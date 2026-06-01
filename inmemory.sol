// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// @verif player alice = _alice
// @verif player bob = _bob
// @verif constraint s > 0
// @verif constraint b > 0
// @verif constraint b < s
// @verif check strict_dominance(cooperate, alice)
// @verif check strict_dominance(cooperate, bob)
// @verif check nash(cooperate, cooperate)
// @verif check pareto(cooperate, cooperate)
// @verif check not_pareto(defect, defect)
// @verif check max_welfare(cooperate, cooperate)
//
// Structural properties:
// @verif structural overflow_safe
// @verif structural access_controlled: lock, oracle
// @verif structural payoff_exhaustive
// @verif structural payoff_deterministic
//
// User-stated properties:
// @verif property solvency: forall a1 a2, payoff(alice, a1, a2) + payoff(bob, a1, a2) <= 2 * s
// @verif property coop_recovers: payoff(alice, cooperate, cooperate) >= s
// @verif property sym: forall a1 a2, payoff(alice, a1, a2) = payoff(bob, a2, a1)
contract PrisonersDilemmaMechanism {
    address private immutable _alice;
    address private immutable _bob;
    address private immutable _oracle;
    // @verif param s
    uint256 private immutable _stakeWei;

    // Unilateral defection burn amount (must be > 0.01 ether and <= stakeWei).
    // @verif param b
    uint256 private constant _BURN_UNILATERAL_WEI = 11_000_000_000_000_000; // 0.011 ether

    enum Phase {
        WaitingForJoins,
        Locked,
        Resolved
    }

    Phase private _phase;

    mapping(address => bool) private _joined;
    uint256 private _joinCount;

    // @verif action cooperate=false defect=true
    bool private _aliceAction; // false=cooperate, true=defect
    // @verif action cooperate=false defect=true
    bool private _bobAction;   // false=cooperate, true=defect
    bool private _hasResult;

    mapping(address => uint256) private _withdrawn;

    modifier onlyOracle() {
        require(msg.sender == _oracle, "ONLY_ORACLE");
        _;
    }

    modifier onlyPlayer() {
        require(msg.sender == _alice || msg.sender == _bob, "ONLY_PLAYER");
        _;
    }

    constructor(address alice_, address bob_, address oracle_, uint256 stakeWei_) {
        require(alice_ != address(0) && bob_ != address(0) && oracle_ != address(0), "ZERO_ADDR");
        require(alice_ != bob_, "SAME_PLAYER");
        require(stakeWei_ > 0, "STAKE_ZERO");
        require(_BURN_UNILATERAL_WEI <= stakeWei_, "BURN_GT_STAKE");
        require(_BURN_UNILATERAL_WEI > 10_000_000_000_000_000, "BURN_NOT_GT_0P01"); // > 0.01 ether

        _alice = alice_;
        _bob = bob_;
        _oracle = oracle_;
        _stakeWei = stakeWei_;
        _phase = Phase.WaitingForJoins;
    }

    function join() external payable onlyPlayer {
        require(_phase == Phase.WaitingForJoins, "NOT_JOIN_PHASE");
        require(!_joined[msg.sender], "ALREADY_JOINED");
        require(msg.value == _stakeWei, "BAD_STAKE");

        _joined[msg.sender] = true;
        unchecked {
            _joinCount += 1;
        }
    }

    function lock() external onlyOracle {
        require(_phase == Phase.WaitingForJoins, "BAD_PHASE");
        require(_joinCount == 2, "NOT_READY");
        _phase = Phase.Locked;
    }

    function ready() external view returns (bool) {
        return (_joinCount == 2);
    }

    function oracle(bool aliceIsSecondAction, bool bobIsSecondAction, bool isFinalRound) external onlyOracle {
        require(_phase == Phase.Locked, "NOT_LOCKED");
        require(!_hasResult, "ALREADY_RESOLVED");
        require(isFinalRound, "NOT_FINAL");

        // Legacy parameter names: these are action flags.
        // false => cooperate, true => defect.
        _aliceAction = aliceIsSecondAction;
        _bobAction = bobIsSecondAction;

        _hasResult = true;
        _phase = Phase.Resolved;
    }

    function claimable(address who) external view returns (uint256) {
        if (who != _alice && who != _bob) return 0;

        // Before both joined, nothing is claimable (prevents early withdrawals).
        if (_joinCount < 2) return 0;

        // While locked and before oracle result, expose 0 (no withdraw allowed anyway).
        if (_phase != Phase.Resolved) return 0;

        uint256 entitlement = _entitlement(who);
        uint256 already = _withdrawn[who];
        if (already >= entitlement) return 0;
        return entitlement - already;
    }

    function withdraw() external onlyPlayer {
        // Must revert after lock() and before oracle() publishes the result.
        require(_phase != Phase.Locked, "LOCKED_NO_WITHDRAW");

        // Also disallow withdrawals before both joined (server flow joins both anyway).
        require(_joinCount == 2, "NOT_READY");

        require(_phase == Phase.Resolved, "NOT_RESOLVED");

        uint256 entitlement = _entitlement(msg.sender);
        uint256 already = _withdrawn[msg.sender];
        require(entitlement > already, "NOTHING_TO_WITHDRAW");

        uint256 amount = entitlement - already;
        _withdrawn[msg.sender] = entitlement;

        (bool ok, ) = payable(msg.sender).call{value: amount}("");
        require(ok, "TRANSFER_FAIL");
    }

    // @verif payoff(alice, bob)
    function _entitlement(address who) internal view returns (uint256) {
        // Requires resolved phase.
        bool aD = _aliceAction;
        bool bD = _bobAction;

        // CC: refund full stake each.
        if (!aD && !bD) {
            return _stakeWei;
        }

        // DD: burn 50% of each stake, refund remaining 50% each.
        if (aD && bD) {
            return _stakeWei / 2;
        }

        // Unilateral defection:
        // Defector gets 0.
        // Cooperator gets own stake back + (stake - burn) from defector.
        uint256 transferPart = _stakeWei - _BURN_UNILATERAL_WEI;

        if (!aD && bD) {
            // Alice cooperates, Bob defects.
            if (who == _alice) return _stakeWei + transferPart;
            return 0;
        } else {
            // Alice defects, Bob cooperates.
            if (who == _bob) return _stakeWei + transferPart;
            return 0;
        }
    }

    // Optional getters (do not conflict with required interface)
    function stakeWei() external view returns (uint256) {
        return _stakeWei;
    }

    function players() external view returns (address aliceAddr, address bobAddr) {
        return (_alice, _bob);
    }

    function oracleAddress() external view returns (address) {
        return _oracle;
    }

    function phase() external view returns (uint8) {
        return uint8(_phase);
    }

    receive() external payable {
        revert("NO_DIRECT_PAY");
    }

    fallback() external payable {
        revert("NO_FALLBACK");
    }
}