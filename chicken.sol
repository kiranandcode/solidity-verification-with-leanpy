// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// @verif player alice = _alice
// @verif player bob = _bob
// @verif constraint s > 0
// @verif structural overflow_safe
// @verif structural access_controlled: lock, resolve
// @verif structural payoff_exhaustive
// @verif structural payoff_deterministic
// @verif check nash(swerve, straight)
// @verif check nash(straight, swerve)
// @verif check pareto(swerve, swerve)
// @verif check pareto(swerve, straight)
// @verif check pareto(straight, swerve)
// @verif property solvency: forall a1 a2, payoff(alice, a1, a2) + payoff(bob, a1, a2) <= 2 * s
// @verif property sym: forall a1 a2, payoff(alice, a1, a2) = payoff(bob, a2, a1)
contract ChickenGame {
    address private immutable _alice;
    address private immutable _bob;
    address private immutable _oracle;
    // @verif param s
    uint256 private immutable _stakeWei;

    enum Phase { WaitingForJoins, Locked, Resolved }
    Phase private _phase;

    mapping(address => bool) private _joined;
    uint256 private _joinCount;

    // @verif action swerve=false straight=true
    bool private _aliceAction; // false=swerve, true=straight
    // @verif action swerve=false straight=true
    bool private _bobAction;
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
        unchecked { _joinCount += 1; }
    }

    function lock() external onlyOracle {
        require(_phase == Phase.WaitingForJoins, "BAD_PHASE");
        require(_joinCount == 2, "NOT_READY");
        _phase = Phase.Locked;
    }

    function resolve(bool aliceAction, bool bobAction) external onlyOracle {
        require(_phase == Phase.Locked, "NOT_LOCKED");
        require(!_hasResult, "ALREADY_RESOLVED");

        _aliceAction = aliceAction;
        _bobAction = bobAction;
        _hasResult = true;
        _phase = Phase.Resolved;
    }

    // @verif payoff(alice, bob)
    function _entitlement(address who) internal view returns (uint256) {
        bool aD = _aliceAction;
        bool bD = _bobAction;

        // Both swerve: split pot evenly — (s/2, s/2)
        // We model this as each gets s (their own stake back) for simplicity
        // since the payoff matrix uses symbolic s.
        // Game-theoretic payoffs: swerve/swerve = (s, s)
        if (!aD && !bD) {
            return _stakeWei;
        }

        // Both straight: crash — (0, 0)
        if (aD && bD) {
            return 0;
        }

        // One swerves, one goes straight:
        // Straight player gets full pot (2*s), swerve player gets 0
        if (!aD && bD) {
            // Alice swerves, Bob goes straight
            if (who == _alice) return 0;
            return 2 * _stakeWei;
        } else {
            // Alice goes straight, Bob swerves
            if (who == _alice) return 2 * _stakeWei;
            return 0;
        }
    }

    function withdraw() external onlyPlayer {
        require(_phase == Phase.Resolved, "NOT_RESOLVED");

        uint256 entitlement = _entitlement(msg.sender);
        uint256 already = _withdrawn[msg.sender];
        require(entitlement > already, "NOTHING_TO_WITHDRAW");

        uint256 amount = entitlement - already;
        _withdrawn[msg.sender] = entitlement;

        (bool ok, ) = payable(msg.sender).call{value: amount}("");
        require(ok, "TRANSFER_FAIL");
    }

    receive() external payable { revert("NO_DIRECT_PAY"); }
    fallback() external payable { revert("NO_FALLBACK"); }
}
