// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// @verif player alice = _alice
// @verif player bob = _bob
// @verif constraint s > 0
// @verif constraint b > 0
// @verif constraint s > b
// @verif structural overflow_safe
// @verif structural access_controlled: lock, resolve
// @verif structural payoff_exhaustive
// @verif structural payoff_deterministic
// @verif check nash(hunt, hunt)
// @verif check nash(gather, gather)
// @verif check pareto(hunt, hunt)
// @verif check max_welfare(hunt, hunt)
// @verif property solvency: forall a1 a2, payoff(alice, a1, a2) + payoff(bob, a1, a2) <= 2 * s
// @verif property hunt_recovers_stake: payoff(alice, hunt, hunt) >= s
// @verif property sym: forall a1 a2, payoff(alice, a1, a2) = payoff(bob, a2, a1)
contract StagHuntGame {
    address private immutable _alice;
    address private immutable _bob;
    address private immutable _oracle;
    // @verif param s
    uint256 private immutable _stakeWei;   // high reward for mutual hunting
    // @verif param b
    uint256 private immutable _safeReward;  // safe reward for gathering

    enum Phase { WaitingForJoins, Locked, Resolved }
    Phase private _phase;

    mapping(address => bool) private _joined;
    uint256 private _joinCount;

    // @verif action hunt=false gather=true
    bool private _aliceAction; // false=hunt, true=gather
    // @verif action hunt=false gather=true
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

    constructor(
        address alice_, address bob_, address oracle_,
        uint256 stakeWei_, uint256 safeReward_
    ) {
        require(alice_ != address(0) && bob_ != address(0) && oracle_ != address(0), "ZERO_ADDR");
        require(alice_ != bob_, "SAME_PLAYER");
        require(stakeWei_ > 0, "STAKE_ZERO");
        require(safeReward_ > 0, "SAFE_ZERO");
        require(stakeWei_ > safeReward_, "STAKE_LE_SAFE");

        _alice = alice_;
        _bob = bob_;
        _oracle = oracle_;
        _stakeWei = stakeWei_;
        _safeReward = safeReward_;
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

        // Both hunt: best outcome — (s, s)
        if (!aD && !bD) {
            return _stakeWei;
        }

        // Both gather: safe outcome — (b, b)
        if (aD && bD) {
            return _safeReward;
        }

        // One hunts, one gathers:
        // Hunter gets 0 (hunted alone, failed), gatherer gets b
        if (!aD && bD) {
            // Alice hunts, Bob gathers
            if (who == _alice) return 0;
            return _safeReward;
        } else {
            // Alice gathers, Bob hunts
            if (who == _alice) return _safeReward;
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
