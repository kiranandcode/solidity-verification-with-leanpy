"""Error types for the verification pipeline."""


class UnsupportedContractError(Exception):
    """Raised when a contract uses Solidity features not supported by the verifier."""
