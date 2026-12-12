"""Check the frozen certificate, every integer overlap and the strict comparison."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import sys

from audit import audit
from verify import overlaps, verify

HERE = Path(__file__).resolve().parent
PREVIOUS = Fraction(3549954051966237470849502470419086492884483,
                    9321014594698346391188757246770994848202752)
IVERS = Fraction(1733376001926348822817726944720952980015,
                 4551276657567551948822635374399899828224)
QUANTAEGIS = Fraction(98531018124013948604279905, 258710125397530643387121664)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    path = HERE / "construction.json"
    expected = json.loads((HERE / "claim.json").read_text())
    require(sha256(path.read_bytes()).hexdigest() == expected["sha256"], "witness digest")
    value = verify(path)
    direct, by_shift = audit(path)
    data = json.loads(path.read_text())
    n, d, h = data["N"], data["D"], data["H"]
    require((n, d) == (6848, 2**54), "unexpected grid or denominator")
    require(len(by_shift) == 2*n-1, "incomplete shift scan")
    packed = list(overlaps(h, d))
    require(packed == [by_shift[k] for k in range(1-n, n)], "shift discrepancy")
    top = max(packed)
    require(top == int(expected["peak"]), "peak mismatch")
    require([i-n+1 for i, t in enumerate(packed) if t == top] == expected["shifts"],
            "maximizer mismatch")
    require(direct == value == Fraction(expected["fraction"]), "incorrect fraction")
    ceiling = Fraction(expected["ceiling"])
    require(ceiling - Fraction(1, 10**18) < value <= ceiling, "rounding mismatch")
    require(value < IVERS < PREVIOUS < QUANTAEGIS, "strict improvement failed")
    if len(sys.argv) >= 2:
        previous = Path(sys.argv[1])
        require(sha256(previous.read_bytes()).hexdigest() ==
                "8effad3e65d839377aefab946a26fc0992b64772d0f0aa7668ed5b37fd7991e8",
                "wrong PR 709 file")
        require(verify(previous) == PREVIOUS, "incorrect baseline")
    if len(sys.argv) == 3:
        ivers = Path(sys.argv[2])
        require(sha256(ivers.read_bytes()).hexdigest() ==
                "60ebe9ffa29413721e24b2e2b262e5dad5de8b3f3f15f539e9916dbe0ce1d63a",
                "wrong PR 710 file")
        iv = json.loads(ivers.read_text())
        direct_iv, shifts_iv = audit(ivers)
        require(direct_iv == verify(ivers) == IVERS, "incorrect Ivers baseline")
        require(list(overlaps(iv["H"], iv["D"])) ==
                [shifts_iv[k] for k in range(1-iv["N"], iv["N"])], "Ivers mismatch")
    print("All", len(packed), "integer coefficients agree.")
    print("Exact gain over PR 710:", IVERS - value)
    print("Exact gain over PR 709:", PREVIOUS - value)
    print("Exact gain over QUANTÆGIS:", QUANTAEGIS - value)
    print("PASS")


if __name__ == "__main__":
    main()
