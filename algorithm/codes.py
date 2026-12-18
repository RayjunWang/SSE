"""Run the proposed solver on the exact input convention of WilliamsSSE.

Input: [[m,xs],[n,ys]]. Output: {"input": ..., "word": null or triples}.
A negative result (null) depends on the manuscript's decision argument.
An empty word ([]) is positive. A returned list can be passed to Checker.lean.
"""

import argparse
import json
import sys

from products import shortest
from verify import verify


def decode(code):
    if not isinstance(code, list) or len(code) != 2:
        raise ValueError("expected [order, entries]")
    n, xs = code
    if type(n) is not int or n < 0 or not isinstance(xs, list):
        raise ValueError("expected natural order and a list")
    if any(type(x) is not int or x < 0 for x in xs):
        raise ValueError("entries must be natural numbers")
    data = xs[:n * n] + [0] * max(0, n * n - len(xs))
    return [data[i * n:(i + 1) * n] for i in range(n)]


def flatten(matrix):
    return [value for row in matrix for value in row]


def solve(pair):
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError("expected exactly two matrix codes")
    a, b = map(decode, pair)
    if a == b:
        return []
    proof = shortest(a, b)
    if proof is None:
        return None
    verify(proof, [a, b])
    return [[len(s), flatten(r), flatten(s)] for r, s in proof["word"]]


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?")
    args = parser.parse_args()
    if args.file:
        with open(args.file, encoding="utf-8-sig") as f:
            pair = json.load(f)
    else:
        pair = json.load(sys.stdin)
    print(json.dumps({"input": pair, "word": solve(pair)}))


if __name__ == "__main__":
    main()
