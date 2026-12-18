"""Validate a positive word from JSON using only natural matrix multiplication.

Usage: python verify.py [certificate.json [original-input.json]]
With no filename read a certificate on standard input. This program checks
the word and any specified product. It does not verify shortest length,
minimal delay, or a negative answer.
"""

import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sequence(x):
    return isinstance(x, (tuple, list))


def rectangle(x, m, n, signed=False):
    require(sequence(x) and len(x) == m, "wrong number of rows")
    require(all(sequence(row) and len(row) == n for row in x), "wrong row width")
    require(all(type(v) is int and (signed or v >= 0)
                for row in x for v in row), "invalid entry")
    return [list(row) for row in x]


def query(x):
    require(sequence(x) and len(x) in (2, 3) and
            sequence(x[0]) and sequence(x[1]), "invalid input")
    m, n = len(x[0]), len(x[1])
    out = [rectangle(x[0], m, m), rectangle(x[1], n, n)]
    if len(x) == 3:
        out.append(rectangle(x[2], m, n, signed=True))
    return out


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def times(A, B, width):
    # width is required since B may have zero rows.
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(width)] for i in range(len(A))]


def power(A, exponent):
    n, M = len(A), identity(len(A))
    while exponent:
        if exponent % 2:
            M = times(M, A, n)
        exponent //= 2
        if exponent:
            A = times(A, A, n)
    return M


def verify(c, expected=None):
    require(type(c) is dict and c.get("exists") is True, "expected a positive word")
    data = query(c["input"])
    if expected is not None:
        require(query(expected) == data, "word is for a different input")
    A, B = data[:2]
    m, n = len(A), len(B)
    word = c["word"]
    require(sequence(word) and type(c["length"]) is int and
            c["length"] == len(word), "incorrect length")
    X, F, G = A, identity(m), identity(m)
    for i, step in enumerate(word, 1):
        require(sequence(step) and len(step) == 2 and sequence(step[1]), "invalid step")
        h, k = len(X), len(step[1])
        U, V = rectangle(step[0], h, k), rectangle(step[1], k, h)
        require(times(U, V, h) == X, f"incorrect first product at step {i}")
        X = times(V, U, k)
        F, G = times(F, U, k), times(V, G, m)
    require(X == B, "incorrect final matrix")
    require(rectangle(c["forward"], m, n) == F, "incorrect forward product")
    require(rectangle(c["reverse"], n, m) == G, "incorrect reverse product")
    require(times(F, G, m) == power(A, len(word)) and
            times(G, F, n) == power(B, len(word)), "incorrect lag products")
    if len(data) == 3:
        a = c["delay"]
        require(type(a) is int and a >= 0, "invalid delay")
        require(times(data[2], power(B, a), n) == F, "wrong prescribed product")
    else:
        require(c["delay"] is None, "unexpected delay")
    return True


def read(name):
    with open(name, encoding="utf-8-sig") as f:
        return json.load(f)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 3 or sys.argv[1:2] in (["-h"], ["--help"]):
        print(__doc__)
        sys.exit(0 if len(sys.argv) <= 3 else 2)
    try:
        certificate = read(sys.argv[1]) if len(sys.argv) >= 2 else json.load(sys.stdin)
        if len(sys.argv) == 3:
            verify(certificate, query(read(sys.argv[2])))
        else:
            verify(certificate)
    except (ValueError, TypeError, KeyError, OSError) as error:
        print(json.dumps({"verified": False, "error": str(error)}))
        sys.exit(1)
    print(json.dumps({"verified": True, "length": certificate["length"],
                      "delay": certificate["delay"], "separate_input": len(sys.argv) == 3}))
