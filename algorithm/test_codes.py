"""Standard-library regression tests for the two encodings."""
import copy
import json
from pathlib import Path
import unittest

import codes
import products
import verify

HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


class SolverTests(unittest.TestCase):
    def test_encoding(self):
        self.assertEqual(codes.decode([0, [123]]), [])
        self.assertEqual(codes.decode([2, [1, 2, 3]]), [[1, 2], [3, 0]])
        self.assertEqual(codes.decode([1, [7, 8]]), [[7]])
        for bad in ([True, []], [-1, []], [0, [-2]], [2, [False]], [1], {}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                codes.decode(bad)

    def test_endpoints(self):
        self.assertEqual(codes.solve([[0, [1]], [0, []]]), [])
        self.assertEqual(codes.solve([[0, []], [1, []]]), [[1, [], []]])
        self.assertEqual(codes.solve([[1, []], [0, []]]), [[0, [], []]])
        self.assertIsNone(codes.solve([[1, [2]], [1, [3]]]))
        self.assertIsNone(codes.solve([[0, []], [1, [1]]]))

    def test_order_change(self):
        pair = read("../examples/codes.json")
        self.assertEqual(codes.solve(pair), read("../examples/valid.json")["word"])

    def test_scalar_pairs(self):
        for i in range(5):
            for j in range(5):
                with self.subTest(i=i, j=j):
                    result = codes.solve([[1, [i]], [1, [j]]])
                    self.assertEqual(result, [] if i == j else None)

    def test_certificates(self):
        for name in ("defect", "shrink", "square-zero", "three"):
            with self.subTest(name=name):
                data = read(name + "-input.json")
                cert = read(name + "-word.json")
                verify.verify(cert, data)
                shorter = products.exact(*data[:2], cert["length"] - 1, *data[2:])
                self.assertIsNone(shorter)
                found = products.shortest(*data)
                verify.verify(found, data)
                self.assertEqual((found["length"], found["delay"]),
                                 (cert["length"], cert["delay"]))

    def test_tampering(self):
        data = read("three-input.json")
        cert = read("three-word.json")
        for field in ("forward", "reverse"):
            bad = copy.deepcopy(cert)
            bad[field][0][0] += 1
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify.verify(bad, data)
        bad = copy.deepcopy(cert)
        bad["word"][0][0][0][0] += 1
        with self.assertRaises(ValueError):
            verify.verify(bad, data)
        for key, new in (("delay", 1), ("length", 100), ("exists", False)):
            with self.subTest(field=key), self.assertRaises(ValueError):
                verify.verify(dict(cert, **{key: new}), data)


if __name__ == "__main__":
    unittest.main()
