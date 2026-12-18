# Strong shift equivalence over the nonnegative integers

The [Lean theorem](../SSE.lean) proves decidability. The Python implementation is separate and has not been formally verified. The programs use exact arithmetic and Python's standard library. Run with assertions enabled. The recorded runs used CPython 3.12.14.

## Try one example

From the directory containing the three programs, run

```text
python -B williams.py three-input.json
python -B products.py three-input.json
python -B verify.py three-word.json three-input.json
```

The [input](three-input.json) asks for a word from the two by two all-ones matrix to the scalar 2 with prescribed forward column (4,4), allowing a delay. The solver accepts, the search produces a word of length three and delay zero, and the checker accepts the [saved word](three-word.json). You can check this example directly. Use the all-ones matrix and the identity as factors twice, followed by the column of ones and the row of ones. A shorter positive length is impossible because the product of the forward and reverse rectangles would have every entry divisible by four, whereas neither the matrix nor its square does. Different matrix orders exclude length zero.

## Data and commands

Matrices are JSON arrays of rows, with `[]` for order zero. Use `[A,B]` for the unrestricted problem. Use `[A,B,R]` to prescribe the forward product $RB^a$ for some integer $a\ge0$. Here $A,B$ are square matrices of nonnegative integers, and $R$ is an integer rectangle with a row for each row of $A$ and a column for each column of $B$. Negative entries in $R$ and an initial failure of $AR=RB$ are both allowed. For example `[[[6]],[[6]],[[3]]]` is accepted. Replacing the three by five gives a rejection.

| Command | Meaning |
| --- | --- |
| `python -B williams.py input.json` | Decide existence at any length using the proposed theorem. |
| `python -B products.py input.json` | Decide, then find a shortest word if one exists. With a prescribed product minimize the delay among shortest words. |
| `python -B products.py --length 2 input.json` | Test length two only, using the separate fixed-length proof. Replace 2 with any nonnegative length. |
| `python -B products.py --products 2 input.json` | For input `[A,B]`, give the pairs of forward and reverse products at that length as a finite union of linear sets. |
| `python -B verify.py word.json input.json` | Verify a positive word and its products against the supplied input. The input file is optional. |
| `python -B williams.py --self-test` | Run the embedded regressions. |

Without a filename each program reads JSON on standard input. For the verifier this means a single certificate with its input inside. For a separate check against the intended problem, give both filenames as above.

The **standalone verifier** needs only [verify.py](verify.py). It checks every rectangle entry, both products at each step, the two accumulated products, their lag identities and the prescribed forward product when present. It checks the given length and delay, with no claim of minimality. A negative answer has no positive word certificate. An error, timeout or resource interruption gives no decision. The finite searches can be extremely large even on small inputs. These programs do not implement the space optimization of the manuscript.

## Additional examples

* [Initial defect](defect-input.json) and [one-step word](defect-word.json). The defect disappears after one delay.
* [Square-zero input](square-zero-input.json) and [two-step word](square-zero-word.json). The requested forward matrix becomes zero after one delay. The two nonzero endpoints rule out a one-step word with this product.
* [Empty target](shrink-input.json) and [three-step word](shrink-word.json). The nilpotence index gives a matching lower bound.
* [All product pairs at length one for two scalar zero matrices](zero-union.json). The two axes give an infinite set of pairs. The origin is also listed separately. Representations can overlap.

The code and proofs were developed as research evidence. A successful check of an individual word can be used independently of the general decision theorem.
