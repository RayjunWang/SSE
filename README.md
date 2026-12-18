# Strong shift equivalence over ℕ

This repository studies Williams’ decision question. Given square nonnegative
integer matrices of possibly different orders, is there a **total computable**
procedure which returns a finite strong shift equivalence word exactly when
one exists?

**Yes.** [The main theorem](SSE.lean),
`WilliamsSSE.strongShiftEquivalence_decidable`, proves the existence of a
total computable solver returning a valid word exactly for strongly shift
equivalent inputs. It covers order zero. The Boolean version is
`WilliamsSSE.strongShiftEquivalence_decision`. Both passed the local Lean
build and [axiom audit](Audit.lean) with only `propext`, `Classical.choice`
and `Quot.sound`. Neither uses QED-E206.

The proof closes the quantitative estimates in
`WilliamsSSE.Timing.feasible` in the [combined proof](Solutions/Sol_WilliamsSSE_direct.lean). The Python implementation is
separate. Its equivalence to the formal solver has not been verified.
The Lean checker certifies positive words. A Python rejection alone
does not constitute a formal negative certificate.

## Quick start

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.12.
The manifest pins Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. No Python packages, credentials
or Prove2Me client are required. The first build needs internet access to
obtain the toolchain, dependencies and binary cache.

```sh
lake exe cache get
lake build SSE
lake env lean -DwarningAsError=true Audit.lean
python3 -B algorithm/williams.py --self-test
python3 -B algorithm/test_codes.py -v
python3 -B algorithm/codes.py examples/codes.json > certificate.json
lake env lean --run Checker.lean certificate.json
```

The final command prints `valid`. The example goes from the two-by-two
all-ones matrix to the one-by-one matrix [2]. The forward column and
reverse row both consist of ones. Their two products give the two inputs.

The [GitHub Actions workflow](.github/workflows/ci.yml) contains the full
Linux setup, build, tests, axiom audit and cross-check. It uses a read-only
checkout and requires no repository secrets. To run it, put the files at
the root of a GitHub repository, retaining the hidden `.github` directory.

## Data and certificates

A code `[n, xs]` gives a square of order `n` with row-major entries. Missing
entries are zero and trailing entries are ignored. Order zero is allowed.
The input to [codes.py](algorithm/codes.py) is a pair of codes. Its output
records that pair under `input` and the result under `word`.

* `null` is the proposed algorithm's negative answer. The Lean checker
  accepts only a list of factors.
* `[]` is the identity certificate on equal decoded matrices.
* Each step `[k, xs, ys]` gives rectangular factors R of shape n × k and S of
  shape k × n, stored in row-major order. The current square must be RS and
  the new square is SR. The last square must equal the target.

[Checker.lean](Checker.lean) reads a file or standard input. It exits with
0 for a valid word, 1 for an invalid word and 2 for an input format error.
The formal proof covers the predicate on decoded natural numbers.
The JSON parser and Python code are outside that proof. The search can be
very expensive. A timeout or exception gives no answer.

For prescribed products, shortest words, fixed lengths and an independent
Python verifier, see the [algorithm guide](algorithm/README.md) and
[search details](algorithm/search.md).


## Reading the proof

[The matrix definitions](Definitions/Def_WilliamsSSE_Matrices.lean) use
the reflexive transitive closure of the moves from RS to SR over the
nonnegative integers. [The certificate definition](Definitions/Def_WilliamsSSE_Words.lean)
checks both factors at each step.

[The combined Lean proof](Solutions/Sol_WilliamsSSE_direct.lean) imports
only the word definitions and targeted Mathlib modules. It includes all
intermediate results and ends in `theorem solution`. [SSE.lean](SSE.lean)
exports it under its full name and derives the Boolean form.
Search for these names in the combined file to follow the main steps.

| Declaration | Role |
| --- | --- |
| `Checks.valid_iff_sse` | Finite lists of rectangular factors witness exactly SSE. |
| `Semi.decide_of_both` | Complementary searches give a total decision algorithm. |
| `Corners.two_corners` | Failure of a prescribed action on recurrent inputs reduces to a primitive failure. |
| `SG.finite_cutoff` | A finite sign–gyration comparison suffices for all periods on growing primitive inputs. |
| `Linear.certificates` | Integer equations and finite images have effective bounds. |
| `computed_lag` | Primitive realization yields a computable lag bound for the negative search. |
| `Timing.feasible` | A common choice of parameters meets all estimates for the two marked graphs. |
| `Timing.primitive_realization` | The finite periodic matching lifts to a positive word after a delay. |
| `parameters_suffice` | The estimates imply the unconditional solver theorem when applied to `Timing.feasible`. |

The proof bounds the lag of one realizable action on equivalent recurrent
inputs. The resulting search can be very large. For background see the
[long manuscript](papers/williams-sse-decision.tex) and the
[signed-word manuscript](papers/williams-sse-signed-proof.tex). The
formal statement and proof in Lean are the reference for this repository.

The combined file can produce an ambiguous-open linter warning for
`Windows`. Lean resolves the name to `Williams.Restriction.Windows`.
The [audit](Audit.lean) checks the actual transitive axiom dependencies.
