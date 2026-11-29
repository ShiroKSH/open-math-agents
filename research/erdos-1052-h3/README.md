# Erdős 1052, step H3

Research notes for the [uniform bound on smooth successors](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3). The uniform bound remains open.

- `Erdos1052SmoothBudget.lean` bounds the number of smooth successors in terms of the exponents of 2 and 11 in the unitary perfect number. The two proofs distinguish the Mersenne primes from the primes whose successor is divisible by 11.
- `PrimeSeedExponents.lean` gives exact valuations for prime divisors of the two seed factors and the resulting unique larger supplier when the exponents are in the specified classes.
- `smooth_eleven_forest.py` checks finite prime-successor profiles with exact rational arithmetic. Two verified profiles through $10^{14}$ have product intervals that still contain 2 after bounding the tail.

## Reproduce

From the repository root, follow [the Lean setup](../../VERIFY.md), then build the first reduction and run the two files.

```bash
bash tools/check.sh proofs/Erdos1052.erdos_1052.R1.H1.lean .oma/erdos1052-r1-verdict.json
(
  cd .oma/formal-conjectures
  lake env lean ../../research/erdos-1052-h3/Erdos1052SmoothBudget.lean
  lake env lean ../../research/erdos-1052-h3/PrimeSeedExponents.lean
)
```

Python 3.10 or newer verifies primality, successor factorizations, and interval comparisons for the two displayed profiles.

```bash
python3 research/erdos-1052-h3/smooth_eleven_forest.py --witness
```

The detailed calculation was also recorded as note 378698 on the step.
