# Parameters for the non-systematic input encoding

This folder documents how we chose the parameters of the countermeasure against two attacks on the strong PRF
`F_k(x) = B ·3 vec(k · elt(E(x)))`:

* the **two-query key recovery** of Shin, Kim, Hong and Lee ([ePrint 2026/2928](https://eprint.iacr.org/2026/2928)), which uses
  inputs whose encodings differ by a factor `alpha^s` (related inputs);
* the **integral attack** on the weak-to-strong transformation, which sums outputs over affine subspaces of encodings
  and is blocked when `r_min · cost_min > d − log2 N = 121`.

Both attacks rely on the systematic code. We replace it with a random **non-systematic** code `G ∈ F3^{r'×d}` and encode

```
E(x) = bin1(z) || bin0(z) || 1 || 1,   z = G ·3 x,   entry k at alpha^k,
```

where `z = 2·bin1(z) + bin0(z)` coordinatewise. The input `x` no longer appears in the encoding, so the protocol must
commit to `x` separately and prove that it is binary.

## Chosen parameters

| | Value |
|---|---|
| Input length | `d = 128` |
| Code length | `r' = 191`, so `n = 2r' + 2 = 384` |
| Field | `F_{2^384}` with modulus `X^384 + X^12 + X^3 + X^2 + 1` |
| Output length | `t = 82`, `B ∈ F3^{82×384}` |
| Tail | `1 || 1` |

## Results

**Model (`attack_model.py`).** For each code length `r'`, the expected number of related inputs per branch,
`2^{2d} · 3^{−(r'+2)}` (Shin et al., eq. 12), and the integral-attack criterion with the Gilbert–Varshamov estimate of the
cheapest differential. The script reproduces the published values: `(43, 30)` and cost 91 at `r' = 191`, `2^{−51.5}`
at `r' = 192` and `2^{50}` at `r' = 128`.

| `r'` | `n` | related inputs per branch (eq. 12, s = 2, uncorrected) | `r_min · cost_min` vs 121 |
|---|---|---|---|
| 128 | 258 | `2^{50.0}` | 106, affordable |
| 160 | 322 | `2^{−0.8}` | 143, blocked ×1.18 |
| 170 | 342 | `2^{−16.6}` | 232, blocked ×1.92 |
| **191** | **384** | **`2^{−49.9}`** | **272, blocked ×2.25** |
| 192 | 386 | `2^{−51.5}` | 273, blocked ×2.26 |

**Exhaustive search (`related_inputs.py`).** All inputs and all shifts `s ∈ [1, n−1]` at small sizes, three random codes
per row, with a sparse and a dense irreducible modulus. The systematic encoding is included to show that the search
finds related inputs when they exist.

| encoding | `d` | `r'` | model (log2, per branch) | related inputs over all shifts, sparse / dense |
|---|---|---|---|---|
| systematic | 16 | 7 | −0.3 | 38, 46, 34 / 28, 29, 33 |
| non-systematic | 16 | 16 | 3.5 | 60, 52, 59 / 8, 6, 10 |
| non-systematic | 16 | 18 | 0.3 | 3, 4, 2 / 0, 2, 0 |
| non-systematic | 16 | 20 | −2.9 | 2, 1, 0 / 0, 1, 0 |
| non-systematic | 16 | 24 | −9.2 | 0, 0, 0 / 0, 0, 0 |
| non-systematic | 20 | 30 | −10.7 | 0, 0, 0 / 0, 0, 0 |

The total over all shifts stays within a few times the single-branch prediction, so the margin of about 50 bits at
`r' = 191` covers the other shifts and branches. At the ratio `r' ≈ 1.5·d` of our parameters, no related input appeared.

**Tail (`tail_comparison.py`).** The tail `0 || 1` rules out relations with shift 1 when the modulus has no `X^{n−1}`
term, but the related inputs move to other shifts and the totals do not decrease. We keep `1 || 1`.

**Modulus (`find_modulus.py`, `pentanomial_check.py`).** No irreducible trinomial of degree 384 exists (Swan's theorem),
and `X^384 + X^12 + X^3 + X^2 + 1` is the irreducible pentanomial with the smallest middle exponents (also confirmed with
Sage). Its middle terms lie far below `384 − 128`, so reduction after 128-bit carry-less multiplication is cheap. Repeating
the search with the lowest pentanomial of each degree gives the same picture as above, with no related inputs at
`r' = 24, d = 16` and `r' = 30, d = 20`.

## Corrections from a validation at toy scale

Exhaustive counts and toy attacks (d <= 24, n <= 64) refine three points above.

* **Model of Shin et al.** Their count (eq. 12) omits a factor `(2/3)^F` for the F cells that the
  shift flips, and overestimates the related inputs at s = 2 by a factor 1.5 to 4. With the factor,
  the exhaustive counts match the model.
* **Shift.** With the tail `1 || 1`, the strongest relation is the shift by `alpha` (s = 1), not
  s = 2, and it costs the decoder only one guessed bit. With the factor, at `r' = 191` and our
  modulus (F = 3 at s = 1, F = 4 at s = 2), the model gives `2^{-50.1}` related inputs at s = 1,
  `2^{-52.2}` at s = 2 and about `2^{-49.1}` summed over all shifts. For comparison, the parameters
  of van Baarsen et al. (CCS 2026: `r' = 192`, a single constant one, n = 385) give `2^{-50.5}` at
  s = 1 and `2^{-48.4}` in total, since a single tail bit admits related inputs at every shift.
* **Integral attack.** The attack still succeeded one to two bits beyond the threshold of the cost
  model, which is therefore not conservative to the bit. This is small against the margin at
  `r' = 191`, but it is why the encoding is used with the field inversion
  (`NonSystematicInversionEncoding384`), which removes the additive structure the attack needs
  whatever the cost model says.

## The single pinned differential

The criterion above concerns stacks of `r >= r_min = 3` differentials. A single pinned differential
(r = 1) fits the budget, e.g. `(a, b) = (79, 19)` at 109 bits, but its class `L_0` has size
`Bin(384, 1/2)`, so the attacker must try about `2^112.3` pinnings until one has `|L_0| <= tau = 76`,
as against the many-to-one parameters of [APRR24]. This costs about `2^120` queries and, since one
differential offers only about `3^b` pinnings (`2^30` for b = 19), at least `2^140` operations for the
base points of the cheapest mix of differentials within the budget, before the search for the
`2^82` or so differentials it needs. Without that limit, i.e. if the cheapest differential supplied
every pinning, the count would be about `2^130`. The code alone therefore blocks this route by
about 12 bits in time, while its query count stays below `2^128`. The field inversion of
`NonSystematicInversionEncoding384` removes the route altogether: inversion over `F_{2^n}`, n even,
is differentially 4-uniform (Nyberg 1993), so at most 4 base points share an output difference,
far fewer than the `N = tau + 8 = 84` the attack needs.

## Caveats

Both attack estimates are heuristic. Only the condition `dmin(G) > d` would bound the integral attack unconditionally,
and it needs a code length of at least 455 (`n ≈ 912`). The exhaustive search covers only small sizes.

## Running the scripts

Requirements: Python 3 and NumPy (Sage is optional, for cross-checking the modulus).

```
python3 attack_model.py                 # seconds
python3 find_modulus.py 384 5           # about 10 s
python3 related_inputs.py               # about 20 min, mostly the d = 20 cases
python3 tail_comparison.py              # a few minutes
python3 pentanomial_check.py            # about 15 min
```
