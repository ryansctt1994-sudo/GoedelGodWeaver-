# Nine points on S³: the square-pentagon configuration is a strict local minimum

December 31, 2026. Theorem 1 is proved in Lean 4. Theorems 2 and 3 have short proofs below, and exact computer algebra supplies the two quartics in Theorem 2. Not peer reviewed.

## 1. Results

Let X be a square in one plane of ℝ⁴ and a regular pentagon in the orthogonal plane, all nine points on the unit sphere. Let E(Y) = −Σ_{i<j} log‖Y_i − Y_j‖.

**Theorem 1 (formalized).** There is δ > 0 such that every configuration Y of nine unit vectors with ‖Y_i − X_i‖ < δ for all i satisfies E(Y) ≥ E(X), and E(Y) = E(X) exactly when
Y = V(X) for a linear isometry V. The same holds on the sphere of any radius, for instance √2.

Theorem 1 is not new here: Section 3 of the reconciliation note of December 31 already proves it, by exact computation and an implicit-function argument. What this note adds is a machine-checked
proof of the whole statement, from the definition of E to the isometry V, and a readable derivation of that note's quartic: once the expansion W is known, the rest is completing squares (Section 3).

**Theorem 2 (why the four soft modes exist).** Replace −log r by the Riesz potential r^(−s), or by −r^|s| for −2 < s < 0. Then X is a strict local minimum modulo rotations exactly for
0 ≤ s ≤ 2. The four soft modes have positive curvature for 0 < s < 2 and negative curvature for s < 0 and s > 2. The curvature is zero exactly at s = 0 (logarithmic) and s = 2 (harmonic).

**Theorem 3 (orthogonal polygons).** For p, q ≥ 3, a regular p-gon and a regular q-gon in orthogonal planes form a local minimum of the logarithmic energy exactly for
{p, q} = {3,3}, {3,4}, {4,4}, {4,5}, {5,5}. Only {4,5} has a degenerate Hessian.

Not claimed: that X is a global minimum (still open), any explicit δ (the proof uses compactness), or priority (Section 6).

## 2. What Lean checks

`lean/NinePoint/Statement.lean` states Theorem 1 with every definition written out in Mathlib terms:

```lean
theorem nine_point_statement :
    let X : Fin 9 → EuclideanSpace ℝ (Fin 4) := fun i =>
      if (i : ℕ) < 4 then !₂[cos (2*π*(i:ℕ)/4), sin (2*π*(i:ℕ)/4), 0, 0]
      else !₂[0, 0, cos (2*π*((i:ℕ)-4)/5), sin (2*π*((i:ℕ)-4)/5)]
    let E : (Fin 9 → EuclideanSpace ℝ (Fin 4)) → ℝ :=
      fun Y => ∑ i, ∑ j, if i < j then -Real.log ‖Y i - Y j‖ else 0
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Fin 9 → EuclideanSpace ℝ (Fin 4),
      (∀ i, ‖Y i‖ = 1) → (∀ i, ‖Y i - X i‖ < δ) →
        E X ≤ E Y ∧
        (E Y = E X ↔ ∃ V : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), ∀ i, Y i = V (X i))
```

| file | content |
|---|---|
| `Pairs` | Taylor bounds for −log(1−x) with uniform error |
| `Gauge` | the best-aligned isometry exists and gives six linear equations that remove rotations |
| `Defs`, `Orders123`, `Order4` | scaled variables; the terms of weight 1, 2, 3 cancel; weight 4 is the form W of Section 3 |
| `Lower` | W ≥ (weighted size)/20, and energy difference ≥ W·ρ⁴ − Kρ⁵ |
| `Coord`, `Scale`, `Local`, `LocalMain` | every nearby configuration is described by bounded scaled variables |
| `Energy`, `Main`, `Statement` | translation back to norms, and the theorem |

Two more checked lemmas in `Scale` are `W_eq_quartic_add_squares`, which says that eliminating the other 17 variables from W leaves exactly the quartic of the reconciliation note, and `quartic_pos`, which says that the quartic is
positive away from 0.

To check it yourself with an ordinary Lean installation, run `lake exe cache get` (it downloads a compiled Mathlib; without it Lake would build Mathlib for hours) and then `lake build`, both in `lean/`.
With plain `lean` and Mathlib v4.37.1 on `LEAN_PATH`, run `make -j4` instead. Section 7 says which of these I ran.
Theorems 2 and 3 are not formalized.

## 3. The proof of Theorem 1 for a human reader

**Coordinates.** Write s_j = 2πj/5. The square lies in plane 1 and the pentagon in plane 2. Six of the 27 degrees of freedom are rotations. Of the other 21, four are soft: the pentagon points move into plane 1 by

z_j = (a cos 2s_j + b sin 2s_j, c cos 2s_j + d sin 2s_j).

The other 17 are the in-plane angles t (3) and v, w (4), the mean heights k, m (2 + 2), the alternating height l of the square (2), and the relative tilt g (4). Take a, b, c, d of size ρ and
the other 17 of size ρ². Radial components follow from the unit norms.

**Expansion.** With c_ij = x_i·x_j and X_ij = (y_i·y_j − c_ij)/(1 − c_ij),

E(Y) − E(X) = −½ Σ_{i<j} log(1 − X_ij) = ½ Σ X_ij + ¼ Σ X_ij² + ….

The sum ½ Σ X_ij is a quadratic form in Y − X: with M_ij = 1/(1−c_ij) off the diagonal and diagonal entries ½ (square) and 0 (pentagon), MX = 0, so ½ Σ X_ij = ¼ Σ (Y−X)ᵀM(Y−X), summed over the four coordinates.
Terms of weight 1, 2 and 3 cancel. All terms of weight 4 together are the form W below. I expanded it with computer algebra, and Lean proves the expansion (`Orders123`, `Order4`). It is
the only step here that you would not want to do by hand.

```text
W = (405/4)|g|² + (15/4)|w|² + 4t₃² + 5t₃(ac+bd)
 + (3/2)|l|² + (5/4)l₁(a²−b²−c²+d²) − (5/2)l₂(ab−cd)
 + (11/2)|k|² + (5/2)|v|² + 5(k₂v₁−k₁v₂) + 5v₁(ab+cd) + (5/2)v₂(a²−b²+c²−d²)
 + (15/2)|m|² + (3/2)(t₁²+t₂²) + 5(m₂t₁−m₁t₂)
 + (5/32)[13(A²+B²) + 4AB + 16(ac+bd)²],  A = a²+b², B = c²+d².
```

**Elimination.** The quadratic part in the 17 variables is positive definite: 4·(11/2)(5/2) = 55 > 25 and 4·(15/2)(3/2) = 45 > 25. Completing squares subtracts

- (25/16)(ac+bd)² from t₃,
- (25/96)[(a²−b²−c²+d²)² + 4(ab−cd)²] from l,
- (55/12)[(ab+cd)² + ¼(a²−b²+c²−d²)²] from (k, v).

Put α = a+ib, γ = c+id, P = (ac+bd)², N = (ad−bc)². Then P + N = AB, the second bracket is |α²−γ²|² = A²+B²−2P+2N, and the third is ¼|α²+γ²|² = ¼(A²+B²+2P−2N). Adding up:

- coefficient of A²+B²: 65/32 − 25/96 − 55/48 = 5/8,
- coefficient of AB: 5/8, of P: −5/6, of N: 85/48.

Substituting P = AB − N gives the formula of the reconciliation note:

**Q = (5/8)(A²+B²) − (5/24)AB + (125/48)(ad−bc)²** = (25/48)(A²+B²) + (5/48)(A−B)² + (125/48)(ad−bc)².

It is positive unless a = b = c = d = 0.

**Conclusion.** Given Y near X, choose the isometry U that maximizes Σ⟨UY_i, X_i⟩. This removes the rotations. Define ρ by ρ⁴ = (a²+b²+c²+d²)² + (sum of squares of the other 17). Then
E(Y) − E(X) ≥ W − Kρ⁵ ≥ ρ⁴/20 − Kρ⁵, which is positive for small ρ > 0. If ρ = 0 then UY = X. ∎

## 4. Proof of Theorem 2

Put n = 1 + s/2, and scale the pair potential so that its derivative in t = x·y is (1−t)^(−n). This is a positive multiple of the potential in the theorem. X is critical for every potential, because at each point the vectors to
the points at a given distance add up to a multiple of that point. The second-order energy splits into the following blocks. D = 1 − cos θ runs over the differences within one polygon.

1. **Soft modes a, b, c, d.** Coefficient n − [(1+x)ⁿ − (1−x)ⁿ]/(2x) per |z_j|², with x = 1/√5. The first term comes from the square. The second uses cos 72° − cos 144° = √5/2 and
   1/(1−cos 72°) = 1+x, 1/(1−cos 144°) = 1−x.
   Let h(n) = (1+x)ⁿ − (1−x)ⁿ − 2xn. Then h(0) = h(1) = h(2) = 0. Its second derivative vanishes for exactly one n, so h has no other zeros. As h → ∞ for n → ∞, h is
   positive on (2,∞), negative on (1,2) and positive on (0,1). The coefficient is −h(n)/(2x).
2. **Alternating height of the square.** ½(5n/2 − 2 + 2^(1−n)), positive for n ≥ 1.
3. **Relative tilt.** (5n/2)|G + Mᵀ|². Its kernel consists of four rotations.
4. **In-plane modes.** The potential is a convex function of the angle for 1 ≤ n ≤ 2: its second derivative is D^(−n)[1 + (n−1)(2−D)] > 0. So these are positive except for the two in-plane rotations.
5. **Mean height of the p-gon with the first in-plane mode of the q-gon.** This block is positive if 2[nq/2 + Σ_p D^(1−n)]·Σ_q D^(1−n)[1+(n−1)(2−D)] > pq. For 1 ≤ n ≤ 2 the arithmetic-geometric mean inequality gives
   Σ D^(1−n) ≥ 3·2^(−1/3) > 2.38 for the square and ≥ 4·(16/25)^(1/4) > 3.57 for the pentagon, and the bracket is at least 1 because D ≤ 2. The left side is then at least 34 for (p,q) = (4,5) and at least 26 for (5,4), and pq = 20.

So for 0 < s < 2 the Hessian is positive except along rotations. For −2 < s < 0 and s > 2 it has at least four negative eigenvalues. At s = 0 and s = 2 the quartic decides, by the argument of Section 3:

| energy | quartic after eliminating the other variables |
|---|---|
| s = 0, −Σ log r | (5/8)(A²+B²) − (5/24)AB + (125/48)(ad−bc)² |
| s = 2, Σ r⁻² | (12/7)(A²+B²) + (4/7)AB + (321/56)(ad−bc)² |

Both are positive definite. ∎

## 5. Proof of Theorem 3

The same blocks for a p-gon and a q-gon, now with n = 1. Since Σ_{k=1}^{q−1} cos(mθ_k)/(1−cos θ_k) = (q²−1)/6 − m(q−m), moving the q-gon out of its plane in Fourier mode m, 2 ≤ m ≤ q−2, costs

¼[p/2 − (m−1)(q−1−m)]·Σ|z_j|².

All other blocks are positive modulo rotations: the in-plane modes by convexity, the tilt as before, and the coupled block because its condition 2(p−1+q/2)(q−1) > pq says (q−2)(p+q−1) > 0. So the Hessian is nonnegative exactly when

(m−1)(q−1−m) ≤ p/2 for 2 ≤ m ≤ q−2, and the same with p and q exchanged.

Let q ≥ p. If q ≥ 6, then m = 2 gives q − 3 ≤ p/2 ≤ q/2, so q = 6, and then m = 3 gives 4 ≤ p/2 ≤ 3, which is impossible. So q ≤ 5. For q = 5 the condition is p ≥ 4, and for q ≤ 4 it always holds.
Equality occurs only for {4,5}, in the modes m = 2, 3 of the pentagon. The four strict cases are local minima because their Hessians are positive modulo rotations, and {4,5} is Theorem 1. In every other case an eigenvalue is negative. ∎

## 6. Related work

- **The soft modes were known for harmonic energy.** Ballinger, Blekherman, Cohn, Giansiracusa, Kelly and Schürmann (arXiv math/0611451, Section 3.3) report X as the apparent minimum of Σ r⁻² for nine points in ℝ⁴, call it a degenerate
  minimum, and describe the same four directions. The pages I read give no quartic. Theorem 2 explains why the same modes appear for the logarithm.
- Dragnev and Musin (arXiv 1909.09909) settle the logarithmic local minima for six points on S³. Musin (arXiv 2001.04067) conjectures the pattern up to eight points, which includes {3,4} and {4,4}.
- **The same five pairs maximize volume.** Horváth and Lángi (arXiv 1402.6496, six points) and Medgyes (arXiv 2610.26886, seven to ten points) show that the largest inscribed 4-polytopes with six to ten vertices are exactly the five pairs in Theorem 3.
- A short search found no earlier proof of Theorems 1 to 3 and no Lean formalization. That does not establish priority.

## 7. Checks

| check | result |
|---|---|
| `make -j4` in `lean/`, from a clean unzip into an empty directory | exit 0. No `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. About 4 minutes on 4 cores |
| `leanchecker` on all 13 compiled modules (Lean's separate kernel replay) | all accepted |
| `leanchecker` on `checks/kernel_control.lean`, which smuggles in a false theorem | rejected, as it should be |
| `lake build` | exit 0, with Mathlib 4.37.1 from the Nix package cache linked in by hand. The download step itself is untested, because this session has no access to Mathlib's repository |
| `python checks/polygon_pairs.py` | full numerical Hessian against the formulas of Section 5 for all 55 pairs 3 ≤ p ≤ q ≤ 12: no mismatch, and the list of Theorem 3 comes out |
| `python checks/riesz_modes.py` | Hessian against the formula of Section 4 at 13 exponents, against the 27 eigenvalues in the reconciliation note (s = 0) and against the 27 published by Ballinger et al. (s = 2): all agree. Both quartics recomputed exactly and compared with 60-digit energies: all agree |

The numerical checks support Theorems 2 and 3; their proofs are Sections 4 and 5. The two quartics are exact computer algebra. The logarithmic one is also proved in Lean, the harmonic one is not.
Saved output is in `checks/out_*.txt`.
