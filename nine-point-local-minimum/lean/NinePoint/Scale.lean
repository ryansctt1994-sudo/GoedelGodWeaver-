import Mathlib
import NinePoint.Coord
open Real
namespace Nine
variable (C S : ℝ) (v : Fin 31 → ℝ)

/-! configuration described by the scaled variables `v` (`v 30 = ρ`) -/
noncomputable def cA (i : Fin 4) : ℝ := (1 + v 30^4 * nu v i) * e1 i - v 30^2 * th v i * e2 i
noncomputable def cB (i : Fin 4) : ℝ := (1 + v 30^4 * nu v i) * e2 i + v 30^2 * th v i * e1 i
noncomputable def cQ1 (i : Fin 4) : ℝ := v 30^2 * q1 v i
noncomputable def cQ2 (i : Fin 4) : ℝ := v 30^2 * q2 v i
noncomputable def cU1 (j : Fin 5) : ℝ := v 30 * z1 C S v j + v 30^2 * P1 C S v j
noncomputable def cU2 (j : Fin 5) : ℝ := v 30 * z2 C S v j + v 30^2 * P2 C S v j
noncomputable def cG (j : Fin 5) : ℝ := (1 + v 30^2 * RR C S v j + v 30^3 * ep v j) * f1 C j - v 30^2 * ta C S v j * f2 C S j
noncomputable def cH (j : Fin 5) : ℝ := (1 + v 30^2 * RR C S v j + v 30^3 * ep v j) * f2 C S j + v 30^2 * ta C S v j * f1 C j

lemma pair_c (i : Fin 4) (j : Fin 5) :
    cA v i * cU1 C S v j + cB v i * cU2 C S v j + cQ1 v i * cG C S v j + cQ2 v i * cH C S v j = Xc C S v i j := by
  unfold cA cB cQ1 cQ2 cU1 cU2 cG cH Xc ct1 ct0 cr cm cl; ring

lemma pair_s (w : ℝ) (i k : Fin 4) (h : w * (1 - ec i k) = 1) :
    w * (1 - (cA v i * cA v k + cB v i * cB v k + cQ1 v i * cQ1 v k + cQ2 v i * cQ2 v k)) = 1 - Xs v w i k := by
  unfold cA cB cQ1 cQ2 Xs s1 s0 sm es; unfold ec at h ⊢; linear_combination h

lemma pair_p (w : ℝ) (j k : Fin 5) (h : w * (1 - fc C S j k) = 1) :
    w * (1 - (cU1 C S v j * cU1 C S v k + cU2 C S v j * cU2 C S v k + cG C S v j * cG C S v k + cH C S v j * cH C S v k))
      = 1 - Xp C S v w j k := by
  unfold cU1 cU2 cG cH Xp p2 p1 p0 pm fs; unfold fc at h ⊢; linear_combination h

lemma ec1 (i : Fin 4) : (1:ℝ) * (1 - ec i (i+1)) = 1 := by fin_cases i <;> simp [ec, e1, e2]
lemma ec2 : (1/2:ℝ) * (1 - ec 0 2) = 1 ∧ (1/2:ℝ) * (1 - ec 1 3) = 1 := by constructor <;> simp [ec, e1, e2] <;> norm_num
lemma fc1 (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (j : Fin 5) : (6+4*C)/5 * (1 - fc C S j (j+1)) = 1 := by
  fin_cases j <;> simp [fc, f1, f2] <;> grind
lemma fc2 (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (j : Fin 5) : (4-4*C)/5 * (1 - fc C S j (j+2)) = 1 := by
  fin_cases j <;> simp [fc, f1, f2] <;> grind

lemma PS_eq_DE (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) :
    PS C (cA v) (cB v) (cQ1 v) (cQ2 v) (cU1 C S v) (cU2 C S v) (cG C S v) (cH C S v) = DE C S v := by
  unfold PS DE
  simp only [pair_c, pair_s v 1 _ _ (ec1 _), pair_s v _ _ _ ec2.1, pair_s v _ _ _ ec2.2,
    pair_p C S v _ _ _ (fc1 C S hC hS _), pair_p C S v _ _ _ (fc2 C S hC hS _)]

lemma DE_zero : DE C S 0 = 0 := by
  simp [DE, Xc, Xs, Xp]

lemma cos_facts : cos (2*π/5) ^2 = 1/4 - cos (2*π/5)/2 ∧ sin (2*π/5)^2 = 3/4 + cos (2*π/5)/2 := by
  have h5 : cos (π/5) = (1 + √5)/4 := cos_pi_div_five
  have h : cos (2*π/5) = 2 * cos (π/5)^2 - 1 := by rw [← cos_two_mul]; ring_nf
  have s5 : √5^2 = 5 := sq_sqrt (by norm_num)
  have hC : cos (2*π/5) ^2 = 1/4 - cos (2*π/5)/2 := by rw [h, h5]; nlinarith
  refine ⟨hC, ?_⟩
  have := sin_sq_add_cos_sq (2*π/5); linarith

/-- the exact relaxed quartic of the nine-point configuration -/
noncomputable def Quartic (a b c d : ℝ) : ℝ :=
  5/8*((a^2+b^2)^2+(c^2+d^2)^2) - 5/24*((a^2+b^2)*(c^2+d^2)) + 125/48*(a*d-b*c)^2

/-- eliminating the seventeen hard variables from `W` gives exactly `Quartic` -/
lemma W_eq_quartic_add_squares : W v = Quartic (v 0) (v 1) (v 2) (v 3) + (405/4*((v 17))^2 + 405/4*((v 18))^2 + 405/4*((v 19))^2 + 405/4*((v 20))^2 + 4*(5*(v 0)*(v 2)/8 + 5*(v 1)*(v 3)/8 + (v 6))^2 + 15/4*((v 9))^2 + 15/4*((v 10))^2 + 3/2*(5*(v 0)^2/12 - 5*(v 1)^2/12 + (v 13) - 5*(v 2)^2/12 + 5*(v 3)^2/12)^2 + 3/2*(-5*(v 0)*(v 1)/6 + (v 14) + 5*(v 2)*(v 3)/6)^2 + 11/2*((v 11) - 5*(v 8)/11)^2 + 11/2*((v 12) + 5*(v 7)/11)^2 + 15/2*((v 15) - (v 5)/3)^2 + 15/2*((v 16) + (v 4)/3)^2 + 15/11*(11*(v 0)*(v 1)/6 + 11*(v 2)*(v 3)/6 + (v 7))^2 + 15/11*(11*(v 0)^2/12 - 11*(v 1)^2/12 + 11*(v 2)^2/12 - 11*(v 3)^2/12 + (v 8))^2 + 2/3*((v 4))^2 + 2/3*((v 5))^2) := by
  simp only [W, Quartic]; ring
lemma W_ge_quartic : Quartic (v 0) (v 1) (v 2) (v 3) ≤ W v := by
  rw [W_eq_quartic_add_squares]; linarith [show (0:ℝ) ≤ 405/4*((v 17))^2 + 405/4*((v 18))^2 + 405/4*((v 19))^2 + 405/4*((v 20))^2 + 4*(5*(v 0)*(v 2)/8 + 5*(v 1)*(v 3)/8 + (v 6))^2 + 15/4*((v 9))^2 + 15/4*((v 10))^2 + 3/2*(5*(v 0)^2/12 - 5*(v 1)^2/12 + (v 13) - 5*(v 2)^2/12 + 5*(v 3)^2/12)^2 + 3/2*(-5*(v 0)*(v 1)/6 + (v 14) + 5*(v 2)*(v 3)/6)^2 + 11/2*((v 11) - 5*(v 8)/11)^2 + 11/2*((v 12) + 5*(v 7)/11)^2 + 15/2*((v 15) - (v 5)/3)^2 + 15/2*((v 16) + (v 4)/3)^2 + 15/11*(11*(v 0)*(v 1)/6 + 11*(v 2)*(v 3)/6 + (v 7))^2 + 15/11*(11*(v 0)^2/12 - 11*(v 1)^2/12 + 11*(v 2)^2/12 - 11*(v 3)^2/12 + (v 8))^2 + 2/3*((v 4))^2 + 2/3*((v 5))^2 by positivity]
lemma quartic_pos (a b c d : ℝ) (h : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : 0 < Quartic a b c d := by
  have e : Quartic a b c d = 25/48*((a^2+b^2)^2+(c^2+d^2)^2) + 5/48*((a^2+b^2)-(c^2+d^2))^2 + 125/48*(a*d-b*c)^2 := by
    unfold Quartic; ring
  rw [e]
  by_contra hn
  have h1 : (a^2+b^2)^2 + (c^2+d^2)^2 ≤ 0 := by nlinarith [sq_nonneg ((a^2+b^2)-(c^2+d^2)), sq_nonneg (a*d-b*c)]
  have h2 : a^2+b^2 = 0 := by nlinarith [sq_nonneg (a^2+b^2), sq_nonneg (c^2+d^2)]
  have h3 : c^2+d^2 = 0 := by nlinarith [sq_nonneg (a^2+b^2), sq_nonneg (c^2+d^2)]
  exact h ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg c, sq_nonneg d], by nlinarith [sq_nonneg c, sq_nonneg d]⟩

end Nine
