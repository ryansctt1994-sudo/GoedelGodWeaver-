import Mathlib
import NinePoint.Lower
open Real
namespace Nine
variable (C S : ℝ)

/-- pair sum for a configuration given by coordinates: square `(A,B,Q1,Q2)`, pentagon `(U1,U2,G,H)` -/
noncomputable def PS (A B Q1 Q2 : Fin 4 → ℝ) (U1 U2 G H : Fin 5 → ℝ) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 5, -Real.log (1 - (A i * U1 j + B i * U2 j + Q1 i * G j + Q2 i * H j)))
  + (∑ i : Fin 4, -Real.log (1 * (1 - (A i * A (i+1) + B i * B (i+1) + Q1 i * Q1 (i+1) + Q2 i * Q2 (i+1))))
     + (-Real.log ((1/2) * (1 - (A 0 * A 2 + B 0 * B 2 + Q1 0 * Q1 2 + Q2 0 * Q2 2)))
        + -Real.log ((1/2) * (1 - (A 1 * A 3 + B 1 * B 3 + Q1 1 * Q1 3 + Q2 1 * Q2 3)))))
  + (∑ j : Fin 5, -Real.log (((6+4*C)/5) * (1 - (U1 j * U1 (j+1) + U2 j * U2 (j+1) + G j * G (j+1) + H j * H (j+1))))
     + ∑ j : Fin 5, -Real.log (((4-4*C)/5) * (1 - (U1 j * U1 (j+2) + U2 j * U2 (j+2) + G j * G (j+2) + H j * H (j+2)))))

lemma e_unit (i : Fin 4) : e1 i ^2 + e2 i ^2 = 1 := by fin_cases i <;> simp [e1, e2]
lemma f_unit (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (j : Fin 5) : f1 C j ^2 + f2 C S j ^2 = 1 := by
  fin_cases j <;> simp [f1, f2] <;> first | linear_combination hS + hC | linear_combination 4*C^2*hS + (3 + 2*C)*hC
lemma F_unit (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (j : Fin 5) : F1 C j ^2 + F2 C S j ^2 = 1 := by
  fin_cases j <;> simp [F1, F2] <;> first | linear_combination hS + hC | linear_combination 4*C^2*hS + (3 + 2*C)*hC

lemma abs_le_one_of_sq {x y : ℝ} (h : x^2 + y^2 = 1) : |x| ≤ 1 ∧ |y| ≤ 1 :=
  ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg y]), abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg x])⟩

lemma sg_abs (i : Fin 4) : |sg i| ≤ 1 := by fin_cases i <;> simp [sg]

lemma sum_bd {n : ℕ} (x y : Fin n → ℝ) {δ : ℝ} (hx : ∀ i, |x i| ≤ δ) (hy : ∀ i, |y i| ≤ 1) :
    |∑ i, x i * y i| ≤ n * δ := by
  calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans (hx i)
    _ = n * δ := by simp

/-- raw Fourier coefficients -/
noncomputable def raw (T : Fin 4 → ℝ) (Q1 Q2 : Fin 4 → ℝ) (U1 U2 R : Fin 5 → ℝ) : Fin 21 → ℝ :=
  ![2/5 * ∑ j, U1 j * F1 C j, 2/5 * ∑ j, U1 j * F2 C S j, 2/5 * ∑ j, U2 j * F1 C j, 2/5 * ∑ j, U2 j * F2 C S j,
    1/2 * ∑ i, T i * e1 i, 1/2 * ∑ i, T i * e2 i, 1/4 * ∑ i, T i * sg i,
    2/5 * ∑ j, R j * f1 C j, 2/5 * ∑ j, R j * f2 C S j, 2/5 * ∑ j, R j * F1 C j, 2/5 * ∑ j, R j * F2 C S j,
    1/4 * ∑ i, Q1 i * 1, 1/4 * ∑ i, Q2 i * 1, 1/4 * ∑ i, Q1 i * sg i, 1/4 * ∑ i, Q2 i * sg i,
    1/5 * ∑ j, U1 j * 1, 1/5 * ∑ j, U2 j * 1,
    1/10 * ∑ j, U1 j * f1 C j, 1/10 * ∑ j, U1 j * f2 C S j, 1/10 * ∑ j, U2 j * f1 C j, 1/10 * ∑ j, U2 j * f2 C S j]

lemma raw_bd (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) {δ : ℝ} (T Q1 Q2 : Fin 4 → ℝ) (U1 U2 R : Fin 5 → ℝ)
    (hT : ∀ i, |T i| ≤ δ) (h1 : ∀ i, |Q1 i| ≤ δ) (h2 : ∀ i, |Q2 i| ≤ δ) (h3 : ∀ i, |U1 i| ≤ δ) (h4 : ∀ i, |U2 i| ≤ δ)
    (h5 : ∀ i, |R i| ≤ δ) (k : Fin 21) : |raw C S T Q1 Q2 U1 U2 R k| ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hT 0)
  have E1 := fun i => (abs_le_one_of_sq (e_unit i)).1
  have E2 := fun i => (abs_le_one_of_sq (e_unit i)).2
  have f1' := fun j => (abs_le_one_of_sq (f_unit C S hC hS j)).1
  have f2' := fun j => (abs_le_one_of_sq (f_unit C S hC hS j)).2
  have F1' := fun j => (abs_le_one_of_sq (F_unit C S hC hS j)).1
  have F2' := fun j => (abs_le_one_of_sq (F_unit C S hC hS j)).2
  have sg' := sg_abs
  have o4 : ∀ i : Fin 4, |(fun _ => (1:ℝ)) i| ≤ 1 := fun i => by simp
  have o5 : ∀ i : Fin 5, |(fun _ => (1:ℝ)) i| ≤ 1 := fun i => by simp
  have aux : ∀ (c : ℝ) (n : ℕ) (x y : Fin n → ℝ), 0 ≤ c → c * n ≤ 2 → (∀ i, |x i| ≤ δ) → (∀ i, |y i| ≤ 1) →
      |c * ∑ i, x i * y i| ≤ 2 * δ := by
    intro c n x y hc hn hx hy
    rw [abs_mul, abs_of_nonneg hc]
    have := mul_le_mul_of_nonneg_left (sum_bd x y hx hy) hc
    nlinarith
  fin_cases k <;> simp only [raw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine aux _ _ _ _ (by norm_num) (by norm_num) ?_ ?_ <;> assumption

/-- Fourier inversion on the pentagon -/
lemma inv5 (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (x : Fin 5 → ℝ) (j : Fin 5) :
    x j = 1/5 * (∑ j, x j * 1) + 2/5 * ((∑ j, x j * f1 C j) * f1 C j + (∑ j, x j * f2 C S j) * f2 C S j)
      + 2/5 * ((∑ j, x j * F1 C j) * F1 C j + (∑ j, x j * F2 C S j) * F2 C S j) := by
  fin_cases j <;> simp [Fin.sum_univ_five, f1, f2, F1, F2] <;> grind
lemma inv4 (x : Fin 4 → ℝ) (i : Fin 4) :
    x i = 1/4 * (∑ i, x i * 1) + 1/2 * ((∑ i, x i * e1 i) * e1 i + (∑ i, x i * e2 i) * e2 i)
      + 1/4 * (∑ i, x i * sg i) * sg i := by
  fin_cases i <;> simp [Fin.sum_univ_four, e1, e2, sg] <;> ring

end Nine
