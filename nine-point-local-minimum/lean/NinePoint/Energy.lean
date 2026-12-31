import Mathlib
import NinePoint.Scale
import NinePoint.Gauge
open Real
namespace Nine

/-- Logarithmic energy `∑_{i<j} -log ‖Yᵢ - Yⱼ‖`. -/
noncomputable def energy {n : ℕ} (Y : Fin n → E4) : ℝ := ∑ i, ∑ j, if i < j then -Real.log ‖Y i - Y j‖ else 0

/-- A square in the plane of the first two coordinates and a regular pentagon in the plane of the last two. -/
noncomputable def X9 (i : Fin 9) : E4 :=
  if (i:ℕ) < 4 then !₂[cos (2*π*(i:ℕ)/4), sin (2*π*(i:ℕ)/4), 0, 0]
  else !₂[0, 0, cos (2*π*((i:ℕ)-4)/5), sin (2*π*((i:ℕ)-4)/5)]

def sq : Fin 4 → Fin 9 := ![0, 1, 2, 3]
def pe : Fin 5 → Fin 9 := ![4, 5, 6, 7, 8]

lemma energy_isometry {n : ℕ} (U : E4 →ₗᵢ[ℝ] E4) (Y : Fin n → E4) : energy (fun i => U (Y i)) = energy Y := by
  unfold energy; simp only [← map_sub, LinearIsometry.norm_map]

lemma norm_sq4 (x : E4) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]

lemma pair_log {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) {w : ℝ} (hw : 0 < w) :
    -Real.log (w * (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3)))
      = 2 * (-Real.log ‖x - y‖) + (Real.log 2 - Real.log w) := by
  have h : 1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) = ‖x - y‖^2/2 := by
    have a := norm_sq4 x; have b := norm_sq4 y; have c := norm_sq4 (x - y)
    rw [hx] at a; rw [hy] at b; rw [c]; simp only [PiLp.sub_apply]; linarith
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [h, Real.log_mul hw.ne' (by positivity), Real.log_div (by positivity) (by norm_num), Real.log_pow]
  push_cast; ring

noncomputable def shift (C : ℝ) : ℝ := 20 * (Real.log 2 - Real.log 1) + 4 * (Real.log 2 - Real.log 1)
  + 2 * (Real.log 2 - Real.log (1/2)) + 5 * (Real.log 2 - Real.log ((6+4*C)/5)) + 5 * (Real.log 2 - Real.log ((4-4*C)/5))

/-- coordinates of a nine-point configuration -/
noncomputable def cs (Y : Fin 9 → E4) (k : Fin 4) (i : Fin 4) : ℝ := Y (sq i) k
noncomputable def cp (Y : Fin 9 → E4) (k : Fin 4) (j : Fin 5) : ℝ := Y (pe j) k

lemma energy_expand (L : Fin 9 → Fin 9 → ℝ) : (∑ i, ∑ j, if i < j then L i j else 0) =
    (∑ i : Fin 4, ∑ j : Fin 5, L (sq i) (pe j)) + (L 0 1 + L 1 2 + L 2 3 + L 0 3 + L 0 2 + L 1 3)
    + (L 4 5 + L 5 6 + L 6 7 + L 7 8 + L 4 8 + L 4 6 + L 5 7 + L 6 8 + L 4 7 + L 5 8) := by
  have s9 : ∀ f : Fin 9 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
    simp [Fin.sum_univ_succ]; ring
  simp only [s9, Fin.sum_univ_four, Fin.sum_univ_five, sq, pe, Matrix.cons_val, Fin.isValue, Fin.reduceLT, ite_true, ite_false]
  ring

lemma energy_eq_PS (C : ℝ) (h1 : 0 < (6+4*C)/5) (h2 : 0 < (4-4*C)/5) (Y : Fin 9 → E4) (hY : ∀ i, ‖Y i‖ = 1)
    (hd : ∀ i j, i ≠ j → Y i ≠ Y j) :
    PS C (cs Y 0) (cs Y 1) (cs Y 2) (cs Y 3) (cp Y 0) (cp Y 1) (cp Y 2) (cp Y 3) = 2 * energy Y + shift C := by
  have T : ∀ w : ℝ, 0 < w → ∀ i j, i ≠ j →
      -Real.log (w * (1 - (Y i 0 * Y j 0 + Y i 1 * Y j 1 + Y i 2 * Y j 2 + Y i 3 * Y j 3)))
        = 2 * (-Real.log ‖Y i - Y j‖) + (Real.log 2 - Real.log w) := fun w hw i j hij => pair_log (hY i) (hY j) (hd i j hij) hw
  have T0 : ∀ i j, i ≠ j →
      -Real.log (1 - (Y i 0 * Y j 0 + Y i 1 * Y j 1 + Y i 2 * Y j 2 + Y i 3 * Y j 3))
        = 2 * (-Real.log ‖Y i - Y j‖) + (Real.log 2 - Real.log 1) := fun i j hij => by
    rw [← T 1 one_pos i j hij, one_mul]
  have c : ∀ i j, sq i ≠ pe j := by decide
  have s1 : ∀ i, sq i ≠ sq (i+1) := by decide
  have p1 : ∀ i, pe i ≠ pe (i+1) := by decide
  have p2 : ∀ i, pe i ≠ pe (i+2) := by decide
  unfold energy
  rw [energy_expand (fun i j => -Real.log ‖Y i - Y j‖)]
  unfold PS cs cp shift
  simp only [T0 _ _ (c _ _), T 1 one_pos _ _ (s1 _), T (1/2) (by norm_num) _ _ (show sq 0 ≠ sq 2 by decide),
    T (1/2) (by norm_num) _ _ (show sq 1 ≠ sq 3 by decide), T _ h1 _ _ (p1 _), T _ h2 _ _ (p2 _)]
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, sq, pe, Matrix.cons_val, Fin.isValue, Fin.reduceAdd]
  rw [norm_sub_rev (Y 3) (Y 0), norm_sub_rev (Y 8) (Y 4), norm_sub_rev (Y 7) (Y 4), norm_sub_rev (Y 8) (Y 5)]
  ring

/-- coordinates of the model configuration -/
lemma X9_coords : cs X9 0 = e1 ∧ cs X9 1 = e2 ∧ cs X9 2 = 0 ∧ cs X9 3 = 0 ∧ cp X9 0 = 0 ∧ cp X9 1 = 0 ∧
    cp X9 2 = f1 (cos (2*π/5)) ∧ cp X9 3 = f2 (cos (2*π/5)) (sin (2*π/5)) := by
  obtain ⟨hC, hS⟩ := cos_facts
  have c2 : cos (2*π*2/5) = -cos (2*π/5) - 1/2 := by
    rw [show 2*π*2/5 = 2*(2*π/5) by ring, cos_two_mul]; linarith
  have s2 : sin (2*π*2/5) = 2 * sin (2*π/5) * cos (2*π/5) := by
    rw [show 2*π*2/5 = 2*(2*π/5) by ring, sin_two_mul]
  have c3 : cos (2*π*3/5) = -cos (2*π/5) - 1/2 := by
    rw [show 2*π*3/5 = 2*π - 2*π*2/5 by ring, cos_two_pi_sub, c2]
  have s3 : sin (2*π*3/5) = -(2 * sin (2*π/5) * cos (2*π/5)) := by
    rw [show 2*π*3/5 = 2*π - 2*π*2/5 by ring, sin_two_pi_sub, s2]
  have c4 : cos (2*π*4/5) = cos (2*π/5) := by
    rw [show 2*π*4/5 = 2*π - 2*π/5 by ring, cos_two_pi_sub]
  have s4 : sin (2*π*4/5) = -sin (2*π/5) := by
    rw [show 2*π*4/5 = 2*π - 2*π/5 by ring, sin_two_pi_sub]
  have q1 : 2*π/4 = π/2 := by ring
  have q2 : 2*π*2/4 = π := by ring
  have q3 : 2*π*3/4 = π + π/2 := by ring
  have a1 : (5:ℝ)-4 = 1 := by norm_num
  have a2 : (6:ℝ)-4 = 2 := by norm_num
  have a3 : (7:ℝ)-4 = 3 := by norm_num
  have a4 : (8:ℝ)-4 = 4 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [cs, cp, X9, sq, pe, e1, e2, f1, f2, q1, q2, q3, a1, a2, a3, a4, c2, c3, c4, s2, s3, s4, cos_add, sin_add]

end Nine
