import NinePoint.Main
open Real

/-! The final theorem with every project definition written out, so that it can be read against Mathlib alone. -/

/-- Nine points on the unit sphere of `ℝ⁴`: a square in one coordinate plane and a regular pentagon in the
orthogonal plane. For the logarithmic energy `E` this configuration `X` is a local minimizer, and a nearby
configuration has the same energy exactly when it is the image of `X` under a linear isometry. -/
theorem nine_point_statement :
    let X : Fin 9 → EuclideanSpace ℝ (Fin 4) := fun i =>
      if (i : ℕ) < 4 then !₂[cos (2*π*(i:ℕ)/4), sin (2*π*(i:ℕ)/4), 0, 0]
      else !₂[0, 0, cos (2*π*((i:ℕ)-4)/5), sin (2*π*((i:ℕ)-4)/5)]
    let E : (Fin 9 → EuclideanSpace ℝ (Fin 4)) → ℝ :=
      fun Y => ∑ i, ∑ j, if i < j then -Real.log ‖Y i - Y j‖ else 0
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Fin 9 → EuclideanSpace ℝ (Fin 4),
      (∀ i, ‖Y i‖ = 1) → (∀ i, ‖Y i - X i‖ < δ) →
        E X ≤ E Y ∧
        (E Y = E X ↔ ∃ V : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), ∀ i, Y i = V (X i)) :=
  Nine.nine_point_strict_local_min

namespace Nine

lemma energy_smul {n : ℕ} (W : Fin n → E4) (hW : ∀ i j, i ≠ j → W i ≠ W j) {R : ℝ} (hR : 0 < R) :
    energy (fun i => R • W i) = energy W - ∑ i : Fin n, ∑ j : Fin n, if i < j then Real.log R else 0 := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hW i j h.ne)))]
    ring
  · simp

/-- The same theorem on the sphere of any radius `R > 0`, for instance `R = √2`. -/
theorem nine_point_strict_local_min_radius {R : ℝ} (hR : 0 < R) : ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Fin 9 → E4,
    (∀ i, ‖Y i‖ = R) → (∀ i, ‖Y i - R • X9 i‖ < δ) →
      energy (fun i => R • X9 i) ≤ energy Y ∧
      (energy Y = energy (fun i => R • X9 i) ↔ ∃ V : E4 ≃ₗᵢ[ℝ] E4, ∀ i, Y i = V (R • X9 i)) := by
  obtain ⟨δ, hδ, h⟩ := nine_point_strict_local_min
  obtain ⟨m, hm, hsep⟩ := exists_sep
  refine ⟨R * min δ (m/3), by positivity, fun Y hY hYX => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 9 → E4, ∀ i, Y i = R • Z i :=
    ⟨fun i => R⁻¹ • Y i, fun i => by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
  have hZ1 : ∀ i, ‖Z i‖ = 1 := fun i => by
    have := hY i
    rw [hZ, norm_smul, Real.norm_of_nonneg hR.le] at this
    exact mul_left_cancel₀ hR.ne' (by rw [this, mul_one])
  have hZX : ∀ i, ‖Z i - X9 i‖ < min δ (m/3) := fun i => by
    have := hYX i
    rw [hZ, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le] at this
    exact lt_of_mul_lt_mul_left this hR.le
  have hZd : ∀ i j, i ≠ j → Z i ≠ Z j := fun i j hij he => by
    have a := hsep i j hij
    have b : ‖X9 i - X9 j‖ ≤ ‖Z i - X9 i‖ + ‖Z j - X9 j‖ := by
      have : X9 i - X9 j = (Z j - X9 j) - (Z i - X9 i) := by rw [he]; abel
      rw [this, add_comm]; exact norm_sub_le _ _
    linarith [(hZX i).trans_le (min_le_right _ _), (hZX j).trans_le (min_le_right _ _)]
  obtain ⟨h1, h2⟩ := h Z hZ1 fun i => (hZX i).trans_le (min_le_left _ _)
  have eY : Y = fun i => R • Z i := funext hZ
  have eV : (∃ V : E4 ≃ₗᵢ[ℝ] E4, ∀ i, Y i = V (R • X9 i)) ↔ ∃ V : E4 ≃ₗᵢ[ℝ] E4, ∀ i, Z i = V (X9 i) := by
    refine exists_congr fun V => forall_congr' fun i => ?_
    rw [hZ, map_smul]
    exact (smul_right_injective E4 hR.ne').eq_iff
  rw [eV, ← h2, eY, energy_smul Z hZd hR, energy_smul X9 X9_inj hR]
  exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

end Nine

#print axioms nine_point_statement
#print axioms Nine.nine_point_strict_local_min_radius
#print axioms Nine.W_eq_quartic_add_squares
#print axioms Nine.quartic_pos
