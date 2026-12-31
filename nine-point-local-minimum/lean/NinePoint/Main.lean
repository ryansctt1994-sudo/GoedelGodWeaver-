import Mathlib
import NinePoint.LocalMain
import NinePoint.Energy
open Real
namespace Nine

lemma coord_le (x : E4) (k : Fin 4) : |x k| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x k; simpa using this

lemma X9_sq (i : Fin 4) : X9 (sq i) 0 = e1 i ∧ X9 (sq i) 1 = e2 i ∧ X9 (sq i) 2 = 0 ∧ X9 (sq i) 3 = 0 := by
  obtain ⟨a, b, c, d, -⟩ := X9_coords
  exact ⟨congrFun a i, congrFun b i, congrFun c i, congrFun d i⟩
lemma X9_pe (j : Fin 5) : X9 (pe j) 0 = 0 ∧ X9 (pe j) 1 = 0 ∧ X9 (pe j) 2 = f1 (cos (2*π/5)) j ∧
    X9 (pe j) 3 = f2 (cos (2*π/5)) (sin (2*π/5)) j := by
  obtain ⟨-, -, -, -, a, b, c, d⟩ := X9_coords
  exact ⟨congrFun a j, congrFun b j, congrFun c j, congrFun d j⟩

lemma idx (i : Fin 9) : (∃ k, i = sq k) ∨ (∃ k, i = pe k) := by revert i; decide

lemma X9_unit (i : Fin 9) : ‖X9 i‖ = 1 := by
  obtain ⟨hC, hS⟩ := cos_facts
  have : ‖X9 i‖^2 = 1 := by
    rw [norm_sq4]
    rcases idx i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨a, b, c, d⟩ := X9_sq k; rw [a, b, c, d]; linear_combination e_unit k
    · obtain ⟨a, b, c, d⟩ := X9_pe k; rw [a, b, c, d]; linear_combination f_unit _ _ hC hS k
  nlinarith [norm_nonneg (X9 i)]

/-- `0 < cos (2π/5) < 1/2` -/
lemma C_bounds : 0 < cos (2*π/5) ∧ cos (2*π/5) < 1/2 := by
  obtain ⟨hC, hS⟩ := cos_facts
  have h : 0 < cos (2*π/5) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact ⟨h, by nlinarith⟩

set_option linter.unusedTactic false in
lemma X9_inj (i j : Fin 9) (h : i ≠ j) : X9 i ≠ X9 j := by
  intro he
  obtain ⟨hC, hS⟩ := cos_facts
  obtain ⟨c0, c1⟩ := C_bounds
  have s0 : 0 < sin (2*π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have E := fun k : Fin 4 => congrArg (fun x : E4 => x k) he
  have E0 := E 0; have E1 := E 1; have E2 := E 2; have E3 := E 3
  simp only at E0 E1 E2 E3
  rcases idx i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases idx j with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [(X9_sq k).1, (X9_sq l).1] at E0; rw [(X9_sq k).2.1, (X9_sq l).2.1] at E1
    fin_cases k <;> fin_cases l <;> simp [e1, e2] at E0 E1 h <;> first | (norm_num at E1; done) | (norm_num at E0; done)
  · rw [(X9_sq k).1, (X9_pe l).1] at E0; rw [(X9_sq k).2.1, (X9_pe l).2.1] at E1
    have := e_unit k; rw [E0, E1] at this; norm_num at this
  · rw [(X9_pe k).1, (X9_sq l).1] at E0; rw [(X9_pe k).2.1, (X9_sq l).2.1] at E1
    have := e_unit l; rw [← E0, ← E1] at this; norm_num at this
  · rw [(X9_pe k).2.2.1, (X9_pe l).2.2.1] at E2; rw [(X9_pe k).2.2.2, (X9_pe l).2.2.2] at E3
    generalize cos (2*π/5) = C at *
    generalize sin (2*π/5) = S at *
    have sc : 0 < S * C := mul_pos s0 c0
    fin_cases k <;> fin_cases l <;> simp [f1, f2] at E2 E3 h <;> nlinarith

lemma exists_sep : ∃ m : ℝ, 0 < m ∧ ∀ i j : Fin 9, i ≠ j → m ≤ ‖X9 i - X9 j‖ := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2)
    (fun p => ‖X9 p.1 - X9 p.2‖) ⟨(0, 1), by decide⟩
  refine ⟨‖X9 p.1 - X9 p.2‖, norm_pos_iff.mpr (sub_ne_zero.mpr (X9_inj _ _ (Finset.mem_filter.mp hp).2)), fun i j h => ?_⟩
  exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

lemma sum9 (f : Fin 9 → ℝ) : ∑ i, f i = ∑ k, f (sq k) + ∑ k, f (pe k) := by
  simp [Fin.sum_univ_succ, sq, pe]; ring

/-- **Nine points on the unit sphere of `ℝ⁴`.** The square-pentagon configuration `X9` is a local minimizer of the
logarithmic energy, and the only nearby configurations of equal energy are its images under linear isometries. -/
theorem nine_point_strict_local_min : ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Fin 9 → E4, (∀ i, ‖Y i‖ = 1) → (∀ i, ‖Y i - X9 i‖ < δ) →
    energy X9 ≤ energy Y ∧ (energy Y = energy X9 ↔ ∃ V : E4 ≃ₗᵢ[ℝ] E4, ∀ i, Y i = V (X9 i)) := by
  obtain ⟨hC, hS⟩ := cos_facts
  obtain ⟨c0, c1⟩ := C_bounds
  obtain ⟨δ, hδ, hloc⟩ := local_coords _ _ hC hS
  obtain ⟨m, hm, hsep⟩ := exists_sep
  have w1 : 0 < (6+4*cos (2*π/5))/5 := by positivity
  have w2 : 0 < (4-4*cos (2*π/5))/5 := by apply div_pos <;> linarith
  refine ⟨min (δ/3) (m/3), by positivity, fun Y hY hYX => ?_⟩
  have hY1 : ∀ i, ‖Y i - X9 i‖ ≤ δ/3 := fun i => (hYX i).le.trans (min_le_left _ _)
  have hY2 : ∀ i, ‖Y i - X9 i‖ ≤ m/3 := fun i => (hYX i).le.trans (min_le_right _ _)
  have hYd : ∀ i j, i ≠ j → Y i ≠ Y j := fun i j hij he => by
    have a := hsep i j hij
    have b : ‖X9 i - X9 j‖ ≤ ‖Y i - X9 i‖ + ‖Y j - X9 j‖ := by
      have : X9 i - X9 j = (Y j - X9 j) - (Y i - X9 i) := by rw [he]; abel
      rw [this, add_comm]; exact norm_sub_le _ _
    linarith [hY2 i, hY2 j]
  obtain ⟨U, hU, hg⟩ := exists_gauge X9 Y
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 9 → E4, ∀ i, Z i = U (Y i) := ⟨_, fun _ => rfl⟩
  simp only [← hZ] at hU hg
  have hZ1 : ∀ i, ‖Z i‖ = 1 := fun i => by rw [hZ, U.norm_map, hY]
  have hZd : ∀ i j, i ≠ j → Z i ≠ Z j := fun i j h he => hYd i j h (U.injective (by rw [← hZ, ← hZ, he]))
  have hZE : energy Z = energy Y := by
    have : Z = fun i => U (Y i) := funext hZ
    rw [this, energy_isometry]
  have hnear : ∀ i, ‖Z i - X9 i‖ ≤ δ := fun i => by
    have e : ∀ W : Fin 9 → E4, (∀ i, ‖W i‖ = 1) → ∑ i, ‖W i - X9 i‖^2 = 18 - 2 * ∑ i, inner ℝ (W i) (X9 i) := fun W hW => by
      simp only [norm_sub_sq_real, hW, X9_unit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp; ring
    have a : ∑ i, ‖Z i - X9 i‖^2 ≤ ∑ i, ‖Y i - X9 i‖^2 := by rw [e Z hZ1, e Y hY]; linarith
    have b : ∑ i, ‖Y i - X9 i‖^2 ≤ ∑ _i : Fin 9, (δ/3)^2 := Finset.sum_le_sum fun i _ => by
      have := hY1 i; gcongr
    have c := Finset.single_le_sum (f := fun i => ‖Z i - X9 i‖^2) (fun i _ => by positivity) (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at b
    have d : ‖Z i - X9 i‖^2 ≤ δ^2 := by linarith
    exact (abs_le_of_sq_le_sq d hδ.le |> le_trans (le_abs_self _))
  have near : ∀ i k, |Z i k - X9 i k| ≤ δ := fun i k => by
    have := (coord_le (Z i - X9 i) k).trans (hnear i); simpa using this
  have hN : Near (cos (2*π/5)) (sin (2*π/5)) δ (cs Z 0) (cs Z 1) (cs Z 2) (cs Z 3) (cp Z 0) (cp Z 1) (cp Z 2) (cp Z 3) := by
    have g01 := hg 0 1 (by decide); have g23 := hg 2 3 (by decide)
    have g02 := hg 0 2 (by decide); have g03 := hg 0 3 (by decide)
    have g12 := hg 1 2 (by decide); have g13 := hg 1 3 (by decide)
    rw [sum9] at g01 g23 g02 g03 g12 g13
    simp only [X9_sq, X9_pe, mul_zero, sub_zero, zero_sub, sub_self, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_neg_distrib] at g01 g23 g02 g03 g12 g13
    constructor
    · intro i; have := norm_sq4 (Z (sq i)); rw [hZ1] at this; unfold cs; linarith
    · intro i; have := norm_sq4 (Z (pe i)); rw [hZ1] at this; unfold cp; linarith
    · intro i; have := near (sq i) 0; rwa [(X9_sq i).1] at this
    · intro i; have := near (sq i) 1; rwa [(X9_sq i).2.1] at this
    · intro i; have := near (sq i) 2; rwa [(X9_sq i).2.2.1, sub_zero] at this
    · intro i; have := near (sq i) 3; rwa [(X9_sq i).2.2.2, sub_zero] at this
    · intro i; have := near (pe i) 0; rwa [(X9_pe i).1, sub_zero] at this
    · intro i; have := near (pe i) 1; rwa [(X9_pe i).2.1, sub_zero] at this
    · intro i; have := near (pe i) 2; rwa [(X9_pe i).2.2.1] at this
    · intro i; have := near (pe i) 3; rwa [(X9_pe i).2.2.2] at this
    · exact g01
    · exact g23
    · unfold cs cp; linarith
    · unfold cs cp; linarith
    · unfold cs cp; linarith
    · unfold cs cp; linarith
  obtain ⟨hpos, heq⟩ := hloc _ _ _ _ _ _ _ _ hN
  have EZ := energy_eq_PS _ w1 w2 Z hZ1 hZd
  have EX := energy_eq_PS _ w1 w2 X9 X9_unit X9_inj
  have PX : PS (cos (2*π/5)) (cs X9 0) (cs X9 1) (cs X9 2) (cs X9 3) (cp X9 0) (cp X9 1) (cp X9 2) (cp X9 3) = 0 := by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := X9_coords
    rw [a, b, c, d, e, f, g, h, ← DE_zero (cos (2*π/5)) (sin (2*π/5)), ← PS_eq_DE _ _ _ hC hS]
    congr 1 <;> funext i <;> simp [cA, cB, cQ1, cQ2, cU1, cU2, cG, cH]
  rw [EZ, hZE] at hpos heq
  rw [PX] at EX
  refine ⟨by linarith, fun hE => ?_, fun ⟨V, hV⟩ => ?_⟩
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := heq (by linarith)
    obtain ⟨a', b', c', d', e', f', g', h'⟩ := X9_coords
    have ZX : ∀ i, Z i = X9 i := by
      intro i
      ext k
      rcases idx i with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · fin_cases k
        · exact congrFun (a.trans a'.symm) l
        · exact congrFun (b.trans b'.symm) l
        · exact congrFun (c.trans c'.symm) l
        · exact congrFun (d.trans d'.symm) l
      · fin_cases k
        · exact congrFun (e.trans e'.symm) l
        · exact congrFun (f.trans f'.symm) l
        · exact congrFun (g.trans g'.symm) l
        · exact congrFun (h.trans h'.symm) l
    refine ⟨(U.toLinearIsometryEquiv rfl).symm, fun i => ?_⟩
    rw [LinearIsometryEquiv.eq_symm_apply]
    exact (hZ i).symm.trans (ZX i)
  · have : Y = fun i => V.toLinearIsometry (X9 i) := funext hV
    rw [this, energy_isometry]

end Nine

