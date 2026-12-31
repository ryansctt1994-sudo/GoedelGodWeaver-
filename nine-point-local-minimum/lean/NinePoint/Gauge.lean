import Mathlib
open Real

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- if `a cos s + b sin s ≤ a` for all `s` then `b = 0` -/
lemma rot_crit {a b : ℝ} (h : ∀ s : ℝ, a * cos s + b * sin s ≤ a) : b = 0 := by
  have hd : HasDerivAt (fun s : ℝ => a * cos s + b * sin s) (a * (-sin 0) + b * cos 0) 0 :=
    ((hasDerivAt_cos 0).const_mul a).add ((hasDerivAt_sin 0).const_mul b)
  have hm : IsLocalMax (fun s : ℝ => a * cos s + b * sin s) 0 :=
    Filter.Eventually.of_forall (fun s => by simpa using h s)
  simpa using hm.hasDerivAt_eq_zero hd

/-- rotation by `s` in the coordinate plane `(p, q)` -/
noncomputable def givens (p q : Fin 4) (s : ℝ) (x : E4) : E4 :=
  WithLp.toLp 2 (fun i => if i = p then cos s * x p - sin s * x q else if i = q then sin s * x p + cos s * x q else x i)

lemma givens_norm (p q : Fin 4) (hpq : p ≠ q) (s : ℝ) (x : E4) : ‖givens p q s x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  have h := sin_sq_add_cos_sq s
  fin_cases p <;> fin_cases q <;> simp [givens, Fin.sum_univ_four] at hpq ⊢ <;>
    first
    | linear_combination (x 0 ^2 + x 1 ^2) * h
    | linear_combination (x 0 ^2 + x 2 ^2) * h
    | linear_combination (x 0 ^2 + x 3 ^2) * h
    | linear_combination (x 1 ^2 + x 2 ^2) * h
    | linear_combination (x 1 ^2 + x 3 ^2) * h
    | linear_combination (x 2 ^2 + x 3 ^2) * h

noncomputable def givensL (p q : Fin 4) (hpq : p ≠ q) (s : ℝ) : E4 →ₗᵢ[ℝ] E4 where
  toFun := givens p q s
  map_add' x y := by
    ext i; simp only [givens, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [givens, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  norm_map' x := givens_norm p q hpq s x

lemma givens_inner (p q : Fin 4) (hpq : p ≠ q) (s : ℝ) (x y : E4) : inner ℝ (givens p q s x) y
    = inner ℝ x y + (x p * y p + x q * y q) * (cos s - 1) + (x p * y q - x q * y p) * sin s := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
  fin_cases p <;> fin_cases q <;> simp [givens] at hpq ⊢ <;> ring

/-- among all linear isometries there is one maximizing `∑ ⟪U Yᵢ, Xᵢ⟫` -/
lemma exists_best {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (X Y : ι → E) :
    ∃ U : E →ₗᵢ[ℝ] E, ∀ V : E →ₗᵢ[ℝ] E, ∑ i, inner ℝ (V (Y i)) (X i) ≤ ∑ i, inner ℝ (U (Y i)) (X i) := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  obtain ⟨T, hT⟩ : ∃ T : Set (E →L[ℝ] E), ∀ A, A ∈ T ↔ ∀ x, ‖A x‖ = ‖x‖ := ⟨{A | ∀ x, ‖A x‖ = ‖x‖}, fun _ => Iff.rfl⟩
  have hcl : IsClosed T := by
    have : T = ⋂ x : E, {A : E →L[ℝ] E | ‖A x‖ = ‖x‖} := by ext A; simp [hT]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  have hbd : Bornology.IsBounded T := by
    refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset fun A hA => ?_
    rw [mem_closedBall_zero_iff]
    exact A.opNorm_le_bound zero_le_one fun x => by rw [(hT A).mp hA x, one_mul]
  have hc : IsCompact T := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hid : ContinuousLinearMap.id ℝ E ∈ T := (hT _).mpr fun x => rfl
  have hcont : ContinuousOn (fun A : E →L[ℝ] E => ∑ i, (inner ℝ (A (Y i)) (X i) : ℝ)) T :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨A, hA, hmax⟩ := hc.exists_isMaxOn ⟨_, hid⟩ hcont
  refine ⟨⟨A.toLinearMap, (hT A).mp hA⟩, fun V => ?_⟩
  have hV : V.toContinuousLinearMap ∈ T := (hT _).mpr fun x => V.norm_map x
  exact isMaxOn_iff.mp hmax _ hV

/-- The best isometry satisfies the six linear gauge equations. -/
lemma exists_gauge {ι : Type*} [Fintype ι] (X Y : ι → E4) :
    ∃ U : E4 →ₗᵢ[ℝ] E4, (∑ i, inner ℝ (Y i) (X i) ≤ ∑ i, inner ℝ (U (Y i)) (X i)) ∧
      ∀ p q : Fin 4, p ≠ q → ∑ i, ((U (Y i)) p * X i q - (U (Y i)) q * X i p) = 0 := by
  obtain ⟨U, hU⟩ := exists_best X Y
  refine ⟨U, hU LinearIsometry.id, fun p q hpq => ?_⟩
  refine rot_crit (a := ∑ i, (U (Y i) p * X i p + U (Y i) q * X i q)) fun s => ?_
  have h1 := hU ((givensL p q hpq s).comp U)
  have e : ∀ i, inner ℝ (((givensL p q hpq s).comp U) (Y i)) (X i)
      = inner ℝ (U (Y i)) (X i) + (U (Y i) p * X i p + U (Y i) q * X i q) * (cos s - 1)
        + (U (Y i) p * X i q - U (Y i) q * X i p) * sin s := fun i => givens_inner p q hpq s (U (Y i)) (X i)
  simp only [e] at h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h1
  linarith
