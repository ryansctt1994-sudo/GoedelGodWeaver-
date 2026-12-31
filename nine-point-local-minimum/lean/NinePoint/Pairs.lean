import Mathlib
open Real

/-- Taylor lower bound for `-log (1 - x)`. -/
lemma neg_log_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    x + x^2/2 + x^3/3 + x^4/4 - 2*|x|^5 ≤ -Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by linarith [abs_nonneg x]) 4
  simp [Finset.sum_range_succ] at h
  have h1 : |x|^5 / (1 - |x|) ≤ 2*|x|^5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg x) 5]
  have h2 := (abs_le.mp (h.trans h1)).2
  norm_num at h2
  linarith


/-- continuous functions are uniformly bounded on boxes -/
lemma bdd_box {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Fin n → ℝ, (∀ k, |v k| ≤ B) → |f v| ≤ K := by
  by_cases hB : 0 ≤ B
  · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin n → ℝ) B).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨|K|, abs_nonneg _, fun v hv => ?_⟩
    have : v ∈ Metric.closedBall (0 : Fin n → ℝ) B := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
      intro k; simpa using hv k
    exact (by simpa using hK v this : |f v| ≤ K).trans (le_abs_self K)
  · by_cases hn : Nonempty (Fin n)
    · exact ⟨0, le_refl _, fun v hv => absurd ((abs_nonneg _).trans (hv hn.some)) hB⟩
    · rw [not_nonempty_iff] at hn
      exact ⟨|f 0|, abs_nonneg _, fun v _ => by rw [Subsingleton.elim v 0]⟩

lemma bdd_fam {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i, Continuous (f i)) (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i, ∀ v : Fin n → ℝ, (∀ k, |v k| ≤ B) → |f i v| ≤ K := by
  choose K hK0 hK using fun i => bdd_box (f i) (hf i) B
  refine ⟨1 + ∑ i, K i, by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hK0 i)], fun i v hv => ?_⟩
  have := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ i)
  linarith [hK i v hv]

lemma cross_lower (B : ℝ) (hB : 1 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ l m q t : ℝ, 0 ≤ ρ → ρ ≤ 1 → ρ * (4*B) ≤ 1/2 →
    |l| ≤ B → |m| ≤ B → |q| ≤ B → |t| ≤ B →
    (ρ*l+ρ^2*m+ρ^3*q+ρ^4*t) + ρ^2*(l^2/2) + ρ^3*(l*m+l^3/3) + ρ^4*(m^2/2+l*q+l^2*m+l^4/4) - K*ρ^5
      ≤ -Real.log (1 - (ρ*l+ρ^2*m+ρ^3*q+ρ^4*t)) := by
  obtain ⟨K, hK0, hK⟩ := bdd_box (n := 5) (fun v => (fun r l m q t : ℝ => (2*l*t+(q+r*t)*(2*m+r*(q+r*t)))/2 + (3*l^2*(q+r*t)+3*l*(m+r*(q+r*t))^2+r*(m+r*(q+r*t))^3)/3 + (4*l^3*(m+r*(q+r*t))+6*r*l^2*(m+r*(q+r*t))^2+4*r^2*l*(m+r*(q+r*t))^3+r^3*(m+r*(q+r*t))^4)/4) (v 0) (v 1) (v 2) (v 3) (v 4))
    (by fun_prop) B
  refine ⟨K + 2*(4*B)^5, by positivity, fun ρ l m q t h0 h1 hs hl hm hq ht => ?_⟩
  have hk := hK ![ρ, l, m, q, t] (by
    intro k; fin_cases k <;> simp <;> first | assumption | (rw [abs_of_nonneg h0]; linarith))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  have hX : |ρ*l+ρ^2*m+ρ^3*q+ρ^4*t| ≤ ρ*(4*B) := by
    have e1 : |ρ*l| ≤ ρ*B := by rw [abs_mul, abs_of_nonneg h0]; gcongr
    have p2 : ρ^2 ≤ ρ := by nlinarith
    have p3 : ρ^3 ≤ ρ := by nlinarith [pow_nonneg h0 2]
    have p4 : ρ^4 ≤ ρ := by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
    have e2 : |ρ^2*m| ≤ ρ*B := by rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have e3 : |ρ^3*q| ≤ ρ*B := by rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have e4 : |ρ^4*t| ≤ ρ*B := by rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have := abs_add_le (ρ*l+ρ^2*m+ρ^3*q) (ρ^4*t)
    have := abs_add_le (ρ*l+ρ^2*m) (ρ^3*q)
    have := abs_add_le (ρ*l) (ρ^2*m)
    linarith
  have hL := neg_log_lower (hX.trans hs)
  have h5 : |ρ*l+ρ^2*m+ρ^3*q+ρ^4*t|^5 ≤ (ρ*(4*B))^5 := by gcongr
  have hk' := mul_le_mul_of_nonneg_right (abs_le.mp hk).1 (pow_nonneg h0 5)
  refine le_trans ?_ hL
  have e : (ρ*(4*B))^5 = (4*B)^5*ρ^5 := by ring
  rw [e] at h5
  nlinarith [hk', h5]

lemma within_lower (B : ℝ) (hB : 1 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ m t : ℝ, 0 ≤ ρ → ρ ≤ 1 → ρ * (4*B) ≤ 1/2 →
    |m| ≤ B → |t| ≤ B →
    (ρ^2*m+ρ^3*t) + ρ^4*(m^2/2) - K*ρ^5 ≤ -Real.log (1 - (ρ^2*m+ρ^3*t)) := by
  obtain ⟨K, hK0, hK⟩ := bdd_box (n := 3) (fun v => (fun r m t : ℝ => (2*m*t+r*t^2)/2 + r*(m+r*t)^3/3 + r^3*(m+r*t)^4/4) (v 0) (v 1) (v 2)) (by fun_prop) B
  refine ⟨K + 2*(4*B)^5, by positivity, fun ρ m t h0 h1 hs hm ht => ?_⟩
  have hk := hK ![ρ, m, t] (by
    intro k; fin_cases k <;> simp <;> first | assumption | (rw [abs_of_nonneg h0]; linarith))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  have hX : |ρ^2*m+ρ^3*t| ≤ ρ*(4*B) := by
    have p2 : ρ^2 ≤ ρ := by nlinarith
    have p3 : ρ^3 ≤ ρ := by nlinarith [pow_nonneg h0 2]
    have e2 : |ρ^2*m| ≤ ρ*B := by rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have e3 : |ρ^3*t| ≤ ρ*B := by rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have := abs_add_le (ρ^2*m) (ρ^3*t)
    nlinarith
  have hL := neg_log_lower (hX.trans hs)
  have h5 : |ρ^2*m+ρ^3*t|^5 ≤ (ρ*(4*B))^5 := by gcongr
  have hk' := mul_le_mul_of_nonneg_right (abs_le.mp hk).1 (pow_nonneg h0 5)
  refine le_trans ?_ hL
  have e : (ρ*(4*B))^5 = (4*B)^5*ρ^5 := by ring
  rw [e] at h5
  nlinarith [hk', h5]
