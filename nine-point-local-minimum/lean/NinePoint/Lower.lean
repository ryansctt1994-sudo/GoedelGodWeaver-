import Mathlib
import NinePoint.Pairs
import NinePoint.Orders123
import NinePoint.Order4
open Real
namespace Nine
variable (C S : ℝ) (v : Fin 31 → ℝ)

/-- weighted size: quartic in the soft variables, quadratic in the others -/
noncomputable def NN : ℝ := ((v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2)^2 + ((v 4)^2+(v 5)^2+(v 6)^2+(v 7)^2+(v 8)^2+(v 9)^2+(v 10)^2+(v 11)^2+(v 12)^2+(v 13)^2+(v 14)^2+(v 15)^2+(v 16)^2+(v 17)^2+(v 18)^2+(v 19)^2+(v 20)^2)

lemma W_coercive : 1/20 * NN v ≤ W v := by
  have h : W v - 1/20 * NN v = 506/5*((v 17))^2 + 506/5*((v 18))^2 + 506/5*((v 19))^2 + 506/5*((v 20))^2 + 79/20*(50*(v 0)*(v 2)/79 + 50*(v 1)*(v 3)/79 + (v 6))^2 + 37/10*((v 9))^2 + 37/10*((v 10))^2 + 29/20*(25*(v 0)^2/58 - 25*(v 1)^2/58 + (v 13) - 25*(v 2)^2/58 + 25*(v 3)^2/58)^2 + 29/20*(-25*(v 0)*(v 1)/29 + (v 14) + 25*(v 2)*(v 3)/29)^2 + 109/20*((v 11) - 50*(v 8)/109)^2 + 109/20*((v 12) + 50*(v 7)/109)^2 + 149/20*((v 15) - 50*(v 5)/149)^2 + 149/20*((v 16) + 50*(v 4)/149)^2 + 2841/2180*(5450*(v 0)*(v 1)/2841 + 5450*(v 2)*(v 3)/2841 + (v 7))^2 + 2841/2180*(2725*(v 0)^2/2841 - 2725*(v 1)^2/2841 + 2725*(v 2)^2/2841 - 2725*(v 3)^2/2841 + (v 8))^2 + 1821/2980*((v 4))^2 + 1821/2980*((v 5))^2 + 10941401/35910240*((v 0)^2 + (v 1)^2)^2 + 10941401/35910240*((v 2)^2 + (v 3)^2)^2 + 54205837/260349240*((v 0)^2 + (v 1)^2 - (v 2)^2 - (v 3)^2)^2 + 72911815/26034924*((v 0)*(v 3) - (v 1)*(v 2))^2 := by
    simp only [W, NN]; ring
  have h2 : 0 ≤ W v - 1/20 * NN v := by rw [h]; positivity
  linarith

noncomputable def Xc (i : Fin 4) (j : Fin 5) : ℝ :=
  v 30 * cl C S v i j + v 30^2 * cm C S v i j + v 30^3 * cr C S v i j + v 30^4 * (ct0 C S v i j + v 30 * ct1 C S v i j)
noncomputable def Xs (w : ℝ) (i k : Fin 4) : ℝ := v 30^2 * (w * sm v i k) + v 30^3 * (w * (v 30 * s0 v i k + v 30^2 * s1 v i k))
noncomputable def Xp (w : ℝ) (j k : Fin 5) : ℝ :=
  v 30^2 * (w * pm C S v j k) + v 30^3 * (w * (p0 C S v j k + v 30 * p1 C S v j k + v 30^2 * p2 C S v j k))

/-- twice the energy difference, as a sum over the 36 pairs -/
noncomputable def DE : ℝ := (∑ i : Fin 4, ∑ j : Fin 5, -Real.log (1 - Xc C S v i j))
  + (∑ i : Fin 4, -Real.log (1 - Xs v 1 i (i+1)) + (-Real.log (1 - Xs v (1/2) 0 2) + -Real.log (1 - Xs v (1/2) 1 3)))
  + (∑ j : Fin 5, -Real.log (1 - Xp C S v ((6+4*C)/5) j (j+1)) + ∑ j : Fin 5, -Real.log (1 - Xp C S v ((4-4*C)/5) j (j+2)))

noncomputable def Err5 : ℝ := (∑ i : Fin 4, ∑ j : Fin 5, ct1 C S v i j)
  + (∑ i : Fin 4, 1 * s1 v i (i+1) + ((1/2) * s1 v 0 2 + (1/2) * s1 v 1 3)) + (∑ j : Fin 5, ((6+4*C)/5) * p2 C S v j (j+1) + ∑ j : Fin 5, ((4-4*C)/5) * p2 C S v j (j+2))

@[fun_prop] lemma cont_nu (i : Fin 4) : Continuous (fun v : Fin 31 → ℝ => nu v i) := by
  fin_cases i <;> simp only [nu, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
@[fun_prop] lemma cont_ep (i : Fin 5) : Continuous (fun v : Fin 31 → ℝ => ep v i) := by
  fin_cases i <;> simp only [ep, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
@[fun_prop] lemma cont_z1 (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => z1 C S v j) := by unfold z1; fun_prop
@[fun_prop] lemma cont_z2 (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => z2 C S v j) := by unfold z2; fun_prop
@[fun_prop] lemma cont_P1 (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => P1 C S v j) := by unfold P1; fun_prop
@[fun_prop] lemma cont_P2 (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => P2 C S v j) := by unfold P2; fun_prop
@[fun_prop] lemma cont_q1 (i : Fin 4) : Continuous (fun v : Fin 31 → ℝ => q1 v i) := by unfold q1; fun_prop
@[fun_prop] lemma cont_q2 (i : Fin 4) : Continuous (fun v : Fin 31 → ℝ => q2 v i) := by unfold q2; fun_prop
@[fun_prop] lemma cont_th (i : Fin 4) : Continuous (fun v : Fin 31 → ℝ => th v i) := by unfold th; fun_prop
@[fun_prop] lemma cont_ta (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => ta C S v j) := by unfold ta; fun_prop
@[fun_prop] lemma cont_RR (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => RR C S v j) := by unfold RR; fun_prop
@[fun_prop] lemma cont_cl (i : Fin 4) (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => cl C S v i j) := by unfold cl; fun_prop
@[fun_prop] lemma cont_cm (i : Fin 4) (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => cm C S v i j) := by unfold cm; fun_prop
@[fun_prop] lemma cont_cr (i : Fin 4) (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => cr C S v i j) := by unfold cr; fun_prop
@[fun_prop] lemma cont_ct0 (i : Fin 4) (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => ct0 C S v i j) := by unfold ct0; fun_prop
@[fun_prop] lemma cont_ct1 (i : Fin 4) (j : Fin 5) : Continuous (fun v : Fin 31 → ℝ => ct1 C S v i j) := by unfold ct1; fun_prop
@[fun_prop] lemma cont_sm (i k : Fin 4) : Continuous (fun v : Fin 31 → ℝ => sm v i k) := by unfold sm; fun_prop
@[fun_prop] lemma cont_s0 (i k : Fin 4) : Continuous (fun v : Fin 31 → ℝ => s0 v i k) := by unfold s0; fun_prop
@[fun_prop] lemma cont_s1 (i k : Fin 4) : Continuous (fun v : Fin 31 → ℝ => s1 v i k) := by unfold s1; fun_prop
@[fun_prop] lemma cont_pm (j k : Fin 5) : Continuous (fun v : Fin 31 → ℝ => pm C S v j k) := by unfold pm; fun_prop
@[fun_prop] lemma cont_p0 (j k : Fin 5) : Continuous (fun v : Fin 31 → ℝ => p0 C S v j k) := by unfold p0; fun_prop
@[fun_prop] lemma cont_p1 (j k : Fin 5) : Continuous (fun v : Fin 31 → ℝ => p1 C S v j k) := by unfold p1; fun_prop
@[fun_prop] lemma cont_p2 (j k : Fin 5) : Continuous (fun v : Fin 31 → ℝ => p2 C S v j k) := by unfold p2; fun_prop

set_option maxHeartbeats 2000000 in
/-- order-by-order bookkeeping: everything below weight four cancels -/
lemma collect (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) :
    (∑ i : Fin 4, ∑ j : Fin 5, (Xc C S v i j + v 30^2*((cl C S v i j)^2/2)
        + v 30^3*(cl C S v i j*cm C S v i j+(cl C S v i j)^3/3)
        + v 30^4*((cm C S v i j)^2/2+cl C S v i j*cr C S v i j+(cl C S v i j)^2*cm C S v i j+(cl C S v i j)^4/4)))
      + (∑ i : Fin 4, (Xs v 1 i (i+1) + v 30^4*((1*sm v i (i+1))^2/2)) + ((Xs v (1/2) 0 2 + v 30^4*(((1/2)*sm v 0 2)^2/2)) + (Xs v (1/2) 1 3 + v 30^4*(((1/2)*sm v 1 3)^2/2))))
      + (∑ j : Fin 5, (Xp C S v ((6+4*C)/5) j (j+1) + v 30^4*((((6+4*C)/5)*pm C S v j (j+1))^2/2)) + ∑ j : Fin 5, (Xp C S v ((4-4*C)/5) j (j+2) + v 30^4*((((4-4*C)/5)*pm C S v j (j+2))^2/2)))
      = v 30^4*(2 * W v - 1/4 * ∑ i : Fin 4, con v i) + v 30^5 * Err5 C S v := by
  have h1 := I1 C S v hC hS
  have h2 := I2 C S v hC hS
  have h3 := I3 C S v hC hS
  have h4 := I4 C S v hC hS
  simp only [Fin.sum_univ_four, Fin.sum_univ_five, Xc, Xs, Xp, Err5] at h1 h2 h3 h4 ⊢
  linear_combination v 30 * h1 + v 30^2 * h2 + v 30^3 * h3 + v 30^4 * h4

set_option maxHeartbeats 1000000 in
theorem core_lower (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ v : Fin 31 → ℝ, (∀ k, |v k| ≤ B) → 0 ≤ v 30 → v 30 ≤ r →
      (∀ i, con v i + v 30^4 * (nu v i)^2 = 0) → v 30^4*(2 * W v) - K * v 30^5 ≤ DE C S v := by
  obtain ⟨M1, hM1, h1⟩ := bdd_fam (ι := Fin 4 × Fin 5) (fun x v => cl C S v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M2, hM2, h2⟩ := bdd_fam (ι := Fin 4 × Fin 5) (fun x v => cm C S v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M3, hM3, h3⟩ := bdd_fam (ι := Fin 4 × Fin 5) (fun x v => cr C S v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M4, hM4, h4⟩ := bdd_fam (ι := Fin 4 × Fin 5) (fun x v => ct0 C S v x.1 x.2 + v 30 * ct1 C S v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M5, hM5, h5⟩ := bdd_fam (ι := Fin 4 × Fin 4) (fun x v => sm v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M6, hM6, h6⟩ := bdd_fam (ι := Fin 4 × Fin 4) (fun x v => v 30 * s0 v x.1 x.2 + v 30^2 * s1 v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M7, hM7, h7⟩ := bdd_fam (ι := Fin 5 × Fin 5) (fun x v => pm C S v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨M8, hM8, h8⟩ := bdd_fam (ι := Fin 5 × Fin 5) (fun x v => p0 C S v x.1 x.2 + v 30 * p1 C S v x.1 x.2 + v 30^2 * p2 C S v x.1 x.2) (fun x => by fun_prop) B
  obtain ⟨K5, hK5, hE⟩ := bdd_box (fun v => Err5 C S v) (by unfold Err5; fun_prop) B
  set w0 : ℝ := 1 + |(6+4*C)/5| + |(4-4*C)/5| with hw0
  have hw1 : 1 ≤ w0 := by have := abs_nonneg ((6+4*C)/5); have := abs_nonneg ((4-4*C)/5); linarith
  set M : ℝ := w0 * (M1+M2+M3+M4+M5+M6+M7+M8) with hM
  have hsum : 1 ≤ M1+M2+M3+M4+M5+M6+M7+M8 := by linarith
  have hM1' : M1+M2+M3+M4+M5+M6+M7+M8 ≤ M := by rw [hM]; nlinarith
  have hMge : 1 ≤ M := hsum.trans hM1'
  obtain ⟨Kc, hKc, hc⟩ := cross_lower M hMge
  obtain ⟨Kw, hKw, hw⟩ := within_lower M hMge
  have wb : ∀ w x Q : ℝ, |w| ≤ w0 → |x| ≤ Q → Q ≤ M1+M2+M3+M4+M5+M6+M7+M8 → |w * x| ≤ M := by
    intro w x Q hw hx hQ
    rw [abs_mul, hM]
    exact mul_le_mul hw (hx.trans hQ) (abs_nonneg _) (by linarith)
  have a1 : |(1:ℝ)| ≤ w0 := by simpa using hw1
  have a2 : |(1/2:ℝ)| ≤ w0 := by rw [abs_of_pos (by norm_num)]; linarith
  have a3 : |(6+4*C)/5| ≤ w0 := by have := abs_nonneg ((4-4*C)/5); linarith
  have a4 : |(4-4*C)/5| ≤ w0 := by have := abs_nonneg ((6+4*C)/5); linarith
  refine ⟨20*Kc + 16*Kw + K5, by positivity, min 1 (1/(8*M)), by positivity, min_le_left _ _, fun v hv h0 hr hcon => ?_⟩
  have hr1 : v 30 ≤ 1 := hr.trans (min_le_left _ _)
  have hr2 : v 30 * (4*M) ≤ 1/2 := by
    have := hr.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have H1 : ∀ i j, Xc C S v i j + v 30^2*((cl C S v i j)^2/2)
        + v 30^3*(cl C S v i j*cm C S v i j+(cl C S v i j)^3/3)
        + v 30^4*((cm C S v i j)^2/2+cl C S v i j*cr C S v i j+(cl C S v i j)^2*cm C S v i j+(cl C S v i j)^4/4) - Kc * v 30^5
        ≤ -Real.log (1 - Xc C S v i j) := fun i j =>
    hc (v 30) _ _ _ _ h0 hr1 hr2 ((h1 (i,j) v hv).trans (by linarith)) ((h2 (i,j) v hv).trans (by linarith))
      ((h3 (i,j) v hv).trans (by linarith)) ((h4 (i,j) v hv).trans (by linarith))
  have H2 : ∀ w, |w| ≤ w0 → ∀ i k, Xs v w i k + v 30^4*((w*sm v i k)^2/2) - Kw * v 30^5 ≤ -Real.log (1 - Xs v w i k) :=
    fun w hw' i k => hw (v 30) _ _ h0 hr1 hr2 (wb w _ M5 hw' (h5 (i,k) v hv) (by linarith)) (wb w _ M6 hw' (h6 (i,k) v hv) (by linarith))
  have H3 : ∀ w, |w| ≤ w0 → ∀ i k, Xp C S v w i k + v 30^4*((w*pm C S v i k)^2/2) - Kw * v 30^5 ≤ -Real.log (1 - Xp C S v w i k) :=
    fun w hw' i k => hw (v 30) _ _ h0 hr1 hr2 (wb w _ M7 hw' (h7 (i,k) v hv) (by linarith)) (wb w _ M8 hw' (h8 (i,k) v hv) (by linarith))
  have col := collect C S v hC hS
  have hcs : ∑ i : Fin 4, con v i ≤ 0 := Finset.sum_nonpos fun i _ => by nlinarith [hcon i, mul_nonneg (pow_nonneg h0 4) (sq_nonneg (nu v i))]
  have hcs' : 0 ≤ v 30^4 * (-(1/4) * ∑ i : Fin 4, con v i) := mul_nonneg (pow_nonneg h0 4) (by linarith)
  have hE' := mul_le_mul_of_nonneg_left (abs_le.mp (hE v hv)).1 (pow_nonneg h0 5)
  have T1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => H1 i j
  have T2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => H2 1 a1 i (i+1)
  have T3 := H2 (1/2) a2 0 2
  have T4 := H2 (1/2) a2 1 3
  have T5 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => H3 _ a3 i (i+1)
  have T6 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => H3 _ a4 i (i+2)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at T1 T2 T5 T6
  unfold DE
  linarith

end Nine
