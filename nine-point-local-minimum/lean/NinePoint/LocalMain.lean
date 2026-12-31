import Mathlib
import NinePoint.Local
open Real
namespace Nine
variable (C S : ℝ)

/-- a normalized configuration close to the square-pentagon configuration -/
structure Near (δ : ℝ) (A B Q1 Q2 : Fin 4 → ℝ) (U1 U2 G H : Fin 5 → ℝ) : Prop where
  n4 : ∀ i, A i^2 + B i^2 + Q1 i^2 + Q2 i^2 = 1
  n5 : ∀ j, U1 j^2 + U2 j^2 + G j^2 + H j^2 = 1
  cA : ∀ i, |A i - e1 i| ≤ δ
  cB : ∀ i, |B i - e2 i| ≤ δ
  cQ1 : ∀ i, |Q1 i| ≤ δ
  cQ2 : ∀ i, |Q2 i| ≤ δ
  cU1 : ∀ j, |U1 j| ≤ δ
  cU2 : ∀ j, |U2 j| ≤ δ
  cG : ∀ j, |G j - f1 C j| ≤ δ
  cH : ∀ j, |H j - f2 C S j| ≤ δ
  g12 : ∑ i, (A i * e2 i - B i * e1 i) = 0
  g34 : ∑ j, (G j * f2 C S j - H j * f1 C j) = 0
  g13 : ∑ j, U1 j * f1 C j = ∑ i, Q1 i * e1 i
  g14 : ∑ j, U1 j * f2 C S j = ∑ i, Q2 i * e1 i
  g23 : ∑ j, U2 j * f1 C j = ∑ i, Q1 i * e2 i
  g24 : ∑ j, U2 j * f2 C S j = ∑ i, Q2 i * e2 i

set_option maxHeartbeats 2000000 in
/-- every normalized nearby configuration is described by bounded scaled variables -/
lemma exists_scaled (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/80)
    {A B Q1 Q2 : Fin 4 → ℝ} {U1 U2 G H : Fin 5 → ℝ} (h : Near C S δ A B Q1 Q2 U1 U2 G H) :
    ∃ v : Fin 31 → ℝ, (∀ k, |v k| ≤ 40000) ∧ 0 ≤ v 30 ∧ v 30^2 ≤ 70*δ ∧ (∀ i, con v i + v 30^4 * (nu v i)^2 = 0) ∧
      (v 30 ≠ 0 → NN v = 1) ∧ A = cA v ∧ B = cB v ∧ Q1 = cQ1 v ∧ Q2 = cQ2 v ∧ U1 = cU1 C S v ∧ U2 = cU2 C S v ∧
      G = cG C S v ∧ H = cH C S v := by
  have E1 := fun i => (abs_le_one_of_sq (e_unit i)).1
  have E2 := fun i => (abs_le_one_of_sq (e_unit i)).2
  have f1' := fun j => (abs_le_one_of_sq (f_unit C S hC hS j)).1
  have f2' := fun j => (abs_le_one_of_sq (f_unit C S hC hS j)).2
  have mb : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ 1 → -δ ≤ x*y ∧ x*y ≤ δ := fun x y hx hy => abs_le.mp (by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx)
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → ℝ, ∀ i, T i = -A i * e2 i + B i * e1 i := ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 4 → ℝ, ∀ i, n i = A i * e1 i + B i * e2 i - 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 5 → ℝ, ∀ j, τ j = -G j * f2 C S j + H j * f1 C j := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin 5 → ℝ, ∀ j, r j = G j * f1 C j + H j * f2 C S j - 1 := ⟨_, fun _ => rfl⟩
  have hTb : ∀ i, |T i| ≤ 2*δ := fun i => by
    have a := mb _ _ (h.cA i) (E2 i); have b := mb _ _ (h.cB i) (E1 i)
    rw [hT, abs_le]; constructor <;> linarith
  have hτb : ∀ i, |τ i| ≤ 2*δ := fun i => by
    have a := mb _ _ (h.cG i) (f2' i); have b := mb _ _ (h.cH i) (f1' i)
    rw [hτ, abs_le]; constructor <;> linarith
  have hn1 : ∀ i, 0 ≤ 1 + n i := fun i => by
    have a := mb _ _ (h.cA i) (E1 i); have b := mb _ _ (h.cB i) (E2 i); have c := e_unit i
    rw [hn]; linarith
  have hr1 : ∀ i, 0 ≤ 1 + r i := fun i => by
    have a := mb _ _ (h.cG i) (f1' i); have b := mb _ _ (h.cH i) (f2' i); have c := f_unit C S hC hS i
    rw [hr]; linarith
  have eA : ∀ i, A i = (1 + n i) * e1 i - T i * e2 i := fun i => by rw [hn, hT]; linear_combination -A i * e_unit i
  have eB : ∀ i, B i = (1 + n i) * e2 i + T i * e1 i := fun i => by rw [hn, hT]; linear_combination -B i * e_unit i
  have eG : ∀ i, G i = (1 + r i) * f1 C i - τ i * f2 C S i := fun i => by rw [hr, hτ]; linear_combination -G i * f_unit C S hC hS i
  have eH : ∀ i, H i = (1 + r i) * f2 C S i + τ i * f1 C i := fun i => by rw [hr, hτ]; linear_combination -H i * f_unit C S hC hS i
  have N4 : ∀ i, 2 * n i + n i^2 + T i^2 + Q1 i^2 + Q2 i^2 = 0 := fun i => by
    have a := h.n4 i; rw [eA, eB] at a; linear_combination a - ((1 + n i)^2 + T i^2) * e_unit i
  have N5 : ∀ i, 2 * r i + r i^2 + τ i^2 + U1 i^2 + U2 i^2 = 0 := fun i => by
    have a := h.n5 i; rw [eG, eH] at a; linear_combination a - ((1 + r i)^2 + τ i^2) * f_unit C S hC hS i
  have sT : ∑ i, T i * 1 = 0 := by
    have := h.g12; simp only [hT, Fin.sum_univ_four] at this ⊢; linarith
  have sτ : ∑ i, τ i * 1 = 0 := by
    have := h.g34; simp only [hτ, Fin.sum_univ_five] at this ⊢; linarith
  obtain ⟨y, hy⟩ : ∃ y, y = raw C S T Q1 Q2 U1 U2 τ := ⟨_, rfl⟩
  have hyb : ∀ k, |y k| ≤ 4*δ := fun k => by
    have := raw_bd C S hC hS (δ := 2*δ) T Q1 Q2 U1 U2 τ hTb (fun i => (h.cQ1 i).trans (by linarith)) (fun i => (h.cQ2 i).trans (by linarith))
      (fun i => (h.cU1 i).trans (by linarith)) (fun i => (h.cU2 i).trans (by linarith)) hτb k
    rw [hy]; linarith
  -- Fourier expansions
  have y0 : y 0 = 2/5 * ∑ j, U1 j * F1 C j := by rw [hy]; rfl
  have y1 : y 1 = 2/5 * ∑ j, U1 j * F2 C S j := by rw [hy]; rfl
  have y2 : y 2 = 2/5 * ∑ j, U2 j * F1 C j := by rw [hy]; rfl
  have y3 : y 3 = 2/5 * ∑ j, U2 j * F2 C S j := by rw [hy]; rfl
  have y4 : y 4 = 1/2 * ∑ i, T i * e1 i := by rw [hy]; rfl
  have y5 : y 5 = 1/2 * ∑ i, T i * e2 i := by rw [hy]; rfl
  have y6 : y 6 = 1/4 * ∑ i, T i * sg i := by rw [hy]; rfl
  have y7 : y 7 = 2/5 * ∑ j, τ j * f1 C j := by rw [hy]; rfl
  have y8 : y 8 = 2/5 * ∑ j, τ j * f2 C S j := by rw [hy]; rfl
  have y9 : y 9 = 2/5 * ∑ j, τ j * F1 C j := by rw [hy]; rfl
  have y10 : y 10 = 2/5 * ∑ j, τ j * F2 C S j := by rw [hy]; rfl
  have y11 : y 11 = 1/4 * ∑ i, Q1 i * 1 := by rw [hy]; rfl
  have y12 : y 12 = 1/4 * ∑ i, Q2 i * 1 := by rw [hy]; rfl
  have y13 : y 13 = 1/4 * ∑ i, Q1 i * sg i := by rw [hy]; rfl
  have y14 : y 14 = 1/4 * ∑ i, Q2 i * sg i := by rw [hy]; rfl
  have y15 : y 15 = 1/5 * ∑ j, U1 j * 1 := by rw [hy]; rfl
  have y16 : y 16 = 1/5 * ∑ j, U2 j * 1 := by rw [hy]; rfl
  have y17 : y 17 = 1/10 * ∑ j, U1 j * f1 C j := by rw [hy]; rfl
  have y18 : y 18 = 1/10 * ∑ j, U1 j * f2 C S j := by rw [hy]; rfl
  have y19 : y 19 = 1/10 * ∑ j, U2 j * f1 C j := by rw [hy]; rfl
  have y20 : y 20 = 1/10 * ∑ j, U2 j * f2 C S j := by rw [hy]; rfl
  have xT : ∀ i, T i = y 4 * e1 i + y 5 * e2 i + y 6 * sg i := fun i => by
    rw [y4, y5, y6]; linear_combination inv4 T i + 1/4 * sT
  have xτ : ∀ j, τ j = y 7 * f1 C j + y 8 * f2 C S j + y 9 * F1 C j + y 10 * F2 C S j := fun j => by
    rw [y7, y8, y9, y10]; linear_combination inv5 C S hC hS τ j + 1/5 * sτ
  have xQ1 : ∀ i, Q1 i = y 11 + 5*(y 17 * e1 i + y 19 * e2 i) + sg i * y 13 := fun i => by
    rw [y11, y17, y19, y13]; linear_combination inv4 Q1 i - 1/2 * e1 i * h.g13 - 1/2 * e2 i * h.g23
  have xQ2 : ∀ i, Q2 i = y 12 + 5*(y 18 * e1 i + y 20 * e2 i) + sg i * y 14 := fun i => by
    rw [y12, y18, y20, y14]; linear_combination inv4 Q2 i - 1/2 * e1 i * h.g14 - 1/2 * e2 i * h.g24
  have xU1 : ∀ j, U1 j = (y 0 * F1 C j + y 1 * F2 C S j) + (y 15 + 4*(y 17 * f1 C j + y 18 * f2 C S j)) := fun j => by
    rw [y0, y1, y15, y17, y18]; linear_combination inv5 C S hC hS U1 j
  have xU2 : ∀ j, U2 j = (y 2 * F1 C j + y 3 * F2 C S j) + (y 16 + 4*(y 19 * f1 C j + y 20 * f2 C S j)) := fun j => by
    rw [y2, y3, y16, y19, y20]; linear_combination inv5 C S hC hS U2 j
  clear y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 hy
  -- the scale
  obtain ⟨ρ, h0, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ^4 = Nraw y := ⟨√√(Nraw y), sqrt_nonneg _, by
    have : √√(Nraw y)^4 = (√√(Nraw y)^2)^2 := by ring
    rw [this, sq_sqrt (sqrt_nonneg _), sq_sqrt (Nraw_nonneg y)]⟩
  have hρ2 : ρ^2 ≤ 70*δ := by
    refine (abs_le.mp (abs_le_of_sq_le_sq ?_ (by positivity))).2
    have : (ρ^2)^2 = ρ^4 := by ring
    rw [this, hρ]; exact Nraw_le hδ.le (by linarith) hyb
  have hρ1 : ρ ≤ 1 := by nlinarith
  obtain ⟨s0, s1, s2, s3⟩ := soft_le h0 hρ
  have hh := hard_le hρ
  rcases h0.eq_or_lt with hz | hpos
  · -- ρ = 0
    subst hz
    have s : ∀ k, y k = 0 := by
      intro k
      by_cases hk : 4 ≤ k
      · have := hh k hk; norm_num at this; exact this
      · have := abs_nonpos_iff.mp s0; have := abs_nonpos_iff.mp s1; have := abs_nonpos_iff.mp s2; have := abs_nonpos_iff.mp s3
        fin_cases k <;> first | assumption | exact absurd (by decide) hk
    have T0 : ∀ i, T i = 0 := fun i => by rw [xT]; simp [s]
    have τ0 : ∀ i, τ i = 0 := fun i => by rw [xτ]; simp [s]
    have a1 : ∀ i, Q1 i = 0 := fun i => by rw [xQ1]; simp [s]
    have a2 : ∀ i, Q2 i = 0 := fun i => by rw [xQ2]; simp [s]
    have a3 : ∀ i, U1 i = 0 := fun i => by rw [xU1]; simp [s]
    have a4 : ∀ i, U2 i = 0 := fun i => by rw [xU2]; simp [s]
    have n0 : ∀ i, n i = 0 := fun i => by have := N4 i; rw [T0, a1, a2] at this; nlinarith [hn1 i]
    have r0 : ∀ i, r i = 0 := fun i => by have := N5 i; rw [τ0, a3, a4] at this; nlinarith [hr1 i]
    refine ⟨0, by simp, by simp, by simp; positivity, fun i => ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [con, nu, th, q1, q2]
    · funext i; rw [eA, n0, T0]; simp [Nine.cA]
    · funext i; rw [eB, n0, T0]; simp [Nine.cB]
    · funext i; rw [a1]; simp [Nine.cQ1]
    · funext i; rw [a2]; simp [Nine.cQ2]
    · funext i; rw [a3]; simp [Nine.cU1]
    · funext i; rw [a4]; simp [Nine.cU2]
    · funext i; rw [eG, r0, τ0]; simp [Nine.cG]
    · funext i; rw [eH, r0, τ0]; simp [Nine.cH]
  · -- ρ > 0
    obtain ⟨e, he⟩ : ∃ e : Fin 5 → ℝ, ∀ j, r j = -((y 0/ρ * F1 C j + y 1/ρ * F2 C S j)^2 + (y 2/ρ * F1 C j + y 3/ρ * F2 C S j)^2)/2*ρ^2 + ρ^3 * e j :=
      ⟨fun j => (r j + ((y 0/ρ * F1 C j + y 1/ρ * F2 C S j)^2 + (y 2/ρ * F1 C j + y 3/ρ * F2 C S j)^2)/2*ρ^2)/ρ^3, fun j => by field_simp; ring⟩
    obtain ⟨v, hv⟩ : ∃ v, v = scl y n e ρ := ⟨_, rfl⟩
    have v30 : v 30 = ρ := by rw [hv]; rfl
    have so : ∀ a : ℝ, ρ * (a/ρ) = a := fun a => by field_simp
    have ha : ∀ a : ℝ, ρ^2 * (a/ρ^2) = a := fun a => by field_simp
    have hν : ∀ i, ρ^4 * nu v i = n i := fun i => by
      rw [hv]; fin_cases i <;> simp [nu, scl] <;> field_simp
    have hep : ∀ j, ep v j = e j := fun i => by rw [hv]; fin_cases i <;> simp [ep, scl]
    have w0 : v 0 = y 0/ρ := by rw [hv]; rfl
    have w1 : v 1 = y 1/ρ := by rw [hv]; rfl
    have w2 : v 2 = y 2/ρ := by rw [hv]; rfl
    have w3 : v 3 = y 3/ρ := by rw [hv]; rfl
    have w4 : v 4 = y 4/ρ^2 := by rw [hv]; rfl
    have w5 : v 5 = y 5/ρ^2 := by rw [hv]; rfl
    have w6 : v 6 = y 6/ρ^2 := by rw [hv]; rfl
    have w7 : v 7 = y 7/ρ^2 := by rw [hv]; rfl
    have w8 : v 8 = y 8/ρ^2 := by rw [hv]; rfl
    have w9 : v 9 = y 9/ρ^2 := by rw [hv]; rfl
    have w10 : v 10 = y 10/ρ^2 := by rw [hv]; rfl
    have w11 : v 11 = y 11/ρ^2 := by rw [hv]; rfl
    have w12 : v 12 = y 12/ρ^2 := by rw [hv]; rfl
    have w13 : v 13 = y 13/ρ^2 := by rw [hv]; rfl
    have w14 : v 14 = y 14/ρ^2 := by rw [hv]; rfl
    have w15 : v 15 = y 15/ρ^2 := by rw [hv]; rfl
    have w16 : v 16 = y 16/ρ^2 := by rw [hv]; rfl
    have w17 : v 17 = y 17/ρ^2 := by rw [hv]; rfl
    have w18 : v 18 = y 18/ρ^2 := by rw [hv]; rfl
    have w19 : v 19 = y 19/ρ^2 := by rw [hv]; rfl
    have w20 : v 20 = y 20/ρ^2 := by rw [hv]; rfl
    have d1 : ∀ a, |a| ≤ ρ → |a/ρ| ≤ 1 := fun a h => by rw [abs_div, abs_of_pos hpos]; exact div_le_one_of_le₀ h h0
    have d2 : ∀ a, |a| ≤ ρ^2 → |a/ρ^2| ≤ 1 := fun a h => by
      rw [abs_div, abs_of_pos (by positivity : 0 < ρ^2)]; exact div_le_one_of_le₀ h (by positivity)
    have small : ∀ k : Fin 31, k < 21 → |v k| ≤ 1 := by
      intro k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> first
        | (exact absurd hk (by decide))
        | (rw [w0]; exact d1 _ s0) | (rw [w1]; exact d1 _ s1) | (rw [w2]; exact d1 _ s2) | (rw [w3]; exact d1 _ s3)
        | (rw [w4]; exact d2 _ (hh _ (by decide))) | (rw [w5]; exact d2 _ (hh _ (by decide)))
        | (rw [w6]; exact d2 _ (hh _ (by decide))) | (rw [w7]; exact d2 _ (hh _ (by decide)))
        | (rw [w8]; exact d2 _ (hh _ (by decide))) | (rw [w9]; exact d2 _ (hh _ (by decide)))
        | (rw [w10]; exact d2 _ (hh _ (by decide))) | (rw [w11]; exact d2 _ (hh _ (by decide)))
        | (rw [w12]; exact d2 _ (hh _ (by decide))) | (rw [w13]; exact d2 _ (hh _ (by decide)))
        | (rw [w14]; exact d2 _ (hh _ (by decide))) | (rw [w15]; exact d2 _ (hh _ (by decide)))
        | (rw [w16]; exact d2 _ (hh _ (by decide))) | (rw [w17]; exact d2 _ (hh _ (by decide)))
        | (rw [w18]; exact d2 _ (hh _ (by decide))) | (rw [w19]; exact d2 _ (hh _ (by decide)))
        | (rw [w20]; exact d2 _ (hh _ (by decide)))
    obtain ⟨bz1, bz2, bP1, bP2, bq1, bq2, bth, bta⟩ := aux_bounds C S hC hS v small
    have cT : ∀ i, T i = ρ^2 * th v i := fun i => by
      rw [xT]; unfold th; rw [w4, w5, w6]; linear_combination -e1 i * ha (y 4) - e2 i * ha (y 5) - sg i * ha (y 6)
    have cτ : ∀ j, τ j = ρ^2 * ta C S v j := fun j => by
      rw [xτ]; unfold ta; rw [w7, w8, w9, w10]
      linear_combination -f1 C j * ha (y 7) - f2 C S j * ha (y 8) - F1 C j * ha (y 9) - F2 C S j * ha (y 10)
    have c1 : ∀ i, Q1 i = ρ^2 * q1 v i := fun i => by
      rw [xQ1]; unfold q1; rw [w11, w17, w19, w13]
      linear_combination -ha (y 11) - 5 * e1 i * ha (y 17) - 5 * e2 i * ha (y 19) - sg i * ha (y 13)
    have c2 : ∀ i, Q2 i = ρ^2 * q2 v i := fun i => by
      rw [xQ2]; unfold q2; rw [w12, w18, w20, w14]
      linear_combination -ha (y 12) - 5 * e1 i * ha (y 18) - 5 * e2 i * ha (y 20) - sg i * ha (y 14)
    have c3 : ∀ j, U1 j = ρ * z1 C S v j + ρ^2 * P1 C S v j := fun j => by
      rw [xU1]; unfold z1 P1; rw [w0, w1, w15, w17, w18]
      linear_combination -F1 C j * so (y 0) - F2 C S j * so (y 1) - ha (y 15) - 4 * f1 C j * ha (y 17) - 4 * f2 C S j * ha (y 18)
    have c4 : ∀ j, U2 j = ρ * z2 C S v j + ρ^2 * P2 C S v j := fun j => by
      rw [xU2]; unfold z2 P2; rw [w2, w3, w16, w19, w20]
      linear_combination -F1 C j * so (y 2) - F2 C S j * so (y 3) - ha (y 16) - 4 * f1 C j * ha (y 19) - 4 * f2 C S j * ha (y 20)
    have c5 : ∀ j, r j = ρ^2 * RR C S v j + ρ^3 * ep v j := fun j => by
      rw [he, hep]; unfold RR z1 z2; rw [w0, w1, w2, w3]; ring
    have hcon : ∀ i, con v i + ρ^4 * (nu v i)^2 = 0 := fun i => by
      have a := N4 i; rw [← hν, cT, c1, c2] at a
      have : ρ^4 * (con v i + ρ^4 * (nu v i)^2) = 0 := by unfold con; linear_combination a
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have hnub : ∀ i, |nu v i| ≤ 40000 := fun i => by
      have sq9 : ∀ x B : ℝ, |x| ≤ B → x^2 ≤ B^2 := fun x B hx => sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
      have a := nu_bound (ν := nu v i) (s := th v i^2 + q1 v i^2 + q2 v i^2) (ρ := ρ) (by positivity)
        (by have := hcon i; unfold con at this; linarith) (by rw [hν]; exact hn1 i)
      linarith [sq9 _ _ (bth i), sq9 _ _ (bq1 i), sq9 _ _ (bq2 i)]
    have hepb : ∀ j, |ep v j| ≤ 40000 := fun j => by
      refine ep_bound (R := RR C S v j + ρ * ep v j) h0 hρ1 hpos (bta j) (bz1 j) (bz2 j) (bP1 j) (bP2 j) rfl ?_ ?_
      · have := hr1 j; rw [c5] at this; linarith
      · have a := N5 j; rw [c5, cτ, c3, c4] at a
        have : ρ^2 * (2*(RR C S v j + ρ * ep v j) + ρ^2*(RR C S v j + ρ * ep v j)^2 + ρ^2*(ta C S v j)^2
          + (z1 C S v j+ρ*P1 C S v j)^2 + (z2 C S v j+ρ*P2 C S v j)^2) = 0 := by linear_combination a
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
    refine ⟨v, fun k => ?_, by rw [v30]; exact h0, by rw [v30]; exact hρ2, by rw [v30]; exact hcon, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hk : k < 21
      · exact (small k hk).trans (by norm_num)
      · fin_cases k <;> first
          | (exact absurd (by decide) hk)
          | exact hnub 0 | exact hnub 1 | exact hnub 2 | exact hnub 3
          | exact hepb 0 | exact hepb 1 | exact hepb 2 | exact hepb 3 | exact hepb 4
          | (show |v 30| ≤ 40000; rw [v30, abs_of_nonneg h0]; linarith)
    · have : ρ^4 * NN v = ρ^4 * 1 := by
        have g0 : y 0 = ρ * v 0 := by rw [w0, so]
        have g1 : y 1 = ρ * v 1 := by rw [w1, so]
        have g2 : y 2 = ρ * v 2 := by rw [w2, so]
        have g3 : y 3 = ρ * v 3 := by rw [w3, so]
        have g4 : y 4 = ρ^2 * v 4 := by rw [w4, ha]
        have g5 : y 5 = ρ^2 * v 5 := by rw [w5, ha]
        have g6 : y 6 = ρ^2 * v 6 := by rw [w6, ha]
        have g7 : y 7 = ρ^2 * v 7 := by rw [w7, ha]
        have g8 : y 8 = ρ^2 * v 8 := by rw [w8, ha]
        have g9 : y 9 = ρ^2 * v 9 := by rw [w9, ha]
        have g10 : y 10 = ρ^2 * v 10 := by rw [w10, ha]
        have g11 : y 11 = ρ^2 * v 11 := by rw [w11, ha]
        have g12 : y 12 = ρ^2 * v 12 := by rw [w12, ha]
        have g13 : y 13 = ρ^2 * v 13 := by rw [w13, ha]
        have g14 : y 14 = ρ^2 * v 14 := by rw [w14, ha]
        have g15 : y 15 = ρ^2 * v 15 := by rw [w15, ha]
        have g16 : y 16 = ρ^2 * v 16 := by rw [w16, ha]
        have g17 : y 17 = ρ^2 * v 17 := by rw [w17, ha]
        have g18 : y 18 = ρ^2 * v 18 := by rw [w18, ha]
        have g19 : y 19 = ρ^2 * v 19 := by rw [w19, ha]
        have g20 : y 20 = ρ^2 * v 20 := by rw [w20, ha]
        rw [mul_one]; nth_rewrite 2 [hρ]; unfold NN Nraw
        rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20]; ring
      exact mul_left_cancel₀ (by positivity) this
    · funext i; rw [eA]; unfold Nine.cA; rw [v30, hν, ← cT]
    · funext i; rw [eB]; unfold Nine.cB; rw [v30, hν, ← cT]
    · funext i; rw [c1]; unfold Nine.cQ1; rw [v30]
    · funext i; rw [c2]; unfold Nine.cQ2; rw [v30]
    · funext i; rw [c3]; unfold Nine.cU1; rw [v30]
    · funext i; rw [c4]; unfold Nine.cU2; rw [v30]
    · funext i; rw [eG]; unfold Nine.cG; rw [v30, c5, ← cτ]; ring
    · funext i; rw [eH]; unfold Nine.cH; rw [v30, c5, ← cτ]; ring

/-- the local theorem in normalized coordinates -/
theorem local_coords (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (A B Q1 Q2 : Fin 4 → ℝ) (U1 U2 G H : Fin 5 → ℝ), Near C S δ A B Q1 Q2 U1 U2 G H →
      0 ≤ PS C A B Q1 Q2 U1 U2 G H ∧ (PS C A B Q1 Q2 U1 U2 G H = 0 →
        A = e1 ∧ B = e2 ∧ Q1 = 0 ∧ Q2 = 0 ∧ U1 = 0 ∧ U2 = 0 ∧ G = f1 C ∧ H = f2 C S) := by
  obtain ⟨K, hK, r, hr0, hr1, hlow⟩ := core_lower C S hC hS 40000
  set R : ℝ := min r (1/(20*(K+1))) with hR
  have hRpos : 0 < R := lt_min hr0 (by positivity)
  refine ⟨min (1/80) (R^2/70), by positivity, fun A B Q1 Q2 U1 U2 G H h => ?_⟩
  obtain ⟨v, hv, h0, h70, hcon, hNN, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_scaled C S hC hS (by positivity) (min_le_left _ _) h
  have hvR : v 30 ≤ R := by
    refine (abs_le.mp (abs_le_of_sq_le_sq ?_ hRpos.le)).2
    linarith [min_le_right (1/80 : ℝ) (R^2/70)]
  have hvr : v 30 ≤ r := hvR.trans (min_le_left _ _)
  have hvK : K * v 30 ≤ 1/20 := by
    have := hvR.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  rw [PS_eq_DE C S v hC hS]
  have L := hlow v hv h0 hvr hcon
  have main : 1/20 * v 30^4 ≤ DE C S v := by
    by_cases hz : v 30 = 0
    · rw [hz] at L ⊢; norm_num at L ⊢; exact L
    · have a := W_coercive v
      rw [hNN hz] at a
      have b := mul_le_mul_of_nonneg_left a (pow_nonneg h0 4)
      have c := mul_le_mul_of_nonneg_left hvK (pow_nonneg h0 4)
      have : v 30^4 * (K * v 30) = K * v 30^5 := by ring
      linarith
  refine ⟨le_trans (by positivity) main, fun hD => ?_⟩
  have hz : v 30 = 0 := by
    rw [hD] at main
    have : v 30^4 ≤ 0 := by linarith
    exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp (le_antisymm this (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> simp [cA, cB, cQ1, cQ2, cU1, cU2, cG, cH, hz]

end Nine
