import Mathlib
import NinePoint.Scale
set_option linter.unusedSimpArgs false
open Real
namespace Nine
variable (C S : ℝ)

lemma m1 {x a : ℝ} (hx : |x| ≤ 1) (ha : |a| ≤ 1) : |x * a| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hx

/-- radial defect of a square point -/
lemma nu_bound {ν s ρ : ℝ} (hs : 0 ≤ s) (h : 2*ν + s + ρ^4*ν^2 = 0) (h1 : 0 ≤ 1 + ρ^4*ν) : |ν| ≤ s := by
  have hp : 0 ≤ ρ^4 * ν^2 := by positivity
  have h0 : ν ≤ 0 := by linarith
  rw [abs_of_nonpos h0]; nlinarith

/-- radial defect of a pentagon point -/
lemma ep_bound {R e t z w P Q ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : 0 < ρ) (ht : |t| ≤ 4) (hz : |z| ≤ 2) (hw : |w| ≤ 2)
    (hP : |P| ≤ 9) (hQ : |Q| ≤ 9) (hR : R = -(z^2+w^2)/2 + ρ*e) (hr : 0 ≤ 1 + ρ^2*R)
    (h : 2*R + ρ^2*R^2 + ρ^2*t^2 + (z+ρ*P)^2 + (w+ρ*Q)^2 = 0) : |e| ≤ 40000 := by
  have a : ∀ x, |x| ≤ 9 → |ρ*x| ≤ 9 := fun x hx => by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg x]
  have b1 : (z+ρ*P)^2 ≤ 121 := by
    have := (abs_add_le z (ρ*P)).trans (add_le_add hz (a P hP))
    nlinarith [sq_abs (z+ρ*P), abs_nonneg (z+ρ*P)]
  have b2 : (w+ρ*Q)^2 ≤ 121 := by
    have := (abs_add_le w (ρ*Q)).trans (add_le_add hw (a Q hQ))
    nlinarith [sq_abs (w+ρ*Q), abs_nonneg (w+ρ*Q)]
  have t2 : t^2 ≤ 16 := by nlinarith [sq_abs t, abs_nonneg t]
  have r2 : ρ^2 ≤ 1 := by nlinarith
  have rt : ρ^2*t^2 ≤ 16 := by nlinarith [sq_nonneg t, sq_nonneg ρ]
  have hR0 : R ≤ 0 := by nlinarith [sq_nonneg (ρ*R), sq_nonneg (ρ*t), sq_nonneg (z+ρ*P), sq_nonneg (w+ρ*Q)]
  have hR1 : -258 ≤ R := by nlinarith
  have hR2 : R^2 ≤ 66564 := by nlinarith
  have key : 2*e = -(ρ*R^2) - ρ*t^2 - 2*(z*P+w*Q) - ρ*(P^2+Q^2) := by
    have : ρ*(2*e) = ρ*(-(ρ*R^2) - ρ*t^2 - 2*(z*P+w*Q) - ρ*(P^2+Q^2)) := by
      rw [hR] at h ⊢; linear_combination h
    exact mul_left_cancel₀ hρ.ne' this
  have zP : |z*P| ≤ 18 := by rw [abs_mul]; nlinarith [abs_nonneg z, abs_nonneg P]
  have wQ : |w*Q| ≤ 18 := by rw [abs_mul]; nlinarith [abs_nonneg w, abs_nonneg Q]
  have P2 : P^2 ≤ 81 := by nlinarith [sq_abs P, abs_nonneg P]
  have Q2 : Q^2 ≤ 81 := by nlinarith [sq_abs Q, abs_nonneg Q]
  have c1 : 0 ≤ ρ*R^2 ∧ ρ*R^2 ≤ 66564 := ⟨by positivity, by nlinarith [sq_nonneg R]⟩
  have c2 : 0 ≤ ρ*t^2 ∧ ρ*t^2 ≤ 16 := ⟨by positivity, by nlinarith [sq_nonneg t]⟩
  have c3 : 0 ≤ ρ*(P^2+Q^2) ∧ ρ*(P^2+Q^2) ≤ 162 := ⟨by positivity, by nlinarith [sq_nonneg P, sq_nonneg Q]⟩
  have := abs_le.mp zP; have := abs_le.mp wQ
  rw [abs_le]; constructor <;> linarith

/-- weighted size of the raw coefficients -/
noncomputable def Nraw (y : Fin 21 → ℝ) : ℝ := ((y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2)^2
  + ((y 4)^2+(y 5)^2+(y 6)^2+(y 7)^2+(y 8)^2+(y 9)^2+(y 10)^2+(y 11)^2+(y 12)^2+(y 13)^2+(y 14)^2+(y 15)^2+(y 16)^2
    +(y 17)^2+(y 18)^2+(y 19)^2+(y 20)^2)

lemma Nraw_nonneg (y : Fin 21 → ℝ) : 0 ≤ Nraw y := by unfold Nraw; positivity

lemma Nraw_le {y : Fin 21 → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h : ∀ k, |y k| ≤ 4*δ) : Nraw y ≤ (70*δ)^2 := by
  have q : ∀ k, (y k)^2 ≤ 16*δ^2 := fun k => by nlinarith [sq_abs (y k), abs_nonneg (y k), h k]
  have s : (y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2 ≤ 64*δ^2 := by linarith [q 0, q 1, q 2, q 3]
  have s2 : ((y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2)^2 ≤ (64*δ^2)^2 := by gcongr
  have d2 : δ^2 ≤ 1 := by nlinarith
  have s3 : (64*δ^2)^2 ≤ 4096*δ^2 := by nlinarith [sq_nonneg δ]
  unfold Nraw
  linarith [q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12, q 13, q 14, q 15, q 16, q 17, q 18, q 19, q 20, sq_nonneg δ]

lemma soft_le {y : Fin 21 → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ^4 = Nraw y) :
    |y 0| ≤ ρ ∧ |y 1| ≤ ρ ∧ |y 2| ≤ ρ ∧ |y 3| ≤ ρ := by
  have h1 : ((y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2)^2 ≤ (ρ^2)^2 := by
    have : (ρ^2)^2 = ρ^4 := by ring
    rw [this, h]; unfold Nraw; linarith [show (0:ℝ) ≤ (y 4)^2+(y 5)^2+(y 6)^2+(y 7)^2+(y 8)^2+(y 9)^2+(y 10)^2+(y 11)^2+(y 12)^2+(y 13)^2+(y 14)^2+(y 15)^2+(y 16)^2
      +(y 17)^2+(y 18)^2+(y 19)^2+(y 20)^2 by positivity]
  have h2 := (abs_le.mp (abs_le_of_sq_le_sq h1 (by positivity))).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ h0 <;>
    linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]

lemma hard_le {y : Fin 21 → ℝ} {ρ : ℝ} (h : ρ^4 = Nraw y) (k : Fin 21) (hk : 4 ≤ k) : |y k| ≤ ρ^2 := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have : (ρ^2)^2 = ρ^4 := by ring
  rw [this, h]; unfold Nraw
  have := sq_nonneg ((y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2)
  have := fun k => sq_nonneg (y k)
  fin_cases k <;> first | (exact absurd hk (by decide)) | (
    simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta]
    linarith [this 4, this 5, this 6, this 7, this 8, this 9, this 10, this 11, this 12, this 13, this 14, this 15, this 16, this 17, this 18, this 19, this 20])

/-- the scaled variables -/
noncomputable def scl (y : Fin 21 → ℝ) (n : Fin 4 → ℝ) (e : Fin 5 → ℝ) (ρ : ℝ) : Fin 31 → ℝ :=
  ![y 0/ρ, y 1/ρ, y 2/ρ, y 3/ρ, y 4/ρ^2, y 5/ρ^2, y 6/ρ^2, y 7/ρ^2, y 8/ρ^2, y 9/ρ^2, y 10/ρ^2, y 11/ρ^2, y 12/ρ^2,
    y 13/ρ^2, y 14/ρ^2, y 15/ρ^2, y 16/ρ^2, y 17/ρ^2, y 18/ρ^2, y 19/ρ^2, y 20/ρ^2,
    n 0/ρ^4, n 1/ρ^4, n 2/ρ^4, n 3/ρ^4, e 0, e 1, e 2, e 3, e 4, ρ]

/-- bounds for the auxiliary quantities when the first 21 scaled variables are at most one -/
lemma aux_bounds (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) (v : Fin 31 → ℝ) (h : ∀ k : Fin 31, k < 21 → |v k| ≤ 1) :
    (∀ j, |z1 C S v j| ≤ 2) ∧ (∀ j, |z2 C S v j| ≤ 2) ∧ (∀ j, |P1 C S v j| ≤ 9) ∧ (∀ j, |P2 C S v j| ≤ 9) ∧
    (∀ i, |q1 v i| ≤ 12) ∧ (∀ i, |q2 v i| ≤ 12) ∧ (∀ i, |th v i| ≤ 3) ∧ (∀ j, |ta C S v j| ≤ 4) := by
  have E1 := fun i => (abs_le_one_of_sq (e_unit i)).1
  have E2 := fun i => (abs_le_one_of_sq (e_unit i)).2
  have f1' := fun j => (abs_le_one_of_sq (f_unit C S hC hS j)).1
  have f2' := fun j => (abs_le_one_of_sq (f_unit C S hC hS j)).2
  have F1' := fun j => (abs_le_one_of_sq (F_unit C S hC hS j)).1
  have F2' := fun j => (abs_le_one_of_sq (F_unit C S hC hS j)).2
  have p : ∀ k : Fin 31, k < 21 → ∀ x : ℝ, |x| ≤ 1 → -1 ≤ v k * x ∧ v k * x ≤ 1 := fun k hk x hx => abs_le.mp (m1 (h k hk) hx)
  have p0 : ∀ k : Fin 31, k < 21 → -1 ≤ v k ∧ v k ≤ 1 := fun k hk => abs_le.mp (h k hk)
  have ps : ∀ k : Fin 31, k < 21 → ∀ i, -1 ≤ sg i * v k ∧ sg i * v k ≤ 1 := fun k hk i => abs_le.mp (m1 (sg_abs i) (h k hk))
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · have a := p 0 (by decide) _ (F1' j); have b := p 1 (by decide) _ (F2' j)
    unfold z1; rw [abs_le]; constructor <;> linarith
  · have a := p 2 (by decide) _ (F1' j); have b := p 3 (by decide) _ (F2' j)
    unfold z2; rw [abs_le]; constructor <;> linarith
  · have a := p 17 (by decide) _ (f1' j); have b := p 18 (by decide) _ (f2' j); have c := p0 15 (by decide)
    unfold P1; rw [abs_le]; constructor <;> linarith
  · have a := p 19 (by decide) _ (f1' j); have b := p 20 (by decide) _ (f2' j); have c := p0 16 (by decide)
    unfold P2; rw [abs_le]; constructor <;> linarith
  · have a := p 17 (by decide) _ (E1 i); have b := p 19 (by decide) _ (E2 i); have c := p0 11 (by decide); have d := ps 13 (by decide) i
    unfold q1; rw [abs_le]; constructor <;> linarith
  · have a := p 18 (by decide) _ (E1 i); have b := p 20 (by decide) _ (E2 i); have c := p0 12 (by decide); have d := ps 14 (by decide) i
    unfold q2; rw [abs_le]; constructor <;> linarith
  · have a := p 4 (by decide) _ (E1 i); have b := p 5 (by decide) _ (E2 i); have d := p 6 (by decide) _ (sg_abs i)
    unfold th; rw [abs_le]; constructor <;> linarith
  · have a := p 7 (by decide) _ (f1' j); have b := p 8 (by decide) _ (f2' j); have c := p 9 (by decide) _ (F1' j); have d := p 10 (by decide) _ (F2' j)
    unfold ta; rw [abs_le]; constructor <;> linarith

end Nine
