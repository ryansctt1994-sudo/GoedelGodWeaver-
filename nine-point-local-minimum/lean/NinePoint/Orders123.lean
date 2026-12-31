import NinePoint.Defs
set_option linter.unusedSimpArgs false
open Real

namespace Nine
variable (C S : ℝ) (v : Fin 31 → ℝ)
/-! `C` and `S` stand for `cos (2π/5)` and `sin (2π/5)`; only `C² = 1/4 - C/2` and `S² = 3/4 + C/2` are used.
The energy has no terms of weight one, two or three. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma I1 (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) :
    (∑ i : Fin 4, ∑ j : Fin 5, cl C S v i j) = 0 := by
  simp only [e1, e2, F1, F2, z1, z2, cl, Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd, Matrix.cons_val]
  linear_combination (0) * hS + (0) * hC

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma I2 (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) :
    (∑ i : Fin 4, ∑ j : Fin 5, cm C S v i j) + (∑ i : Fin 4, sm v i (i+1) + 1/2*(sm v 0 2 + sm v 1 3)) + ((6+4*C)/5*∑ j : Fin 5, pm C S v j (j+1) + (4-4*C)/5*∑ j : Fin 5, pm C S v j (j+2)) + 1/2*(∑ i : Fin 4, ∑ j : Fin 5, (cl C S v i j)^2) = 0 := by
  simp only [e1, e2, sg, f1, f2, F1, F2, z1, z2, P1, P2, q1, q2, th, ta, nu, ep, RR, cl, cm, cr, ct0, ec, es, sm, s0, fc, fs, pm, p0, p1, con, W, Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd, Matrix.cons_val]
  linear_combination (16*C^5*(v 0)^2/5 - 16*C^5*(v 1)^2/5 + 16*C^5*(v 2)^2/5 - 16*C^5*(v 3)^2/5 - 64*C^4*S^2*(v 1)^2/5 - 64*C^4*S^2*(v 3)^2/5 - 8*C^4*(v 0)^2/5 - 48*C^4*(v 1)^2/5 + 64*C^4*(v 10)/5 - 8*C^4*(v 2)^2/5 - 48*C^4*(v 3)^2/5 + 64*C^4*(v 8)/5 - 16*C^3*S^2*(v 1)^2/5 - 16*C^3*S^2*(v 3)^2/5 - 28*C^3*(v 0)^2/5 + 8*C^3*(v 1)^2/5 + 16*C^3*(v 10)/5 - 28*C^3*(v 2)^2/5 + 8*C^3*(v 3)^2/5 + 16*C^3*(v 8) + 24*C^2*S^2*(v 1)^2/5 + 24*C^2*S^2*(v 3)^2/5 - 8*C^2*(v 0)^2/5 + 4*C^2*(v 1)^2/5 - 32*C^2*(v 10)/5 - 8*C^2*(v 2)^2/5 + 4*C^2*(v 3)^2/5 + 16*C^2*(v 8)/5 - 4*C*S^2*(v 1)^2/5 - 4*C*S^2*(v 3)^2/5 + 2*C*(v 0)^2/5 - 3*C*(v 1)^2 + 2*C*(v 2)^2/5 - 3*C*(v 3)^2 - 8*C*(v 8)/5 + (v 0)^2/5 + 9*(v 1)^2/10 + 2*(v 10)/5 + (v 2)^2/5 + 9*(v 3)^2/10 - 2*(v 8)/5) * hS + (8*C^4*(v 0)^2/5 - 8*C^4*(v 1)^2/5 + 8*C^4*(v 2)^2/5 - 8*C^4*(v 3)^2/5 + 4*C^3*(v 0)^2/5 - 32*C^3*(v 1)^2/5 + 32*C^3*(v 10)/5 + 4*C^3*(v 2)^2/5 - 32*C^3*(v 3)^2/5 + 32*C^3*(v 8)/5 - 18*C^2*(v 0)^2/5 - 18*C^2*(v 1)^2/5 + 8*C^2*(v 10) - 18*C^2*(v 2)^2/5 - 18*C^2*(v 3)^2/5 + 72*C^2*(v 8)/5 - 13*C*(v 0)^2/5 + 9*C*(v 1)^2/5 - 16*C*(v 10)/5 - 13*C*(v 2)^2/5 + 9*C*(v 3)^2/5 + 8*C*(v 8) - 21*(v 0)^2/5 - 27*(v 1)^2/10 - 6*(v 10)/5 - 21*(v 2)^2/5 - 27*(v 3)^2/10 + 6*(v 8)/5) * hC

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma I3 (hC : C^2 = 1/4 - C/2) (hS : S^2 = 3/4 + C/2) :
    (∑ i : Fin 4, ∑ j : Fin 5, cr C S v i j) + ((6+4*C)/5*∑ j : Fin 5, p0 C S v j (j+1) + (4-4*C)/5*∑ j : Fin 5, p0 C S v j (j+2)) + (∑ i : Fin 4, ∑ j : Fin 5, (cl C S v i j * cm C S v i j + (cl C S v i j)^3/3)) = 0 := by
  simp only [e1, e2, sg, f1, f2, F1, F2, z1, z2, P1, P2, q1, q2, th, ta, nu, ep, RR, cl, cm, cr, ct0, ec, es, sm, s0, fc, fs, pm, p0, p1, con, W, Fin.sum_univ_four, Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd, Matrix.cons_val]
  linear_combination (256*C^3*(v 1)*(v 18)/5 + 256*C^3*(v 20)*(v 3)/5 - 16*C^3*(v 27)/5 - 16*C^3*(v 28)/5 + 192*C^2*(v 1)*(v 18)/5 + 192*C^2*(v 20)*(v 3)/5 + 16*C^2*(v 26)/5 - 8*C^2*(v 27)/5 - 8*C^2*(v 28)/5 + 16*C^2*(v 29)/5 - 32*C*(v 1)*(v 18)/5 - 32*C*(v 20)*(v 3)/5 + 8*C*(v 26)/5 + 4*C*(v 27)/5 + 4*C*(v 28)/5 + 8*C*(v 29)/5 - 16*(v 1)*(v 18)/5 - 16*(v 20)*(v 3)/5 - 4*(v 26)/5 - 4*(v 29)/5) * hS + (128*C^2*(v 1)*(v 18)/5 + 128*C^2*(v 20)*(v 3)/5 - 8*C^2*(v 27)/5 - 8*C^2*(v 28)/5 + 224*C*(v 1)*(v 18)/5 + 224*C*(v 20)*(v 3)/5 + 4*C*(v 26)/5 - 8*C*(v 27)/5 - 8*C*(v 28)/5 + 4*C*(v 29)/5 - 56*(v 0)*(v 17) + 48*(v 1)*(v 18)/5 - 56*(v 19)*(v 2) + 48*(v 20)*(v 3)/5 + 16*(v 25)/5 + 12*(v 26)/5 + 2*(v 27)/5 + 2*(v 28)/5 + 12*(v 29)/5) * hC

end Nine
