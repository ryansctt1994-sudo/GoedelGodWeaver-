import Mathlib
open Real

namespace Nine
variable (C S : ℝ) (v : Fin 31 → ℝ)

def e1 : Fin 4 → ℝ := ![1, 0, -1, 0]
def e2 : Fin 4 → ℝ := ![0, 1, 0, -1]
def sg : Fin 4 → ℝ := ![1, -1, 1, -1]
noncomputable def f1 : Fin 5 → ℝ := ![1, C, -C-1/2, -C-1/2, C]
noncomputable def f2 : Fin 5 → ℝ := ![0, S, 2*S*C, -2*S*C, -S]
noncomputable def F1 : Fin 5 → ℝ := ![1, -C-1/2, C, C, -C-1/2]
noncomputable def F2 : Fin 5 → ℝ := ![0, 2*S*C, -S, S, -2*S*C]
/-- soft displacement of the pentagon into the plane of the square; `v 0..3 = a b c d` -/
noncomputable def z1 (j : Fin 5) : ℝ := v 0 * F1 C j + v 1 * F2 C S j
noncomputable def z2 (j : Fin 5) : ℝ := v 2 * F1 C j + v 3 * F2 C S j
noncomputable def P1 (j : Fin 5) : ℝ := v 15 + 4*(v 17 * f1 C j + v 18 * f2 C S j)
noncomputable def P2 (j : Fin 5) : ℝ := v 16 + 4*(v 19 * f1 C j + v 20 * f2 C S j)
noncomputable def q1 (i : Fin 4) : ℝ := v 11 + 5*(v 17 * e1 i + v 19 * e2 i) + sg i * v 13
noncomputable def q2 (i : Fin 4) : ℝ := v 12 + 5*(v 18 * e1 i + v 20 * e2 i) + sg i * v 14
noncomputable def th (i : Fin 4) : ℝ := v 4 * e1 i + v 5 * e2 i + v 6 * sg i
noncomputable def ta (j : Fin 5) : ℝ := v 7 * f1 C j + v 8 * f2 C S j + v 9 * F1 C j + v 10 * F2 C S j
noncomputable def nu : Fin 4 → ℝ := ![v 21, v 22, v 23, v 24]
noncomputable def ep : Fin 5 → ℝ := ![v 25, v 26, v 27, v 28, v 29]
noncomputable def RR (j : Fin 5) : ℝ := -(z1 C S v j^2 + z2 C S v j^2)/2

noncomputable def cl (i : Fin 4) (j : Fin 5) : ℝ := e1 i * z1 C S v j + e2 i * z2 C S v j
noncomputable def cm (i : Fin 4) (j : Fin 5) : ℝ :=
  e1 i * P1 C S v j + e2 i * P2 C S v j + q1 v i * f1 C j + q2 v i * f2 C S j
noncomputable def cr (i : Fin 4) (j : Fin 5) : ℝ := th v i * (-e2 i * z1 C S v j + e1 i * z2 C S v j)
noncomputable def ct0 (i : Fin 4) (j : Fin 5) : ℝ :=
  th v i * (-e2 i * P1 C S v j + e1 i * P2 C S v j) + ta C S v j * (-q1 v i * f2 C S j + q2 v i * f1 C j)
    + RR C S v j * (q1 v i * f1 C j + q2 v i * f2 C S j)
noncomputable def ct1 (i : Fin 4) (j : Fin 5) : ℝ :=
  nu v i * cl C S v i j + ep v j * (q1 v i * f1 C j + q2 v i * f2 C S j)
    + v 30 * nu v i * (e1 i * P1 C S v j + e2 i * P2 C S v j)

noncomputable def ec (i k : Fin 4) : ℝ := e1 i * e1 k + e2 i * e2 k
noncomputable def es (i k : Fin 4) : ℝ := -e1 i * e2 k + e2 i * e1 k
noncomputable def sm (i k : Fin 4) : ℝ := th v k * es i k + th v i * es k i
noncomputable def s0 (i k : Fin 4) : ℝ :=
  (nu v i + nu v k) * ec i k + th v i * th v k * ec i k + q1 v i * q1 v k + q2 v i * q2 v k
noncomputable def s1 (i k : Fin 4) : ℝ :=
  v 30 * (nu v i * th v k * es i k + nu v k * th v i * es k i) + v 30 ^3 * (nu v i * nu v k * ec i k)

noncomputable def fc (j k : Fin 5) : ℝ := f1 C j * f1 C k + f2 C S j * f2 C S k
noncomputable def fs (j k : Fin 5) : ℝ := -f1 C j * f2 C S k + f2 C S j * f1 C k
noncomputable def pm (j k : Fin 5) : ℝ :=
  z1 C S v j * z1 C S v k + z2 C S v j * z2 C S v k + (RR C S v j + RR C S v k) * fc C S j k
    + ta C S v k * fs C S j k + ta C S v j * fs C S k j
noncomputable def p0 (j k : Fin 5) : ℝ :=
  z1 C S v j * P1 C S v k + z2 C S v j * P2 C S v k + P1 C S v j * z1 C S v k + P2 C S v j * z2 C S v k
    + (ep v j + ep v k) * fc C S j k
noncomputable def p1 (j k : Fin 5) : ℝ :=
  P1 C S v j * P1 C S v k + P2 C S v j * P2 C S v k + RR C S v j * RR C S v k * fc C S j k
    + RR C S v j * ta C S v k * fs C S j k + RR C S v k * ta C S v j * fs C S k j
    + ta C S v j * ta C S v k * fc C S j k
noncomputable def p2 (j k : Fin 5) : ℝ :=
  (RR C S v j * ep v k + ep v j * RR C S v k) * fc C S j k + v 30 * (ep v j * ep v k * fc C S j k)
    + ep v j * ta C S v k * fs C S j k + ep v k * ta C S v j * fs C S k j

/-- the exact weighted quartic, rational coefficients, 46 monomials -/
noncomputable def W : ℝ :=
  405/4*((v 17)^2+(v 18)^2+(v 19)^2+(v 20)^2) + 11/2*((v 11)^2+(v 12)^2) + 5*(v 12*v 7-v 11*v 8) + 5/2*((v 7)^2+(v 8)^2)
  + 5*v 7*(v 0*v 1+v 2*v 3) + 5/2*v 8*((v 0)^2-(v 1)^2+(v 2)^2-(v 3)^2) + 3/2*((v 13)^2+(v 14)^2)
  + 5/4*v 13*((v 0)^2-(v 1)^2-(v 2)^2+(v 3)^2) - 5/2*v 14*(v 0*v 1-v 2*v 3) + 15/2*((v 15)^2+(v 16)^2)
  + 5*(v 16*v 4-v 15*v 5) + 3/2*((v 4)^2+(v 5)^2) + 4*(v 6)^2 + 5*v 6*(v 0*v 2+v 1*v 3) + 15/4*((v 9)^2+(v 10)^2)
  + 5/32*(13*(v 0)^4+26*(v 0)^2*(v 1)^2+20*(v 0)^2*(v 2)^2+4*(v 0)^2*(v 3)^2+32*v 0*v 1*v 2*v 3+13*(v 1)^4
      +4*(v 1)^2*(v 2)^2+20*(v 1)^2*(v 3)^2+13*(v 2)^4+26*(v 2)^2*(v 3)^2+13*(v 3)^4)

/-- norm constraint for the square points at leading order -/
noncomputable def con (i : Fin 4) : ℝ := 2 * nu v i + th v i^2 + q1 v i^2 + q2 v i^2

end Nine
