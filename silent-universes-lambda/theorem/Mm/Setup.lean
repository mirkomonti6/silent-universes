import Mm.Tower
import Mm.Slices
set_option maxRecDepth 100000
/-! From the evolution equations to the normal form. -/
namespace Silent
open E
variable {K : Type*} [Field K]

/-- The equations of a silent dust universe of type I in the direction `e₁`, as identities in a field.
`D` is the derivative along the particles, `E` the one along `e₁`; `k a` are the eigenvalues of the expansion tensor,
`s a` those of the electric part plus `μ/6`, `L = Λ/3`, `c2 = e₁(ln A₂)`, `c3 = e₁(ln A₃)`. -/
structure Sys (D E : Derivation ℤ K K) (k1 k2 k3 s1 s2 s3 L c2 c3 : K) : Prop where
  comm : ∀ x, D (E x) = E (D x) - k1 * E x
  dk1 : D k1 = -k1^2 - s1 + L
  dk2 : D k2 = -k2^2 - s2 + L
  dk3 : D k3 = -k3^2 - s3 + L
  ds1 : D s1 = -k1 * (s1+s2+s3) - (k2+k3) * s1 + k2 * s3 + k3 * s2
  ds2 : D s2 = -k2 * (s1+s2+s3) - (k3+k1) * s2 + k3 * s1 + k1 * s3
  ds3 : D s3 = -k3 * (s1+s2+s3) - (k1+k2) * s3 + k1 * s2 + k2 * s1
  dL : D L = 0
  eL : E L = 0
  ek2 : E k2 = (k1 - k2) * c2
  ek3 : E k3 = (k1 - k3) * c3
  es2 : E s2 = (s1 - s2) * c2
  es3 : E s3 = (s1 - s3) * c3
  dc2 : D c2 = -k2 * c2
  dc3 : D c3 = -k3 * c3
  s12 : s1 ≠ s2
  s13 : s1 ≠ s3
  s23 : s2 ≠ s3

variable {D E : Derivation ℤ K K} {k1 k2 k3 s1 s2 s3 L c2 c3 : K}

namespace Sys
variable (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3)
include S

theorem k12 : k1 - k2 ≠ 0 := by
  intro h; have h1 := congrArg D h
  rw [map_sub, S.dk1, S.dk2, map_zero] at h1
  exact S.s12 (by linear_combination -h1 - (k1+k2) * h)
theorem k13 : k1 - k3 ≠ 0 := by
  intro h; have h1 := congrArg D h
  rw [map_sub, S.dk1, S.dk3, map_zero] at h1
  exact S.s13 (by linear_combination -h1 - (k1+k3) * h)
theorem k23 : k2 - k3 ≠ 0 := by
  intro h; have h1 := congrArg D h
  rw [map_sub, S.dk2, S.dk3, map_zero] at h1
  exact S.s23 (by linear_combination -h1 - (k2+k3) * h)

theorem dX : D (E k1) = -3 * k1 * E k1 - E s1 := by
  rw [S.comm, S.dk1]; simp only [map_add, map_sub, map_neg, Derivation.leibniz_pow, S.eL, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

theorem dY : D (E s1) = -(s1+s2+s3) * E k1 - (2*k1+k2+k3) * E s1
    - ((k1-k3)*(s1-s2) + (k1-k2)*(s1-s3)) * (c2+c3) := by
  rw [S.comm, S.ds1]
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, S.ek2, S.ek3, S.es2, S.es3]
  ring

theorem r0 : (s2-s3) * E k1 + (k2-k3) * E s1 + ((k1-k3)*(s1-s2) + (k1-k2)*(s1-s3)) * (c2-c3) = 0 := by
  have h := S.comm s2
  rw [S.es2, S.ds2] at h
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, S.ek2, S.ek3, S.es2, S.es3, S.ds1, S.ds2,
    S.dc2] at h
  linear_combination h
end Sys

/-- the normal form -/
structure NF (k1 k2 k3 s1 s2 s3 H b q B G m : K) : Prop where
  hk1 : k1 = H + 2*b
  hk2 : k2 = H - b + q
  hk3 : k3 = H - b - q
  hs1 : s1 = m + 2*b*B + G * (2*b^2 - 2*q^2/3)
  hs2 : s2 = m + (q-b)*B + G * ((q-b)^2 - 2*b^2 - 2*q^2/3)
  hs3 : s3 = m + (-q-b)*B + G * ((q+b)^2 - 2*b^2 - 2*q^2/3)

theorem exNF [CharZero K] (h12 : k1 - k2 ≠ 0) (h13 : k1 - k3 ≠ 0) (h23 : k2 - k3 ≠ 0) :
    ∃ H b q B G m, NF k1 k2 k3 s1 s2 s3 H b q B G m := by
  set G := ((s1-s2)/(k1-k2) - (s1-s3)/(k1-k3))/(k2-k3) with hG
  refine ⟨(k1+k2+k3)/3, (2*k1-k2-k3)/6, (k2-k3)/2, (s1-s2)/(k1-k2) + G * (k3 - (k1+k2+k3)/3), G, (s1+s2+s3)/3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  all_goals rw [hG]; field_simp; ring

namespace NF
variable {H b q B G m : K} (N : NF k1 k2 k3 s1 s2 s3 H b q B G m)
include N

theorem isFlow [CharZero K] (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) :
    Flow D (Loc.pt7 H b (q^2/3) B G m L) := by
  have hq : q ≠ 0 := by
    intro h; apply S.k23; rw [N.hk2, N.hk3, h]; ring
  have hP : 9*b^2 - q^2 ≠ 0 := by
    have := mul_ne_zero S.k12 S.k13
    rw [N.hk1, N.hk2, N.hk3] at this
    intro h; apply this; linear_combination h
  have h2 : (2:K) ≠ 0 := two_ne_zero
  have h3 : (3:K) ≠ 0 := three_ne_zero
  have hc : ∀ (a : K) (n : ℕ), D (a / (n:K)) = D a / n := by
    intro a n; rw [div_eq_mul_inv, Derivation.leibniz]
    have : D ((n:K)⁻¹) = 0 := by
      have := D.map_natCast n
      rw [Derivation.leibniz_inv, this]; simp
    rw [this]; simp; ring
  have d3 : ∀ a : K, D (a/3) = D a / 3 := fun a => by exact_mod_cast hc a 3
  have c2' : D (2:K) = 0 := by exact_mod_cast D.map_natCast 2
  have c3' : D (3:K) = 0 := by exact_mod_cast D.map_natCast 3
  have e1 := S.dk1; have e2 := S.dk2; have e3 := S.dk3
  have f1 := S.ds1; have f2 := S.ds2; have f3 := S.ds3
  rw [N.hk1, N.hs1] at e1; rw [N.hk2, N.hs2] at e2; rw [N.hk3, N.hs3] at e3
  rw [N.hk1, N.hk2, N.hk3, N.hs1, N.hs2, N.hs3] at f1 f2 f3
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, d3, smul_eq_mul, nsmul_eq_mul, c2']
    at e1 e2 e3 f1 f2 f3
  push_cast at e1 e2 e3 f1 f2 f3
  have DH : D H = -H^2 - 2*b^2 - 2*q^2/3 - m + L := by linear_combination (e1+e2+e3)/3
  have Db : D b = -2*H*b - b^2 + q^2/3 - b*B + G*(-b^2 + q^2/3) := by linear_combination (2*e1-e2-e3)/6
  have Dq : D q = q * (-B + 2*G*b - 2*H + 2*b) := by linear_combination (e2-e3)/2
  have Dm : D m = -3*H*m := by linear_combination (f1+f2+f3)/3
  simp only [DH, Db, Dq, Dm] at f1 f2 f3
  set u := D B - (B^2 - B*H + 2*G^2*b^2 + 2*G^2*q^2/3 + 5*G*b^2 + 5*G*q^2/3 - 3*m) with hu
  set v := D G - (3*B*G + 4*B + G*H) with hv
  have hB : D B = u + (B^2 - B*H + 2*G^2*b^2 + 2*G^2*q^2/3 + 5*G*b^2 + 5*G*q^2/3 - 3*m) := by rw [hu]; ring
  have hG : D G = v + (3*B*G + 4*B + G*H) := by rw [hv]; ring
  rw [hB, hG] at f1 f2 f3
  have g1 : u - 2*b*v = 0 := mul_left_cancel₀ (mul_ne_zero h2 hq) (by linear_combination f2 - f3)
  have a1 : 3*b - q ≠ 0 := by intro h; apply hP; linear_combination (3*b+q)*h
  have a2 : 3*b + q ≠ 0 := by intro h; apply hP; linear_combination (3*b-q)*h
  have g2 : u + (b+q)*v = 0 := mul_left_cancel₀ a1 (by linear_combination f1 - f2)
  have v0 : v = 0 := mul_left_cancel₀ a2 (by linear_combination g2 - g1)
  have u0 : u = 0 := by linear_combination g1 + 2*b*v0
  rw [u0, zero_add] at hB; rw [v0, zero_add] at hG
  constructor
  · intro i hi
    rcases i with _|_|_|_|_|_|i
    · simp [Loc.pt7, flow, val]; linear_combination DH
    · simp [Loc.pt7, flow, val]; linear_combination Db
    · simp [Loc.pt7, flow, val]; rw [d3, Derivation.leibniz_pow, Dq]; simp; ring
    · simp [Loc.pt7, flow, val]; linear_combination hB
    · simp [Loc.pt7, flow, val]; linear_combination hG
    · simp [Loc.pt7, flow, val]; linear_combination Dm
    · omega
  · exact S.dL

theorem tower [CharZero K] (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3)
    (hV : ¬ (E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0)) : val (Loc.pt7 H b (q^2/3) B G m L) F0 = 0 := by
  have F := N.isFlow S
  have hq : q ≠ 0 := by
    intro h; apply S.k23; rw [N.hk2, N.hk3, h]; ring
  have hP : 9*b^2 - q^2 ≠ 0 := by
    have := mul_ne_zero S.k12 S.k13
    rw [N.hk1, N.hk2, N.hk3] at this
    intro h; apply this; linear_combination h
  have h2 : (2:K) ≠ 0 := two_ne_zero
  have hY : E s1 = -(B - 2*G*b) * E k1 - (2*(B+G*b)*(9*b^2-q^2)) * ((c2-c3)/(2*q)) := by
    have r := S.r0
    generalize E k1 = X at r ⊢
    generalize E s1 = Y at r ⊢
    simp only [N.hk1, N.hk2, N.hk3, N.hs1, N.hs2, N.hs3] at r
    field_simp; linear_combination r/2
  have Dq : D q = q * (-B + 2*G*b - 2*H + 2*b) := by
    have e2 := S.dk2; have e3 := S.dk3
    rw [N.hk2, N.hs2] at e2; rw [N.hk3, N.hs3] at e3
    simp only [map_add, map_sub] at e2 e3
    linear_combination (e2-e3)/2
  have c2' : D (2:K) = 0 := by exact_mod_cast D.map_natCast 2
  refine F0_zero D _ F (E k1) ((c2+c3)/2) ((c2-c3)/(2*q)) (E s1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hY]; simp only [gb, psi, PP, val, Loc.pt7]; push_cast; ring
  · rw [S.dX, N.hk1]; simp only [kk1, val, Loc.pt7]; push_cast; ring
  · rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, c2', map_add, S.dc2, S.dc3, N.hk2, N.hk3]
    simp only [kk, val, Loc.pt7, smul_eq_mul]; push_cast; field_simp; ring
  · rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz, c2', map_sub, S.dc2, S.dc3,
      Dq, N.hk2, N.hk3]
    simp only [kk, gb, val, Loc.pt7, smul_eq_mul]; push_cast; field_simp; ring
  · rw [S.dY, N.hk1, N.hk2, N.hk3, N.hs1, N.hs2, N.hs3]
    simp only [kk, kk1, psi, PP, val, Loc.pt7]; push_cast; ring
  · simp only [PP, val, Loc.pt7]; push_cast; intro h; apply hP; linear_combination h
  · rintro ⟨a1, a2, a3⟩
    have a3' : c2 - c3 = 0 := by
      rcases div_eq_zero_iff.1 a3 with h | h
      · exact h
      · exact absurd h (mul_ne_zero h2 hq)
    have a2' : c2 + c3 = 0 := by linear_combination 2*a2
    refine hV ⟨a1, ?_, ?_, ?_⟩
    · rw [hY, a1, a3]; ring
    · linear_combination (a2'+a3')/2
    · linear_combination (a2'-a3')/2
end NF
end Silent
