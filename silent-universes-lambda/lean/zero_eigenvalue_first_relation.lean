set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Lean.Grind

/-- A derivation: additive, with the Leibniz rule. -/
structure Der (K : Type) [CommRing K] where
  D : K → K
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = D a * b + a * D b

namespace Der
variable {K : Type} [CommRing K] (d : Der K)
theorem zero : d.D 0 = 0 := by
  have h := d.add 0 0
  rw [show (0 : K) + 0 = 0 by grind] at h; grind
theorem one : d.D 1 = 0 := by
  have h := d.mul 1 1
  rw [show (1 : K) * 1 = 1 by grind] at h; grind
theorem neg (a : K) : d.D (-a) = - d.D a := by
  have h := d.add a (-a)
  rw [show a + -a = 0 by grind, d.zero] at h; grind
theorem sub (a b : K) : d.D (a - b) = d.D a - d.D b := by
  rw [show a - b = a + -b by grind, d.add, d.neg]; grind
theorem nat (n : Nat) : d.D (no_index (OfNat.ofNat n) : K) = 0 := by
  induction n with
  | zero => exact d.zero
  | succ n ih =>
    have h : (OfNat.ofNat (n+1) : K) = OfNat.ofNat n + 1 := Semiring.ofNat_succ n
    rw [h, d.add, ih, d.one]; grind
theorem inv (x y : K) (h : x * y = 1) : d.D y = -(y * y * d.D x) := by
  have h1 := d.mul x y; have h2 := d.one; rw [h] at h1; grind
theorem p1 (x : K) : d.D (x ^ 1) = d.D x := by
  have : x ^ 1 = x := by grind
  rw [this]
theorem p2 (x : K) : d.D (x ^ 2) = 2 * x * d.D x := by
  have : x ^ 2 = x * x := by grind
  rw [this, d.mul]; grind
theorem p3 (x : K) : d.D (x ^ 3) = 3 * x ^ 2 * d.D x := by
  have : x ^ 3 = x ^ 2 * x := by grind
  rw [this, d.mul, d.p2]; grind
theorem p4 (x : K) : d.D (x ^ 4) = 4 * x ^ 3 * d.D x := by
  have : x ^ 4 = x ^ 3 * x := by grind
  rw [this, d.mul, d.p3]; grind
theorem p5 (x : K) : d.D (x ^ 5) = 5 * x ^ 4 * d.D x := by
  have : x ^ 5 = x ^ 4 * x := by grind
  rw [this, d.mul, d.p4]; grind
theorem p6 (x : K) : d.D (x ^ 6) = 6 * x ^ 5 * d.D x := by
  have : x ^ 6 = x ^ 5 * x := by grind
  rw [this, d.mul, d.p5]; grind
theorem p7 (x : K) : d.D (x ^ 7) = 7 * x ^ 6 * d.D x := by
  have : x ^ 7 = x ^ 6 * x := by grind
  rw [this, d.mul, d.p6]; grind
theorem p8 (x : K) : d.D (x ^ 8) = 8 * x ^ 7 * d.D x := by
  have : x ^ 8 = x ^ 7 * x := by grind
  rw [this, d.mul, d.p7]; grind
theorem p9 (x : K) : d.D (x ^ 9) = 9 * x ^ 8 * d.D x := by
  have : x ^ 9 = x ^ 8 * x := by grind
  rw [this, d.mul, d.p8]; grind
theorem p10 (x : K) : d.D (x ^ 10) = 10 * x ^ 9 * d.D x := by
  have : x ^ 10 = x ^ 9 * x := by grind
  rw [this, d.mul, d.p9]; grind
theorem p11 (x : K) : d.D (x ^ 11) = 11 * x ^ 10 * d.D x := by
  have : x ^ 11 = x ^ 10 * x := by grind
  rw [this, d.mul, d.p10]; grind
theorem p12 (x : K) : d.D (x ^ 12) = 12 * x ^ 11 * d.D x := by
  have : x ^ 12 = x ^ 11 * x := by grind
  rw [this, d.mul, d.p11]; grind
theorem p13 (x : K) : d.D (x ^ 13) = 13 * x ^ 12 * d.D x := by
  have : x ^ 13 = x ^ 12 * x := by grind
  rw [this, d.mul, d.p12]; grind
theorem p14 (x : K) : d.D (x ^ 14) = 14 * x ^ 13 * d.D x := by
  have : x ^ 14 = x ^ 13 * x := by grind
  rw [this, d.mul, d.p13]; grind
theorem p15 (x : K) : d.D (x ^ 15) = 15 * x ^ 14 * d.D x := by
  have : x ^ 15 = x ^ 14 * x := by grind
  rw [this, d.mul, d.p14]; grind
theorem p16 (x : K) : d.D (x ^ 16) = 16 * x ^ 15 * d.D x := by
  have : x ^ 16 = x ^ 15 * x := by grind
  rw [this, d.mul, d.p15]; grind
theorem rad2 (x b i y : K) (h : x ^ 2 = b) (hi : 2 * i = 1) (hy : x * y = 1) :
    d.D x = i * y ^ 1 * d.D b := by
  have h1 := d.p2 x
  rw [h] at h1
  have h3 : (x * y) ^ 1 = 1 := by rw [hy]; grind
  rw [h1]; grind
omit d in
theorem unique2 (x y k : K) (h : x ^ 2 = y ^ 2) (hk : (x + y) * k = 1) : x = y := by
  grind (ring := true)
theorem rad3 (x b i y : K) (h : x ^ 3 = b) (hi : 3 * i = 1) (hy : x * y = 1) :
    d.D x = i * y ^ 2 * d.D b := by
  have h1 := d.p3 x
  rw [h] at h1
  have h3 : (x * y) ^ 2 = 1 := by rw [hy]; grind
  rw [h1]; grind
omit d in
theorem unique3 (x y k : K) (h : x ^ 3 = y ^ 3) (hk : (x ^ 2 + x * y + y ^ 2) * k = 1) : x = y := by
  grind (ring := true)
theorem rad5 (x b i y : K) (h : x ^ 5 = b) (hi : 5 * i = 1) (hy : x * y = 1) :
    d.D x = i * y ^ 4 * d.D b := by
  have h1 := d.p5 x
  rw [h] at h1
  have h3 : (x * y) ^ 4 = 1 := by rw [hy]; grind
  rw [h1]; grind
omit d in
theorem unique5 (x y k : K) (h : x ^ 5 = y ^ 5) (hk : (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) * k = 1) : x = y := by
  grind (ring := true)
end Der

theorem step {K : Type} [CommRing K] [NoNatZeroDivisors K]
    (D_t : Der K)
    (v_k2 v_s3 v_L v_k3 v_s2 v_k1 v_s1 : K)
    (hD_t_v_L : ((D_t.D v_L) : K) = 0)
    (ip0 : (v_k1 : K) = 0)
    (ip1 : (v_s1 : K) = v_L)
    (ip2 : ((D_t.D v_s1) : K) = (((((-v_k1) * ((v_s1 + v_s2) + v_s3)) - ((v_k2 + v_k3) * v_s1)) + (v_k2 * v_s3)) + (v_k3 * v_s2)))
    : (((v_k2 * (v_s3 - v_L)) + (v_k3 * (v_s2 - v_L))) : K) = 0 := by
  subst ip0
  subst ip1
  (try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, hD_t_v_L] at ip2 ⊢) <;> grind (ring := true) (ringSteps := 1000000)
#print axioms step
