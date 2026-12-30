-- ds^2 = -dt^2 + dx^2 + (exp(-w*t) + f*cos(w*x))^2*dy^2 + (exp(w*t) + g*sin(w*x))^2*dz^2; matter: dust; cosmological constant: w^2; rho = (w^2 - w^2*exp(-w*t)/(exp(-w*t) + f*cos(w*x)) - w^2*exp(w*t)/(exp(w*t) + g*sin(w*x)))/(4*pi), p = 0
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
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

theorem neg_zero' {K : Type} [CommRing K] : -(0 : K) = 0 := by grind

/-- The coordinates. -/
inductive Ix where | x_t | x_x | x_y | x_z

-- exp0 = exp(t*w)
-- iv0 = 1/exp(t*w)
-- sin0 = sin(w*x)
-- cos0 = cos(w*x)
-- iv1 = 1/2
-- pi0 = pi
-- iv2 = 1/4
-- iv3 = 1/pi
-- iv4 = 1/(exp(-w*t) + f*cos(w*x))
-- iv5 = 1/(exp(w*t) + g*sin(w*x))
/-- Everything that is assumed: derivations, atoms, relations, differentiation rules, constraints. -/
structure Geo (K : Type) [CommRing K] where
  D_t : Der K
  D_x : Der K
  D_y : Der K
  D_z : Der K
  v_w : K
  v_t : K
  exp0 : K
  iv0 : K
  v_f : K
  v_x : K
  sin0 : K
  cos0 : K
  v_g : K
  iv1 : K
  pi0 : K
  iv2 : K
  iv3 : K
  iv4 : K
  iv5 : K
  hD_t_v_w : ((D_t.D v_w) : K) = 0
  hD_x_v_w : ((D_x.D v_w) : K) = 0
  hD_y_v_w : ((D_y.D v_w) : K) = 0
  hD_z_v_w : ((D_z.D v_w) : K) = 0
  hD_t_v_t : ((D_t.D v_t) : K) = 1
  hD_x_v_t : ((D_x.D v_t) : K) = 0
  hD_y_v_t : ((D_y.D v_t) : K) = 0
  hD_z_v_t : ((D_z.D v_t) : K) = 0
  hD_t_exp0 : ((D_t.D exp0) : K) = (exp0 * (D_t.D (v_t * v_w)))
  hD_x_exp0 : ((D_x.D exp0) : K) = (exp0 * (D_x.D (v_t * v_w)))
  hD_y_exp0 : ((D_y.D exp0) : K) = (exp0 * (D_y.D (v_t * v_w)))
  hD_z_exp0 : ((D_z.D exp0) : K) = (exp0 * (D_z.D (v_t * v_w)))
  h_iv0 : ((exp0 * iv0) : K) = 1
  hD_t_v_f : ((D_t.D v_f) : K) = 0
  hD_x_v_f : ((D_x.D v_f) : K) = 0
  hD_z_v_f : ((D_z.D v_f) : K) = 0
  hD_t_v_x : ((D_t.D v_x) : K) = 0
  hD_x_v_x : ((D_x.D v_x) : K) = 1
  hD_y_v_x : ((D_y.D v_x) : K) = 0
  hD_z_v_x : ((D_z.D v_x) : K) = 0
  h_sin0 : (((sin0 ^ 2) + (cos0 ^ 2)) : K) = 1
  hD_t_sin0 : ((D_t.D sin0) : K) = (cos0 * (D_t.D (v_w * v_x)))
  hD_x_sin0 : ((D_x.D sin0) : K) = (cos0 * (D_x.D (v_w * v_x)))
  hD_y_sin0 : ((D_y.D sin0) : K) = (cos0 * (D_y.D (v_w * v_x)))
  hD_z_sin0 : ((D_z.D sin0) : K) = (cos0 * (D_z.D (v_w * v_x)))
  hD_t_cos0 : ((D_t.D cos0) : K) = ((-sin0) * (D_t.D (v_w * v_x)))
  hD_x_cos0 : ((D_x.D cos0) : K) = ((-sin0) * (D_x.D (v_w * v_x)))
  hD_y_cos0 : ((D_y.D cos0) : K) = ((-sin0) * (D_y.D (v_w * v_x)))
  hD_z_cos0 : ((D_z.D cos0) : K) = ((-sin0) * (D_z.D (v_w * v_x)))
  hD_t_v_g : ((D_t.D v_g) : K) = 0
  hD_x_v_g : ((D_x.D v_g) : K) = 0
  hD_y_v_g : ((D_y.D v_g) : K) = 0
  h_iv1 : ((2 * iv1) : K) = 1
  hD_t_pi0 : ((D_t.D pi0) : K) = 0
  hD_x_pi0 : ((D_x.D pi0) : K) = 0
  hD_y_pi0 : ((D_y.D pi0) : K) = 0
  hD_z_pi0 : ((D_z.D pi0) : K) = 0
  h_iv2 : ((4 * iv2) : K) = 1
  h_iv3 : ((pi0 * iv3) : K) = 1
  h_iv4 : (((iv0 + (v_f * cos0)) * iv4) : K) = 1
  h_iv5 : (((exp0 + (v_g * sin0)) * iv5) : K) = 1
  commute_t_x : ∀ x, D_x.D (D_t.D x) = D_t.D (D_x.D x)
  commute_t_y : ∀ x, D_y.D (D_t.D x) = D_t.D (D_y.D x)
  commute_t_z : ∀ x, D_z.D (D_t.D x) = D_t.D (D_z.D x)
  commute_x_y : ∀ x, D_y.D (D_x.D x) = D_x.D (D_y.D x)
  commute_x_z : ∀ x, D_z.D (D_x.D x) = D_x.D (D_z.D x)
  commute_y_z : ∀ x, D_z.D (D_y.D x) = D_y.D (D_z.D x)

variable {K : Type} [CommRing K] [NoNatZeroDivisors K]

theorem Geo.hD_t_iv0 (X : Geo K) : ((X.D_t.D X.iv0) : K) = (-((X.iv0 * X.iv0) * (X.D_t.D X.exp0))) := Der.inv X.D_t _ _ X.h_iv0
theorem Geo.hD_x_iv0 (X : Geo K) : ((X.D_x.D X.iv0) : K) = (-((X.iv0 * X.iv0) * (X.D_x.D X.exp0))) := Der.inv X.D_x _ _ X.h_iv0
theorem Geo.hD_y_iv0 (X : Geo K) : ((X.D_y.D X.iv0) : K) = (-((X.iv0 * X.iv0) * (X.D_y.D X.exp0))) := Der.inv X.D_y _ _ X.h_iv0
theorem Geo.hD_z_iv0 (X : Geo K) : ((X.D_z.D X.iv0) : K) = (-((X.iv0 * X.iv0) * (X.D_z.D X.exp0))) := Der.inv X.D_z _ _ X.h_iv0
theorem Geo.hD_t_iv1 (X : Geo K) : ((X.D_t.D X.iv1) : K) = (-((X.iv1 * X.iv1) * (X.D_t.D 2))) := Der.inv X.D_t _ _ X.h_iv1
theorem Geo.hD_x_iv1 (X : Geo K) : ((X.D_x.D X.iv1) : K) = (-((X.iv1 * X.iv1) * (X.D_x.D 2))) := Der.inv X.D_x _ _ X.h_iv1
theorem Geo.hD_y_iv1 (X : Geo K) : ((X.D_y.D X.iv1) : K) = (-((X.iv1 * X.iv1) * (X.D_y.D 2))) := Der.inv X.D_y _ _ X.h_iv1
theorem Geo.hD_z_iv1 (X : Geo K) : ((X.D_z.D X.iv1) : K) = (-((X.iv1 * X.iv1) * (X.D_z.D 2))) := Der.inv X.D_z _ _ X.h_iv1
theorem Geo.hD_t_iv2 (X : Geo K) : ((X.D_t.D X.iv2) : K) = (-((X.iv2 * X.iv2) * (X.D_t.D 4))) := Der.inv X.D_t _ _ X.h_iv2
theorem Geo.hD_x_iv2 (X : Geo K) : ((X.D_x.D X.iv2) : K) = (-((X.iv2 * X.iv2) * (X.D_x.D 4))) := Der.inv X.D_x _ _ X.h_iv2
theorem Geo.hD_y_iv2 (X : Geo K) : ((X.D_y.D X.iv2) : K) = (-((X.iv2 * X.iv2) * (X.D_y.D 4))) := Der.inv X.D_y _ _ X.h_iv2
theorem Geo.hD_z_iv2 (X : Geo K) : ((X.D_z.D X.iv2) : K) = (-((X.iv2 * X.iv2) * (X.D_z.D 4))) := Der.inv X.D_z _ _ X.h_iv2
theorem Geo.hD_t_iv3 (X : Geo K) : ((X.D_t.D X.iv3) : K) = (-((X.iv3 * X.iv3) * (X.D_t.D X.pi0))) := Der.inv X.D_t _ _ X.h_iv3
theorem Geo.hD_x_iv3 (X : Geo K) : ((X.D_x.D X.iv3) : K) = (-((X.iv3 * X.iv3) * (X.D_x.D X.pi0))) := Der.inv X.D_x _ _ X.h_iv3
theorem Geo.hD_y_iv3 (X : Geo K) : ((X.D_y.D X.iv3) : K) = (-((X.iv3 * X.iv3) * (X.D_y.D X.pi0))) := Der.inv X.D_y _ _ X.h_iv3
theorem Geo.hD_z_iv3 (X : Geo K) : ((X.D_z.D X.iv3) : K) = (-((X.iv3 * X.iv3) * (X.D_z.D X.pi0))) := Der.inv X.D_z _ _ X.h_iv3
theorem Geo.hD_t_iv4 (X : Geo K) : ((X.D_t.D X.iv4) : K) = (-((X.iv4 * X.iv4) * (X.D_t.D (X.iv0 + (X.v_f * X.cos0))))) := Der.inv X.D_t _ _ X.h_iv4
theorem Geo.hD_x_iv4 (X : Geo K) : ((X.D_x.D X.iv4) : K) = (-((X.iv4 * X.iv4) * (X.D_x.D (X.iv0 + (X.v_f * X.cos0))))) := Der.inv X.D_x _ _ X.h_iv4
theorem Geo.hD_y_iv4 (X : Geo K) : ((X.D_y.D X.iv4) : K) = (-((X.iv4 * X.iv4) * (X.D_y.D (X.iv0 + (X.v_f * X.cos0))))) := Der.inv X.D_y _ _ X.h_iv4
theorem Geo.hD_z_iv4 (X : Geo K) : ((X.D_z.D X.iv4) : K) = (-((X.iv4 * X.iv4) * (X.D_z.D (X.iv0 + (X.v_f * X.cos0))))) := Der.inv X.D_z _ _ X.h_iv4
theorem Geo.hD_t_iv5 (X : Geo K) : ((X.D_t.D X.iv5) : K) = (-((X.iv5 * X.iv5) * (X.D_t.D (X.exp0 + (X.v_g * X.sin0))))) := Der.inv X.D_t _ _ X.h_iv5
theorem Geo.hD_x_iv5 (X : Geo K) : ((X.D_x.D X.iv5) : K) = (-((X.iv5 * X.iv5) * (X.D_x.D (X.exp0 + (X.v_g * X.sin0))))) := Der.inv X.D_x _ _ X.h_iv5
theorem Geo.hD_y_iv5 (X : Geo K) : ((X.D_y.D X.iv5) : K) = (-((X.iv5 * X.iv5) * (X.D_y.D (X.exp0 + (X.v_g * X.sin0))))) := Der.inv X.D_y _ _ X.h_iv5
theorem Geo.hD_z_iv5 (X : Geo K) : ((X.D_z.D X.iv5) : K) = (-((X.iv5 * X.iv5) * (X.D_z.D (X.exp0 + (X.v_g * X.sin0))))) := Der.inv X.D_z _ _ X.h_iv5
theorem Geo.hz_t_v_f_y (X : Geo K) : ((X.D_t.D (X.D_y.D X.v_f)) : K) = 0 := (X.commute_t_y X.v_f).symm.trans ((congrArg X.D_y.D X.hD_t_v_f).trans (Der.zero X.D_y))
theorem Geo.hz_t_v_f_y_y (X : Geo K) : ((X.D_t.D (X.D_y.D (X.D_y.D X.v_f))) : K) = 0 := (X.commute_t_y (X.D_y.D X.v_f)).symm.trans ((congrArg X.D_y.D X.hz_t_v_f_y).trans (Der.zero X.D_y))
theorem Geo.hz_x_v_f_y (X : Geo K) : ((X.D_x.D (X.D_y.D X.v_f)) : K) = 0 := (X.commute_x_y X.v_f).symm.trans ((congrArg X.D_y.D X.hD_x_v_f).trans (Der.zero X.D_y))
theorem Geo.hz_x_v_f_y_y (X : Geo K) : ((X.D_x.D (X.D_y.D (X.D_y.D X.v_f))) : K) = 0 := (X.commute_x_y (X.D_y.D X.v_f)).symm.trans ((congrArg X.D_y.D X.hz_x_v_f_y).trans (Der.zero X.D_y))
theorem Geo.hz_t_v_g_z (X : Geo K) : ((X.D_t.D (X.D_z.D X.v_g)) : K) = 0 := (X.commute_t_z X.v_g).symm.trans ((congrArg X.D_z.D X.hD_t_v_g).trans (Der.zero X.D_z))
theorem Geo.hz_t_v_g_z_z (X : Geo K) : ((X.D_t.D (X.D_z.D (X.D_z.D X.v_g))) : K) = 0 := (X.commute_t_z (X.D_z.D X.v_g)).symm.trans ((congrArg X.D_z.D X.hz_t_v_g_z).trans (Der.zero X.D_z))
theorem Geo.hz_x_v_g_z (X : Geo K) : ((X.D_x.D (X.D_z.D X.v_g)) : K) = 0 := (X.commute_x_z X.v_g).symm.trans ((congrArg X.D_z.D X.hD_x_v_g).trans (Der.zero X.D_z))
theorem Geo.hz_x_v_g_z_z (X : Geo K) : ((X.D_x.D (X.D_z.D (X.D_z.D X.v_g))) : K) = 0 := (X.commute_x_z (X.D_z.D X.v_g)).symm.trans ((congrArg X.D_z.D X.hz_x_v_g_z).trans (Der.zero X.D_z))
theorem Geo.hz_y_v_g_z (X : Geo K) : ((X.D_y.D (X.D_z.D X.v_g)) : K) = 0 := (X.commute_y_z X.v_g).symm.trans ((congrArg X.D_z.D X.hD_y_v_g).trans (Der.zero X.D_z))
theorem Geo.hz_y_v_g_z_z (X : Geo K) : ((X.D_y.D (X.D_z.D (X.D_z.D X.v_g))) : K) = 0 := (X.commute_y_z (X.D_z.D X.v_g)).symm.trans ((congrArg X.D_z.D X.hz_y_v_g_z).trans (Der.zero X.D_z))

def sum4 (f : Ix → K) : K := f .x_t + f .x_x + f .x_y + f .x_z
def der (X : Geo K) : Ix → Der K
  | .x_t => X.D_t
  | .x_x => X.D_x
  | .x_y => X.D_y
  | .x_z => X.D_z

def g (X : Geo K) : Ix → Ix → K
  | .x_t, .x_t => (-1)
  | .x_t, .x_x => 0
  | .x_t, .x_y => 0
  | .x_t, .x_z => 0
  | .x_x, .x_t => 0
  | .x_x, .x_x => 1
  | .x_x, .x_y => 0
  | .x_x, .x_z => 0
  | .x_y, .x_t => 0
  | .x_y, .x_x => 0
  | .x_y, .x_y => ((X.iv0 + (X.v_f * X.cos0)) ^ 2)
  | .x_y, .x_z => 0
  | .x_z, .x_t => 0
  | .x_z, .x_x => 0
  | .x_z, .x_y => 0
  | .x_z, .x_z => ((X.exp0 + (X.v_g * X.sin0)) ^ 2)

theorem g_v_0_0 (X : Geo K) : g X .x_t .x_t = (-1) := rfl
theorem g_v_0_1 (X : Geo K) : g X .x_t .x_x = 0 := rfl
theorem g_v_0_2 (X : Geo K) : g X .x_t .x_y = 0 := rfl
theorem g_v_0_3 (X : Geo K) : g X .x_t .x_z = 0 := rfl
theorem g_v_1_0 (X : Geo K) : g X .x_x .x_t = 0 := rfl
theorem g_v_1_1 (X : Geo K) : g X .x_x .x_x = 1 := rfl
theorem g_v_1_2 (X : Geo K) : g X .x_x .x_y = 0 := rfl
theorem g_v_1_3 (X : Geo K) : g X .x_x .x_z = 0 := rfl
theorem g_v_2_0 (X : Geo K) : g X .x_y .x_t = 0 := rfl
theorem g_v_2_1 (X : Geo K) : g X .x_y .x_x = 0 := rfl
theorem g_v_2_2 (X : Geo K) : g X .x_y .x_y = ((X.iv0 + (X.v_f * X.cos0)) ^ 2) := rfl
theorem g_v_2_3 (X : Geo K) : g X .x_y .x_z = 0 := rfl
theorem g_v_3_0 (X : Geo K) : g X .x_z .x_t = 0 := rfl
theorem g_v_3_1 (X : Geo K) : g X .x_z .x_x = 0 := rfl
theorem g_v_3_2 (X : Geo K) : g X .x_z .x_y = 0 := rfl
theorem g_v_3_3 (X : Geo K) : g X .x_z .x_z = ((X.exp0 + (X.v_g * X.sin0)) ^ 2) := rfl

def gi (X : Geo K) : Ix → Ix → K
  | .x_t, .x_t => (-1)
  | .x_t, .x_x => 0
  | .x_t, .x_y => 0
  | .x_t, .x_z => 0
  | .x_x, .x_t => 0
  | .x_x, .x_x => 1
  | .x_x, .x_y => 0
  | .x_x, .x_z => 0
  | .x_y, .x_t => 0
  | .x_y, .x_x => 0
  | .x_y, .x_y => ((X.exp0 ^ 2) * ((X.iv4 * X.iv0) ^ 2))
  | .x_y, .x_z => 0
  | .x_z, .x_t => 0
  | .x_z, .x_x => 0
  | .x_z, .x_y => 0
  | .x_z, .x_z => (X.iv5 ^ 2)

theorem gi_v_0_0 (X : Geo K) : gi X .x_t .x_t = (-1) := rfl
theorem gi_v_0_1 (X : Geo K) : gi X .x_t .x_x = 0 := rfl
theorem gi_v_0_2 (X : Geo K) : gi X .x_t .x_y = 0 := rfl
theorem gi_v_0_3 (X : Geo K) : gi X .x_t .x_z = 0 := rfl
theorem gi_v_1_0 (X : Geo K) : gi X .x_x .x_t = 0 := rfl
theorem gi_v_1_1 (X : Geo K) : gi X .x_x .x_x = 1 := rfl
theorem gi_v_1_2 (X : Geo K) : gi X .x_x .x_y = 0 := rfl
theorem gi_v_1_3 (X : Geo K) : gi X .x_x .x_z = 0 := rfl
theorem gi_v_2_0 (X : Geo K) : gi X .x_y .x_t = 0 := rfl
theorem gi_v_2_1 (X : Geo K) : gi X .x_y .x_x = 0 := rfl
theorem gi_v_2_2 (X : Geo K) : gi X .x_y .x_y = ((X.exp0 ^ 2) * ((X.iv4 * X.iv0) ^ 2)) := rfl
theorem gi_v_2_3 (X : Geo K) : gi X .x_y .x_z = 0 := rfl
theorem gi_v_3_0 (X : Geo K) : gi X .x_z .x_t = 0 := rfl
theorem gi_v_3_1 (X : Geo K) : gi X .x_z .x_x = 0 := rfl
theorem gi_v_3_2 (X : Geo K) : gi X .x_z .x_y = 0 := rfl
theorem gi_v_3_3 (X : Geo K) : gi X .x_z .x_z = (X.iv5 ^ 2) := rfl

def rho (X : Geo K) : K := ((((X.v_w ^ 2) - (((X.v_w ^ 2) * X.iv0) * X.iv4)) - (((X.v_w ^ 2) * X.exp0) * X.iv5)) * (X.iv2 * X.iv3))
def p (X : Geo K) : K := 0
/-- Christoffel symbols: Gam a b c is Γ^a_bc. `gi` is the inverse of `g` by the theorem `inverse_metric`. -/
def Gam (X : Geo K) (a b c : Ix) : K :=
  X.iv1 * sum4 fun e => gi X a e *
    ((der X b).D (g X e c) + (der X c).D (g X e b) - (der X e).D (g X b c))

/-- Ricci tensor of the connection G. -/
def Ric (X : Geo K) (G : Ix → Ix → Ix → K) (b d : Ix) : K :=
  sum4 fun a => (der X a).D (G a b d) - (der X d).D (G a b a)
    + sum4 fun e => G a a e * G e b d - G a d e * G e b a

/-- Right-hand side of the equations, in the form R_ab = Matter_ab. -/
def cosmological (X : Geo K) : K := (X.v_w ^ 2)
def uu (X : Geo K) (a b : Ix) : K := g X a .x_t * g X b .x_t * 1
def Matter (X : Geo K) (a b : Ix) : K :=
  8 * X.pi0 * ((rho X + p X) * uu X a b + X.iv1 * (rho X - p X) * g X a b) + cosmological X * g X a b

theorem inverse_v_0_0 (X : Geo K) : sum4 (fun e => gi X .x_t e * g X e .x_t) = 1 := by
  try simp only [sum4, gi_v_0_0, g_v_0_0, gi_v_0_1, g_v_1_0, gi_v_0_2, g_v_2_0, gi_v_0_3, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_0_1 (X : Geo K) : sum4 (fun e => gi X .x_t e * g X e .x_x) = 0 := by
  try simp only [sum4, gi_v_0_0, g_v_0_1, gi_v_0_1, g_v_1_1, gi_v_0_2, g_v_2_1, gi_v_0_3, g_v_3_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_0_2 (X : Geo K) : sum4 (fun e => gi X .x_t e * g X e .x_y) = 0 := by
  try simp only [sum4, gi_v_0_0, g_v_0_2, gi_v_0_1, g_v_1_2, gi_v_0_2, g_v_2_2, gi_v_0_3, g_v_3_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_0_3 (X : Geo K) : sum4 (fun e => gi X .x_t e * g X e .x_z) = 0 := by
  try simp only [sum4, gi_v_0_0, g_v_0_3, gi_v_0_1, g_v_1_3, gi_v_0_2, g_v_2_3, gi_v_0_3, g_v_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_1_0 (X : Geo K) : sum4 (fun e => gi X .x_x e * g X e .x_t) = 0 := by
  try simp only [sum4, gi_v_1_0, g_v_0_0, gi_v_1_1, g_v_1_0, gi_v_1_2, g_v_2_0, gi_v_1_3, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_1_1 (X : Geo K) : sum4 (fun e => gi X .x_x e * g X e .x_x) = 1 := by
  try simp only [sum4, gi_v_1_0, g_v_0_1, gi_v_1_1, g_v_1_1, gi_v_1_2, g_v_2_1, gi_v_1_3, g_v_3_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_1_2 (X : Geo K) : sum4 (fun e => gi X .x_x e * g X e .x_y) = 0 := by
  try simp only [sum4, gi_v_1_0, g_v_0_2, gi_v_1_1, g_v_1_2, gi_v_1_2, g_v_2_2, gi_v_1_3, g_v_3_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_1_3 (X : Geo K) : sum4 (fun e => gi X .x_x e * g X e .x_z) = 0 := by
  try simp only [sum4, gi_v_1_0, g_v_0_3, gi_v_1_1, g_v_1_3, gi_v_1_2, g_v_2_3, gi_v_1_3, g_v_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_2_0 (X : Geo K) : sum4 (fun e => gi X .x_y e * g X e .x_t) = 0 := by
  try simp only [sum4, gi_v_2_0, g_v_0_0, gi_v_2_1, g_v_1_0, gi_v_2_2, g_v_2_0, gi_v_2_3, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_2_1 (X : Geo K) : sum4 (fun e => gi X .x_y e * g X e .x_x) = 0 := by
  try simp only [sum4, gi_v_2_0, g_v_0_1, gi_v_2_1, g_v_1_1, gi_v_2_2, g_v_2_1, gi_v_2_3, g_v_3_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_2_2 (X : Geo K) : sum4 (fun e => gi X .x_y e * g X e .x_y) = 1 := by
  try simp only [sum4, gi_v_2_0, g_v_0_2, gi_v_2_1, g_v_1_2, gi_v_2_2, g_v_2_2, gi_v_2_3, g_v_3_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_2_3 (X : Geo K) : sum4 (fun e => gi X .x_y e * g X e .x_z) = 0 := by
  try simp only [sum4, gi_v_2_0, g_v_0_3, gi_v_2_1, g_v_1_3, gi_v_2_2, g_v_2_3, gi_v_2_3, g_v_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_3_0 (X : Geo K) : sum4 (fun e => gi X .x_z e * g X e .x_t) = 0 := by
  try simp only [sum4, gi_v_3_0, g_v_0_0, gi_v_3_1, g_v_1_0, gi_v_3_2, g_v_2_0, gi_v_3_3, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_3_1 (X : Geo K) : sum4 (fun e => gi X .x_z e * g X e .x_x) = 0 := by
  try simp only [sum4, gi_v_3_0, g_v_0_1, gi_v_3_1, g_v_1_1, gi_v_3_2, g_v_2_1, gi_v_3_3, g_v_3_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_3_2 (X : Geo K) : sum4 (fun e => gi X .x_z e * g X e .x_y) = 0 := by
  try simp only [sum4, gi_v_3_0, g_v_0_2, gi_v_3_1, g_v_1_2, gi_v_3_2, g_v_2_2, gi_v_3_3, g_v_3_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem inverse_v_3_3 (X : Geo K) : sum4 (fun e => gi X .x_z e * g X e .x_z) = 1 := by
  try simp only [sum4, gi_v_3_0, g_v_0_3, gi_v_3_1, g_v_1_3, gi_v_3_2, g_v_2_3, gi_v_3_3, g_v_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
def delta : Ix → Ix → K
  | .x_t, .x_t => 1
  | .x_t, .x_x => 0
  | .x_t, .x_y => 0
  | .x_t, .x_z => 0
  | .x_x, .x_t => 0
  | .x_x, .x_x => 1
  | .x_x, .x_y => 0
  | .x_x, .x_z => 0
  | .x_y, .x_t => 0
  | .x_y, .x_x => 0
  | .x_y, .x_y => 1
  | .x_y, .x_z => 0
  | .x_z, .x_t => 0
  | .x_z, .x_x => 0
  | .x_z, .x_y => 0
  | .x_z, .x_z => 1
theorem inverse_metric (X : Geo K) (a b : Ix) : sum4 (fun e => gi X a e * g X e b) = delta a b := by
  cases a <;> cases b
  · exact inverse_v_0_0 X
  · exact inverse_v_0_1 X
  · exact inverse_v_0_2 X
  · exact inverse_v_0_3 X
  · exact inverse_v_1_0 X
  · exact inverse_v_1_1 X
  · exact inverse_v_1_2 X
  · exact inverse_v_1_3 X
  · exact inverse_v_2_0 X
  · exact inverse_v_2_1 X
  · exact inverse_v_2_2 X
  · exact inverse_v_2_3 X
  · exact inverse_v_3_0 X
  · exact inverse_v_3_1 X
  · exact inverse_v_3_2 X
  · exact inverse_v_3_3 X
def G_v_0_2_2 (X : Geo K) : K := ((((-1) * (((X.exp0 * X.v_f) * X.cos0) + 1)) * X.v_w) * (X.iv0 ^ 2))
def G_v_0_3_3 (X : Geo K) : K := ((X.exp0 * X.v_w) * ((X.sin0 * X.v_g) + X.exp0))
def G_v_1_2_2 (X : Geo K) : K := ((((X.v_f * (((X.exp0 * X.v_f) * X.cos0) + 1)) * X.v_w) * X.sin0) * X.iv0)
def G_v_1_3_3 (X : Geo K) : K := (((((-1) * X.v_g) * X.cos0) * X.v_w) * ((X.sin0 * X.v_g) + X.exp0))
def G_v_2_0_2 (X : Geo K) : K := (((-1) * X.v_w) * (X.iv4 * X.iv0))
def G_v_2_1_2 (X : Geo K) : K := ((((((-1) * X.v_f) * X.exp0) * X.v_w) * X.sin0) * (X.iv4 * X.iv0))
def G_v_2_2_2 (X : Geo K) : K := (((X.cos0 * (X.D_y.D X.v_f)) * X.exp0) * (X.iv4 * X.iv0))
def G_v_3_0_3 (X : Geo K) : K := ((X.exp0 * X.v_w) * X.iv5)
def G_v_3_1_3 (X : Geo K) : K := (((X.v_g * X.cos0) * X.v_w) * X.iv5)
def G_v_3_3_3 (X : Geo K) : K := (((X.D_z.D X.v_g) * X.sin0) * X.iv5)
def GamT (X : Geo K) : Ix → Ix → Ix → K
  | .x_t, .x_t, .x_t => 0
  | .x_t, .x_t, .x_x => 0
  | .x_t, .x_t, .x_y => 0
  | .x_t, .x_t, .x_z => 0
  | .x_t, .x_x, .x_t => 0
  | .x_t, .x_x, .x_x => 0
  | .x_t, .x_x, .x_y => 0
  | .x_t, .x_x, .x_z => 0
  | .x_t, .x_y, .x_t => 0
  | .x_t, .x_y, .x_x => 0
  | .x_t, .x_y, .x_y => G_v_0_2_2 X
  | .x_t, .x_y, .x_z => 0
  | .x_t, .x_z, .x_t => 0
  | .x_t, .x_z, .x_x => 0
  | .x_t, .x_z, .x_y => 0
  | .x_t, .x_z, .x_z => G_v_0_3_3 X
  | .x_x, .x_t, .x_t => 0
  | .x_x, .x_t, .x_x => 0
  | .x_x, .x_t, .x_y => 0
  | .x_x, .x_t, .x_z => 0
  | .x_x, .x_x, .x_t => 0
  | .x_x, .x_x, .x_x => 0
  | .x_x, .x_x, .x_y => 0
  | .x_x, .x_x, .x_z => 0
  | .x_x, .x_y, .x_t => 0
  | .x_x, .x_y, .x_x => 0
  | .x_x, .x_y, .x_y => G_v_1_2_2 X
  | .x_x, .x_y, .x_z => 0
  | .x_x, .x_z, .x_t => 0
  | .x_x, .x_z, .x_x => 0
  | .x_x, .x_z, .x_y => 0
  | .x_x, .x_z, .x_z => G_v_1_3_3 X
  | .x_y, .x_t, .x_t => 0
  | .x_y, .x_t, .x_x => 0
  | .x_y, .x_t, .x_y => G_v_2_0_2 X
  | .x_y, .x_t, .x_z => 0
  | .x_y, .x_x, .x_t => 0
  | .x_y, .x_x, .x_x => 0
  | .x_y, .x_x, .x_y => G_v_2_1_2 X
  | .x_y, .x_x, .x_z => 0
  | .x_y, .x_y, .x_t => G_v_2_0_2 X
  | .x_y, .x_y, .x_x => G_v_2_1_2 X
  | .x_y, .x_y, .x_y => G_v_2_2_2 X
  | .x_y, .x_y, .x_z => 0
  | .x_y, .x_z, .x_t => 0
  | .x_y, .x_z, .x_x => 0
  | .x_y, .x_z, .x_y => 0
  | .x_y, .x_z, .x_z => 0
  | .x_z, .x_t, .x_t => 0
  | .x_z, .x_t, .x_x => 0
  | .x_z, .x_t, .x_y => 0
  | .x_z, .x_t, .x_z => G_v_3_0_3 X
  | .x_z, .x_x, .x_t => 0
  | .x_z, .x_x, .x_x => 0
  | .x_z, .x_x, .x_y => 0
  | .x_z, .x_x, .x_z => G_v_3_1_3 X
  | .x_z, .x_y, .x_t => 0
  | .x_z, .x_y, .x_x => 0
  | .x_z, .x_y, .x_y => 0
  | .x_z, .x_y, .x_z => 0
  | .x_z, .x_z, .x_t => G_v_3_0_3 X
  | .x_z, .x_z, .x_x => G_v_3_1_3 X
  | .x_z, .x_z, .x_y => 0
  | .x_z, .x_z, .x_z => G_v_3_3_3 X
theorem GamT_v_0_0_0 (X : Geo K) : GamT X .x_t .x_t .x_t = 0 := rfl
theorem GamT_v_0_0_1 (X : Geo K) : GamT X .x_t .x_t .x_x = 0 := rfl
theorem GamT_v_0_0_2 (X : Geo K) : GamT X .x_t .x_t .x_y = 0 := rfl
theorem GamT_v_0_0_3 (X : Geo K) : GamT X .x_t .x_t .x_z = 0 := rfl
theorem GamT_v_0_1_0 (X : Geo K) : GamT X .x_t .x_x .x_t = 0 := rfl
theorem GamT_v_0_1_1 (X : Geo K) : GamT X .x_t .x_x .x_x = 0 := rfl
theorem GamT_v_0_1_2 (X : Geo K) : GamT X .x_t .x_x .x_y = 0 := rfl
theorem GamT_v_0_1_3 (X : Geo K) : GamT X .x_t .x_x .x_z = 0 := rfl
theorem GamT_v_0_2_0 (X : Geo K) : GamT X .x_t .x_y .x_t = 0 := rfl
theorem GamT_v_0_2_1 (X : Geo K) : GamT X .x_t .x_y .x_x = 0 := rfl
theorem GamT_v_0_2_2 (X : Geo K) : GamT X .x_t .x_y .x_y = ((((-1) * (((X.exp0 * X.v_f) * X.cos0) + 1)) * X.v_w) * (X.iv0 ^ 2)) := rfl
theorem GamT_v_0_2_3 (X : Geo K) : GamT X .x_t .x_y .x_z = 0 := rfl
theorem GamT_v_0_3_0 (X : Geo K) : GamT X .x_t .x_z .x_t = 0 := rfl
theorem GamT_v_0_3_1 (X : Geo K) : GamT X .x_t .x_z .x_x = 0 := rfl
theorem GamT_v_0_3_2 (X : Geo K) : GamT X .x_t .x_z .x_y = 0 := rfl
theorem GamT_v_0_3_3 (X : Geo K) : GamT X .x_t .x_z .x_z = ((X.exp0 * X.v_w) * ((X.sin0 * X.v_g) + X.exp0)) := rfl
theorem GamT_v_1_0_0 (X : Geo K) : GamT X .x_x .x_t .x_t = 0 := rfl
theorem GamT_v_1_0_1 (X : Geo K) : GamT X .x_x .x_t .x_x = 0 := rfl
theorem GamT_v_1_0_2 (X : Geo K) : GamT X .x_x .x_t .x_y = 0 := rfl
theorem GamT_v_1_0_3 (X : Geo K) : GamT X .x_x .x_t .x_z = 0 := rfl
theorem GamT_v_1_1_0 (X : Geo K) : GamT X .x_x .x_x .x_t = 0 := rfl
theorem GamT_v_1_1_1 (X : Geo K) : GamT X .x_x .x_x .x_x = 0 := rfl
theorem GamT_v_1_1_2 (X : Geo K) : GamT X .x_x .x_x .x_y = 0 := rfl
theorem GamT_v_1_1_3 (X : Geo K) : GamT X .x_x .x_x .x_z = 0 := rfl
theorem GamT_v_1_2_0 (X : Geo K) : GamT X .x_x .x_y .x_t = 0 := rfl
theorem GamT_v_1_2_1 (X : Geo K) : GamT X .x_x .x_y .x_x = 0 := rfl
theorem GamT_v_1_2_2 (X : Geo K) : GamT X .x_x .x_y .x_y = ((((X.v_f * (((X.exp0 * X.v_f) * X.cos0) + 1)) * X.v_w) * X.sin0) * X.iv0) := rfl
theorem GamT_v_1_2_3 (X : Geo K) : GamT X .x_x .x_y .x_z = 0 := rfl
theorem GamT_v_1_3_0 (X : Geo K) : GamT X .x_x .x_z .x_t = 0 := rfl
theorem GamT_v_1_3_1 (X : Geo K) : GamT X .x_x .x_z .x_x = 0 := rfl
theorem GamT_v_1_3_2 (X : Geo K) : GamT X .x_x .x_z .x_y = 0 := rfl
theorem GamT_v_1_3_3 (X : Geo K) : GamT X .x_x .x_z .x_z = (((((-1) * X.v_g) * X.cos0) * X.v_w) * ((X.sin0 * X.v_g) + X.exp0)) := rfl
theorem GamT_v_2_0_0 (X : Geo K) : GamT X .x_y .x_t .x_t = 0 := rfl
theorem GamT_v_2_0_1 (X : Geo K) : GamT X .x_y .x_t .x_x = 0 := rfl
theorem GamT_v_2_0_2 (X : Geo K) : GamT X .x_y .x_t .x_y = (((-1) * X.v_w) * (X.iv4 * X.iv0)) := rfl
theorem GamT_v_2_0_3 (X : Geo K) : GamT X .x_y .x_t .x_z = 0 := rfl
theorem GamT_v_2_1_0 (X : Geo K) : GamT X .x_y .x_x .x_t = 0 := rfl
theorem GamT_v_2_1_1 (X : Geo K) : GamT X .x_y .x_x .x_x = 0 := rfl
theorem GamT_v_2_1_2 (X : Geo K) : GamT X .x_y .x_x .x_y = ((((((-1) * X.v_f) * X.exp0) * X.v_w) * X.sin0) * (X.iv4 * X.iv0)) := rfl
theorem GamT_v_2_1_3 (X : Geo K) : GamT X .x_y .x_x .x_z = 0 := rfl
theorem GamT_v_2_2_0 (X : Geo K) : GamT X .x_y .x_y .x_t = (((-1) * X.v_w) * (X.iv4 * X.iv0)) := rfl
theorem GamT_v_2_2_1 (X : Geo K) : GamT X .x_y .x_y .x_x = ((((((-1) * X.v_f) * X.exp0) * X.v_w) * X.sin0) * (X.iv4 * X.iv0)) := rfl
theorem GamT_v_2_2_2 (X : Geo K) : GamT X .x_y .x_y .x_y = (((X.cos0 * (X.D_y.D X.v_f)) * X.exp0) * (X.iv4 * X.iv0)) := rfl
theorem GamT_v_2_2_3 (X : Geo K) : GamT X .x_y .x_y .x_z = 0 := rfl
theorem GamT_v_2_3_0 (X : Geo K) : GamT X .x_y .x_z .x_t = 0 := rfl
theorem GamT_v_2_3_1 (X : Geo K) : GamT X .x_y .x_z .x_x = 0 := rfl
theorem GamT_v_2_3_2 (X : Geo K) : GamT X .x_y .x_z .x_y = 0 := rfl
theorem GamT_v_2_3_3 (X : Geo K) : GamT X .x_y .x_z .x_z = 0 := rfl
theorem GamT_v_3_0_0 (X : Geo K) : GamT X .x_z .x_t .x_t = 0 := rfl
theorem GamT_v_3_0_1 (X : Geo K) : GamT X .x_z .x_t .x_x = 0 := rfl
theorem GamT_v_3_0_2 (X : Geo K) : GamT X .x_z .x_t .x_y = 0 := rfl
theorem GamT_v_3_0_3 (X : Geo K) : GamT X .x_z .x_t .x_z = ((X.exp0 * X.v_w) * X.iv5) := rfl
theorem GamT_v_3_1_0 (X : Geo K) : GamT X .x_z .x_x .x_t = 0 := rfl
theorem GamT_v_3_1_1 (X : Geo K) : GamT X .x_z .x_x .x_x = 0 := rfl
theorem GamT_v_3_1_2 (X : Geo K) : GamT X .x_z .x_x .x_y = 0 := rfl
theorem GamT_v_3_1_3 (X : Geo K) : GamT X .x_z .x_x .x_z = (((X.v_g * X.cos0) * X.v_w) * X.iv5) := rfl
theorem GamT_v_3_2_0 (X : Geo K) : GamT X .x_z .x_y .x_t = 0 := rfl
theorem GamT_v_3_2_1 (X : Geo K) : GamT X .x_z .x_y .x_x = 0 := rfl
theorem GamT_v_3_2_2 (X : Geo K) : GamT X .x_z .x_y .x_y = 0 := rfl
theorem GamT_v_3_2_3 (X : Geo K) : GamT X .x_z .x_y .x_z = 0 := rfl
theorem GamT_v_3_3_0 (X : Geo K) : GamT X .x_z .x_z .x_t = ((X.exp0 * X.v_w) * X.iv5) := rfl
theorem GamT_v_3_3_1 (X : Geo K) : GamT X .x_z .x_z .x_x = (((X.v_g * X.cos0) * X.v_w) * X.iv5) := rfl
theorem GamT_v_3_3_2 (X : Geo K) : GamT X .x_z .x_z .x_y = 0 := rfl
theorem GamT_v_3_3_3 (X : Geo K) : GamT X .x_z .x_z .x_z = (((X.D_z.D X.v_g) * X.sin0) * X.iv5) := rfl
theorem g_sim (X : Geo K) (a b : Ix) : g X a b = g X b a := by cases a <;> cases b <;> rfl
theorem gam_sim (X : Geo K) (a b c : Ix) : Gam X a b c = Gam X a c b := by
  simp only [Gam, sum4, g_sim X c b]; grind
theorem gam_v_0_0_0 (X : Geo K) : Gam X .x_t .x_t .x_t = GamT X .x_t .x_t .x_t := by
  try simp only [Gam, sum4, der, g_v_0_0, g_v_1_0, g_v_2_0, g_v_3_0, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_0_1 (X : Geo K) : Gam X .x_t .x_t .x_x = GamT X .x_t .x_t .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_0_0, g_v_1_1, g_v_1_0, g_v_2_1, g_v_2_0, g_v_3_1, g_v_3_0, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_0_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_0_2 (X : Geo K) : Gam X .x_t .x_t .x_y = GamT X .x_t .x_t .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_0, g_v_1_2, g_v_1_0, g_v_2_2, g_v_2_0, g_v_3_2, g_v_3_0, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_0_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_0_3 (X : Geo K) : Gam X .x_t .x_t .x_z = GamT X .x_t .x_t .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_0, g_v_1_3, g_v_1_0, g_v_2_3, g_v_2_0, g_v_3_3, g_v_3_0, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_1_1 (X : Geo K) : Gam X .x_t .x_x .x_x = GamT X .x_t .x_x .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_1_1, g_v_2_1, g_v_3_1, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_1_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_1_2 (X : Geo K) : Gam X .x_t .x_x .x_y = GamT X .x_t .x_x .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_1, g_v_1_2, g_v_1_1, g_v_2_2, g_v_2_1, g_v_3_2, g_v_3_1, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_1_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_1_3 (X : Geo K) : Gam X .x_t .x_x .x_z = GamT X .x_t .x_x .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_1, g_v_1_3, g_v_1_1, g_v_2_3, g_v_2_1, g_v_3_3, g_v_3_1, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_2_2 (X : Geo K) : Gam X .x_t .x_y .x_y = GamT X .x_t .x_y .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_2_2, g_v_1_2, g_v_3_2, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_2_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_2_3 (X : Geo K) : Gam X .x_t .x_y .x_z = GamT X .x_t .x_y .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_2, g_v_2_3, g_v_1_3, g_v_1_2, g_v_2_2, g_v_3_3, g_v_3_2, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_0_3_3 (X : Geo K) : Gam X .x_t .x_z .x_z = GamT X .x_t .x_z .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_3_3, g_v_1_3, g_v_2_3, gi_v_0_0, gi_v_0_1, gi_v_0_2, gi_v_0_3, GamT_v_0_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_0_0 (X : Geo K) : Gam X .x_x .x_t .x_t = GamT X .x_x .x_t .x_t := by
  try simp only [Gam, sum4, der, g_v_0_0, g_v_1_0, g_v_2_0, g_v_3_0, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_0_1 (X : Geo K) : Gam X .x_x .x_t .x_x = GamT X .x_x .x_t .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_0_0, g_v_1_1, g_v_1_0, g_v_2_1, g_v_2_0, g_v_3_1, g_v_3_0, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_0_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_0_2 (X : Geo K) : Gam X .x_x .x_t .x_y = GamT X .x_x .x_t .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_0, g_v_1_2, g_v_1_0, g_v_2_2, g_v_2_0, g_v_3_2, g_v_3_0, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_0_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_0_3 (X : Geo K) : Gam X .x_x .x_t .x_z = GamT X .x_x .x_t .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_0, g_v_1_3, g_v_1_0, g_v_2_3, g_v_2_0, g_v_3_3, g_v_3_0, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_1_1 (X : Geo K) : Gam X .x_x .x_x .x_x = GamT X .x_x .x_x .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_1_1, g_v_2_1, g_v_3_1, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_1_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_1_2 (X : Geo K) : Gam X .x_x .x_x .x_y = GamT X .x_x .x_x .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_1, g_v_1_2, g_v_1_1, g_v_2_2, g_v_2_1, g_v_3_2, g_v_3_1, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_1_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_1_3 (X : Geo K) : Gam X .x_x .x_x .x_z = GamT X .x_x .x_x .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_1, g_v_1_3, g_v_1_1, g_v_2_3, g_v_2_1, g_v_3_3, g_v_3_1, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_2_2 (X : Geo K) : Gam X .x_x .x_y .x_y = GamT X .x_x .x_y .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_2_2, g_v_1_2, g_v_3_2, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_2_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_2_3 (X : Geo K) : Gam X .x_x .x_y .x_z = GamT X .x_x .x_y .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_2, g_v_2_3, g_v_1_3, g_v_1_2, g_v_2_2, g_v_3_3, g_v_3_2, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_1_3_3 (X : Geo K) : Gam X .x_x .x_z .x_z = GamT X .x_x .x_z .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_3_3, g_v_1_3, g_v_2_3, gi_v_1_0, gi_v_1_1, gi_v_1_2, gi_v_1_3, GamT_v_1_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_0_0 (X : Geo K) : Gam X .x_y .x_t .x_t = GamT X .x_y .x_t .x_t := by
  try simp only [Gam, sum4, der, g_v_0_0, g_v_1_0, g_v_2_0, g_v_3_0, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_0_1 (X : Geo K) : Gam X .x_y .x_t .x_x = GamT X .x_y .x_t .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_0_0, g_v_1_1, g_v_1_0, g_v_2_1, g_v_2_0, g_v_3_1, g_v_3_0, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_0_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_0_2 (X : Geo K) : Gam X .x_y .x_t .x_y = GamT X .x_y .x_t .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_0, g_v_1_2, g_v_1_0, g_v_2_2, g_v_2_0, g_v_3_2, g_v_3_0, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_0_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_0_3 (X : Geo K) : Gam X .x_y .x_t .x_z = GamT X .x_y .x_t .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_0, g_v_1_3, g_v_1_0, g_v_2_3, g_v_2_0, g_v_3_3, g_v_3_0, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_1_1 (X : Geo K) : Gam X .x_y .x_x .x_x = GamT X .x_y .x_x .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_1_1, g_v_2_1, g_v_3_1, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_1_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_1_2 (X : Geo K) : Gam X .x_y .x_x .x_y = GamT X .x_y .x_x .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_1, g_v_1_2, g_v_1_1, g_v_2_2, g_v_2_1, g_v_3_2, g_v_3_1, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_1_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_1_3 (X : Geo K) : Gam X .x_y .x_x .x_z = GamT X .x_y .x_x .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_1, g_v_1_3, g_v_1_1, g_v_2_3, g_v_2_1, g_v_3_3, g_v_3_1, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_2_2 (X : Geo K) : Gam X .x_y .x_y .x_y = GamT X .x_y .x_y .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_2_2, g_v_1_2, g_v_3_2, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_2_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_2_3 (X : Geo K) : Gam X .x_y .x_y .x_z = GamT X .x_y .x_y .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_2, g_v_2_3, g_v_1_3, g_v_1_2, g_v_2_2, g_v_3_3, g_v_3_2, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_2_3_3 (X : Geo K) : Gam X .x_y .x_z .x_z = GamT X .x_y .x_z .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_3_3, g_v_1_3, g_v_2_3, gi_v_2_0, gi_v_2_1, gi_v_2_2, gi_v_2_3, GamT_v_2_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_0_0 (X : Geo K) : Gam X .x_z .x_t .x_t = GamT X .x_z .x_t .x_t := by
  try simp only [Gam, sum4, der, g_v_0_0, g_v_1_0, g_v_2_0, g_v_3_0, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_0_1 (X : Geo K) : Gam X .x_z .x_t .x_x = GamT X .x_z .x_t .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_0_0, g_v_1_1, g_v_1_0, g_v_2_1, g_v_2_0, g_v_3_1, g_v_3_0, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_0_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_0_2 (X : Geo K) : Gam X .x_z .x_t .x_y = GamT X .x_z .x_t .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_0, g_v_1_2, g_v_1_0, g_v_2_2, g_v_2_0, g_v_3_2, g_v_3_0, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_0_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_0_3 (X : Geo K) : Gam X .x_z .x_t .x_z = GamT X .x_z .x_t .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_0, g_v_1_3, g_v_1_0, g_v_2_3, g_v_2_0, g_v_3_3, g_v_3_0, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_1_1 (X : Geo K) : Gam X .x_z .x_x .x_x = GamT X .x_z .x_x .x_x := by
  try simp only [Gam, sum4, der, g_v_0_1, g_v_1_1, g_v_2_1, g_v_3_1, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_1_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_1_2 (X : Geo K) : Gam X .x_z .x_x .x_y = GamT X .x_z .x_x .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_0_1, g_v_1_2, g_v_1_1, g_v_2_2, g_v_2_1, g_v_3_2, g_v_3_1, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_1_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_1_3 (X : Geo K) : Gam X .x_z .x_x .x_z = GamT X .x_z .x_x .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_1, g_v_1_3, g_v_1_1, g_v_2_3, g_v_2_1, g_v_3_3, g_v_3_1, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_2_2 (X : Geo K) : Gam X .x_z .x_y .x_y = GamT X .x_z .x_y .x_y := by
  try simp only [Gam, sum4, der, g_v_0_2, g_v_2_2, g_v_1_2, g_v_3_2, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_2_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_2_3 (X : Geo K) : Gam X .x_z .x_y .x_z = GamT X .x_z .x_y .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_0_2, g_v_2_3, g_v_1_3, g_v_1_2, g_v_2_2, g_v_3_3, g_v_3_2, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_v_3_3_3 (X : Geo K) : Gam X .x_z .x_z .x_z = GamT X .x_z .x_z .x_z := by
  try simp only [Gam, sum4, der, g_v_0_3, g_v_3_3, g_v_1_3, g_v_2_3, gi_v_3_0, gi_v_3_1, gi_v_3_2, gi_v_3_3, GamT_v_3_3_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem gam_eq (X : Geo K) : Gam X = GamT X := by
  funext a b c; cases a <;> cases b <;> cases c
  · exact gam_v_0_0_0 X
  · exact gam_v_0_0_1 X
  · exact gam_v_0_0_2 X
  · exact gam_v_0_0_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_0_0_1 X)
  · exact gam_v_0_1_1 X
  · exact gam_v_0_1_2 X
  · exact gam_v_0_1_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_0_0_2 X)
  · exact (gam_sim X _ _ _).trans (gam_v_0_1_2 X)
  · exact gam_v_0_2_2 X
  · exact gam_v_0_2_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_0_0_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_0_1_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_0_2_3 X)
  · exact gam_v_0_3_3 X
  · exact gam_v_1_0_0 X
  · exact gam_v_1_0_1 X
  · exact gam_v_1_0_2 X
  · exact gam_v_1_0_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_1_0_1 X)
  · exact gam_v_1_1_1 X
  · exact gam_v_1_1_2 X
  · exact gam_v_1_1_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_1_0_2 X)
  · exact (gam_sim X _ _ _).trans (gam_v_1_1_2 X)
  · exact gam_v_1_2_2 X
  · exact gam_v_1_2_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_1_0_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_1_1_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_1_2_3 X)
  · exact gam_v_1_3_3 X
  · exact gam_v_2_0_0 X
  · exact gam_v_2_0_1 X
  · exact gam_v_2_0_2 X
  · exact gam_v_2_0_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_2_0_1 X)
  · exact gam_v_2_1_1 X
  · exact gam_v_2_1_2 X
  · exact gam_v_2_1_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_2_0_2 X)
  · exact (gam_sim X _ _ _).trans (gam_v_2_1_2 X)
  · exact gam_v_2_2_2 X
  · exact gam_v_2_2_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_2_0_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_2_1_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_2_2_3 X)
  · exact gam_v_2_3_3 X
  · exact gam_v_3_0_0 X
  · exact gam_v_3_0_1 X
  · exact gam_v_3_0_2 X
  · exact gam_v_3_0_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_3_0_1 X)
  · exact gam_v_3_1_1 X
  · exact gam_v_3_1_2 X
  · exact gam_v_3_1_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_3_0_2 X)
  · exact (gam_sim X _ _ _).trans (gam_v_3_1_2 X)
  · exact gam_v_3_2_2 X
  · exact gam_v_3_2_3 X
  · exact (gam_sim X _ _ _).trans (gam_v_3_0_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_3_1_3 X)
  · exact (gam_sim X _ _ _).trans (gam_v_3_2_3 X)
  · exact gam_v_3_3_3 X
theorem dgam_v_0_2_2_0 (X : Geo K) : X.D_t.D (GamT X .x_t .x_y .x_y) = (((((X.exp0 * X.v_f) * X.cos0) + 2) * (X.v_w ^ 2)) * (X.iv0 ^ 2)) := by
  try simp only [GamT_v_0_2_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_0_3_3_0 (X : Geo K) : X.D_t.D (GamT X .x_t .x_z .x_z) = ((X.exp0 * ((X.sin0 * X.v_g) + (2 * X.exp0))) * (X.v_w ^ 2)) := by
  try simp only [GamT_v_0_3_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_1_2_2_1 (X : Geo K) : X.D_x.D (GamT X .x_x .x_y .x_y) = (((X.v_f * (((((2 * X.exp0) * X.v_f) * (X.cos0 ^ 2)) - (X.exp0 * X.v_f)) + X.cos0)) * (X.v_w ^ 2)) * X.iv0) := by
  try simp only [GamT_v_1_2_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_1_3_3_1 (X : Geo K) : X.D_x.D (GamT X .x_x .x_z .x_z) = ((X.v_g * (((X.sin0 * X.exp0) - ((2 * (X.cos0 ^ 2)) * X.v_g)) + X.v_g)) * (X.v_w ^ 2)) := by
  try simp only [GamT_v_1_3_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_0_2_0 (X : Geo K) : X.D_t.D (GamT X .x_y .x_t .x_y) = ((((X.cos0 * X.v_f) * X.exp0) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_0_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_0_2_1 (X : Geo K) : X.D_x.D (GamT X .x_y .x_t .x_y) = ((((((-1) * X.v_f) * X.exp0) * X.sin0) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_0_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_0_2_2 (X : Geo K) : X.D_y.D (GamT X .x_y .x_t .x_y) = ((((X.cos0 * (X.D_y.D X.v_f)) * X.exp0) * X.v_w) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_0_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_0_2_3 (X : Geo K) : X.D_z.D (GamT X .x_y .x_t .x_y) = 0 := by
  try simp only [GamT_v_2_0_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_1_2_0 (X : Geo K) : X.D_t.D (GamT X .x_y .x_x .x_y) = ((((((-1) * X.v_f) * X.exp0) * X.sin0) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_1_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_1_2_1 (X : Geo K) : X.D_x.D (GamT X .x_y .x_x .x_y) = ((((((-1) * X.v_f) * X.exp0) * ((X.exp0 * X.v_f) + X.cos0)) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_1_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_1_2_2 (X : Geo K) : X.D_y.D (GamT X .x_y .x_x .x_y) = ((((((-1) * (X.D_y.D X.v_f)) * X.exp0) * X.v_w) * X.sin0) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_1_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_1_2_3 (X : Geo K) : X.D_z.D (GamT X .x_y .x_x .x_y) = 0 := by
  try simp only [GamT_v_2_1_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_2_2_0 (X : Geo K) : X.D_t.D (GamT X .x_y .x_y .x_y) = ((((X.cos0 * (X.D_y.D X.v_f)) * X.exp0) * X.v_w) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_2_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_2_2_1 (X : Geo K) : X.D_x.D (GamT X .x_y .x_y .x_y) = ((((((-1) * (X.D_y.D X.v_f)) * X.exp0) * X.v_w) * X.sin0) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_2_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_2_2_2 (X : Geo K) : X.D_y.D (GamT X .x_y .x_y .x_y) = (((X.cos0 * X.exp0) * (((((X.exp0 * X.v_f) * (X.D_y.D (X.D_y.D X.v_f))) * X.cos0) - ((X.exp0 * ((X.D_y.D X.v_f) ^ 2)) * X.cos0)) + (X.D_y.D (X.D_y.D X.v_f)))) * ((X.iv4 * X.iv0) ^ 2)) := by
  try simp only [GamT_v_2_2_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_2_2_3 (X : Geo K) : X.D_z.D (GamT X .x_y .x_y .x_y) = 0 := by
  try simp only [GamT_v_2_2_2]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_0_3_0 (X : Geo K) : X.D_t.D (GamT X .x_z .x_t .x_z) = ((((X.v_g * X.exp0) * X.sin0) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_0_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_0_3_1 (X : Geo K) : X.D_x.D (GamT X .x_z .x_t .x_z) = ((((((-1) * X.v_g) * X.cos0) * X.exp0) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_0_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_0_3_2 (X : Geo K) : X.D_y.D (GamT X .x_z .x_t .x_z) = 0 := by
  try simp only [GamT_v_3_0_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_0_3_3 (X : Geo K) : X.D_z.D (GamT X .x_z .x_t .x_z) = ((((((-1) * (X.D_z.D X.v_g)) * X.exp0) * X.v_w) * X.sin0) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_0_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_1_3_0 (X : Geo K) : X.D_t.D (GamT X .x_z .x_x .x_z) = ((((((-1) * X.v_g) * X.cos0) * X.exp0) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_1_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_1_3_1 (X : Geo K) : X.D_x.D (GamT X .x_z .x_x .x_z) = (((((-1) * X.v_g) * ((X.sin0 * X.exp0) + X.v_g)) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_1_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_1_3_2 (X : Geo K) : X.D_y.D (GamT X .x_z .x_x .x_z) = 0 := by
  try simp only [GamT_v_3_1_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_1_3_3 (X : Geo K) : X.D_z.D (GamT X .x_z .x_x .x_z) = (((((X.D_z.D X.v_g) * X.cos0) * X.exp0) * X.v_w) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_1_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_3_3_0 (X : Geo K) : X.D_t.D (GamT X .x_z .x_z .x_z) = ((((((-1) * (X.D_z.D X.v_g)) * X.exp0) * X.v_w) * X.sin0) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_3_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_3_3_1 (X : Geo K) : X.D_x.D (GamT X .x_z .x_z .x_z) = (((((X.D_z.D X.v_g) * X.cos0) * X.exp0) * X.v_w) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_3_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_3_3_2 (X : Geo K) : X.D_y.D (GamT X .x_z .x_z .x_z) = 0 := by
  try simp only [GamT_v_3_3_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_3_3_3_3 (X : Geo K) : X.D_z.D (GamT X .x_z .x_z .x_z) = (((((((X.sin0 * X.exp0) * (X.D_z.D (X.D_z.D X.v_g))) - (((X.cos0 ^ 2) * X.v_g) * (X.D_z.D (X.D_z.D X.v_g)))) + ((X.cos0 ^ 2) * ((X.D_z.D X.v_g) ^ 2))) + (X.v_g * (X.D_z.D (X.D_z.D X.v_g)))) - ((X.D_z.D X.v_g) ^ 2)) * (X.iv5 ^ 2)) := by
  try simp only [GamT_v_3_3_3]
  try simp only [Der.add, Der.sub, Der.neg, Der.mul, Der.zero, Der.one, Der.nat, Der.p1, Der.p2, Der.p3, Der.p4, Der.p5, Der.p6, Der.p7, Der.p8, Der.p9, Der.p10, Der.p11, Der.p12, Der.p13, Der.p14, Der.p15, Der.p16, X.hD_t_v_w, X.hD_x_v_w, X.hD_y_v_w, X.hD_z_v_w, X.hD_t_v_t, X.hD_x_v_t, X.hD_y_v_t, X.hD_z_v_t, X.hD_t_exp0, X.hD_x_exp0, X.hD_y_exp0, X.hD_z_exp0, X.hD_t_iv0, X.hD_x_iv0, X.hD_y_iv0, X.hD_z_iv0, X.hD_t_v_f, X.hD_x_v_f, X.hD_z_v_f, X.hD_t_v_x, X.hD_x_v_x, X.hD_y_v_x, X.hD_z_v_x, X.hD_t_sin0, X.hD_x_sin0, X.hD_y_sin0, X.hD_z_sin0, X.hD_t_cos0, X.hD_x_cos0, X.hD_y_cos0, X.hD_z_cos0, X.hD_t_v_g, X.hD_x_v_g, X.hD_y_v_g, X.hD_t_iv1, X.hD_x_iv1, X.hD_y_iv1, X.hD_z_iv1, X.hD_t_pi0, X.hD_x_pi0, X.hD_y_pi0, X.hD_z_pi0, X.hD_t_iv2, X.hD_x_iv2, X.hD_y_iv2, X.hD_z_iv2, X.hD_t_iv3, X.hD_x_iv3, X.hD_y_iv3, X.hD_z_iv3, X.hD_t_iv4, X.hD_x_iv4, X.hD_y_iv4, X.hD_z_iv4, X.hD_t_iv5, X.hD_x_iv5, X.hD_y_iv5, X.hD_z_iv5, X.hz_t_v_f_y, X.hz_t_v_f_y_y, X.hz_x_v_f_y, X.hz_x_v_f_y_y, X.hz_t_v_g_z, X.hz_t_v_g_z_z, X.hz_x_v_g_z, X.hz_x_v_g_z_z, X.hz_y_v_g_z, X.hz_y_v_g_z_z, X.commute_t_x, X.commute_t_y, X.commute_t_z, X.commute_x_y, X.commute_x_z, X.commute_y_z, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem dgam_v_2_2_0_2 (X : Geo K) : X.D_y.D (GamT X .x_y .x_y .x_t) = ((((X.cos0 * (X.D_y.D X.v_f)) * X.exp0) * X.v_w) * ((X.iv4 * X.iv0) ^ 2)) := dgam_v_2_0_2_2 X
theorem dgam_v_2_2_1_2 (X : Geo K) : X.D_y.D (GamT X .x_y .x_y .x_x) = ((((((-1) * (X.D_y.D X.v_f)) * X.exp0) * X.v_w) * X.sin0) * ((X.iv4 * X.iv0) ^ 2)) := dgam_v_2_1_2_2 X
theorem dgam_v_3_3_0_3 (X : Geo K) : X.D_z.D (GamT X .x_z .x_z .x_t) = ((((((-1) * (X.D_z.D X.v_g)) * X.exp0) * X.v_w) * X.sin0) * (X.iv5 ^ 2)) := dgam_v_3_0_3_3 X
theorem dgam_v_3_3_1_3 (X : Geo K) : X.D_z.D (GamT X .x_z .x_z .x_x) = (((((X.D_z.D X.v_g) * X.cos0) * X.exp0) * X.v_w) * (X.iv5 ^ 2)) := dgam_v_3_1_3_3 X
theorem dgam_v_2_2_0_0 (X : Geo K) : X.D_t.D (GamT X .x_y .x_y .x_t) = ((((X.cos0 * X.v_f) * X.exp0) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := dgam_v_2_0_2_0 X
theorem dgam_v_2_2_0_1 (X : Geo K) : X.D_x.D (GamT X .x_y .x_y .x_t) = ((((((-1) * X.v_f) * X.exp0) * X.sin0) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := dgam_v_2_0_2_1 X
theorem dgam_v_2_2_0_3 (X : Geo K) : X.D_z.D (GamT X .x_y .x_y .x_t) = 0 := dgam_v_2_0_2_3 X
theorem dgam_v_2_2_1_0 (X : Geo K) : X.D_t.D (GamT X .x_y .x_y .x_x) = ((((((-1) * X.v_f) * X.exp0) * X.sin0) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := dgam_v_2_1_2_0 X
theorem dgam_v_2_2_1_1 (X : Geo K) : X.D_x.D (GamT X .x_y .x_y .x_x) = ((((((-1) * X.v_f) * X.exp0) * ((X.exp0 * X.v_f) + X.cos0)) * (X.v_w ^ 2)) * ((X.iv4 * X.iv0) ^ 2)) := dgam_v_2_1_2_1 X
theorem dgam_v_2_2_1_3 (X : Geo K) : X.D_z.D (GamT X .x_y .x_y .x_x) = 0 := dgam_v_2_1_2_3 X
theorem dgam_v_3_3_0_0 (X : Geo K) : X.D_t.D (GamT X .x_z .x_z .x_t) = ((((X.v_g * X.exp0) * X.sin0) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := dgam_v_3_0_3_0 X
theorem dgam_v_3_3_0_1 (X : Geo K) : X.D_x.D (GamT X .x_z .x_z .x_t) = ((((((-1) * X.v_g) * X.cos0) * X.exp0) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := dgam_v_3_0_3_1 X
theorem dgam_v_3_3_0_2 (X : Geo K) : X.D_y.D (GamT X .x_z .x_z .x_t) = 0 := dgam_v_3_0_3_2 X
theorem dgam_v_3_3_1_0 (X : Geo K) : X.D_t.D (GamT X .x_z .x_z .x_x) = ((((((-1) * X.v_g) * X.cos0) * X.exp0) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := dgam_v_3_1_3_0 X
theorem dgam_v_3_3_1_1 (X : Geo K) : X.D_x.D (GamT X .x_z .x_z .x_x) = (((((-1) * X.v_g) * ((X.sin0 * X.exp0) + X.v_g)) * (X.v_w ^ 2)) * (X.iv5 ^ 2)) := dgam_v_3_1_3_1 X
theorem dgam_v_3_3_1_2 (X : Geo K) : X.D_y.D (GamT X .x_z .x_z .x_x) = 0 := dgam_v_3_1_3_2 X
theorem ric_v_0_0 (X : Geo K) : Ric X (GamT X) .x_t .x_t = (((((-1) * (((X.sin0 * X.v_g) + (((X.exp0 ^ 2) * X.v_f) * X.cos0)) + (2 * X.exp0))) * (X.v_w ^ 2)) * (X.iv4 * X.iv0)) * X.iv5) := by
  try simp only [Ric, sum4, der, dgam_v_2_0_2_0, dgam_v_3_0_3_0]
  try simp only [GamT_v_0_0_0, GamT_v_1_0_0, GamT_v_1_0_1, GamT_v_2_0_0, GamT_v_2_0_2, GamT_v_3_0_0, GamT_v_3_0_3, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_1_0_2, GamT_v_2_0_1, GamT_v_1_0_3, GamT_v_3_0_1, GamT_v_2_0_3, GamT_v_3_0_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; have q4 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_0_1 (X : Geo K) : Ric X (GamT X) .x_t .x_x = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_0_2_1, dgam_v_3_0_3_1]
  try simp only [GamT_v_0_0_1, GamT_v_0_0_0, GamT_v_1_0_1, GamT_v_2_0_1, GamT_v_2_0_2, GamT_v_3_0_1, GamT_v_3_0_3, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_1_0, GamT_v_0_1_1, GamT_v_1_0_0, GamT_v_0_1_2, GamT_v_2_0_0, GamT_v_0_1_3, GamT_v_3_0_0, GamT_v_2_1_0, GamT_v_2_1_1, GamT_v_1_0_2, GamT_v_2_1_2, GamT_v_2_1_3, GamT_v_3_0_2, GamT_v_3_1_0, GamT_v_3_1_1, GamT_v_1_0_3, GamT_v_3_1_2, GamT_v_2_0_3, GamT_v_3_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; have q4 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_0_2 (X : Geo K) : Ric X (GamT X) .x_t .x_y = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_0_2_2, dgam_v_3_0_3_2]
  try simp only [GamT_v_0_0_2, GamT_v_0_0_0, GamT_v_1_0_2, GamT_v_1_0_1, GamT_v_2_0_2, GamT_v_3_0_2, GamT_v_3_0_3, GamT_v_0_0_1, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_2_0, GamT_v_0_2_1, GamT_v_1_0_0, GamT_v_0_2_2, GamT_v_2_0_0, GamT_v_0_2_3, GamT_v_3_0_0, GamT_v_1_2_0, GamT_v_1_2_1, GamT_v_1_2_2, GamT_v_2_0_1, GamT_v_1_2_3, GamT_v_3_0_1, GamT_v_3_2_0, GamT_v_3_2_1, GamT_v_1_0_3, GamT_v_3_2_2, GamT_v_2_0_3, GamT_v_3_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_0_3 (X : Geo K) : Ric X (GamT X) .x_t .x_z = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_0_2_3, dgam_v_3_0_3_3]
  try simp only [GamT_v_0_0_3, GamT_v_0_0_0, GamT_v_1_0_3, GamT_v_1_0_1, GamT_v_2_0_3, GamT_v_2_0_2, GamT_v_3_0_3, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_3_0, GamT_v_0_3_1, GamT_v_1_0_0, GamT_v_0_3_2, GamT_v_2_0_0, GamT_v_0_3_3, GamT_v_3_0_0, GamT_v_1_3_0, GamT_v_1_3_1, GamT_v_1_3_2, GamT_v_2_0_1, GamT_v_1_3_3, GamT_v_3_0_1, GamT_v_2_3_0, GamT_v_2_3_1, GamT_v_1_0_2, GamT_v_2_3_2, GamT_v_2_3_3, GamT_v_3_0_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_1_0 (X : Geo K) : Ric X (GamT X) .x_x .x_t = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_1_2_0, dgam_v_3_1_3_0]
  try simp only [GamT_v_0_1_0, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_2_1_0, GamT_v_2_1_2, GamT_v_3_1_0, GamT_v_3_1_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_1_0_0, GamT_v_0_1_1, GamT_v_1_0_1, GamT_v_1_0_2, GamT_v_2_1_1, GamT_v_1_0_3, GamT_v_3_1_1, GamT_v_2_0_0, GamT_v_0_1_2, GamT_v_2_0_1, GamT_v_2_0_2, GamT_v_2_0_3, GamT_v_3_1_2, GamT_v_3_0_0, GamT_v_0_1_3, GamT_v_3_0_1, GamT_v_3_0_2, GamT_v_2_1_3, GamT_v_3_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; have q4 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_1_1 (X : Geo K) : Ric X (GamT X) .x_x .x_x = ((((((((((2 * X.sin0) * X.exp0) * X.v_f) * X.cos0) * X.v_g) + (X.sin0 * X.v_g)) + (((X.exp0 ^ 2) * X.v_f) * X.cos0)) * (X.v_w ^ 2)) * (X.iv4 * X.iv0)) * X.iv5) := by
  try simp only [Ric, sum4, der, dgam_v_2_1_2_1, dgam_v_3_1_3_1]
  try simp only [GamT_v_0_1_1, GamT_v_0_1_0, GamT_v_1_1_1, GamT_v_2_1_1, GamT_v_2_1_2, GamT_v_3_1_1, GamT_v_3_1_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_1_2, GamT_v_2_1_0, GamT_v_0_1_3, GamT_v_3_1_0, GamT_v_2_1_3, GamT_v_3_1_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; have q4 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_1_2 (X : Geo K) : Ric X (GamT X) .x_x .x_y = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_1_2_2, dgam_v_3_1_3_2]
  try simp only [GamT_v_0_1_2, GamT_v_0_1_0, GamT_v_1_1_2, GamT_v_1_1_1, GamT_v_2_1_2, GamT_v_3_1_2, GamT_v_3_1_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_2_0, GamT_v_0_2_1, GamT_v_0_2_2, GamT_v_2_1_0, GamT_v_0_2_3, GamT_v_3_1_0, GamT_v_1_2_0, GamT_v_0_1_1, GamT_v_1_2_1, GamT_v_1_2_2, GamT_v_2_1_1, GamT_v_1_2_3, GamT_v_3_1_1, GamT_v_3_2_0, GamT_v_0_1_3, GamT_v_3_2_1, GamT_v_3_2_2, GamT_v_2_1_3, GamT_v_3_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_1_3 (X : Geo K) : Ric X (GamT X) .x_x .x_z = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_1_2_3, dgam_v_3_1_3_3]
  try simp only [GamT_v_0_1_3, GamT_v_0_1_0, GamT_v_1_1_3, GamT_v_1_1_1, GamT_v_2_1_3, GamT_v_2_1_2, GamT_v_3_1_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_2, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_3_0, GamT_v_0_3_1, GamT_v_0_3_2, GamT_v_2_1_0, GamT_v_0_3_3, GamT_v_3_1_0, GamT_v_1_3_0, GamT_v_0_1_1, GamT_v_1_3_1, GamT_v_1_3_2, GamT_v_2_1_1, GamT_v_1_3_3, GamT_v_3_1_1, GamT_v_2_3_0, GamT_v_0_1_2, GamT_v_2_3_1, GamT_v_2_3_2, GamT_v_2_3_3, GamT_v_3_1_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_2_0 (X : Geo K) : Ric X (GamT X) .x_y .x_t = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_2_0_2, dgam_v_2_2_2_0]
  try simp only [GamT_v_0_2_0, GamT_v_1_2_0, GamT_v_1_2_1, GamT_v_2_2_0, GamT_v_2_2_2, GamT_v_3_2_0, GamT_v_3_2_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_1, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_1_0_0, GamT_v_0_2_1, GamT_v_1_0_1, GamT_v_1_0_2, GamT_v_1_0_3, GamT_v_3_2_1, GamT_v_2_0_0, GamT_v_0_2_2, GamT_v_2_0_1, GamT_v_1_2_2, GamT_v_2_0_2, GamT_v_2_0_3, GamT_v_3_2_2, GamT_v_3_0_0, GamT_v_0_2_3, GamT_v_3_0_1, GamT_v_1_2_3, GamT_v_3_0_2, GamT_v_3_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_2_1 (X : Geo K) : Ric X (GamT X) .x_y .x_x = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_2_1_2, dgam_v_2_2_2_1]
  try simp only [GamT_v_0_2_1, GamT_v_0_2_0, GamT_v_1_2_1, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_3_2_1, GamT_v_3_2_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_1_0, GamT_v_0_1_1, GamT_v_1_2_0, GamT_v_0_1_2, GamT_v_0_1_3, GamT_v_3_2_0, GamT_v_2_1_0, GamT_v_0_2_2, GamT_v_2_1_1, GamT_v_1_2_2, GamT_v_2_1_2, GamT_v_2_1_3, GamT_v_3_2_2, GamT_v_3_1_0, GamT_v_0_2_3, GamT_v_3_1_1, GamT_v_1_2_3, GamT_v_3_1_2, GamT_v_3_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_2_2 (X : Geo K) : Ric X (GamT X) .x_y .x_y = (((((((X.exp0 * X.v_f) * X.cos0) + 1) * (((((((2 * X.sin0) * X.exp0) * X.v_f) * X.cos0) * X.v_g) + (X.sin0 * X.v_g)) + (((X.exp0 ^ 2) * X.v_f) * X.cos0))) * (X.v_w ^ 2)) * (X.iv0 ^ 2)) * X.iv5) := by
  try simp only [Ric, sum4, der, dgam_v_0_2_2_0, dgam_v_1_2_2_1, dgam_v_2_2_2_2]
  try simp only [GamT_v_0_2_2, GamT_v_0_2_0, GamT_v_1_2_2, GamT_v_1_2_1, GamT_v_2_2_2, GamT_v_3_2_2, GamT_v_3_2_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_2_1, GamT_v_1_2_0, GamT_v_0_2_3, GamT_v_3_2_0, GamT_v_1_2_3, GamT_v_3_2_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; have q4 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_2_3 (X : Geo K) : Ric X (GamT X) .x_y .x_z = 0 := by
  try simp only [Ric, sum4, der, dgam_v_2_2_2_3]
  try simp only [GamT_v_0_2_3, GamT_v_0_2_0, GamT_v_1_2_3, GamT_v_1_2_1, GamT_v_2_2_3, GamT_v_2_2_2, GamT_v_3_2_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_3_0, GamT_v_0_3_1, GamT_v_1_2_0, GamT_v_0_3_2, GamT_v_0_3_3, GamT_v_3_2_0, GamT_v_1_3_0, GamT_v_0_2_1, GamT_v_1_3_1, GamT_v_1_3_2, GamT_v_1_3_3, GamT_v_3_2_1, GamT_v_2_3_0, GamT_v_0_2_2, GamT_v_2_3_1, GamT_v_1_2_2, GamT_v_2_3_2, GamT_v_2_3_3, GamT_v_3_2_2, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_3_0 (X : Geo K) : Ric X (GamT X) .x_z .x_t = 0 := by
  try simp only [Ric, sum4, der, dgam_v_3_3_0_3, dgam_v_3_3_3_0]
  try simp only [GamT_v_0_3_0, GamT_v_1_3_0, GamT_v_1_3_1, GamT_v_2_3_0, GamT_v_2_3_2, GamT_v_3_3_0, GamT_v_3_3_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_1_0_0, GamT_v_0_3_1, GamT_v_1_0_1, GamT_v_1_0_2, GamT_v_2_3_1, GamT_v_1_0_3, GamT_v_2_0_0, GamT_v_0_3_2, GamT_v_2_0_1, GamT_v_1_3_2, GamT_v_2_0_2, GamT_v_2_0_3, GamT_v_3_0_0, GamT_v_0_3_3, GamT_v_3_0_1, GamT_v_1_3_3, GamT_v_3_0_2, GamT_v_2_3_3, GamT_v_3_0_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_3_1 (X : Geo K) : Ric X (GamT X) .x_z .x_x = 0 := by
  try simp only [Ric, sum4, der, dgam_v_3_3_1_3, dgam_v_3_3_3_1]
  try simp only [GamT_v_0_3_1, GamT_v_0_3_0, GamT_v_1_3_1, GamT_v_2_3_1, GamT_v_2_3_2, GamT_v_3_3_1, GamT_v_3_3_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_2, GamT_v_0_1_0, GamT_v_0_1_1, GamT_v_1_3_0, GamT_v_0_1_2, GamT_v_2_3_0, GamT_v_0_1_3, GamT_v_2_1_0, GamT_v_0_3_2, GamT_v_2_1_1, GamT_v_1_3_2, GamT_v_2_1_2, GamT_v_2_1_3, GamT_v_3_1_0, GamT_v_0_3_3, GamT_v_3_1_1, GamT_v_1_3_3, GamT_v_3_1_2, GamT_v_2_3_3, GamT_v_3_1_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_sin0; have q1 := X.h_iv1; have q2 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_3_2 (X : Geo K) : Ric X (GamT X) .x_z .x_y = 0 := by
  try simp only [Ric, sum4, der, dgam_v_3_3_3_2]
  try simp only [GamT_v_0_3_2, GamT_v_0_3_0, GamT_v_1_3_2, GamT_v_1_3_1, GamT_v_2_3_2, GamT_v_3_3_2, GamT_v_3_3_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_0_2_0, GamT_v_0_2_1, GamT_v_1_3_0, GamT_v_0_2_2, GamT_v_2_3_0, GamT_v_0_2_3, GamT_v_1_2_0, GamT_v_0_3_1, GamT_v_1_2_1, GamT_v_1_2_2, GamT_v_2_3_1, GamT_v_1_2_3, GamT_v_3_2_0, GamT_v_0_3_3, GamT_v_3_2_1, GamT_v_1_3_3, GamT_v_3_2_2, GamT_v_2_3_3, GamT_v_3_2_3, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv1; grind (ring := true) (ringSteps := 20000000))
theorem ric_v_3_3 (X : Geo K) : Ric X (GamT X) .x_z .x_z = ((((((((((2 * X.sin0) * X.exp0) * X.v_f) * X.cos0) * X.v_g) + (X.sin0 * X.v_g)) + (((X.exp0 ^ 2) * X.v_f) * X.cos0)) * (X.v_w ^ 2)) * ((X.sin0 * X.v_g) + X.exp0)) * (X.iv4 * X.iv0)) := by
  try simp only [Ric, sum4, der, dgam_v_0_3_3_0, dgam_v_1_3_3_1, dgam_v_3_3_3_3]
  try simp only [GamT_v_0_3_3, GamT_v_0_3_0, GamT_v_1_3_3, GamT_v_1_3_1, GamT_v_2_3_3, GamT_v_2_3_2, GamT_v_3_3_3, GamT_v_0_0_0, GamT_v_0_0_1, GamT_v_0_0_2, GamT_v_0_0_3, GamT_v_1_1_0, GamT_v_1_1_1, GamT_v_1_1_2, GamT_v_1_1_3, GamT_v_2_2_0, GamT_v_2_2_1, GamT_v_2_2_2, GamT_v_2_2_3, GamT_v_3_3_0, GamT_v_3_3_1, GamT_v_3_3_2, GamT_v_0_3_1, GamT_v_1_3_0, GamT_v_0_3_2, GamT_v_2_3_0, GamT_v_1_3_2, GamT_v_2_3_1, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv4; have q4 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_0_0 (X : Geo K) : Matter X .x_t .x_t = (((((-1) * (((X.sin0 * X.v_g) + (((X.exp0 ^ 2) * X.v_f) * X.cos0)) + (2 * X.exp0))) * (X.v_w ^ 2)) * (X.iv4 * X.iv0)) * X.iv5) := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_0_1 (X : Geo K) : Matter X .x_t .x_x = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_0_1, g_v_0_0, g_v_1_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_0_2 (X : Geo K) : Matter X .x_t .x_y = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_0_2, g_v_0_0, g_v_2_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_0_3 (X : Geo K) : Matter X .x_t .x_z = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_0_3, g_v_0_0, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_1_0 (X : Geo K) : Matter X .x_x .x_t = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_1_0, g_v_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_1_1 (X : Geo K) : Matter X .x_x .x_x = ((((((((((2 * X.sin0) * X.exp0) * X.v_f) * X.cos0) * X.v_g) + (X.sin0 * X.v_g)) + (((X.exp0 ^ 2) * X.v_f) * X.cos0)) * (X.v_w ^ 2)) * (X.iv4 * X.iv0)) * X.iv5) := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_1_1, g_v_1_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_1_2 (X : Geo K) : Matter X .x_x .x_y = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_1_2, g_v_1_0, g_v_2_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_1_3 (X : Geo K) : Matter X .x_x .x_z = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_1_3, g_v_1_0, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_2_0 (X : Geo K) : Matter X .x_y .x_t = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_2_0, g_v_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_2_1 (X : Geo K) : Matter X .x_y .x_x = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_2_1, g_v_2_0, g_v_1_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_2_2 (X : Geo K) : Matter X .x_y .x_y = (((((((X.exp0 * X.v_f) * X.cos0) + 1) * (((((((2 * X.sin0) * X.exp0) * X.v_f) * X.cos0) * X.v_g) + (X.sin0 * X.v_g)) + (((X.exp0 ^ 2) * X.v_f) * X.cos0))) * (X.v_w ^ 2)) * (X.iv0 ^ 2)) * X.iv5) := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_2_2, g_v_2_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_2_3 (X : Geo K) : Matter X .x_y .x_z = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_2_3, g_v_2_0, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_3_0 (X : Geo K) : Matter X .x_z .x_t = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_3_0, g_v_0_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_3_1 (X : Geo K) : Matter X .x_z .x_x = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_3_1, g_v_3_0, g_v_1_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_3_2 (X : Geo K) : Matter X .x_z .x_y = 0 := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_3_2, g_v_3_0, g_v_2_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem mat_v_3_3 (X : Geo K) : Matter X .x_z .x_z = ((((((((((2 * X.sin0) * X.exp0) * X.v_f) * X.cos0) * X.v_g) + (X.sin0 * X.v_g)) + (((X.exp0 ^ 2) * X.v_f) * X.cos0)) * (X.v_w ^ 2)) * ((X.sin0 * X.v_g) + X.exp0)) * (X.iv4 * X.iv0)) := by
  try simp only [Matter, sum4, cosmological, uu, rho, p, g_v_3_3, g_v_3_0, Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero, AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one, Ring.sub_eq_add_neg, neg_zero', Der.zero]
  try (have q0 := X.h_iv0; have q1 := X.h_sin0; have q2 := X.h_iv1; have q3 := X.h_iv2; have q4 := X.h_iv3; have q5 := X.h_iv4; have q6 := X.h_iv5; grind (ring := true) (ringSteps := 20000000))
theorem einstein_equations (X : Geo K) (a b : Ix) : Ric X (Gam X) a b = Matter X a b := by
  rw [gam_eq]; cases a <;> cases b
  · exact (ric_v_0_0 X).trans (mat_v_0_0 X).symm
  · exact (ric_v_0_1 X).trans (mat_v_0_1 X).symm
  · exact (ric_v_0_2 X).trans (mat_v_0_2 X).symm
  · exact (ric_v_0_3 X).trans (mat_v_0_3 X).symm
  · exact (ric_v_1_0 X).trans (mat_v_1_0 X).symm
  · exact (ric_v_1_1 X).trans (mat_v_1_1 X).symm
  · exact (ric_v_1_2 X).trans (mat_v_1_2 X).symm
  · exact (ric_v_1_3 X).trans (mat_v_1_3 X).symm
  · exact (ric_v_2_0 X).trans (mat_v_2_0 X).symm
  · exact (ric_v_2_1 X).trans (mat_v_2_1 X).symm
  · exact (ric_v_2_2 X).trans (mat_v_2_2 X).symm
  · exact (ric_v_2_3 X).trans (mat_v_2_3 X).symm
  · exact (ric_v_3_0 X).trans (mat_v_3_0 X).symm
  · exact (ric_v_3_1 X).trans (mat_v_3_1 X).symm
  · exact (ric_v_3_2 X).trans (mat_v_3_2 X).symm
  · exact (ric_v_3_3 X).trans (mat_v_3_3 X).symm

#print axioms inverse_metric
#print axioms einstein_equations
