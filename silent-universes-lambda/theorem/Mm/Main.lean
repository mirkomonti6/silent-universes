import Mm.GenG
import Mm.ConstG
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Algebra.TrivSqZeroExt.Basic
/-! # Silent dust universes of type I with a cosmological constant: no gradients

`Sys D E k1 k2 k3 s1 s2 s3 L c2 c3` collects the equations in the direction `e₁`. -/
namespace Silent
variable {K : Type*} [Field K] [CharZero K] {D E : Derivation ℤ K K} {k1 k2 k3 s1 s2 s3 L c2 c3 : K}

/-- a derivation kills the algebraic numbers -/
theorem der_alg_zero (Δ : Derivation ℤ K K) {a : K} (ha : IsAlgebraic ℚ a) : Δ a = 0 := by
  have h1 : a ∈ Tcl (1:K) 1 := mem_algebraicClosure_iff.2 (ha.extendScalars (algebraMap ℚ _).injective)
  have := derTcl Δ 1 1 ⊥ (by simp) (by simp) h1
  simpa using this

/-- **One direction.** If the three expansion eigenvalues are not zero, all derivatives of the state along `e₁`
vanish. There is no condition on the cosmological constant or on the density. -/
theorem one_direction (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3)
    (n1 : k1 ≠ 0) (n2 : k2 ≠ 0) (n3 : k3 ≠ 0) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  obtain ⟨H, b, q, B, G, m, N⟩ := exNF (s1 := s1) (s2 := s2) (s3 := s3) S.k12 S.k13 S.k23
  by_cases hG : IsAlgebraic ℚ G
  · exact caseGconst S n1 n2 n3 N (der_alg_zero D hG) (der_alg_zero E hG)
  · exact caseGtrans S n1 n2 n3 N hG

end Silent

/-! From fields to any reduced ring, for example a ring of smooth functions. -/
namespace Silent
open scoped TrivSqZeroExt

section ext
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (M : Submonoid R) [IsLocalization M K]

/-- `a ↦ a + ε D a` -/
noncomputable def dual (D : Derivation ℤ R R) : R →+* TrivSqZeroExt K K where
  toFun a := TrivSqZeroExt.inl (algebraMap R K a) + TrivSqZeroExt.inr (algebraMap R K (D a))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm]
  map_mul' a b := by
    ext
    · simp
    · simp [add_comm, mul_comm]

theorem dual_unit (D : Derivation ℤ R R) (s : M) : IsUnit (dual (K := K) D s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simpa [dual] using IsLocalization.map_units K s

include M in
theorem exists_ext (D : Derivation ℤ R R) :
    ∃ D' : Derivation ℤ K K, ∀ a, D' (algebraMap R K a) = algebraMap R K (D a) := by
  let φ : K →+* TrivSqZeroExt K K := IsLocalization.lift (M := M) (g := dual (K := K) D) (dual_unit M D)
  have hφ : ∀ a, φ (algebraMap R K a) = dual D a := fun a => IsLocalization.lift_eq _ a
  have hf : ∀ x, (φ x).fst = x := by
    have : ((TrivSqZeroExt.fstHom K K K).toRingHom.comp φ) = RingHom.id K := by
      apply IsLocalization.ringHom_ext M
      ext a; simp [hφ, dual]
    intro x; exact congrArg (fun r => r x) this
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => (φ x).snd, map_zero' := by simp, map_add' := by simp }) ?_, ?_⟩
  · intro a b
    simp [hf, mul_comm]
  · intro a
    show (φ (algebraMap R K a)).snd = _
    simp [hφ, dual]

include M in
theorem der_zero (Δ : Derivation ℤ K K) (h : ∀ a, Δ (algebraMap R K a) = 0) : Δ = 0 := by
  ext x
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  have hs : algebraMap R K s ≠ 0 := (IsLocalization.map_units K s).ne_zero
  have := congrArg Δ hx
  rw [Derivation.leibniz, h, h, smul_zero, zero_add] at this
  exact (smul_eq_zero.1 this).resolve_left hs
end ext

/-- the equations of `Sys` in a ring, without conditions of non-degeneracy -/
structure SysR {R : Type*} [CommRing R] (D E : Derivation ℤ R R) (k1 k2 k3 s1 s2 s3 L c2 c3 : R) : Prop where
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

/-- **One direction, in a reduced ring of characteristic zero.** -/
theorem ring_direction {R : Type*} [CommRing R] [IsReduced R] [Algebra ℚ R] {D E : Derivation ℤ R R}
    {k1 k2 k3 s1 s2 s3 L c2 c3 : R} (S : SysR D E k1 k2 k3 s1 s2 s3 L c2 c3) (f : R)
    (hf : f = E k1 ∨ f = E s1 ∨ f = c2 ∨ f = c3) :
    (k1*k2*k3) * ((s1-s2)*(s1-s3)*(s2-s3)) * f = 0 := by
  by_contra hne
  -- a minimal prime that does not contain the product
  obtain ⟨P, hP, hPn⟩ : ∃ P ∈ (⊥ : Ideal R).minimalPrimes, (k1*k2*k3) * ((s1-s2)*(s1-s3)*(s2-s3)) * f ∉ P := by
    by_contra h
    push_neg at h
    apply hne
    have : (k1*k2*k3) * ((s1-s2)*(s1-s3)*(s2-s3)) * f ∈ sInf (⊥ : Ideal R).minimalPrimes := by
      rw [Submodule.mem_sInf]; exact h
    rw [Ideal.sInf_minimalPrimes] at this
    simpa [Ideal.radical_bot_of_isReduced] using this
  have : P.IsPrime := hP.1.1
  let Q := Localization.AtPrime P
  have hfield : IsField Q := by
    have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Q) P ⊥ hP
    haveI : IsReduced Q := isReduced_localizationPreserves P.primeCompl Q inferInstance
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, ← h1, Ideal.map_bot,
      Ideal.radical_bot_of_isReduced]
  letI : Field Q := hfield.toField
  let j := algebraMap R Q
  obtain ⟨D', hD⟩ := exists_ext (K := Q) P.primeCompl D
  obtain ⟨E', hE⟩ := exists_ext (K := Q) P.primeCompl E
  have hc : ⁅D', E'⁆ + j k1 • E' = 0 := by
    apply der_zero (R := R) P.primeCompl
    intro a
    have := congrArg j (S.comm a)
    simp only [map_sub, map_mul] at this
    simp only [add_apply, Derivation.commutator_apply, smul_apply, hD, hE, smul_eq_mul]
    linear_combination this
  have nz : ∀ a, a ∉ P → j a ≠ 0 := fun a ha => (IsLocalization.map_units Q (⟨a, ha⟩ : P.primeCompl)).ne_zero
  have hp := nz _ hPn
  simp only [map_mul, map_sub, mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, ⟨d12, d13⟩, d23⟩, nf⟩ := hp
  haveI : CharZero Q := by
    haveI : Algebra ℚ Q := ((algebraMap R Q).comp (algebraMap ℚ R)).toAlgebra
    exact algebraRat.charZero Q
  have m2 : ∀ {a b : R}, a = b → j a = j b := fun h => congrArg j h
  have S' : Sys D' E' (j k1) (j k2) (j k3) (j s1) (j s2) (j s3) (j L) (j c2) (j c3) := by
    refine { comm := ?_, dk1 := ?_, dk2 := ?_, dk3 := ?_, ds1 := ?_, ds2 := ?_, ds3 := ?_, dL := ?_, eL := ?_,
             ek2 := ?_, ek3 := ?_, es2 := ?_, es3 := ?_, dc2 := ?_, dc3 := ?_,
             s12 := sub_ne_zero.1 d12, s13 := sub_ne_zero.1 d13, s23 := sub_ne_zero.1 d23 }
    · intro x
      have := DFunLike.congr_fun hc x
      simp only [add_apply, Derivation.commutator_apply, smul_apply, smul_eq_mul,
        zero_apply] at this
      linear_combination this
    · rw [hD, S.dk1]; simp [j]
    · rw [hD, S.dk2]; simp [j]
    · rw [hD, S.dk3]; simp [j]
    · rw [hD, S.ds1]; simp [j]
    · rw [hD, S.ds2]; simp [j]
    · rw [hD, S.ds3]; simp [j]
    · rw [hD, S.dL]; simp [j]
    · rw [hE, S.eL]; simp [j]
    · rw [hE, S.ek2]; simp [j]
    · rw [hE, S.ek3]; simp [j]
    · rw [hE, S.es2]; simp [j]
    · rw [hE, S.es3]; simp [j]
    · rw [hD, S.dc2]; simp [j]
    · rw [hD, S.dc3]; simp [j]
  obtain ⟨r1, r2, r3, r4⟩ := one_direction S' n1 n2 n3
  rw [hE] at r1 r2
  apply nf
  rcases hf with rfl | rfl | rfl | rfl <;> assumption
end Silent

/-! The equations of a diagonal metric `-dt² + Σ A_a² dx_a²`, in any ring with commuting derivations. -/
namespace Silent
variable {R : Type*} [CommRing R]

section
variable (T : Derivation ℤ R R) (X : Fin 3 → Derivation ℤ R R) (A I : Fin 3 → R)
/-- expansion along `e_a` -/
def kk' (a : Fin 3) : R := I a * T (A a)
/-- `A_a''/A_a` -/
def ac (a : Fin 3) : R := I a * T (T (A a))
/-- the unit vector `e_a` as a derivation -/
def ev' (a : Fin 3) : Derivation ℤ R R := I a • X a
/-- `e_a (ln A_b)` -/
def cc' (a b : Fin 3) : R := I b * ev' X I a (A b)
/-- sectional curvature of the slices in the plane `bc` -/
def kap (a b c : Fin 3) : R :=
  -(ev' X I b (cc' X A I b c) + cc' X A I b c ^ 2 + ev' X I c (cc' X A I c b) + cc' X A I c b ^ 2
    + cc' X A I a b * cc' X A I a c)
/-- sectional curvature of the space-time in the plane `bc` -/
def KK (a b c : Fin 3) : R := kap X A I a b c + kk' T A I b * kk' T A I c

/-- The metric is a silent solution with dust and cosmological constant `3L`: `silent` says that the components
`R_{0bab}` of the curvature vanish, `gauss` is equivalent to the diagonal Einstein equations (see `Mm/Smooth.lean`). -/
structure Dust (L : R) : Prop where
  comm : ∀ a f, T (X a f) = X a (T f)
  inv : ∀ a, A a * I a = 1
  cT : T L = 0
  cX : ∀ a, X a L = 0
  silent : ∀ a b, a ≠ b → X a (T (A b)) = kk' T A I a * X a (A b)
  gauss : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → KK T X A I a b c = 3 * L - ac T A I b - ac T A I c
end

namespace Dust
variable {T : Derivation ℤ R R} {X : Fin 3 → Derivation ℤ R R} {A I : Fin 3 → R} {L : R}
variable (S : Dust T X A I L)
include S

local notation "k" => kk' T A I
local notation "e" => ev' X I
local notation "c" => cc' X A I
/-- tidal eigenvalues plus `μ/6` -/
local notation "s" => fun a => L - ac T A I a

theorem dI (Δ : Derivation ℤ R R) (a : Fin 3) : Δ (I a) = -(I a)^2 * Δ (A a) := by
  have h := congrArg Δ (S.inv a)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
  simp only [smul_eq_mul] at h
  linear_combination I a * h - Δ (I a) * S.inv a

theorem comm' (a : Fin 3) (f : R) : T (e a f) = e a (T f) - k a * e a f := by
  simp only [ev', smul_apply, smul_eq_mul, Derivation.leibniz, S.comm, S.dI, kk']; ring

theorem dk (a : Fin 3) : T (k a) = -(k a)^2 - s a + L := by
  simp only [kk', ac, Derivation.leibniz, smul_eq_mul, S.dI]; ring

theorem eA {a b : Fin 3} (h : a ≠ b) : e a (T (A b)) = k a * e a (A b) := by
  simp only [ev', smul_apply, smul_eq_mul, S.silent a b h]; ring

theorem ek {a b : Fin 3} (h : a ≠ b) : e a (k b) = (k a - k b) * c a b := by
  have h1 := S.eA h
  have h2 := S.dI (e a) b
  have : e a (k b) = I b * e a (T (A b)) + T (A b) * e a (I b) := by
    simp only [kk', Derivation.leibniz, smul_eq_mul]
  rw [this, h1, h2]; simp only [cc', kk']; ring

theorem dc {a b : Fin 3} (h : a ≠ b) : T (c a b) = - k b * c a b := by
  have h1 := S.eA h
  have : T (c a b) = I b * T (e a (A b)) + e a (A b) * T (I b) := by
    simp only [cc', Derivation.leibniz, smul_eq_mul]
  rw [this, S.comm', h1, S.dI]; simp only [cc', kk']; ring

theorem eL (a : Fin 3) : e a L = 0 := by simp [ev', S.cX]

theorem es {a b : Fin 3} (h : a ≠ b) : e a (s b) = (s a - s b) * c a b := by
  have h1 := S.comm' a (k b)
  rw [S.ek h, S.dk b] at h1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_add, map_neg, smul_eq_mul, nsmul_eq_mul, S.dk,
    S.dc h, S.eL, S.cT] at h1
  rw [S.ek h] at h1
  push_cast at h1
  show e a (L - ac T A I b) = _
  rw [map_sub, S.eL]
  linear_combination h1

theorem dkap {a b d : Fin 3} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    T (kap X A I a b d) = -(k b + k d) * kap X A I a b d := by
  have h1 := S.comm' b (c b d)
  have h2 := S.comm' d (c d b)
  rw [S.dc bd] at h1; rw [S.dc bd.symm] at h2
  simp only [Derivation.leibniz, map_neg, smul_eq_mul, S.ek bd, S.ek bd.symm] at h1 h2
  simp only [kap, map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, h1, h2,
    S.dc ab, S.dc ad, S.dc bd, S.dc bd.symm]
  push_cast; ring

theorem dsum {a b d : Fin 3} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    T (s b) + T (s d) = -(k b + k d) * (s b + s d + L - k b * k d) + k d * (-(k b)^2 - s b + L)
      + k b * (-(k d)^2 - s d + L) := by
  have g := S.gauss a b d ab ad bd
  have h := congrArg T g
  simp only [KK, map_add, map_sub, Derivation.leibniz, smul_eq_mul, S.dkap ab ad bd, S.dk, S.cT] at h
  simp only [KK] at g
  have t3 : T (3 : R) = 0 := by exact_mod_cast T.map_natCast 3
  rw [t3] at h
  show T (L - ac T A I b) + T (L - ac T A I d) = _
  rw [map_sub, map_sub, S.cT]
  linear_combination -h - (k b + k d) * g

/-- the equations of `SysR` along `e_a` -/
theorem sys [Algebra ℚ R] {a b d : Fin 3} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    SysR T (e a) (k a) (k b) (k d) (s a) (s b) (s d) L (c a b) (c a d) := by
  have half : ∀ x y : R, 2 * x = 2 * y → x = y := by
    intro x y h
    have h2 : algebraMap ℚ R (1/2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    linear_combination algebraMap ℚ R (1/2) * h - (x - y) * h2
  have h1 := S.dsum ab ad bd
  have h2 := S.dsum bd ab.symm ad.symm
  have h3 := S.dsum ad.symm bd.symm ab
  exact { comm := S.comm' a, dk1 := S.dk a, dk2 := S.dk b, dk3 := S.dk d
          ds1 := half _ _ (by linear_combination h2 + h3 - h1)
          ds2 := half _ _ (by linear_combination h1 + h3 - h2)
          ds3 := half _ _ (by linear_combination h1 + h2 - h3)
          dL := S.cT, eL := S.eL a, ek2 := S.ek ab, ek3 := S.ek ad, es2 := S.es ab, es3 := S.es ad
          dc2 := S.dc ab, dc3 := S.dc ad }
end Dust
end Silent
