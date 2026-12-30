import Mm.Setup
import Mm.Curve
import Mm.ZeroL
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
set_option maxRecDepth 100000
/-! States that depend algebraically on one parameter. -/
namespace Silent
open E

section der
variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

theorem derAlg (δ : Derivation ℤ K K) (V : Submodule (algebraicClosure k K) K)
    (hk : ∀ c : k, δ (algebraMap k K c) ∈ V) {a : K} (ha : IsAlgebraic k a) : δ a ∈ V := by
  have haT : a ∈ algebraicClosure k K := mem_algebraicClosure_iff.2 ha
  have key : ∀ p : Polynomial k, ∃ s ∈ V, δ (Polynomial.aeval a p) = s + Polynomial.aeval a p.derivative * δ a := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨s, hs, h1⟩ := hp; obtain ⟨s', hs', h2⟩ := hq
      refine ⟨s + s', V.add_mem hs hs', ?_⟩
      rw [map_add, map_add, h1, h2, Polynomial.derivative_add, map_add]; ring
    | monomial n c =>
      refine ⟨a^n * δ (algebraMap k K c), V.smul_mem (⟨a, haT⟩^n : algebraicClosure k K) (hk c), ?_⟩
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp; ring
  have hi : IsIntegral k a := ha.isIntegral
  obtain ⟨s, hs, h⟩ := key (minpoly k a)
  rw [minpoly.aeval, map_zero] at h
  have : CharZero k := (algebraMap k K).charZero_iff (algebraMap k K).injective |>.2 inferInstance
  have hne : Polynomial.aeval a (minpoly k a).derivative ≠ 0 :=
    (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval k a)
  have hT : Polynomial.aeval a (minpoly k a).derivative ∈ algebraicClosure k K :=
    by
    have : Polynomial.aeval a (minpoly k a).derivative
        = ((Polynomial.aeval (⟨a, haT⟩ : algebraicClosure k K) (minpoly k a).derivative : algebraicClosure k K) : K) :=
      Polynomial.aeval_algebraMap_apply K (⟨a, haT⟩ : algebraicClosure k K) _
    rw [this]; exact SetLike.coe_mem _
  have : δ a = -((⟨_, hT⟩ : algebraicClosure k K)⁻¹ • s) := by
    rw [Algebra.smul_def]
    show δ a = -((Polynomial.aeval a (minpoly k a).derivative)⁻¹ * s)
    field_simp; linear_combination -h
  rw [this]; exact V.neg_mem (V.smul_mem _ hs)
end der

variable {K : Type*} [Field K] [CharZero K]

/-- the elements that are algebraic over `ℚ(c, u)` -/
def Tcl (c u : K) : IntermediateField (IntermediateField.adjoin ℚ {c, u}) K :=
  algebraicClosure (IntermediateField.adjoin ℚ {c, u}) K

theorem Tcl_c (c u : K) : c ∈ Tcl c u :=
  (Tcl c u).algebraMap_mem ⟨c, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
theorem Tcl_u (c u : K) : u ∈ Tcl c u :=
  (Tcl c u).algebraMap_mem ⟨u, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

theorem derTcl (δ : Derivation ℤ K K) (c u : K) (V : Submodule (Tcl c u) K) (hc : δ c ∈ V) (hu : δ u ∈ V)
    {a : K} (ha : a ∈ Tcl c u) : δ a ∈ V := by
  refine derAlg (k := IntermediateField.adjoin ℚ {c, u}) δ V ?_ (mem_algebraicClosure_iff.1 ha)
  have inT : ∀ x ∈ IntermediateField.adjoin ℚ {c, u}, x ∈ Tcl c u := fun x hx => (Tcl c u).algebraMap_mem ⟨x, hx⟩
  rintro ⟨x, hx⟩
  show δ x ∈ V
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hc
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hu
  | algebraMap x =>
    have : δ (algebraMap ℚ K x) = 0 := by
      have h1 : algebraMap ℚ K x = (x.num : K) / (x.den : K) := by
        rw [eq_ratCast]; exact Rat.cast_def x
      have h2 : δ (x.num : K) = 0 := δ.map_intCast _
      have h3 : δ (x.den : K) = 0 := δ.map_natCast _
      rw [h1, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, h2, h3]; simp
    rw [this]; exact V.zero_mem
  | add x y hx hy h1 h2 => rw [map_add]; exact V.add_mem h1 h2
  | inv x hx h1 =>
    rw [Derivation.leibniz_inv]
    have := V.smul_mem (-(⟨x, inT x hx⟩⁻¹)^2 : Tcl c u) h1
    exact this
  | mul x y hx hy h1 h2 =>
    rw [Derivation.leibniz]
    exact V.add_mem (V.smul_mem (⟨x, inT x hx⟩ : Tcl c u) h2) (V.smul_mem (⟨y, inT y hy⟩ : Tcl c u) h1)

variable {D E : Derivation ℤ K K} {k1 k2 k3 s1 s2 s3 L c2 c3 : K}

theorem stationary (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) (h1 : D k1 = 0) (h2 : D k2 = 0) (h3 : D k3 = 0) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have a2 := S.comm k2
  rw [h2, map_zero, S.ek2, Derivation.leibniz, map_sub, h1, h2, S.dc2] at a2
  have a3 := S.comm k3
  rw [h3, map_zero, S.ek3, Derivation.leibniz, map_sub, h1, h3, S.dc3] at a3
  simp only [smul_eq_mul] at a2 a3
  have hc2 : c2 = 0 := mul_left_cancel₀ (mul_ne_zero S.k12 S.k12) (by linear_combination a2)
  have hc3 : c3 = 0 := mul_left_cancel₀ (mul_ne_zero S.k13 S.k13) (by linear_combination a3)
  have a1 := S.comm k1
  rw [h1, map_zero, S.dX] at a1
  have hY : E s1 = -2 * k1 * E k1 := by linear_combination -a1
  have r := S.r0
  have e2 := S.dk2; have e3 := S.dk3
  rw [h2] at e2; rw [h3] at e3
  rw [hY, hc2, hc3] at r
  have r' : (E k1) * (2*k1 + k2 + k3) = 0 := mul_left_cancel₀ S.k23 (by linear_combination -r + (E k1) * (e2 - e3))
  have hX : E k1 = 0 := by
    rcases mul_eq_zero.1 r' with h | h
    · exact h
    · have := congrArg E h
      rw [map_add, map_add, Derivation.leibniz, S.ek2, S.ek3, hc2, hc3, map_zero] at this
      have e : E (2:K) = 0 := by exact_mod_cast E.map_natCast 2
      rw [e] at this; simp at this; exact this
  exact ⟨hX, by rw [hY, hX, mul_zero], hc2, hc3⟩

theorem curveCase (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) (n1 : k1 ≠ 0) (n2 : k2 ≠ 0) (n3 : k3 ≠ 0) (τ : K)
    (h1 : E k1 = τ * D k1) (h2 : E k2 = τ * D k2) (h3 : E k3 = τ * D k3)
    (g1 : E s1 = τ * D s1) (g2 : E s2 = τ * D s2) (g3 : E s3 = τ * D s3) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  by_cases t0 : τ = 0
  · refine ⟨by rw [h1, t0, zero_mul], by rw [g1, t0, zero_mul], ?_, ?_⟩
    · have := S.ek2; rw [h2, t0, zero_mul] at this; exact (mul_eq_zero.1 this.symm).resolve_left S.k12
    · have := S.ek3; rw [h3, t0, zero_mul] at this; exact (mul_eq_zero.1 this.symm).resolve_left S.k13
  by_cases hst : D k1 = 0 ∧ D k2 = 0 ∧ D k3 = 0
  · exact stationary S hst.1 hst.2.1 hst.2.2
  -- the derivative of τ
  have aux : ∀ k s : K, D k = -k^2 - s + L → E k = τ * D k → E s = τ * D s → D k ≠ 0 → D τ = -k1 * τ := by
    intro k s dk ek es hk
    have h := S.comm k
    have e1 : E (D k) = τ * D (D k) := by
      have a := congrArg E dk; have b := congrArg D dk
      simp only [map_add, map_sub, map_neg, Derivation.leibniz_pow, S.eL, S.dL, smul_eq_mul, nsmul_eq_mul, ek, es] at a b
      rw [a, b]; ring
    rw [e1, ek, Derivation.leibniz] at h
    simp only [smul_eq_mul] at h
    exact mul_left_cancel₀ hk (by linear_combination h)
  have dτ : D τ = -k1 * τ := by
    by_cases h1' : D k1 = 0
    · by_cases h2' : D k2 = 0
      · exact aux k3 s3 S.dk3 h3 g3 (fun h => hst ⟨h1', h2', h⟩)
      · exact aux k2 s2 S.dk2 h2 g2 h2'
    · exact aux k1 s1 S.dk1 h1 g1 h1'
  set p := c2 / τ with hp
  set q := c3 / τ with hq
  have cp : c2 = p * τ := by rw [hp]; field_simp
  have cq : c3 = q * τ := by rw [hq]; field_simp
  have Dk2 : D k2 = p * (k1 - k2) := mul_left_cancel₀ t0 (by rw [← h2, S.ek2, cp]; ring)
  have Dk3 : D k3 = q * (k1 - k3) := mul_left_cancel₀ t0 (by rw [← h3, S.ek3, cq]; ring)
  have Dp : D p = p * (k1 - k2) := by
    have := congrArg D cp; rw [S.dc2, Derivation.leibniz, dτ, cp] at this
    simp only [smul_eq_mul] at this
    exact mul_left_cancel₀ t0 (by linear_combination -this)
  have Dq : D q = q * (k1 - k3) := by
    have := congrArg D cq; rw [S.dc3, Derivation.leibniz, dτ, cq] at this
    simp only [smul_eq_mul] at this
    exact mul_left_cancel₀ t0 (by linear_combination -this)
  have hs1 : s1 = L - k1^2 - D k1 := by linear_combination S.dk1
  have hs2 : s2 = L - k2^2 - p * (k1-k2) := by linear_combination S.dk2 - Dk2
  have hs3 : s3 = L - k3^2 - q * (k1-k3) := by linear_combination S.dk3 - Dk3
  have Ds2 : D s2 = -2*k2*(p*(k1-k2)) - (p*(D k1 - p*(k1-k2)) + (k1-k2)*(p*(k1-k2))) := by
    have := congrArg D hs2
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, S.dL, Dk2, Dp] at this
    rw [this]; push_cast; ring
  have Ds3 : D s3 = -2*k3*(q*(k1-k3)) - (q*(D k1 - q*(k1-k3)) + (k1-k3)*(q*(k1-k3))) := by
    have := congrArg D hs3
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, S.dL, Dk3, Dq] at this
    rw [this]; push_cast; ring
  have E2 := S.ds2; have E3 := S.ds3
  rw [Ds2, hs1, hs2, hs3] at E2; rw [Ds3, hs1, hs2, hs3] at E3
  have hyp : Curve.Hyp D k1 p q (k2 - p) (k3 - q) (D k1) (3*L) := by
    refine ⟨rfl, by rw [Dp]; ring, by rw [Dq]; ring, by rw [map_sub, Dk2, Dp]; ring, by rw [map_sub, Dk3, Dq]; ring, by rw [Derivation.leibniz, S.dL, show D (3:K) = 0 by exact_mod_cast D.map_natCast 3]; simp,
      ?_, ?_, n1, by rwa [add_sub_cancel], by rwa [add_sub_cancel], ?_, ?_, ?_, ?_⟩
    · linear_combination E2
    · linear_combination E3
    · have := S.k23; intro h; apply this; linear_combination h
    · have := S.k12; intro h; apply this; linear_combination h
    · have := S.k13; intro h; apply this; linear_combination h
    · intro h; apply S.s23; rw [hs2, hs3]; linear_combination -h
  obtain ⟨p0, q0⟩ := Curve.empty _ _ _ _ _ _ _ _ hyp
  have hc2 : c2 = 0 := by rw [cp, p0, zero_mul]
  have hc3 : c3 = 0 := by rw [cq, q0, zero_mul]
  rw [p0] at E2 Dk2 hs2; rw [q0] at E2 E3 Dk3 hs3; rw [p0] at E3
  rw [zero_mul] at Dk2 Dk3
  exfalso
  have hn : D k1 ≠ 0 := fun h => hst ⟨h, Dk2, Dk3⟩
  have ne23 := S.k23
  have A : 2 * s1 = 2 * (k2+k3) * k1 + (k2^2 + k2*k3 + k3^2 - L) := by
    refine mul_left_cancel₀ S.k23 ?_
    rw [hs1]; linear_combination E2 - E3
  have B : D s1 = (k2+k3) * D k1 := by
    have := congrArg D A
    have e : D (2:K) = 0 := by exact_mod_cast D.map_natCast 2
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, S.dL, Dk2, Dk3, e]
      at this
    refine mul_left_cancel₀ (two_ne_zero (α := K)) ?_
    linear_combination this
  have M : k1 * (k2^2 + k2*k3 + k3^2 - L + 2*s2 + 2*s3) + 2*(k2*k3*(k2+k3)) = 0 := by
    have h := S.ds1
    rw [B] at h
    have h' : D k1 = L - k1^2 - s1 := by linear_combination hs1
    rw [h'] at h
    linear_combination -k1 * A + 2 * h + 2*k3*hs2 + 2*k2*hs3
  have M' : D k1 * (k2^2 + k2*k3 + k3^2 - L + 2*s2 + 2*s3) = 0 := by
    have Es2 : D s2 = 0 := by rw [hs2]; simp [Derivation.leibniz_pow, S.dL, Dk2]
    have Es3 : D s3 = 0 := by rw [hs3]; simp [Derivation.leibniz_pow, S.dL, Dk3]
    have := congrArg D M
    have e : D (2:K) = 0 := by exact_mod_cast D.map_natCast 2
    simp only [map_add, map_sub, map_zero, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, S.dL,
      Dk2, Dk3, e, Es2, Es3] at this
    linear_combination this
  rw [(mul_eq_zero.1 M').resolve_left hn, mul_zero, zero_add] at M
  have hde : k2 + k3 = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 M).resolve_left two_ne_zero)).resolve_left (mul_ne_zero n2 n3)
  exact S.s23 (by rw [hs2, hs3]; linear_combination (k3-k2) * hde)

/-- all states algebraic over one parameter `u` (and a constant `c`), up to the scale `h`: no gradient -/
theorem oneParam (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) (n1 : k1 ≠ 0) (n2 : k2 ≠ 0) (n3 : k3 ≠ 0)
    {H b q B G m : K} (N : NF k1 k2 k3 s1 s2 s3 H b q B G m) (c u h : K) (Dc : D c = 0) (Ec : E c = 0) (h0 : h ≠ 0)
    (aH : H/h ∈ Tcl c u) (ab : b/h ∈ Tcl c u) (aR : (q^2/3)/h^2 ∈ Tcl c u) (aB : B/h ∈ Tcl c u) (aG : G ∈ Tcl c u)
    (am : m/h^2 ∈ Tcl c u) (aL : L/h^2 ∈ Tcl c u) : E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have hq0 : q ≠ 0 := by
    intro h; apply S.k23; rw [N.hk2, N.hk3, h]; ring
  by_cases hL : L = 0
  · subst hL
    -- `L = 0`: a derivation that kills `c`, `u` scales the state
    have scale : ∀ Δ : Derivation ℤ K K, Δ c = 0 → Δ u = 0 → ∃ σ, Δ k1 = σ * k1 ∧ Δ k2 = σ * k2 ∧ Δ k3 = σ * k3 ∧
        Δ s1 = 2 * σ * s1 ∧ Δ s2 = 2 * σ * s2 ∧ Δ s3 = 2 * σ * s3 := by
      intro Δ hc hu
      have e2 : Δ (2:K) = 0 := by exact_mod_cast Δ.map_natCast 2
      have T : ∀ {a : K}, a ∈ Tcl c u → Δ a = 0 := fun ha => by
        have := derTcl Δ c u ⊥ (by simp [hc]) (by simp [hu]) ha
        simpa using this
      refine ⟨Δ h / h, ?_⟩
      set σ := Δ h / h with hσ
      have hh : Δ h = σ * h := by rw [hσ]; field_simp
      have sc1 : ∀ {a : K}, a/h ∈ Tcl c u → Δ a = σ * a := by
        intro a ha
        have a' : a = (a/h) * h := by field_simp
        have := congrArg Δ a'
        rw [Derivation.leibniz, T ha, hh] at this
        simp only [smul_eq_mul] at this
        rw [this]; field_simp; try ring
      have sc2 : ∀ {a : K}, a/h^2 ∈ Tcl c u → Δ a = 2 * σ * a := by
        intro a ha
        have a' : a = (a/h^2) * (h*h) := by field_simp
        have := congrArg Δ a'
        rw [Derivation.leibniz, T ha, Derivation.leibniz, hh] at this
        simp only [smul_eq_mul] at this
        rw [this]; field_simp; try ring
      have hH := sc1 aH; have hb := sc1 ab; have hB := sc1 aB
      have hm := sc2 am; have hR := sc2 aR; have hG := T aG
      have hq : Δ q = σ * q := by
        have a : q*q = 3 * (q^2/3) := by ring
        have b := congrArg Δ a
        have e3 : Δ (3:K) = 0 := by exact_mod_cast Δ.map_natCast 3
        rw [Derivation.leibniz, Derivation.leibniz, hR, e3] at b
        simp only [smul_eq_mul] at b
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hq0) (by linear_combination b)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [N.hk1]; simp only [map_add, Derivation.leibniz, smul_eq_mul, hH, hb, e2]; ring
      · rw [N.hk2]; simp only [map_add, map_sub, hH, hb, hq]; ring
      · rw [N.hk3]; simp only [map_sub, hH, hb, hq]; ring
      · have e : s1 = m + 2*(b*B) + G * (2*(b*b) - 2*(q^2/3)) := by rw [N.hs1]; ring
        rw [e]; simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, hm, hb, hB, hG, hR, e2]; ring
      · have e : s2 = m + (q-b)*B + G * ((q-b)*(q-b) - 2*(b*b) - 2*(q^2/3)) := by rw [N.hs2]; ring
        rw [e]; simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, hm, hb, hB, hG, hR, hq, e2]; ring
      · have e : s3 = m + (-q-b)*B + G * ((q+b)*(q+b) - 2*(b*b) - 2*(q^2/3)) := by rw [N.hs3]; ring
        rw [e]; simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hm, hb, hB, hG, hR, hq, e2]; ring
    by_cases hu : D u = 0
    · obtain ⟨g, a1, a2, a3, a4, a5, a6⟩ := scale D Dc hu
      exact fixedPoint S n1 g a1 a2 a3 a4 a5 a6
    · obtain ⟨σ, a1, a2, a3, a4, a5, a6⟩ := scale (E - (E u / D u) • D) (by simp [Dc, Ec]) (by simp [hu])
      have t : ∀ a r, (E - (E u / D u) • D) a = r → E a = (E u / D u) * D a + r := fun a r ha => by
        rw [← ha]; simp
      exact curve0 S n1 _ σ (t _ _ a1) (t _ _ a2) (t _ _ a3) (t _ _ a4) (t _ _ a5) (t _ _ a6)
  -- a derivation that kills `c`, `u`, `L` kills the state
  have kill : ∀ Δ : Derivation ℤ K K, Δ c = 0 → Δ u = 0 → Δ L = 0 →
      Δ k1 = 0 ∧ Δ k2 = 0 ∧ Δ k3 = 0 ∧ Δ s1 = 0 ∧ Δ s2 = 0 ∧ Δ s3 = 0 := by
    intro Δ hc hu hl
    have e2 : Δ (2:K) = 0 := by exact_mod_cast Δ.map_natCast 2
    have e3 : Δ (3:K) = 0 := by exact_mod_cast Δ.map_natCast 3
    have T : ∀ {a : K}, a ∈ Tcl c u → Δ a = 0 := fun ha => by
      have := derTcl Δ c u ⊥ (by simp [hc]) (by simp [hu]) ha
      simpa using this
    have hh : Δ h = 0 := by
      have a : L = (L/h^2) * h^2 := by field_simp
      have b := congrArg Δ a
      rw [hl, Derivation.leibniz, T aL, Derivation.leibniz_pow] at b
      simp at b
      rcases b with h | h
      · exact absurd h (by simp [hL, h0])
      · tauto
    have sc : ∀ {a : K} (n : ℕ), a/h^n ∈ Tcl c u → Δ a = 0 := by
      intro a n ha
      have a' : a = (a/h^n) * h^n := by field_simp
      rw [a', Derivation.leibniz, T ha, Derivation.leibniz_pow, hh]; simp
    have hH := sc 1 (by rwa [pow_one]); have hb := sc 1 (by rwa [pow_one])
    have hH : Δ H = 0 := sc 1 (by rwa [pow_one])
    have hb : Δ b = 0 := sc 1 (by rwa [pow_one])
    have hB : Δ B = 0 := sc 1 (by rwa [pow_one])
    have hm : Δ m = 0 := sc 2 am
    have hR : Δ (q^2/3) = 0 := sc 2 aR
    have hG : Δ G = 0 := T aG
    have hq0 : q ≠ 0 := by
      intro h; apply S.k23; rw [N.hk2, N.hk3, h]; ring
    have hq : Δ q = 0 := by
      have a : q^2 = 3 * (q^2/3) := by ring
      have b := congrArg Δ a
      rw [Derivation.leibniz, hR, e3, Derivation.leibniz_pow] at b
      simp at b
      tauto
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [N.hk1]; simp [hH, hb, e2]
    · rw [N.hk2]; simp [hH, hb, hq]
    · rw [N.hk3]; simp [hH, hb, hq]
    · rw [N.hs1, mul_div_assoc]; simp [hb, hB, hm, hG, hR, e2]
    · rw [N.hs2, mul_div_assoc]; simp [hb, hB, hm, hG, hR, hq, e2]
    · rw [N.hs3, mul_div_assoc]; simp [hb, hB, hm, hG, hR, hq, e2]
  by_cases hu : D u = 0
  · obtain ⟨a1, a2, a3, -⟩ := kill D Dc hu S.dL
    exact stationary S a1 a2 a3
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := kill (E - (E u / D u) • D) (by simp [Dc, Ec]) (by simp [hu]) (by simp [S.dL, S.eL])
    have t : ∀ a, (E - (E u / D u) • D) a = 0 → E a = (E u / D u) * D a := fun a ha => by
      simpa [sub_eq_zero] using ha
    exact curveCase S n1 n2 n3 _ (t _ a1) (t _ a2) (t _ a3) (t _ a4) (t _ a5) (t _ a6)

end Silent
