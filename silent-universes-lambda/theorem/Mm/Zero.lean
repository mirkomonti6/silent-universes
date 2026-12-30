import Mm.Smooth
/-! # One vanishing expansion eigenvalue, the vacuum, and the case `Λ ≤ 0` -/
namespace Silent
open scoped ContDiff Topology
variable {A : Fin 3 → Pt → ℝ} {U : Set Pt} {μ : Pt → ℝ} {Λ : ℝ}

namespace SilentDust

theorem mono (S : SilentDust A U μ Λ) {V : Set Pt} (hV : IsOpen V) (h : V ⊆ U) : SilentDust A V μ Λ where
  isOpen := hV
  smooth a := (S.smooth a).mono h
  pos a p hp := S.pos a p (h hp)
  silent a b ab p hp := S.silent a b ab p (h hp)
  r00 p hp := S.r00 p (h hp)
  r11 p hp := S.r11 p (h hp)
  r22 p hp := S.r22 p (h hp)
  r33 p hp := S.r33 p (h hp)

theorem dist {p : Pt} (hI : TypeI A p) : ∀ i j : Fin 3, i ≠ j → acf A i p ≠ acf A j p := by
  obtain ⟨h1, h2, h3⟩ := hI
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact Ne.symm (by assumption)

/-- the relations in the ring when `k_a = 0` -/
theorem zero_ring (S : SilentDust A U μ Λ) {a b d : Fin 3} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (hk : ∀ p ∈ U, kf A a p = 0) (hI : ∀ p ∈ U, TypeI A p) :
    ∀ p ∈ U, acf A a p = 0 ∧ kf A b p * acf A d p + kf A d p * acf A b p = 0 ∧ acf A b p * acf A d p
      + kf A b p * kf A d p * Λ = 0 := by
  have Y := S.dust.sys ab ad bd
  beta_reduce at Y
  rw [S.kR, S.kR, S.kR, S.aR, S.aR, S.aR] at Y
  set l : Sm U := algebraMap ℝ (Sm U) (Λ/3)
  set k1 := rs (kf A a) (S.sk a); set k2 := rs (kf A b) (S.sk b); set k3 := rs (kf A d) (S.sk d)
  set x1 := rs (acf A a) (S.sa a); set x2 := rs (acf A b) (S.sa b); set x3 := rs (acf A d) (S.sa d)
  have k0 : k1 = 0 := by ext p; exact hk p p.2
  have h0 : x1 = 0 := by
    have := Y.dk1; rw [k0, map_zero] at this; linear_combination -this
  have dl : S.T l = 0 := Y.dL
  have h1 : k2 * x3 + k3 * x2 = 0 := by
    have := Y.ds1; rw [h0, k0, sub_zero, dl] at this; linear_combination this
  have t2 := Y.ds2
  rw [map_sub, dl, zero_sub, neg_eq_iff_eq_neg] at t2
  have t3 := Y.ds3
  rw [map_sub, dl, zero_sub, neg_eq_iff_eq_neg] at t3
  have h2 := congrArg S.T h1
  simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, t2, t3, Y.dk2, Y.dk3] at h2
  rw [h0, k0] at h2
  have h3 : 2 * (x2 * x3 + k2 * k3 * (3 * l)) = 0 := by linear_combination h2 + 2 * (k2 + k3) * h1
  intro p hp
  have e0 := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) h0
  have e1 := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) h1
  have e3 := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) h3
  have e3' : 2 * (acf A b p * acf A d p + kf A b p * kf A d p * (3 * (Λ/3))) = 0 := e3
  exact ⟨e0, e1, by linear_combination e3'/2⟩

/-- **One vanishing eigenvalue.** If `k_a = 0` on the open set `U`, of type I, then `Λ = w²` and
`A_b'' = -w A_b'`, `A_d'' = w A_d'`; the other two eigenvalues do not vanish. -/
theorem zero_case (S : SilentDust A U μ Λ) {a b d : Fin 3} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (hk : ∀ p ∈ U, kf A a p = 0) (hI : ∀ p ∈ U, TypeI A p) {p : Pt} (hp : p ∈ U) :
    kf A b p ≠ 0 ∧ kf A d p ≠ 0 ∧ acf A a p = 0 ∧
      ∃ w, w^2 = Λ ∧ w ≠ 0 ∧ acf A b p = -w * kf A b p ∧ acf A d p = w * kf A d p := by
  obtain ⟨h0, h1, h2⟩ := S.zero_ring ab ad bd hk hI p hp
  have D := dist (hI p hp)
  have xb : acf A b p ≠ 0 := by rw [← h0]; exact D b a ab.symm
  have xd : acf A d p ≠ 0 := by rw [← h0]; exact D d a ad.symm
  have kd : kf A d p ≠ 0 := by
    intro h; rw [h] at h2; exact mul_ne_zero xb xd (by linear_combination h2)
  have kb : kf A b p ≠ 0 := by
    intro h; rw [h] at h2; exact mul_ne_zero xb xd (by linear_combination h2)
  obtain ⟨w, hw⟩ : ∃ w, acf A d p = w * kf A d p := ⟨acf A d p / kf A d p, by field_simp⟩
  have w1 : acf A b p = -w * kf A b p := by
    refine mul_left_cancel₀ kd ?_
    rw [hw] at h1; linear_combination h1
  refine ⟨kb, kd, h0, w, ?_, by rintro rfl; exact xd (by rw [hw, zero_mul]), w1, hw⟩
  refine mul_left_cancel₀ (mul_ne_zero kb kd) ?_
  rw [w1, hw] at h2; linear_combination -h2

theorem zero_pos (S : SilentDust A U μ Λ) {a : Fin 3} (hk : ∀ p ∈ U, kf A a p = 0) (hI : ∀ p ∈ U, TypeI A p)
    {p : Pt} (hp : p ∈ U) : 0 < Λ := by
  have other : ∀ a : Fin 3, ∃ b d, a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide
  obtain ⟨b, d, ab, ad, bd⟩ := other a
  obtain ⟨-, -, -, w, hw, hw0, -⟩ := S.zero_case ab ad bd hk hI hp
  rw [← hw]; positivity

/-- **Vacuum.** Without matter no eigenvalue vanishes on an open set. -/
theorem vacuum_zero (S : SilentDust A U μ Λ) (hμ : ∀ p ∈ U, μ p = 0) {a : Fin 3} (hk : ∀ p ∈ U, kf A a p = 0)
    (hI : ∀ p ∈ U, TypeI A p) {p : Pt} (hp : p ∈ U) : False := by
  have other : ∀ a : Fin 3, ∃ b d, a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide
  obtain ⟨b, d, ab, ad, bd⟩ := other a
  have hΛ := S.zero_pos hk hI hp
  have Z := fun q hq => S.zero_case ab ad bd hk hI (p := q) hq
  -- the sum of the tidal eigenvalues
  have sum : ∀ q ∈ U, acf A b q + acf A d q = Λ := by
    intro q hq
    have h := S.r00 q hq
    have ha := (Z q hq).2.2.1
    rw [hμ q hq] at h
    have : acf A 0 q + acf A 1 q + acf A 2 q = acf A a q + acf A b q + acf A d q := by
      fin_cases a <;> fin_cases b <;> fin_cases d <;> first
        | exact absurd rfl ab | exact absurd rfl ad | exact absurd rfl bd 
        | rfl | exact (by intros; ring : ∀ x y z : ℝ, x+y+z = x+z+y) _ _ _ | exact (by intros; ring : ∀ x y z : ℝ, x+y+z = y+x+z) _ _ _
        | exact (by intros; ring : ∀ x y z : ℝ, x+y+z = y+z+x) _ _ _ | exact (by intros; ring : ∀ x y z : ℝ, x+y+z = z+x+y) _ _ _
        | exact (by intros; ring : ∀ x y z : ℝ, x+y+z = z+y+x) _ _ _
    linear_combination -h - this - ha
  have k0 : kk' S.T S.AR S.IR a = 0 := by rw [S.kR]; ext q; exact hk q q.2
  have x0 : ac S.T S.AR S.IR a = 0 := by rw [S.aR]; ext q; exact (Z q q.2).2.2.1
  -- `A_a` does not depend on `x_b`, `x_d`
  have cz : ∀ i, i ≠ a → cc' S.X S.AR S.IR i a = 0 := by
    intro i hi
    have h := S.dust.ek hi
    rw [k0, map_zero, sub_zero] at h
    have kin : ∀ q ∈ U, kf A i q ≠ 0 := by
      intro q hq
      obtain ⟨h1, h2, -⟩ := Z q hq
      have : ∀ a b d i : Fin 3, a ≠ b → a ≠ d → b ≠ d → i ≠ a → i = b ∨ i = d := by decide
      rcases this a b d i ab ad bd hi with r | r <;> rw [r] <;> assumption
    ext q
    have h' := congrArg (fun g : Sm U => g.1 q) h
    rw [S.kR] at h'
    have h'' : 0 = kf A i q * (cc' S.X S.AR S.IR i a).1 q := h'
    exact (mul_eq_zero.1 h''.symm).resolve_left (kin q q.2)
  set l : Sm U := algebraMap ℝ (Sm U) (Λ/3)
  set x2 := ac S.T S.AR S.IR b; set x3 := ac S.T S.AR S.IR d
  set c2 := cc' S.X S.AR S.IR a b with hc2; set c3 := cc' S.X S.AR S.IR a d with hc3
  have sR : x2 + x3 = 3 * l := by
    rw [show x2 = _ from S.aR b, show x3 = _ from S.aR d]; ext q
    show acf A b q + acf A d q = 3 * (Λ/3); rw [sum q q.2]; ring
  set Ea := ev' S.X S.IR a
  have eb : Ea x2 = -x2 * c2 := by
    have h := S.dust.es ab
    beta_reduce at h
    rw [map_sub, S.dust.eL, x0] at h; linear_combination -h
  have ed : Ea x3 = -x3 * c3 := by
    have h := S.dust.es ad
    beta_reduce at h
    rw [map_sub, S.dust.eL, x0] at h; linear_combination -h
  have r1 : x2 * c2 + x3 * c3 = 0 := by
    have h := congrArg Ea sR
    have e3 : Ea (3 : Sm U) = 0 := by exact_mod_cast Ea.map_natCast 3
    rw [map_add, eb, ed, Derivation.leibniz, S.dust.eL, e3] at h
    simp only [smul_zero, add_zero] at h; linear_combination -h
  have g2 : Ea c2 = -c2^2 - 3*l + x2 := by
    have h := S.dust.gauss d a b ad.symm bd.symm ab
    rw [KK, kap, k0, x0, cz b ab.symm, cz d ad.symm, map_zero] at h
    linear_combination -h
  have g3 : Ea c3 = -c3^2 - 3*l + x3 := by
    have h := S.dust.gauss b a d ab.symm bd ad
    rw [KK, kap, k0, x0, cz b ab.symm, cz d ad.symm, map_zero] at h
    linear_combination -h
  have r2 := congrArg Ea r1
  simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, eb, ed, g2, g3] at r2
  have r3 : 2 * (x2 * c2^2 + x3 * c3^2 + x2 * x3) = 0 := by linear_combination -r2 + (x2 + x3) * sR
  have p1 : acf A b p * c2.1 ⟨p, hp⟩ + acf A d p * c3.1 ⟨p, hp⟩ = 0 := by
    have h := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) r1
    rw [show x2 = _ from S.aR b, show x3 = _ from S.aR d] at h; exact h
  have p3 : 2 * (acf A b p * c2.1 ⟨p, hp⟩^2 + acf A d p * c3.1 ⟨p, hp⟩^2 + acf A b p * acf A d p) = 0 := by
    have h := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) r3
    rw [show x2 = _ from S.aR b, show x3 = _ from S.aR d] at h; exact h
  have ps := sum p hp
  have D := dist (hI p hp)
  have h0 := (Z p hp).2.2.1
  have xb : acf A b p ≠ 0 := by rw [← h0]; exact D b a ab.symm
  have xd : acf A d p ≠ 0 := by rw [← h0]; exact D d a ad.symm
  generalize acf A b p = x at *; generalize acf A d p = y at *
  generalize c2.1 ⟨p, hp⟩ = u at *; generalize c3.1 ⟨p, hp⟩ = v at *
  have : (x*u)^2 * Λ + (x*y)^2 = 0 := by
    rw [← ps]; linear_combination x*y/2 * p3 + (x*x*u - x*y*v) * p1 
  have h1 : 0 < (x*y)^2 := by positivity
  have h2 : 0 ≤ (x*u)^2 * Λ := by positivity
  linarith

/-- **Alternative.** At a point of type I with a gradient, one eigenvalue vanishes on open sets as near as we like. -/
theorem alternative (S : SilentDust A U μ Λ) {p : Pt} (hp : p ∈ U) (hI : TypeI A p)
    (hN : ¬ NoGradient A p) : ∀ V ∈ 𝓝 p, ∃ W ⊆ V ∩ U, IsOpen W ∧ W.Nonempty ∧ (∀ q ∈ W, TypeI A q) ∧
      ∃ a, ∀ q ∈ W, kf A a q = 0 := by
  intro V hV
  have cont : ∀ f : Pt → ℝ, ContDiffOn ℝ ∞ f U → ContinuousAt f p := fun f hf =>
    hf.continuousOn.continuousAt (S.isOpen.mem_nhds hp)
  have ne0 : ∀ f : Pt → ℝ, ContDiffOn ℝ ∞ f U → f p ≠ 0 → ∀ᶠ q in 𝓝 p, f q ≠ 0 := fun f hf h =>
    (cont f hf).eventually_ne h
  have eN : ∀ᶠ q in 𝓝 p, ¬ NoGradient A q := by
    simp only [NoGradient, not_and_or, not_forall] at hN
    rcases hN with ⟨a, b, ab, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩
    · filter_upwards [ne0 _ (pd_smooth S.isOpen (S.smooth b) a.succ) h] with q hq hN
      exact hq (hN.1 a b ab)
    · filter_upwards [ne0 _ (pd_smooth S.isOpen (S.sk b) a.succ) h] with q hq hN
      exact hq (hN.2.1 a b)
    · filter_upwards [ne0 _ (pd_smooth S.isOpen (S.sa b) a.succ) h] with q hq hN
      exact hq (hN.2.2 a b)
  have eT : ∀ᶠ q in 𝓝 p, TypeI A q := by
    have h := fun i j => (S.sa i).sub (S.sa j)
    filter_upwards [ne0 _ (h 0 1) (sub_ne_zero.2 hI.1), ne0 _ (h 0 2) (sub_ne_zero.2 hI.2.1),
      ne0 _ (h 1 2) (sub_ne_zero.2 hI.2.2)] with q h1 h2 h3
    exact ⟨sub_ne_zero.1 h1, sub_ne_zero.1 h2, sub_ne_zero.1 h3⟩
  obtain ⟨W, hW, oW, pW⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hV (S.isOpen.mem_nhds hp))
    (Filter.inter_mem eN eT))
  have kz : ∀ q ∈ W, kf A 0 q = 0 ∨ kf A 1 q = 0 ∨ kf A 2 q = 0 := by
    intro q hq
    by_contra h
    push_neg at h
    refine (hW hq).2.1 (S.no_gradient (hW hq).1.2 (hW hq).2.2 ?_)
    intro a; fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have op : ∀ (a : Fin 3) (V' : Set Pt), IsOpen V' → V' ⊆ W → IsOpen (V' ∩ {q | kf A a q ≠ 0}) := fun a V' h1 h2 =>
    ((S.sk a).continuousOn.mono fun q hq => (hW (h2 hq)).1.2).isOpen_inter_preimage h1 isOpen_ne
  have fin : ∀ (V' : Set Pt), IsOpen V' → V' ⊆ W → V'.Nonempty → ∀ a, (∀ q ∈ V', kf A a q = 0) →
      ∃ W ⊆ V ∩ U, IsOpen W ∧ W.Nonempty ∧ (∀ q ∈ W, TypeI A q) ∧ ∃ a, ∀ q ∈ W, kf A a q = 0 :=
    fun V' h1 h2 h3 a h => ⟨V', fun q hq => (hW (h2 hq)).1, h1, h3, fun q hq => (hW (h2 hq)).2.2, a, h⟩
  by_cases h0 : ∀ q ∈ W, kf A 0 q = 0
  · exact fin W oW subset_rfl ⟨p, pW⟩ 0 h0
  push_neg at h0
  obtain ⟨q0, hq0, n0⟩ := h0
  have o1 := op 0 W oW subset_rfl
  by_cases h1 : ∀ q ∈ W ∩ {q | kf A 0 q ≠ 0}, kf A 1 q = 0
  · exact fin _ o1 Set.inter_subset_left ⟨q0, hq0, n0⟩ 1 h1
  push_neg at h1
  obtain ⟨q1, hq1, n1⟩ := h1
  refine fin _ (op 1 _ o1 Set.inter_subset_left) (Set.inter_subset_left.trans Set.inter_subset_left) ⟨q1, hq1, n1⟩ 2 ?_
  rintro q ⟨⟨h1, h2⟩, h3⟩
  exact ((kz q h1).resolve_left h2).resolve_left h3

/-- **Cosmological constant zero or negative**: no gradient at any point of type I. For `Λ = 0` this is the conjecture
of 1997 on silent universes. -/
theorem nonpositive (S : SilentDust A U μ Λ) (hΛ : Λ ≤ 0) {p : Pt} (hp : p ∈ U) (hI : TypeI A p) : NoGradient A p := by
  by_contra hN
  obtain ⟨W, hW, oW, ⟨q, hq⟩, hT, a, ha⟩ := S.alternative hp hI hN Set.univ Filter.univ_mem
  exact absurd ((S.mono oW fun q hq => (hW hq).2).zero_pos ha hT hq) (not_lt.2 hΛ)

/-- **Vacuum**, with any cosmological constant: no gradient at any point of type I. -/
theorem vacuum (S : SilentDust A U μ Λ) (hμ : ∀ p ∈ U, μ p = 0) {p : Pt} (hp : p ∈ U)
    (hI : TypeI A p) : NoGradient A p := by
  by_contra hN
  obtain ⟨W, hW, oW, ⟨q, hq⟩, hT, a, ha⟩ := S.alternative hp hI hN Set.univ Filter.univ_mem
  exact (S.mono oW fun q hq => (hW hq).2).vacuum_zero (fun q hq => hμ q (hW hq).2) ha hT hq
end SilentDust
end Silent
