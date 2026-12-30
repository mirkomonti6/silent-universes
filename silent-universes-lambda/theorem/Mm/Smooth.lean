import Mm.Main
import Mm.Fun
/-! # The theorem for smooth functions

The space-time is an open set `U` of `ℝ⁴` with coordinates `t, x₁, x₂, x₃` and metric `-dt² + Σ A_a² dx_a²`.
Every silent dust universe of Petrov type I has such coordinates near every point (not proved here). -/
namespace Silent
open scoped ContDiff

section defs
variable (A : Fin 3 → Pt → ℝ)
/-- eigenvalue of the expansion tensor -/
noncomputable def kf (a : Fin 3) (p : Pt) : ℝ := pd 0 (A a) p / A a p
/-- `A_a''/A_a`; `-acf A a` is the component `R_{0a0a}` of the curvature in the orthonormal frame -/
noncomputable def acf (a : Fin 3) (p : Pt) : ℝ := pd 0 (pd 0 (A a)) p / A a p
/-- `e_a (ln A_b)`, with `e_a = (1/A_a) ∂_a` -/
noncomputable def cf (a b : Fin 3) (p : Pt) : ℝ := pd a.succ (A b) p / (A a p * A b p)
/-- component `R_{bcbc}` of the curvature: sectional curvature of the slices plus `k_b k_c` -/
noncomputable def Kf (a b c : Fin 3) (p : Pt) : ℝ :=
  -(pd b.succ (cf A b c) p / A b p + cf A b c p ^ 2 + pd c.succ (cf A c b) p / A c p + cf A c b p ^ 2
    + cf A a b p * cf A a c p) + kf A b p * kf A c p

/-- The metric is a silent solution of the Einstein equations with dust of density `μ` (zero is allowed) and
cosmological constant `Λ`. -/
structure SilentDust (U : Set Pt) (μ : Pt → ℝ) (Λ : ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ∀ a, ContDiffOn ℝ ∞ (A a) U
  pos : ∀ a, ∀ p ∈ U, 0 < A a p
  /-- the components `R_{0bab}` of the curvature are zero -/
  silent : ∀ a b : Fin 3, a ≠ b → ∀ p ∈ U, pd a.succ (pd 0 (A b)) p = kf A a p * pd a.succ (A b) p
  /-- `R_{00} = μ/2 - Λ` -/
  r00 : ∀ p ∈ U, -(acf A 0 p + acf A 1 p + acf A 2 p) = μ p / 2 - Λ
  /-- `R_{aa} = μ/2 + Λ` -/
  r11 : ∀ p ∈ U, acf A 0 p + Kf A 1 2 0 p + Kf A 2 0 1 p = μ p / 2 + Λ
  r22 : ∀ p ∈ U, acf A 1 p + Kf A 2 0 1 p + Kf A 0 1 2 p = μ p / 2 + Λ
  r33 : ∀ p ∈ U, acf A 2 p + Kf A 0 1 2 p + Kf A 1 2 0 p = μ p / 2 + Λ

/-- Petrov type I at `p`: the electric part of the Weyl tensor has three distinct eigenvalues. -/
def TypeI (p : Pt) : Prop := acf A 0 p ≠ acf A 1 p ∧ acf A 0 p ≠ acf A 2 p ∧ acf A 1 p ≠ acf A 2 p

/-- All the spatial derivatives that matter vanish at `p`: those of `A_b` along `x_a`, `a ≠ b`, and those of the
eigenvalues of the expansion and of the tidal tensor. -/
def NoGradient (p : Pt) : Prop :=
  (∀ a b : Fin 3, a ≠ b → pd a.succ (A b) p = 0) ∧ (∀ a b : Fin 3, pd a.succ (kf A b) p = 0) ∧ (∀ a b : Fin 3, pd a.succ (acf A b) p = 0)
end defs

variable {A : Fin 3 → Pt → ℝ} {U : Set Pt} {μ : Pt → ℝ} {Λ : ℝ}

namespace SilentDust
variable (S : SilentDust A U μ Λ)
include S

theorem ne (a : Fin 3) {p : Pt} (hp : p ∈ U) : A a p ≠ 0 := (S.pos a p hp).ne'
theorem sI (a : Fin 3) : ContDiffOn ℝ ∞ (fun p => (A a p)⁻¹) U := (S.smooth a).inv fun _ hp => S.ne _ hp
theorem sk (a : Fin 3) : ContDiffOn ℝ ∞ (kf A a) U := (pd_smooth S.isOpen (S.smooth a) 0).div (S.smooth a) fun _ hp => S.ne _ hp
theorem sa (a : Fin 3) : ContDiffOn ℝ ∞ (acf A a) U :=
  (pd_smooth S.isOpen (pd_smooth S.isOpen (S.smooth a) 0) 0).div (S.smooth a) fun _ hp => S.ne _ hp
theorem sc (a b : Fin 3) : ContDiffOn ℝ ∞ (cf A a b) U :=
  (pd_smooth S.isOpen (S.smooth b) a.succ).div ((S.smooth a).mul (S.smooth b)) fun _ hp => mul_ne_zero (S.ne _ hp) (S.ne _ hp)

noncomputable abbrev T := pdR S.isOpen 0
noncomputable abbrev X (a : Fin 3) := pdR S.isOpen a.succ
noncomputable abbrev AR (a : Fin 3) : Sm U := rs (A a) (S.smooth a)
noncomputable abbrev IR (a : Fin 3) : Sm U := rs _ (S.sI a)

theorem kR (a : Fin 3) : kk' S.T S.AR S.IR a = rs (kf A a) (S.sk a) := by
  rw [kk', T, AR, pdR_rs]; ext p; show (A a p)⁻¹ * pd 0 (A a) p = pd 0 (A a) p / A a p; ring
theorem aR (a : Fin 3) : ac S.T S.AR S.IR a = rs (acf A a) (S.sa a) := by
  rw [ac, T, AR, pdR_rs, pdR_rs]; ext p
  show (A a p)⁻¹ * pd 0 (pd 0 (A a)) p = pd 0 (pd 0 (A a)) p / A a p; ring
theorem eR (a : Fin 3) (f : Pt → ℝ) (h : ContDiffOn ℝ ∞ f U) (p : U) :
    (ev' S.X S.IR a (rs f h)).1 p = pd a.succ f p / A a p := by
  have : ev' S.X S.IR a (rs f h) = S.IR a * rs (pd a.succ f) (pd_smooth S.isOpen h _) := by
    rw [← pdR_rs S.isOpen]; rfl
  rw [this]; show (A a p)⁻¹ * pd a.succ f p = _; ring
theorem cR (a b : Fin 3) : cc' S.X S.AR S.IR a b = rs (cf A a b) (S.sc a b) := by
  ext p
  show (A b p)⁻¹ * (ev' S.X S.IR a (S.AR b)).1 p = pd a.succ (A b) p / (A a p * A b p)
  rw [AR, S.eR]; field_simp
theorem KR (a b c : Fin 3) (p : U) : (KK S.T S.X S.AR S.IR a b c).1 p = Kf A a b c p := by
  rw [KK, kap, S.kR, S.kR, S.cR, S.cR, S.cR, S.cR]
  show -((ev' S.X S.IR b (rs _ _)).1 p + cf A b c p ^ 2 + (ev' S.X S.IR c (rs _ _)).1 p + cf A c b p ^ 2
    + cf A a b p * cf A a c p) + kf A b p * kf A c p = _
  rw [S.eR, S.eR, Kf]

theorem Ksymm (a b c : Fin 3) (p : Pt) : Kf A a b c p = Kf A a c b p := by simp only [Kf]; ring

theorem gaussf (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p : Pt) (hp : p ∈ U) :
    Kf A a b c p = Λ - acf A b p - acf A c p := by
  have h0 := S.r00 p hp; have h1 := S.r11 p hp; have h2 := S.r22 p hp; have h3 := S.r33 p hp
  have g0 : Kf A 0 1 2 p = Λ - acf A 1 p - acf A 2 p := by linear_combination (h2 + h3 - h1 - h0)/2
  have g1 : Kf A 1 2 0 p = Λ - acf A 2 p - acf A 0 p := by linear_combination (h1 + h3 - h2 - h0)/2
  have g2 : Kf A 2 0 1 p = Λ - acf A 0 p - acf A 1 p := by linear_combination (h1 + h2 - h3 - h0)/2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first
    | exact absurd rfl ab | exact absurd rfl ac | exact absurd rfl bc
    | exact g0 | exact g1 | exact g2
    | (refine (S.Ksymm _ _ _ p).trans (Eq.trans g0 ?_); exact sub_right_comm _ _ _)
    | (refine (S.Ksymm _ _ _ p).trans (Eq.trans g1 ?_); exact sub_right_comm _ _ _)
    | (refine (S.Ksymm _ _ _ p).trans (Eq.trans g2 ?_); exact sub_right_comm _ _ _)

theorem dust : Dust S.T S.X S.AR S.IR (algebraMap ℝ (Sm U) (Λ/3)) where
  comm a f := pdR_comm S.isOpen _ _ f
  inv a := by ext p; exact mul_inv_cancel₀ (S.ne a p.2)
  cT := by
    have : algebraMap ℝ (Sm U) (Λ/3) = rs (fun _ => Λ/3) contDiffOn_const := rfl
    rw [this, T, pdR_rs]; ext p; show pd 0 (fun _ => Λ/3) p = 0; simp [pd]
  cX a := by
    have : algebraMap ℝ (Sm U) (Λ/3) = rs (fun _ => Λ/3) contDiffOn_const := rfl
    rw [this, X, pdR_rs]; ext p; show pd a.succ (fun _ => Λ/3) p = 0; simp [pd]
  silent a b h := by
    rw [S.kR, T, X, AR, pdR_rs, pdR_rs, pdR_rs]; ext p; exact S.silent a b h p p.2
  gauss a b c ab ac bc := by
    ext p; rw [S.KR, S.gaussf a b c ab ac bc p p.2, S.aR, S.aR]
    show _ = 3 * (Λ/3) - acf A b p - acf A c p
    ring

/-- **Main theorem.** Take a silent dust universe, or a silent vacuum, with any cosmological constant. At each point
of Petrov type I where the three expansion eigenvalues are not zero there is no spatial gradient. -/
theorem no_gradient {p : Pt} (hp : p ∈ U) (hI : TypeI A p) (hk : ∀ a, kf A a p ≠ 0) :
    NoGradient A p := by
  have key : ∀ a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d → pd a.succ (kf A a) p = 0 ∧ pd a.succ (acf A a) p = 0
      ∧ cf A a b p = 0 ∧ cf A a d p = 0 := by
    intro a b d ab ad bd
    have Y := S.dust.sys ab ad bd
    have hT : ∀ i j : Fin 3, i ≠ j → acf A i p ≠ acf A j p := by
      obtain ⟨h1, h2, h3⟩ := hI
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact Ne.symm (by assumption)
    have z : ∀ f : Sm U, (f = ev' S.X S.IR a (kk' S.T S.AR S.IR a) ∨
        f = ev' S.X S.IR a (algebraMap ℝ (Sm U) (Λ/3) - ac S.T S.AR S.IR a) ∨ f = cc' S.X S.AR S.IR a b ∨
        f = cc' S.X S.AR S.IR a d) → f.1 ⟨p, hp⟩ = 0 := by
      intro f hf
      have nt : ((Λ/3 - acf A a p) - (Λ/3 - acf A b p)) *
        ((Λ/3 - acf A a p) - (Λ/3 - acf A d p)) * ((Λ/3 - acf A b p) - (Λ/3 - acf A d p)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (fun h => hT a b ab (by linarith)) (fun h => hT a d ad (by linarith)))
          (fun h => hT b d bd (by linarith))
      have nk := mul_ne_zero (mul_ne_zero (hk a) (hk b)) (hk d)
      have h := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) (ring_direction Y f hf)
      beta_reduce at h
      rw [S.kR, S.kR, S.kR, S.aR, S.aR, S.aR] at h
      have h' : (kf A a p * kf A b p * kf A d p) * (((Λ/3 - acf A a p) - (Λ/3 - acf A b p)) *
        ((Λ/3 - acf A a p) - (Λ/3 - acf A d p)) * ((Λ/3 - acf A b p) - (Λ/3 - acf A d p))) * f.1 ⟨p, hp⟩ = 0 := h
      exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero nk nt)
    have z1 := z _ (Or.inl rfl)
    have z2 := z _ (Or.inr (Or.inl rfl))
    have z3 := z _ (Or.inr (Or.inr (Or.inl rfl)))
    have z4 := z _ (Or.inr (Or.inr (Or.inr rfl)))
    rw [S.kR] at z1; rw [S.cR] at z3 z4
    rw [map_sub, S.dust.eL, zero_sub, S.aR] at z2
    have z1' : pd a.succ (kf A a) p / A a p = 0 := (S.eR a _ (S.sk a) ⟨p, hp⟩).symm.trans z1
    have z2' : pd a.succ (acf A a) p / A a p = 0 := (S.eR a _ (S.sa a) ⟨p, hp⟩).symm.trans (neg_eq_zero.1 z2)
    exact ⟨(div_eq_zero_iff.1 z1').resolve_right (S.ne a hp), (div_eq_zero_iff.1 z2').resolve_right (S.ne a hp), z3, z4⟩
  have third : ∀ a b : Fin 3, a ≠ b → ∃ d, a ≠ d ∧ b ≠ d := by decide
  have hc : ∀ a b, a ≠ b → cf A a b p = 0 := by
    intro a b ab
    obtain ⟨d, ad, bd⟩ := third a b ab
    exact (key a b d ab ad bd).2.2.1
  have other : ∀ a : Fin 3, ∃ b d, a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro a b ab
    have := hc a b ab
    rw [cf, div_eq_zero_iff] at this
    exact this.resolve_right (mul_ne_zero (S.ne a hp) (S.ne b hp))
  · intro a b
    by_cases ab : a = b
    · obtain ⟨b', d, h1, h2, h3⟩ := other a
      rw [← ab]; exact (key a b' d h1 h2 h3).1
    · have h := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) (S.dust.ek ab)
      rw [S.kR, S.kR, S.cR] at h
      have h' : pd a.succ (kf A b) p / A a p = (kf A a p - kf A b p) * cf A a b p :=
        (S.eR a _ (S.sk b) ⟨p, hp⟩).symm.trans h
      rw [hc a b ab, mul_zero, div_eq_zero_iff] at h'
      exact h'.resolve_right (S.ne a hp)
  · intro a b
    by_cases ab : a = b
    · obtain ⟨b', d, h1, h2, h3⟩ := other a
      rw [← ab]; exact (key a b' d h1 h2 h3).2.1
    · have h := congrArg (fun g : Sm U => g.1 ⟨p, hp⟩) (S.dust.es ab)
      beta_reduce at h
      rw [map_sub, S.dust.eL, zero_sub, S.aR, S.aR, S.cR] at h
      have h' : -(pd a.succ (acf A b) p / A a p) = ((Λ/3 - acf A a p) - (Λ/3 - acf A b p)) * cf A a b p :=
        (congrArg Neg.neg (S.eR a _ (S.sa b) ⟨p, hp⟩).symm).trans h
      rw [hc a b ab, mul_zero, neg_eq_zero, div_eq_zero_iff] at h'
      exact h'.resolve_right (S.ne a hp)

end SilentDust
end Silent
