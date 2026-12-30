import Mm.Kron
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! The same test for weighted homogeneous polynomials, where one variable can be set to one. -/
namespace Silent
open MvPolynomial
namespace E
variable {R : Type*} [CommRing R]

/-- syntactically zero -/
def isz : E → Bool
  | c k => match k with
    | .ofNat n => Nat.beq n 0
    | .negSucc _ => false
  | v _ => false
  | add a b => isz a && isz b
  | mul a b => isz a || isz b
  | pow _ _ => false
  | sh a _ _ => isz a

/-- candidate for the weighted degree -/
def dg (wt : ℕ → ℕ) : E → ℕ
  | c _ => 0
  | v i => wt i
  | add a b => bif isz a then dg wt b else dg wt a
  | mul a b => dg wt a + dg wt b
  | pow a k => k * dg wt a
  | sh a i k => dg wt a + k * wt i

/-- `e` is zero or weighted homogeneous of degree `dg wt e` -/
def isH (wt : ℕ → ℕ) : E → Bool
  | c _ => true
  | v _ => true
  | add a b => isH wt a && (isH wt b && (isz a || (isz b || Nat.beq (dg wt a) (dg wt b))))
  | mul a b => isH wt a && isH wt b
  | pow a _ => isH wt a
  | sh a _ _ => isH wt a

theorem isz_mv (e : E) (h : isz e = true) : mv e = 0 := by
  induction e with
  | c k =>
    simp only [isz] at h
    cases k with
    | ofNat n => simp at h; subst h; simp only [mv]; exact map_zero _
    | negSucc n => simp at h
  | v i => simp [isz] at h
  | add a b ha hb => simp [isz] at h; simp [mv, ha h.1, hb h.2]
  | mul a b ha hb =>
    simp [isz] at h; rcases h with h | h
    · simp [mv, ha h]
    · simp [mv, hb h]
  | pow a k _ => simp [isz] at h
  | sh a i k ha => simp only [isz] at h; simp [mv, ha h]

theorem isH_mv (wt : ℕ → ℕ) (e : E) (h : isH wt e = true) :
    IsWeightedHomogeneous wt (mv e) (dg wt e) := by
  induction e with
  | c k => exact isWeightedHomogeneous_C wt k
  | v i => exact isWeightedHomogeneous_X ℤ wt i
  | add a b ha hb =>
    simp only [isH, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [mv, dg]
    by_cases hz : isz a = true
    · rw [isz_mv a hz, zero_add, hz]; exact hb h2
    · rcases h3 with h3 | h3 | h3
      · exact absurd h3 hz
      · rw [isz_mv b h3, add_zero, (Bool.not_eq_true _).mp hz]; exact ha h1
      · rw [(Bool.not_eq_true _).mp hz]
        have := Nat.eq_of_beq_eq_true h3
        exact (ha h1).add (this ▸ hb h2)
  | mul a b ha hb =>
    simp only [isH, Bool.and_eq_true] at h
    exact (ha h.1).mul (hb h.2)
  | pow a k ha => simp only [isH] at h; have := (ha h).pow k; simpa [mv, dg] using this
  | sh a i k ha =>
    simp only [isH] at h
    have := (ha h).mul ((isWeightedHomogeneous_X ℤ wt i).pow k); simpa [mv, dg] using this

def degsOkH (v0 : ℕ) (e : E) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, i => (bif Nat.beq i v0 then Nat.beq d 1 else Nat.blt (deg i e) d) && degsOkH v0 e ds (i+1)

theorem degsOkH_spec (v0 : ℕ) (e : E) (ds : List ℕ) : ∀ k, degsOkH v0 e ds k = true → ∀ i < ds.length,
    (k + i = v0 → lookN ds i = 1) ∧ (k + i ≠ v0 → deg (k+i) e < lookN ds i) := by
  induction ds with
  | nil => intro k _ i h; simp at h
  | cons d ds ih =>
    intro k h i hi
    simp only [degsOkH, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [lookN, add_zero]
      by_cases hk : k = v0
      · subst hk; simpa using h.1
      · have : Nat.beq k v0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hk
        have h1 := h.1; rw [this] at h1; simp only [Bool.cond_false, Nat.blt_eq] at h1
        exact ⟨fun h => absurd h hk, fun _ => h1⟩
    | succ i =>
      have := ih (k+1) h.2 i (by simpa using hi)
      rwa [show k+1+i = k+(i+1) by omega] at this

/-- the test for weighted homogeneous expressions; the variable `v0` (of positive weight) is put
equal to one, and its entry in the list `d` of box sizes has to be one -/
def chkH (w : ℕ) (d wt : List ℕ) (v0 : ℕ) (e : E) : Bool :=
  Nat.blt (nrm e) (Nat.pow 2 w) && (vb d.length e && (degsOkH v0 e d 0 && (isH (lookN wt) e &&
    (Nat.blt 0 (lookN wt v0) &&
    (match ival (fun i => bif Nat.beq i v0 then 0 else look (pts d w) i) e with
      | .ofNat k => Nat.beq k 0
      | .negSucc _ => false)))))

theorem chkH_mv (w : ℕ) (d wt : List ℕ) (v0 : ℕ) (e : E) (h : chkH w d wt v0 e = true) : mv e = 0 := by
  simp only [chkH, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h5, h6, h4⟩ := h
  have h1 : nrm e < 2^w := by simpa using h1
  have h6 : 0 < lookN wt v0 := by simpa using h6
  have h4 : ival (fun i => bif Nat.beq i v0 then 0 else look (pts d w) i) e = 0 := by
    revert h4
    cases ival (fun i => bif Nat.beq i v0 then 0 else look (pts d w) i) e with
    | ofNat k => intro h; simp at h; simp [h]
    | negSucc k => intro h; simp at h
  have h3 := degsOkH_spec v0 e d 0 h3
  simp only [zero_add] at h3
  have hH := isH_mv _ e h5
  have hv := vb_mv _ e h2
  rw [ival_val, ← val_mv] at h4
  set f := mv e with hf
  have hsup : ∀ m ∈ f.support, ∀ i, d.length ≤ i → m i = 0 := by
    intro m hm i hi
    by_contra hne
    exact absurd (hv i ((mem_vars_iff_mem_support i).2 ⟨m, hm, by simpa using hne⟩)) (by omega)
  let up : (ℕ →₀ ℕ) → ℕ → ℕ := fun m i => if i = v0 then 0 else m i
  have hbox : ∀ m ∈ f.support, ∀ i < d.length, up m i < lookN d i := by
    intro m hm i hi
    by_cases h0 : i = v0
    · simp only [up, h0, ite_true]; rw [← h0, (h3 i hi).1 h0]; exact Nat.one_pos
    · simp only [up, h0, ite_false]
      exact lt_of_le_of_lt ((monomial_le_degreeOf i hm).trans (deg_mv i e)) ((h3 i hi).2 h0)
  let enc : (ℕ →₀ ℕ) → ℕ := fun m => ∑ i ∈ Finset.range d.length, up m i * strd (lookN d) i
  have hinj : Set.InjOn enc f.support := by
    intro m hm m' hm' he
    have h7 := enc_inj _ _ _ _ (hbox m hm) (hbox m' hm') he
    have h8 : ∀ i, i ≠ v0 → m i = m' i := by
      intro i hi0
      by_cases hi : i < d.length
      · have := h7 i hi; simpa [up, hi0] using this
      · rw [hsup m hm i (by omega), hsup m' hm' i (by omega)]
    have h9 := hH (mem_support_iff.1 hm)
    have h10 := hH (mem_support_iff.1 hm')
    have h11 : m.erase v0 = m'.erase v0 := by
      ext i; by_cases hi : i = v0
      · simp [hi]
      · simp [Finsupp.erase_ne hi, h8 i hi]
    rw [← Finsupp.single_add_erase v0 m, map_add] at h9
    rw [← Finsupp.single_add_erase v0 m', map_add, ← h11] at h10
    have h12 := h9.trans h10.symm
    simp only [Finsupp.weight_single, smul_eq_mul, add_left_inj] at h12
    have h13 := Nat.eq_of_mul_eq_mul_right h6 h12
    ext i; by_cases hi : i = v0
    · rw [hi, h13]
    · exact h8 i hi
  have key : ∑ m ∈ f.support, f.coeff m * ((2^w : ℕ):ℤ)^(enc m) = 0 := by
    rw [← h4, eval₂_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [eq_intCast, Int.cast_id]
    congr 1
    have hsub : m.support ⊆ Finset.range d.length := fun i hi => by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hi) (hsup m hm i (by simpa using hne))
    rw [Finset.prod_subset hsub (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, pow_zero]),
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    by_cases h0 : i = v0
    · subst h0; simp [up]
    · have : Nat.beq i v0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
      simp only [this, Bool.cond_false, up, h0, ite_false]
      rw [look_pts d w i (Finset.mem_range.1 hi), ← pow_mul]; push_cast; rw [← pow_mul]; congr 1; ring
  have := digits_zero f.support (fun m => f.coeff m) enc (2^w) hinj
    (fun m _ => lt_of_le_of_lt ((coeff_le_L1 f m).trans (L1_mv e)) h1) key
  ext m
  by_cases hm : m ∈ f.support
  · rw [this m hm]; simp
  · simpa [MvPolynomial.mem_support_iff] using hm

theorem chkH_val (w : ℕ) (d wt : List ℕ) (v0 : ℕ) (e : E) (h : chkH w d wt v0 e = true) (x : ℕ → R) :
    val x e = 0 := by
  rw [← val_mv, chkH_mv w d wt v0 e h, eval₂_zero]

end E
end Silent

namespace Silent.E
variable {R : Type*} [CommRing R]

/-- linear combination of pairs (cofactor, generator) -/
def lc : List (E × E) → E
  | [] => c 0
  | (a, g) :: l => add (mul a g) (lc l)

/-- product -/
def pr : List E → E
  | [] => c 1
  | a :: l => mul a (pr l)

theorem val_lc (x : ℕ → R) (l : List (E × E)) (h : ∀ p ∈ l, val x p.2 = 0) : val x (lc l) = 0 := by
  induction l with
  | nil => simp [lc, val]
  | cons p l ih =>
    simp only [lc, val, h p (by simp), mul_zero, zero_add]
    exact ih fun q hq => h q (by simp [hq])

theorem val_pr [IsDomain R] (x : ℕ → R) (l : List E) (h : ∀ p ∈ l, val x p ≠ 0) : val x (pr l) ≠ 0 := by
  induction l with
  | nil => simp [pr, val]
  | cons p l ih =>
    simp only [pr, val]
    exact mul_ne_zero (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- the expression whose vanishing is a certificate for `den * ms * t = combination of l` -/
def cert (den : ℤ) (ms : List E) (t : E) (l : List (E × E)) : E :=
  add (mul (mul (c den) (pr ms)) t) (mul (c (-1)) (lc l))

theorem cert_use [IsDomain R] (x : ℕ → R) {den : ℤ} {ms : List E} {t : E} {l : List (E × E)} {w d wt v0}
    (h : chkH w d wt v0 (cert den ms t l) = true) (hd : (den : R) ≠ 0)
    (hm : ∀ m ∈ ms, val x m ≠ 0) (hl : ∀ p ∈ l, val x p.2 = 0) : val x t = 0 := by
  have h1 := chkH_val w d wt v0 _ h x
  simp only [cert, val, val_lc x l hl, mul_zero, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hd (val_pr x ms hm))

end Silent.E
