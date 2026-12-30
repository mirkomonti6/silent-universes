import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Derivation.Basic

/-! Verified test for polynomial identities with integer coefficients: a polynomial whose
coefficients and degrees are bounded vanishes as soon as it vanishes at one point whose coordinates
are suitable powers of two.  The kernel only has to do arithmetic with (large) integers. -/
namespace Silent
open MvPolynomial

/-- polynomial expressions with integer coefficients -/
inductive E where
  | c : Int → E
  | v : ℕ → E
  | add : E → E → E
  | mul : E → E → E
  | pow : E → ℕ → E
  /-- `sh a i k` is `a * x_i ^ k` -/
  | sh : E → ℕ → ℕ → E

namespace E
variable {R : Type*} [CommRing R]

def val (x : ℕ → R) : E → R
  | c k => (k : R)
  | v i => x i
  | add a b => val x a + val x b
  | mul a b => val x a * val x b
  | pow a k => val x a ^ k
  | sh a i k => val x a * x i ^ k

/-- shift of an integer -/
def shl : Int → ℕ → Int
  | .ofNat a, k => .ofNat (Nat.shiftLeft a k)
  | .negSucc a, k => .negSucc (Nat.pred (Nat.shiftLeft (Nat.succ a) k))

/-- value at the point `x_i = 2 ^ s i`, written with operations that the kernel accelerates -/
def ival (s : ℕ → ℕ) : E → Int
  | c k => k
  | v i => .ofNat (Nat.pow 2 (s i))
  | add a b => Int.add (ival s a) (ival s b)
  | mul a b => Int.mul (ival s a) (ival s b)
  | pow a k => Int.pow (ival s a) k
  | sh a i k => shl (ival s a) (Nat.mul k (s i))

def nrm : E → ℕ
  | c k => k.natAbs
  | v _ => 1
  | add a b => nrm a + nrm b
  | mul a b => nrm a * nrm b
  | pow a k => nrm a ^ k
  | sh a _ _ => nrm a

def deg (i : ℕ) : E → ℕ
  | c _ => 0
  | v j => bif Nat.beq j i then 1 else 0
  | add a b => bif Nat.ble (deg i a) (deg i b) then deg i b else deg i a
  | mul a b => deg i a + deg i b
  | pow a k => k * deg i a
  | sh a j k => bif Nat.beq j i then deg i a + k else deg i a

def vb (n : ℕ) : E → Bool
  | c _ => true
  | v j => Nat.blt j n
  | add a b => vb n a && vb n b
  | mul a b => vb n a && vb n b
  | pow a _ => vb n a
  | sh a j _ => Nat.blt j n && vb n a

noncomputable def mv : E → MvPolynomial ℕ ℤ
  | c k => C k
  | v i => X i
  | add a b => mv a + mv b
  | mul a b => mv a * mv b
  | pow a k => mv a ^ k
  | sh a i k => mv a * X i ^ k

/-- substitution -/
def sub (s : ℕ → E) : E → E
  | c k => c k
  | v i => s i
  | add a b => add (sub s a) (sub s b)
  | mul a b => mul (sub s a) (sub s b)
  | pow a k => pow (sub s a) k
  | sh a i k => mul (sub s a) (pow (s i) k)

/-- partial derivative -/
def pd (j : ℕ) : E → E
  | c _ => c 0
  | v i => bif Nat.beq i j then c 1 else c 0
  | add a b => add (pd j a) (pd j b)
  | mul a b => add (mul a (pd j b)) (mul b (pd j a))
  | pow _ 0 => c 0
  | pow a (k+1) => mul (mul (c (Int.ofNat (k+1))) (pow a k)) (pd j a)
  | sh a i 0 => pd j a
  | sh a i (k+1) => bif Nat.beq i j then add (sh (pd j a) i (k+1)) (mul (c (Int.ofNat (k+1))) (sh a i k))
      else sh (pd j a) i (k+1)

/-- derivative along the vector field `fl` in `n` variables -/
def lie (fl : ℕ → E) (e : E) : ℕ → E
  | 0 => c 0
  | n+1 => add (lie fl e n) (mul (pd n e) (fl n))

theorem val_mv (x : ℕ → R) (e : E) : eval₂ (Int.castRingHom R) x (mv e) = val x e := by
  induction e with
  | c k => simp only [mv, val, eval₂_C]; rfl
  | v i => simp [mv, val]
  | add a b ha hb => simp [mv, val, ha, hb]
  | mul a b ha hb => simp [mv, val, ha, hb]
  | pow a k ha => simp [mv, val, ha]
  | sh a i k ha => simp [mv, val, ha]

theorem shl_eq (a : Int) (k : ℕ) : shl a k = a * 2^k := by
  cases a with
  | ofNat a => simp only [shl]; rw [show Nat.shiftLeft a k = a <<< k from rfl, Nat.shiftLeft_eq]; simp
  | negSucc a =>
    simp only [shl]; rw [show Nat.shiftLeft (a+1) k = (a+1) <<< k from rfl, Nat.shiftLeft_eq]
    have h : 0 < (a+1) * 2^k := by positivity
    obtain ⟨n, hn⟩ : ∃ n, (a+1) * 2^k = n+1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hn]; simp only [Nat.pred_succ, Int.negSucc_eq]
    have : ((a:ℤ)+1) * 2^k = n+1 := by exact_mod_cast hn
    linarith

theorem ival_val (s : ℕ → ℕ) (e : E) : ival s e = val (fun i => (2:ℤ)^(s i)) e := by
  induction e with
  | c k => simp [ival, val]
  | v i => simp [ival, val]
  | add a b ha hb => simp only [ival, val, ha, hb]; rfl
  | mul a b ha hb => simp only [ival, val, ha, hb]; rfl
  | pow a k ha => simp only [ival, val, ha]; rfl
  | sh a i k ha => simp only [ival, val, ha, shl_eq]; rw [show Nat.mul k (s i) = s i * k from Nat.mul_comm _ _, pow_mul]

theorem val_sub (x : ℕ → R) (s : ℕ → E) (e : E) : val x (sub s e) = val (fun i => val x (s i)) e := by
  induction e with
  | c k => rfl
  | v i => rfl
  | add a b ha hb => simp only [sub, val, ha, hb]
  | mul a b ha hb => simp only [sub, val, ha, hb]
  | pow a k ha => simp only [sub, val, ha]
  | sh a i k ha => simp only [sub, val, ha]

theorem map_val {S : Type*} [CommRing S] (φ : R →+* S) (x : ℕ → R) (e : E) :
    φ (val x e) = val (fun i => φ (x i)) e := by
  induction e with
  | c k => simp [val]
  | v i => rfl
  | add a b ha hb => simp only [val, ha, hb, map_add]
  | mul a b ha hb => simp only [val, ha, hb, map_mul]
  | pow a k ha => simp only [val, ha, map_pow]
  | sh a i k ha => simp only [val, ha, map_pow, map_mul]

theorem deriv_val (δ : Derivation ℤ R R) (x : ℕ → R) (n : ℕ) (e : E) (hn : vb n e = true) :
    δ (val x e) = ∑ j ∈ Finset.range n, val x (pd j e) * δ (x j) := by
  have hv : ∀ i < n, δ (x i) = ∑ j ∈ Finset.range n, (if i = j then 1 else 0) * δ (x j) := by
    intro i hi; simp [Finset.sum_ite_eq, hi]
  induction e with
  | c k => simp [pd, val]
  | v i =>
    simp only [vb, Nat.blt_eq] at hn
    simp only [val]
    rw [hv i hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [pd, val]
    · simp [pd, val, h]
  | add a b ha hb =>
    simp only [vb, Bool.and_eq_true] at hn
    simp only [val, map_add, ha hn.1, hb hn.2, pd, add_mul, Finset.sum_add_distrib]
  | mul a b ha hb =>
    simp only [vb, Bool.and_eq_true] at hn
    simp only [val, Derivation.leibniz, ha hn.1, hb hn.2, pd, add_mul, Finset.sum_add_distrib, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  | pow a k ha =>
    simp only [vb] at hn
    cases k with
    | zero => simp [pd, val]
    | succ k =>
      simp only [val, Derivation.leibniz_pow, ha hn, pd, smul_eq_mul, Finset.mul_sum, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.add_sub_cancel, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
  | sh a i k ha =>
    simp only [vb, Bool.and_eq_true, Nat.blt_eq] at hn
    cases k with
    | zero => simp only [val, pd, pow_zero, mul_one]; exact ha hn.2
    | succ k =>
      simp only [val, Derivation.leibniz, Derivation.leibniz_pow, ha hn.2, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      rw [hv i hn.1]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp only [pd, Nat.beq_refl, Bool.cond_true, val, if_true, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      · have : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
        simp only [pd, this, Bool.cond_false, val, h, if_false]; ring

theorem val_lie (δ : Derivation ℤ R R) (x : ℕ → R) (fl : ℕ → E) (n : ℕ)
    (h : ∀ i < n, δ (x i) = val x (fl i)) (e : E) (hn : vb n e = true) :
    val x (lie fl e n) = δ (val x e) := by
  rw [deriv_val δ x n e hn]
  have : ∀ k ≤ n, val x (lie fl e k) = ∑ j ∈ Finset.range k, val x (pd j e) * δ (x j) := by
    intro k
    induction k with
    | zero => intro _; simp [lie, val]
    | succ k ih => intro hk; rw [Finset.sum_range_succ, ← ih (by omega), h k (by omega)]; rfl
  exact this n le_rfl

/-- sum of the absolute values of the coefficients -/
noncomputable def L1 (f : MvPolynomial ℕ ℤ) : ℕ := ∑ m ∈ f.support, (f.coeff m).natAbs

theorem L1_eq (f : MvPolynomial ℕ ℤ) (s : Finset (ℕ →₀ ℕ)) (h : f.support ⊆ s) :
    L1 f = ∑ m ∈ s, (f.coeff m).natAbs := by
  refine Finset.sum_subset h (fun m _ hm => ?_)
  simpa [MvPolynomial.mem_support_iff] using hm

theorem coeff_le_L1 (f : MvPolynomial ℕ ℤ) (m) : (f.coeff m).natAbs ≤ L1 f := by
  by_cases h : m ∈ f.support
  · exact Finset.single_le_sum (f := fun m => (f.coeff m).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [MvPolynomial.mem_support_iff] at h; simp [h]

theorem L1_add (f g : MvPolynomial ℕ ℤ) : L1 (f+g) ≤ L1 f + L1 g := by
  classical
  have hs : (f+g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [L1_eq _ _ hs, L1_eq f _ Finset.subset_union_left, L1_eq g _ (Finset.subset_union_right (s₁ := f.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem L1_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ ℤ) : L1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, L1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L1]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (L1_add _ _).trans (by omega)

theorem L1_monomial (m : ℕ →₀ ℕ) (k : ℤ) : L1 (monomial m k) = k.natAbs := by
  classical
  rw [L1_eq _ {m} (support_monomial_subset)]; simp

theorem L1_mul (f g : MvPolynomial ℕ ℤ) : L1 (f*g) ≤ L1 f * L1 g := by
  classical
  have : f * g = ∑ m ∈ f.support, ∑ n ∈ g.support, monomial (m+n) (f.coeff m * g.coeff n) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul_sum]; simp [monomial_mul_monomial]
  rw [this]
  refine (L1_sum _ _).trans ?_
  rw [L1, L1, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (L1_sum _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [L1_monomial, Int.natAbs_mul]

theorem L1_mv (e : E) : L1 (mv e) ≤ nrm e := by
  induction e with
  | c k => simp only [mv, nrm]; rw [show (C k : MvPolynomial ℕ ℤ) = monomial 0 k from rfl, L1_monomial]
  | v i => simp only [mv, nrm]; rw [show (X i : MvPolynomial ℕ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, L1_monomial]; rfl
  | add a b ha hb => exact (L1_add _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb => exact (L1_mul _ _).trans (Nat.mul_le_mul ha hb)
  | pow a k ha =>
    simp only [mv, nrm]
    induction k with
    | zero => rw [pow_zero, pow_zero, show (1 : MvPolynomial ℕ ℤ) = monomial 0 1 from rfl, L1_monomial]; rfl
    | succ k ih => rw [pow_succ, pow_succ]; exact (L1_mul _ _).trans (Nat.mul_le_mul ih ha)
  | sh a i k ha =>
    refine (L1_mul _ _).trans ?_
    rw [X_pow_eq_monomial, L1_monomial]; simpa [nrm] using ha

theorem deg_mv (i : ℕ) (e : E) : degreeOf i (mv e) ≤ deg i e := by
  classical
  induction e with
  | c k => simp only [mv, degreeOf_C, deg]; exact le_rfl
  | v j =>
    simp only [mv, deg, degreeOf_X]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  | add a b ha hb =>
    refine (degreeOf_add_le i _ _).trans ?_
    simp only [deg]
    by_cases h : deg i a ≤ deg i b
    · simp only [Nat.ble_eq_true_of_le h, Bool.cond_true]; omega
    · have : Nat.ble (deg i a) (deg i b) = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
      simp only [this, Bool.cond_false]; omega
  | mul a b ha hb => exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | pow a k ha => exact (degreeOf_pow_le i _ _).trans (Nat.mul_le_mul le_rfl ha)
  | sh a j k ha =>
    refine (degreeOf_mul_le i _ _).trans ?_
    have h1 := (degreeOf_pow_le i (X j : MvPolynomial ℕ ℤ) k)
    rw [degreeOf_X] at h1
    simp only [deg]
    by_cases h : i = j
    · subst h; simp only [if_true, mul_one] at h1; simp only [Nat.beq_refl, Bool.cond_true]; omega
    · have h' : Nat.beq j i = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h2 => h h2.symm
      simp only [h, if_false, mul_zero] at h1; simp only [h', Bool.cond_false]; omega

theorem vb_mv (n : ℕ) (e : E) (h : vb n e = true) : ∀ i ∈ (mv e).vars, i < n := by
  classical
  induction e with
  | c k => simp only [mv, vars_C]; simp
  | v j => simpa [mv, vb] using h
  | add a b ha hb =>
    simp [vb] at h; intro i hi
    rcases Finset.mem_union.1 (vars_add_subset _ _ hi) with h' | h'
    exacts [ha h.1 i h', hb h.2 i h']
  | mul a b ha hb =>
    simp [vb] at h; intro i hi
    rcases Finset.mem_union.1 (vars_mul _ _ hi) with h' | h'
    exacts [ha h.1 i h', hb h.2 i h']
  | pow a k ha => simp only [vb] at h; intro i hi; exact ha h i (vars_pow _ _ hi)
  | sh a j k ha =>
    simp only [vb, Bool.and_eq_true, Nat.blt_eq] at h; intro i hi
    rcases Finset.mem_union.1 (vars_mul _ _ hi) with h' | h'
    · exact ha h.2 i h'
    · have := vars_pow _ _ h'
      rw [vars_X, Finset.mem_singleton] at this; omega

/-- uniqueness of the expansion in base `B` with digits smaller than `B` in absolute value -/
theorem digits_zero {ι : Type*} (S : Finset ι) (a : ι → ℤ) (enc : ι → ℕ) (B : ℕ)
    (hinj : Set.InjOn enc S) (ha : ∀ m ∈ S, (a m).natAbs < B)
    (h0 : ∑ m ∈ S, a m * (B:ℤ)^(enc m) = 0) : ∀ m ∈ S, a m = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set T := S.filter (fun m => a m ≠ 0) with hT
  have hne : T.Nonempty := by obtain ⟨m, hm, hm'⟩ := hcon; exact ⟨m, by simp [hT, hm, hm']⟩
  obtain ⟨m0, hm0, hmin⟩ := T.exists_min_image enc hne
  have hm0S : m0 ∈ S := (Finset.mem_filter.1 hm0).1
  have hsum : ∑ m ∈ T, a m * (B:ℤ)^(enc m) = 0 := by
    rw [← h0, hT]; refine Finset.sum_filter_of_ne fun m _ h => ?_
    intro h'; simp [h'] at h
  have hdiv : (B:ℤ)^(enc m0 + 1) ∣ ∑ m ∈ T.erase m0, a m * (B:ℤ)^(enc m) := by
    refine Finset.dvd_sum fun m hm => ?_
    have hm' := Finset.mem_erase.1 hm
    have h1 := hmin m hm'.2
    have h2 : enc m ≠ enc m0 := fun h => hm'.1 (hinj (Finset.mem_filter.1 hm'.2).1 hm0S h)
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  rw [← Finset.add_sum_erase _ _ hm0] at hsum
  have h3 : (B:ℤ)^(enc m0) * B ∣ (B:ℤ)^(enc m0) * a m0 := by
    rw [← pow_succ, show (B:ℤ)^(enc m0) * a m0 = -∑ m ∈ T.erase m0, a m * (B:ℤ)^(enc m) by linarith]
    exact (dvd_neg).2 hdiv
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (ha m0 hm0S)
  have h4 : (B:ℤ) ∣ a m0 := (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hB.ne'))).1 h3
  have h5 := Int.natAbs_dvd_natAbs.2 h4
  rw [Int.natAbs_natCast] at h5
  have h6 := Nat.eq_zero_of_dvd_of_lt h5 (ha m0 hm0S)
  exact (Finset.mem_filter.1 hm0).2 (Int.natAbs_eq_zero.1 h6)

/-- `strd d i` is the product of the first `i` box sizes -/
def strd (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => strd d i * d i

theorem enc_inj (d : ℕ → ℕ) (n : ℕ) (m m' : ℕ → ℕ) (h : ∀ i < n, m i < d i) (h' : ∀ i < n, m' i < d i)
    (e : ∑ i ∈ Finset.range n, m i * strd d i = ∑ i ∈ Finset.range n, m' i * strd d i) :
    ∀ i < n, m i = m' i := by
  have bound : ∀ (m : ℕ → ℕ) k, (∀ i < k, m i < d i) → ∑ i ∈ Finset.range k, m i * strd d i < strd d k := by
    intro m k
    induction k with
    | zero => intro _; simp [strd]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, strd]
      have := ih (fun i hi => hk i (by omega))
      have h2 := hk k (by omega)
      calc _ < strd d k + m k * strd d k := by omega
        _ = strd d k * (m k + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul le_rfl h2
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have b1 := bound m n (fun i hi => h i (by omega))
    have b2 := bound m' n (fun i hi => h' i (by omega))
    have hpos : 0 < strd d n := by omega
    have e1 := congrArg (· / strd d n) e
    simp only [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt b1, Nat.div_eq_of_lt b2, zero_add] at e1
    rw [e1] at e
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact ih (fun i hi => h i (by omega)) (fun i hi => h' i (by omega)) (by omega) i h1
    · rw [h1, e1]

def look : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => look l i

def lookN : List ℕ → ℕ → ℕ
  | [], _ => 1
  | a :: _, 0 => a
  | _ :: l, i+1 => lookN l i

/-- exponents of the evaluation point -/
def pts : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, s => s :: pts ds (Nat.mul s d)

def degsOk (e : E) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, i => Nat.blt (deg i e) d && degsOk e ds (i+1)

/-- the test: box sizes `d`, digits of `w` bits -/
def chk (w : ℕ) (d : List ℕ) (e : E) : Bool :=
  Nat.blt (nrm e) (Nat.pow 2 w) && (vb d.length e && (degsOk e d 0 &&
    (match ival (look (pts d w)) e with
      | .ofNat k => Nat.beq k 0
      | .negSucc _ => false)))

theorem look_pts (ds : List ℕ) : ∀ s i, i < ds.length →
    look (pts ds s) i = s * strd (lookN ds) i := by
  induction ds with
  | nil => intro s i h; simp at h
  | cons d ds ih =>
    intro s i h
    cases i with
    | zero => simp [pts, look, strd]
    | succ i =>
      simp only [pts, look]
      rw [show Nat.mul s d = s*d from rfl, ih (s*d) i (by simpa using h)]
      have : ∀ i, strd (lookN (d::ds)) (i+1) = d * strd (lookN ds) i := by
        intro i
        induction i with
        | zero => simp [strd, lookN]
        | succ i ih' => rw [strd, ih', strd, lookN]; ring
      rw [this]; ring

theorem degsOk_spec (e : E) (ds : List ℕ) : ∀ k, degsOk e ds k = true → ∀ i < ds.length, deg (k+i) e < lookN ds i := by
  induction ds with
  | nil => intro k _ i h; simp at h
  | cons d ds ih =>
    intro k h i hi
    simp [degsOk] at h
    cases i with
    | zero => simpa [lookN] using h.1
    | succ i => have := ih (k+1) h.2 i (by simpa using hi); rwa [show k+1+i = k+(i+1) by omega] at this

theorem chk_mv (w : ℕ) (d : List ℕ) (e : E) (h : chk w d e = true) : mv e = 0 := by
  simp only [chk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 : nrm e < 2^w := by simpa using h1
  have h4 : ival (look (pts d w)) e = 0 := by
    revert h4
    cases ival (look (pts d w)) e with
    | ofNat k => intro h; simp at h; simp [h]
    | negSucc k => intro h; simp at h
  have h3 := degsOk_spec e d 0 h3
  simp only [zero_add] at h3
  have hv := vb_mv _ e h2
  rw [ival_val, ← val_mv] at h4
  set f := mv e with hf
  have hsup : ∀ m ∈ f.support, ∀ i, d.length ≤ i → m i = 0 := by
    intro m hm i hi
    by_contra hne
    exact absurd (hv i ((mem_vars_iff_mem_support i).2 ⟨m, hm, by simpa using hne⟩)) (by omega)
  have hbox : ∀ m ∈ f.support, ∀ i < d.length, m i < lookN d i := fun m hm i hi =>
    lt_of_le_of_lt ((monomial_le_degreeOf i hm).trans (deg_mv i e)) (h3 i hi)
  let enc : (ℕ →₀ ℕ) → ℕ := fun m => ∑ i ∈ Finset.range d.length, m i * strd (lookN d) i
  have hinj : Set.InjOn enc f.support := by
    intro m hm m' hm' he
    ext i
    by_cases hi : i < d.length
    · exact enc_inj _ _ _ _ (hbox m hm) (hbox m' hm') he i hi
    · rw [hsup m hm i (by omega), hsup m' hm' i (by omega)]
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
    rw [look_pts d w i (Finset.mem_range.1 hi), ← pow_mul]; push_cast; rw [← pow_mul]; congr 1; ring
  have := digits_zero f.support (fun m => f.coeff m) enc (2^w) hinj
    (fun m _ => lt_of_le_of_lt ((coeff_le_L1 f m).trans (L1_mv e)) h1) key
  ext m
  by_cases hm : m ∈ f.support
  · rw [this m hm]; simp
  · simpa [MvPolynomial.mem_support_iff] using hm

/-- an identity that passes the test holds in every commutative ring -/
theorem chk_val (w : ℕ) (d : List ℕ) (e : E) (h : chk w d e = true) (x : ℕ → R) : val x e = 0 := by
  rw [← val_mv, chk_mv w d e h, eval₂_zero]

end E
end Silent
