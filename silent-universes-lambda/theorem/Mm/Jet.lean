import Mm.Hom
/-! Second order expansion of a polynomial along `s0 + t s1 + t^2 s2`. -/
namespace Silent.E
variable {R : Type*} [CommRing R]

def J0 (s0 : ℕ → E) : E → E
  | c k => c k
  | v i => s0 i
  | add a b => add (J0 s0 a) (J0 s0 b)
  | mul a b => mul (J0 s0 a) (J0 s0 b)
  | pow a k => pow (J0 s0 a) k
  | sh a i k => mul (J0 s0 a) (pow (s0 i) k)

/-- `t`-derivative of `a^k` -/
def P1 (a0 a1 : E) : ℕ → E
  | 0 => c 0
  | k+1 => mul (mul (c (Int.ofNat (k+1))) (pow a0 k)) a1

/-- half of the second `t`-derivative of `a^k` -/
def P2 (a0 a1 a2 : E) : ℕ → E
  | 0 => c 0
  | 1 => a2
  | k+2 => add (mul (mul (c (Int.ofNat (k+2))) (pow a0 (k+1))) a2)
      (mul (mul (c (Int.ofNat ((k+2)*(k+1)/2))) (pow a0 k)) (mul a1 a1))

def J1 (s0 s1 : ℕ → E) : E → E
  | c _ => c 0
  | v i => s1 i
  | add a b => add (J1 s0 s1 a) (J1 s0 s1 b)
  | mul a b => add (mul (J0 s0 a) (J1 s0 s1 b)) (mul (J1 s0 s1 a) (J0 s0 b))
  | pow a k => P1 (J0 s0 a) (J1 s0 s1 a) k
  | sh a i k => add (mul (J0 s0 a) (P1 (s0 i) (s1 i) k)) (mul (J1 s0 s1 a) (pow (s0 i) k))

def J2 (s0 s1 s2 : ℕ → E) : E → E
  | c _ => c 0
  | v i => s2 i
  | add a b => add (J2 s0 s1 s2 a) (J2 s0 s1 s2 b)
  | mul a b => add (add (mul (J0 s0 a) (J2 s0 s1 s2 b)) (mul (J2 s0 s1 s2 a) (J0 s0 b))) (mul (J1 s0 s1 a) (J1 s0 s1 b))
  | pow a k => P2 (J0 s0 a) (J1 s0 s1 a) (J2 s0 s1 s2 a) k
  | sh a i k => add (add (mul (J0 s0 a) (P2 (s0 i) (s1 i) (s2 i) k)) (mul (J2 s0 s1 s2 a) (pow (s0 i) k)))
      (mul (J1 s0 s1 a) (P1 (s0 i) (s1 i) k))

def Ex (t y a b d : R) : Prop := ∃ r, y = a + t * b + t^2 * d + t^3 * r

theorem Ex.mul {t y a b d y' a' b' d' : R} (h : Ex t y a b d) (h' : Ex t y' a' b' d') :
    Ex t (y*y') (a*a') (a*b' + b*a') (a*d' + d*a' + b*b') := by
  obtain ⟨r, rfl⟩ := h; obtain ⟨r', rfl⟩ := h'
  exact ⟨a*r' + b*d' + d*b' + r*a' + t*(b*r' + d*d' + r*b') + t^2*(d*r' + r*d') + t^3*(r*r'), by ring⟩

theorem half (k : ℕ) : (((k+2)*(k+1)/2 : ℕ) : R) * 2 = (k+2)*(k+1) := by
  have h : 2 ∣ (k+2)*(k+1) := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨(m+1)*(k+1), by subst hm; ring⟩
    · exact ⟨(k+2)*(m+1), by subst hm; ring⟩
  have := Nat.div_mul_cancel h
  exact_mod_cast congrArg (Nat.cast : ℕ → R) this

theorem ex_pow (x : ℕ → R) (t y : R) (a0 a1 a2 : E) (h : Ex t y (val x a0) (val x a1) (val x a2)) (k : ℕ) :
    Ex t (y^k) (val x a0 ^ k) (val x (P1 a0 a1 k)) (val x (P2 a0 a1 a2 k)) := by
  have tri : ∀ k, (((k+3)*(k+2)/2 : ℕ)) = (k+2)*(k+1)/2 + (k+2) := by
    intro k
    have : (k+3)*(k+2) = (k+2)*(k+1) + (k+2)*2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  induction k with
  | zero => exact ⟨0, by simp [P1, P2, val]⟩
  | succ k ih =>
    have h2 := h.mul ih
    rw [pow_succ', pow_succ']
    convert h2 using 1
    · cases k with
      | zero => simp [P1, val]
      | succ k => simp only [P1, val, Int.ofNat_eq_natCast, Int.cast_natCast]; push_cast; ring
    · cases k with
      | zero => simp [P1, P2, val]
      | succ k =>
        cases k with
        | zero => simp [P1, P2, val]; ring
        | succ k =>
          simp only [P1, P2, val, Int.ofNat_eq_natCast, Int.cast_natCast, tri]; push_cast; ring

theorem jet (x : ℕ → R) (t : R) (s0 s1 s2 : ℕ → E) (y : ℕ → R)
    (hy : ∀ i, y i = val x (s0 i) + t * val x (s1 i) + t^2 * val x (s2 i)) (e : E) :
    Ex t (val y e) (val x (J0 s0 e)) (val x (J1 s0 s1 e)) (val x (J2 s0 s1 s2 e)) := by
  have hv : ∀ i, Ex t (y i) (val x (s0 i)) (val x (s1 i)) (val x (s2 i)) := fun i => ⟨0, by rw [hy i]; ring⟩
  induction e with
  | c k => exact ⟨0, by simp [J0, J1, J2, val]⟩
  | v i => exact hv i
  | add a b ha hb =>
    obtain ⟨r, h1⟩ := ha; obtain ⟨r', h2⟩ := hb
    exact ⟨r + r', by simp only [val, J0, J1, J2]; rw [h1, h2]; ring⟩
  | mul a b ha hb => exact ha.mul hb
  | pow a k ha => exact ex_pow x t _ _ _ _ ha k
  | sh a i k ha =>
    have := ha.mul (ex_pow x t _ _ _ _ (hv i) k)
    simpa only [val, J0, J1, J2] using this

theorem order1 [IsDomain R] (x : ℕ → R) (t : R) (ht : t ≠ 0) (s0 s1 s2 : ℕ → E) (y : ℕ → R)
    (hy : ∀ i, y i = val x (s0 i) + t * val x (s1 i) + t^2 * val x (s2 i)) (e : E) (h : val y e = 0)
    (h0 : val x (J0 s0 e) = 0) : ∃ r, val x (J1 s0 s1 e) = t * r := by
  obtain ⟨r, h1⟩ := jet x t s0 s1 s2 y hy e
  refine ⟨-(val x (J2 s0 s1 s2 e) + t * r), mul_left_cancel₀ ht ?_⟩
  rw [h, h0] at h1; linear_combination -h1

theorem order2 [IsDomain R] (x : ℕ → R) (t : R) (ht : t ≠ 0) (s0 s1 s2 : ℕ → E) (y : ℕ → R)
    (hy : ∀ i, y i = val x (s0 i) + t * val x (s1 i) + t^2 * val x (s2 i)) (e : E) (h : val y e = 0)
    (h0 : val x (J0 s0 e) = 0) (h1' : val x (J1 s0 s1 e) = 0) : ∃ r, val x (J2 s0 s1 s2 e) = t * r := by
  obtain ⟨r, h1⟩ := jet x t s0 s1 s2 y hy e
  refine ⟨-r, mul_left_cancel₀ (pow_ne_zero 2 ht) ?_⟩
  rw [h, h0, h1'] at h1; linear_combination -h1

/-- independence of a variable that does not occur -/
theorem val_indep (j : ℕ) (x y : ℕ → R) (h : ∀ i, i ≠ j → x i = y i) (e : E) (he : deg j e = 0) :
    val x e = val y e := by
  induction e with
  | c k => rfl
  | v i =>
    by_cases hi : i = j
    · subst hi; simp [deg] at he
    · exact h i hi
  | add a b ha hb =>
    simp only [deg] at he
    by_cases h' : deg j a ≤ deg j b
    · simp only [Nat.ble_eq_true_of_le h', Bool.cond_true] at he
      simp only [val, ha (by omega), hb he]
    · have : Nat.ble (deg j a) (deg j b) = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h'
      simp only [this, Bool.cond_false] at he; omega
  | mul a b ha hb => simp only [deg] at he; simp only [val, ha (by omega), hb (by omega)]
  | pow a k ha =>
    simp only [deg, mul_eq_zero] at he
    rcases he with rfl | he
    · simp [val]
    · simp only [val, ha he]
  | sh a i k ha =>
    simp only [deg] at he
    by_cases hi : i = j
    · subst hi; simp only [Nat.beq_refl, Bool.cond_true] at he
      obtain rfl : k = 0 := by omega
      simp only [val, pow_zero, ha (by omega)]
    · have : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hi
      simp only [this, Bool.cond_false] at he
      simp only [val, ha he, h i hi]

end Silent.E
