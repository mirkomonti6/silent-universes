import Mm.RowsChk
import Mm.Chain0
import Mm.Chain1
import Mm.Chain2
import Mm.Chain3
namespace Silent
open E

variable {K : Type*} [Field K] [CharZero K]

/-- fifth derivative of the first condition -/
def F5' : E := lie flow F4 6

theorem val_lie6 (D : Derivation ℤ K K) (x : ℕ → K) (hx : ∀ i < 6, D (x i) = val x (flow i))
    (h6 : D (x 6) = 0) (e : E) (he : vb 7 e = true) : val x (lie flow e 6) = D (val x e) := by
  have h := val_lie D x flow 7 (by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact hx i h
    · subst h; rw [h6]; simp [flow, val]) e he
  rw [← h]; simp [lie, val, flow]

theorem vF0 : vb 7 F0 = true := by decide +kernel
theorem vF1 : vb 7 F1 = true := by decide +kernel
theorem vF2 : vb 7 F2 = true := by decide +kernel
theorem vF3 : vb 7 F3 = true := by decide +kernel
theorem vF4 : vb 7 F4 = true := by decide +kernel
theorem v1a : vb 7 C1a = true := by decide +kernel
theorem v1c : vb 7 C1c = true := by decide +kernel
theorem v1e : vb 7 C1e = true := by decide +kernel
theorem v2a : vb 7 C2a = true := by decide +kernel
theorem v2c : vb 7 C2c = true := by decide +kernel
theorem v2e : vb 7 C2e = true := by decide +kernel

/-- the point of `K` given by the seven invariants -/
structure Flow (D : Derivation ℤ K K) (x : ℕ → K) : Prop where
  hx : ∀ i < 6, D (x i) = val x (flow i)
  h6 : D (x 6) = 0

theorem step (D : Derivation ℤ K K) (x : ℕ → K) (h : Flow D x) (e e' : E) (he : vb 7 e = true)
    {w d wt v0} (hc : chkH w d wt v0 (add (lie flow e 6) (mul (c (-1)) e')) = true)
    (h0 : val x e = 0) : val x e' = 0 := by
  have h1 := chkH_val _ _ _ _ _ hc x
  have h2 := val_lie6 D x h.hx h.h6 e he
  simp only [val] at h1
  rw [h2, h0, map_zero] at h1
  push_cast at h1; linear_combination -h1

theorem F_all (D : Derivation ℤ K K) (x : ℕ → K) (h : Flow D x) (h0 : val x F0 = 0) :
    val x F1 = 0 ∧ val x F2 = 0 ∧ val x F3 = 0 ∧ val x F4 = 0 ∧ val x F5' = 0 := by
  have h1 := step D x h _ _ vF0 chain0 h0
  have h2 := step D x h _ _ vF1 chain1 h1
  have h3 := step D x h _ _ vF2 chain2 h2
  have h4 := step D x h _ _ vF3 chain3 h3
  exact ⟨h1, h2, h3, h4, by rw [F5', val_lie6 D x h.hx h.h6 _ vF4, h4, map_zero]⟩

theorem F0_zero (D : Derivation ℤ K K) (x : ℕ → K) (h : Flow D x) (X cc e Y : K)
    (hY : Y = -(val x gb) * X - val x psi * e)
    (dX : D X = -3 * val x kk1 * X - Y)
    (dc : D cc = -(val x kk) * cc - 3 * x 2 * e)
    (de : D e = -cc + (val x kk + val x gb) * e)
    (dY : D Y = -3 * x 5 * X - (2 * val x kk1 + 2 * val x kk) * Y - 2 * val x psi * cc)
    (hP : val x PP ≠ 0) (hV : ¬ (X = 0 ∧ cc = 0 ∧ e = 0)) : val x F0 = 0 := by
  have L := fun e he => (val_lie6 D x h.hx h.h6 e he).symm
  -- derivative of a linear form
  have key : ∀ a b d a' b' d' : E, vb 7 a = true → vb 7 b = true → vb 7 d = true →
      val x (add (DVa a) (neg a')) = 0 → val x (add (DVc b d) (neg b')) = 0 →
      val x (add (DVe a b d) (neg d')) = 0 →
      val x a * X + val x b * cc + val x d * e = 0 → val x a' * X + val x b' * cc + val x d' * e = 0 := by
    intro a b d a' b' d' ha hb hd h1 h2 h3 h0
    have h4 := congrArg D h0
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_zero, L a ha, L b hb, L d hd, dX, dc, de, hY] at h4
    simp only [DVa, DVc, DVe, neg, val] at h1 h2 h3
    push_cast at h1 h2 h3
    linear_combination h4 - X * h1 - cc * h2 - e * h3
  have g1 : vb 7 gb = true := by decide +kernel
  have g2 : vb 7 psi = true := by decide +kernel
  have r1 : val x C1a * X + val x C1c * cc + val x C1e * e = 0 := by
    have h1 := chkH_val _ _ _ _ _ row1a x
    have h2 := chkH_val _ _ _ _ _ row1c x
    have h3 := chkH_val _ _ _ _ _ row1e x
    have h4 := congrArg D hY
    have h5 := L (neg gb) (by decide +kernel)
    have h6 := L (neg psi) (by decide +kernel)
    simp only [neg, val] at h5 h6; push_cast at h5 h6
    have e1 : D Y = D ((-1) * val x gb) * X + (-1) * val x gb * D X + D ((-1) * val x psi) * e
        + (-1) * val x psi * D e := by
      rw [h4]; simp only [map_sub, map_neg, Derivation.leibniz, smul_eq_mul, neg_mul]; simp; ring
    rw [h5, h6, dX, de, dY, hY] at e1
    simp only [DVa, DVc, DVe, neg, val] at h1 h2 h3
    have z : val x (lie flow (c 0) 6) = 0 := by
      rw [← L (c 0) (by decide)]; simp [val]
    rw [z] at h2
    push_cast at h1 h2 h3
    linear_combination -(X * h1 + cc * h2 + e * h3) - e1
  have r2 := key _ _ _ _ _ _ v1a v1c v1e (chkH_val _ _ _ _ _ row2a x) (chkH_val _ _ _ _ _ row2c x)
    (chkH_val _ _ _ _ _ row2e x) r1
  have r3 := key _ _ _ _ _ _ v2a v2c v2e (chkH_val _ _ _ _ _ row3a x) (chkH_val _ _ _ _ _ row3c x)
    (chkH_val _ _ _ _ _ row3e x) r2
  have hd := chkH_val _ _ _ _ _ rowdet x
  simp only [det3, neg, val] at hd
  push_cast at hd
  generalize val x C1a = a1 at *; generalize val x C1c = b1 at *; generalize val x C1e = d1 at *
  generalize val x C2a = a2 at *; generalize val x C2c = b2 at *; generalize val x C2e = d2 at *
  generalize val x C3a = a3 at *; generalize val x C3c = b3 at *; generalize val x C3e = d3 at *
  generalize val x F0 = f at *; generalize val x PP = P at *
  have t1 : P ^ 3 * f * X = 0 := by
    linear_combination (3/4 * (b2*d3-d2*b3)) * r1 - (3/4 * (b1*d3-d1*b3)) * r2 + (3/4 * (b1*d2-d1*b2)) * r3 - X/4 * hd
  have t2 : P ^ 3 * f * cc = 0 := by
    linear_combination -(3/4 * (a2*d3-d2*a3)) * r1 + (3/4 * (a1*d3-d1*a3)) * r2 - (3/4 * (a1*d2-d1*a2)) * r3 - cc/4 * hd
  have t3 : P ^ 3 * f * e = 0 := by
    linear_combination (3/4 * (a2*b3-b2*a3)) * r1 - (3/4 * (a1*b3-b1*a3)) * r2 + (3/4 * (a1*b2-b1*a2)) * r3 - e/4 * hd
  by_contra hf
  have hPf : P ^ 3 * f ≠ 0 := mul_ne_zero (pow_ne_zero _ hP) hf
  exact hV ⟨(mul_eq_zero.1 t1).resolve_left hPf, (mul_eq_zero.1 t2).resolve_left hPf, (mul_eq_zero.1 t3).resolve_left hPf⟩

end Silent
