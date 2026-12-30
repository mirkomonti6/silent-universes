import Mm.CertG1
import Mm.CertG2
import Mm.CertG3
import Mm.CertG4
/-! The common zeros of the conditions modulo 32003 at `G = 7`, `H = 0`. -/
set_option maxRecDepth 100000
namespace Silent.Loc
open Silent.E
variable {κ : Type*} [Field κ]

theorem nz (hp : (32003 : κ) = 0) (n : ℕ) (hn : Nat.Coprime n 32003) : (n : κ) ≠ 0 := by
  intro h
  have h1 := Nat.gcd_eq_gcd_ab n 32003
  rw [hn] at h1
  have h2 := congrArg (Int.cast : ℤ → κ) h1
  push_cast at h2
  rw [h, hp] at h2; simp at h2

theorem vcp (hp : (32003 : κ) = 0) (z : ℕ → κ) : val z cp = 0 := by simp [cp, val, hp]

section
variable (z : ℕ → κ)
theorem veb : val z eb = z 1 := by simp [eb, val]
theorem veR : val z eR = z 2 := by simp [eR, val]
theorem veB : val z eB = z 3 := by simp [eB, val]
theorem vem : val z em = z 5 := by simp [em, val]
theorem veRB : val z eRB = z 2 * z 3 := by simp [eRB, val]; try ring
theorem veBm : val z eBm = z 3 * z 5 := by simp [eBm, val]; try ring
theorem vemL : val z emL = z 5 - z 6 := by simp [emL, val]; try ring
theorem veBL : val z eBL = z 3 ^ 2 - 3 * z 6 := by simp [eBL, val]; try ring
theorem vemR : val z emR = z 5 - 63 * z 2 := by simp [emR, val]; try ring
theorem veLR : val z eLR = z 6 - 49 * z 2 := by simp [eLR, val]; try ring
theorem veRb : val z eRb = 3 * z 2 - z 1 ^ 2 := by simp [eRb, val]; try ring
theorem veLb : val z eLb = 12 * z 6 - 784 * z 1 ^ 2 := by simp [eLb, val]; try ring
theorem vemb : val z emb = 6 * z 5 - 6 * z 6 - 112 * z 1 ^ 2 := by simp [emb, val]; try ring
theorem veQ : val z eQ = (z 3 + 7 * z 1) * (z 3 - 14 * z 1) := by simp [eQ, val]; try ring
theorem veR3 : val z eR3 = z 2 - 3 * z 1 ^ 2 := by simp [eR3, val]; try ring
theorem veEE : val z eEE = 7 * z 2 - 2 * z 5 := by simp [eEE, val]; try ring
theorem veB1 : val z eB1 = z 3 + 7 * z 1 := by simp [eB1, val]; try ring
theorem veB2 : val z eB2 = z 3 - 14 * z 1 := by simp [eB2, val]; try ring
end

theorem cert_use' {R : Type*} [CommRing R] [IsDomain R] (x : ℕ → R) {den : ℤ} {ms : List E} {t : E}
    {l : List (E × E)} {w d} (h : chk w d (cert den ms t l) = true) (hd : (den : R) ≠ 0)
    (hm : ∀ m ∈ ms, val x m ≠ 0) (hl : ∀ p ∈ l, val x p.2 = 0) : val x t = 0 := by
  have h1 := chk_val w d _ h x
  simp only [cert, val, val_lc x l hl, mul_zero, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hd (val_pr x ms hm))

theorem one_ne : ((1 : ℤ) : κ) ≠ 0 := by simp

theorem pw {z : ℕ → κ} {e : E} {k : ℕ} (h : val z (pow e k) = 0) : val z e = 0 := by
  simp only [val] at h; exact pow_eq_zero_iff_of_pos_aux h
where
  pow_eq_zero_iff_of_pos_aux {a : κ} {k : ℕ} (h : a ^ k = 0) : a = 0 := by
    by_contra ha; exact pow_ne_zero k ha h

/-- the families, `L` finite -/
theorem glob (hp : (32003 : κ) = 0) (z : ℕ → κ) (h0 : val z S0 = 0) (h1 : val z S1 = 0) (h2 : val z S2 = 0)
    (h3 : val z S3 = 0) (h4 : val z S4 = 0) (hn : ¬ (z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 5 = 0)) :
    (z 1 ≠ 0 ∧ z 2 = 0 ∧ z 5 = 0 ∧ z 3 = -(7 * z 1)) ∨                      -- C1
    (z 1 ≠ 0 ∧ z 2 = 3 * z 1 ^ 2 ∧ z 5 = 0 ∧ z 3 = 14 * z 1) ∨              -- C2
    (z 1 = 0 ∧ z 3 = 0 ∧ z 2 ≠ 0 ∧ z 6 = 49 * z 2 ∧ z 5 = 63 * z 2) ∨       -- F1
    (z 1 = 0 ∧ z 2 = 0 ∧ z 3 ≠ 0 ∧ z 5 = z 6 ∧ z 3 ^ 2 = 3 * z 6) ∨         -- F4
    (z 1 ≠ 0 ∧ z 3 = 0 ∧ 3 * z 2 = z 1 ^ 2 ∧ 12 * z 6 = 784 * z 1 ^ 2 ∧
      6 * z 5 = 6 * z 6 + 112 * z 1 ^ 2) := by                               -- F23
  have hc := vcp hp z
  by_cases b0 : z 1 = 0
  · have e1 := pw (cert_use' z cert_G1 one_ne (by simp) (by simp [h0, h1, h2, h3, h4, hc, veb, b0]))
    rw [veRB] at e1
    rcases mul_eq_zero.1 e1 with r0 | B0
    · by_cases B0 : z 3 = 0
      · have e2 := pw (cert_use' z cert_G3 one_ne (by simp) (by simp [h0, h2, hc, veb, veR, veB, b0, r0, B0]))
        rw [vem] at e2; exact absurd ⟨b0, r0, B0, e2⟩ hn
      · have e2 := cert_use' z cert_G2a one_ne (by simp [veB, B0]) (by simp [h0, h1, h2, h3, hc, veb, veR, b0, r0])
        have e3 := cert_use' z cert_G2b one_ne (by simp [veB, B0]) (by simp [h0, h1, h2, h3, hc, veb, veR, b0, r0])
        rw [vemL] at e2; rw [veBL] at e3
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b0, r0, B0, by linear_combination e2, by linear_combination e3⟩)))
    · by_cases r0 : z 2 = 0
      · have e2 := pw (cert_use' z cert_G3 one_ne (by simp) (by simp [h0, h2, hc, veb, veR, veB, b0, r0, B0]))
        rw [vem] at e2; exact absurd ⟨b0, r0, B0, e2⟩ hn
      · have e2 := pw (cert_use' z cert_G4a one_ne (by simp [veR, r0]) (by simp [h0, h2, h4, hc, veb, veB, b0, B0]))
        have e3 := pw (cert_use' z cert_G4b one_ne (by simp [veR, r0]) (by simp [h0, h2, h4, hc, veb, veB, b0, B0]))
        rw [vemR] at e2; rw [veLR] at e3
        exact Or.inr (Or.inr (Or.inl ⟨b0, B0, r0, by linear_combination e3, by linear_combination e2⟩))
  · have e1 := pw (cert_use' z cert_G5 one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc]))
    rw [veBm] at e1
    rcases mul_eq_zero.1 e1 with B0 | m0
    · have e2 := cert_use' z cert_G6a one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc, veB, B0])
      have e3 := cert_use' z cert_G6b one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc, veB, B0])
      have e4 := cert_use' z cert_G6c one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc, veB, B0])
      rw [veRb] at e2; rw [veLb] at e3; rw [vemb] at e4
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b0, B0, by linear_combination e2, by linear_combination e3,
        by linear_combination e4⟩)))
    · have e2 := pw (cert_use' z cert_G7 one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc, vem, m0]))
      rw [veQ] at e2
      rcases mul_eq_zero.1 e2 with q | q
      · have e3 := pw (cert_use' z cert_G8 one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, hc, vem, m0, veB1, q]))
        rw [veR] at e3
        exact Or.inl ⟨b0, e3, m0, by linear_combination q⟩
      · have e3 := cert_use' z cert_G9 one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc, vem, m0, veB2, q])
        rw [veR3] at e3
        exact Or.inr (Or.inl ⟨b0, by linear_combination e3, m0, by linear_combination q⟩)

/-- the families, `L` infinite -/
theorem globT (hp : (32003 : κ) = 0) (z : ℕ → κ) (h0 : val z T0 = 0) (h1 : val z T1 = 0) (h2 : val z T2 = 0)
    (h3 : val z T3 = 0) (h4 : val z T4 = 0) (hn : ¬ (z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 5 = 0)) :
    (z 1 ≠ 0 ∧ z 2 = 0 ∧ z 5 = 0 ∧ z 3 = -(7 * z 1)) ∨
    (z 1 ≠ 0 ∧ z 2 = 3 * z 1 ^ 2 ∧ z 5 = 0 ∧ z 3 = 14 * z 1) ∨
    (z 5 ≠ 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧ 7 * z 2 = 2 * z 5) := by
  have hc := vcp hp z
  by_cases m0 : z 5 = 0
  · have e2 := pw (cert_use' z cert_T2 one_ne (by simp) (by simp [h0, h1, h2, h3, h4, hc, vem, m0]))
    rw [veQ] at e2
    by_cases b0 : z 1 = 0
    · have B0 : z 3 = 0 := by rw [b0] at e2; simpa using e2
      have e3 := pw (cert_use' z cert_T6 one_ne (by simp) (by simp [h0, h1, h2, h3, h4, hc, vem, m0, veb, veB, b0, B0]))
      rw [veR] at e3; exact absurd ⟨b0, e3, B0, m0⟩ hn
    · rcases mul_eq_zero.1 e2 with q | q
      · have e3 := pw (cert_use' z cert_T3 one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, hc, vem, m0, veB1, q]))
        rw [veR] at e3
        exact Or.inl ⟨b0, e3, m0, by linear_combination q⟩
      · have e3 := cert_use' z cert_T4 one_ne (by simp [veb, b0]) (by simp [h0, h1, h2, h3, h4, hc, vem, m0, veB2, q])
        rw [veR3] at e3
        exact Or.inr (Or.inl ⟨b0, by linear_combination e3, m0, by linear_combination q⟩)
  · have e2 := cert_use' z cert_T1a one_ne (by simp [vem, m0]) (by simp [h0, h1, h2, h3, h4, hc])
    have e3 := cert_use' z cert_T1b one_ne (by simp [vem, m0]) (by simp [h0, h1, h2, h3, h4, hc])
    have e4 := cert_use' z cert_T1c one_ne (by simp [vem, m0]) (by simp [h0, h1, h2, h3, h4, hc])
    rw [veb] at e2; rw [veB] at e3; rw [veEE] at e4
    exact Or.inr (Or.inr ⟨m0, e2, e3, by linear_combination e4⟩)

end Silent.Loc
