import Mm.CurveAll
import Mm.CurveSide
namespace Silent.Curve
open Silent.E
variable {K : Type*} [Field K] [CharZero K]

theorem val_lie3 (δ : Derivation ℤ K K) (x : ℕ → K) (f : ℕ → E) (h : ∀ i < 3, δ (x i) = val x (f i))
    (h3 : δ (x 3) = 0) (h4 : δ (x 4) = 0) (f3 : val x (f 3) = 0) (f4 : val x (f 4) = 0)
    (e : E) (he : vb 5 e = true) : val x (lie f e 3) = δ (val x e) := by
  have := val_lie δ x f 5 (by
    intro i hi
    interval_cases i
    · exact h 0 (by norm_num)
    · exact h 1 (by norm_num)
    · exact h 2 (by norm_num)
    · rw [h3, f3]
    · rw [h4, f4]) e he
  rw [← this]; simp only [lie, val, f3, f4, mul_zero, add_zero]

/-- the assumptions of the curve case; `n = k1'`, the two equations are those of `s2'`, `s3'` -/
structure Hyp (D : Derivation ℤ K K) (a p q d e n L : K) : Prop where
  da : D a = n
  dp : D p = p * (a - p - d)
  dq : D q = q * (a - q - e)
  dd : D d = 0
  de : D e = 0
  dL : D L = 0
  eq2 : -3*a^2*p + 2*a^2*q - 2*a*p*q - a^2*d - 2*a*p*d - a*q*d - p*q*d - a*d^2 - p*d^2 - q*d^2 - d^3 + a^2*e - a*p*e + a*q*e - p*q*e - p*d*e - q*d*e - d^2*e + a*e^2 - p*e^2 - d*e^2 - 2*n*p + n*q - n*d + n*e + p*L + d*L = 0
  eq3 : 2*a^2*p - 3*a^2*q - 2*a*p*q + a^2*d + a*p*d - a*q*d - p*q*d + a*d^2 - q*d^2 - a^2*e - a*p*e - 2*a*q*e - p*q*e - p*d*e - q*d*e - d^2*e - a*e^2 - p*e^2 - q*e^2 - d*e^2 - e^3 + n*p - 2*n*q + n*d - n*e + q*L + e*L = 0
  ha : a ≠ 0
  h2 : p + d ≠ 0
  h3 : q + e ≠ 0
  h23 : p + d - (q + e) ≠ 0
  h12 : a - (p + d) ≠ 0
  h13 : a - (q + e) ≠ 0
  hs : a*p - a*q + d*(p+d) - e*(q+e) ≠ 0

/-- the point of the certificates -/
def pt (a p q d e : K) : ℕ → K
  | 0 => a
  | 1 => p
  | 2 => q
  | 3 => d
  | _ => e

theorem empty (D : Derivation ℤ K K) (a p q d e n L : K) (H : Hyp D a p q d e n L) : p = 0 ∧ q = 0 := by
  obtain ⟨da, dp, dq, dd, de, dL, eq2, eq3, ha, h2, h3, h23, h12, h13, hs⟩ := H
  set x := pt a p q d e with hx
  have vA : val x cA = a := by simp [cA, val, x, pt]
  have vP : val x cP = p := by simp [cP, val, x, pt]
  have vQ : val x cQ = q := by simp [cQ, val, x, pt]
  have v2 : val x cK2 = p + d := by simp [cK2, val, x, pt] <;> ring
  have v3 : val x cK3 = q + e := by simp [cK3, val, x, pt] <;> ring
  have v23 : val x cK23 = p + d - (q + e) := by simp [cK23, val, x, pt] <;> ring
  have vA2 : val x cA2 = a - (p + d) := by simp [cA2, val, x, pt] <;> ring
  have vA3 : val x cA3 = a - (q + e) := by simp [cA3, val, x, pt] <;> ring
  have vS : val x cS23 = a*p - a*q + d*(p+d) - e*(q+e) := by simp [cS23, val, x, pt] <;> ring
  have nA : val x cA ≠ 0 := by rw [vA]; exact ha
  have n2 : val x cK2 ≠ 0 := by rw [v2]; exact h2
  have n3 : val x cK3 ≠ 0 := by rw [v3]; exact h3
  have n23 : val x cK23 ≠ 0 := by rw [v23]; exact h23
  have nA2 : val x cA2 ≠ 0 := by rw [vA2]; exact h12
  have nA3 : val x cA3 ≠ 0 := by rw [vA3]; exact h13
  have nS : val x cS23 ≠ 0 := by rw [vS]; exact hs
  have dp' : D p = p * (a - (p + d)) := by rw [dp]; ring
  have dq' : D q = q * (a - (q + e)) := by rw [dq]; ring
  -- `p`, `q` cannot be nonzero constants
  have cp : D p = 0 → p = 0 := fun h => (mul_eq_zero.1 (dp' ▸ h)).resolve_right h12
  have cq : D q = 0 → q = 0 := fun h => (mul_eq_zero.1 (dq' ▸ h)).resolve_right h13
  have num : ∀ k : ℕ, D ((k : K)) = 0 := fun k => D.map_natCast k
  -- linear relations with constant coefficients
  have lin : ∀ (y : K) (m i j : ℕ), (m : K) ≠ 0 → m * y + i * d + j * e = 0 → D y = 0 := by
    intro y m i j hm h
    have h1 := congrArg D h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, num, dd, de, mul_zero, add_zero, map_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hm
  have hdet : -2 * val x cDet * n = val x cN1 := by
    have : val x cN1 + 2 * val x cDet * n = 0 := by
      simp only [cN1, cDet, val, x, pt]; push_cast
      linear_combination (-(p + q + d + e)) * (eq2 - eq3) + (p - q + d - e) * (eq2 + eq3)
    linear_combination -this
  have hdL : -2 * val x cDet * L = val x cNL := by
    have : val x cNL + 2 * val x cDet * L = 0 := by
      simp only [cNL, cDet, val, x, pt]; push_cast
      linear_combination (-p-q) * (eq2 - eq3) - (-3*p + 3*q - 2*d + 2*e) * (eq2 + eq3)
    linear_combination -this
  by_cases hpq : p + q = 0
  · have h1 := congrArg D hpq
    rw [map_add, map_zero, dp', dq'] at h1
    have h4 : p * (p + d - (q + e)) = 0 := by linear_combination -h1 + (a - q - e) * hpq
    have hp := (mul_eq_zero.1 h4).resolve_right h23
    exact ⟨hp, by rw [hp, zero_add] at hpq; exact hpq⟩
  have flow0 : ∀ i < 3, (D : K → K) (x i) = val x (fl0 i) + (if i = 0 then n else 0) := by
    intro i hi
    interval_cases i
    · simp [fl0, val, x, pt, da]
    · simp only [fl0, val, vP, vA2]; simp [x, pt, dp']
    · simp only [fl0, val, vQ, vA3]; simp [x, pt, dq']
  by_cases h0 : val x cDet = 0
  · -- the determinant vanishes
    have hN1 : val x cN1 = 0 := by rw [← hdet, h0]; ring
    have hNL : val x cNL = 0 := by rw [← hdL, h0]; ring
    -- derivative of a polynomial, with `a' = n` kept apart
    have der : ∀ f : E, vb 5 f = true → D (val x f) = val x (pd 0 f) * n + val x (lie fl0 f 3) := by
      intro f hf
      rw [deriv_val D x 5 f hf]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lie, val]
      rw [flow0 0 (by norm_num), flow0 1 (by norm_num), flow0 2 (by norm_num)]
      rw [show D (x 3) = 0 from dd, show D (x 4) = 0 from de]
      simp [fl0, val]; ring
    have hF2 : val x tF2 = 0 := by
      have h1 := der cDet (by decide +kernel)
      rw [h0, map_zero] at h1
      have h4 := chkH_val _ _ _ _ _ cF2 x
      simp only [val] at h4; push_cast at h4
      have h5 : val x (pd 0 cDet) = 0 := by simp [cDet, pd, val]
      rw [h5] at h1
      linear_combination -h4 - h1
    have hp0 : p ≠ 0 → q ≠ 0 → False := by
      intro hp hq
      have nP : val x cP ≠ 0 := by rw [vP]; exact hp
      have e0 := cert_use x cert_h0 (by norm_num) (by simp [n23, nS]) (by simp [h0, hN1, hF2])
      have e1 := cert_use x cert_h1 (by norm_num) (by simp [n23, nS]) (by simp [h0, hN1, hF2])
      have d0 := der tH0 (by decide +kernel)
      have d1 := der tH1 (by decide +kernel)
      rw [e0, map_zero] at d0
      rw [e1, map_zero] at d1
      have eE : val x tEl = 0 := by
        have h4 := chkH_val _ _ _ _ _ cEl x
        simp only [val] at h4
        have h5 : ((-1 : ℤ) : K) = -1 := by push_cast; ring
        have h6 : val x (pd 0 tH0) * val x (lie fl0 tH1 3) - val x (pd 0 tH1) * val x (lie fl0 tH0 3) = 0 := by
          linear_combination val x (pd 0 tH1) * d0 - val x (pd 0 tH0) * d1
        push_cast at h4
        have h8 : (-2 : K) * val x tEl = 0 := by linear_combination h4 - h6
        exact (mul_eq_zero.1 h8).resolve_left (by norm_num)
      have hde := cert_use x cert_de (by norm_num) (by simp [nP, nA2, nA]) (by simp [e0, e1, h0, eE])
      have hde' : d + e = 0 := by
        rw [← hde]; simp [tDE, val, x, pt] <;> ring
      have hd : d = -e := by linear_combination hde'
      have h5 : (p + q) * (p - q - e) = 0 := by
        have : val x cDet = (p + q) * (p - q - e) := by
          simp only [cDet, val, x, pt]; rw [hd]; push_cast; ring
        rw [← this, h0]
      have h6 := (mul_eq_zero.1 h5).resolve_left hpq
      have h7 : D p = D q := by
        have := congrArg D h6
        simp only [map_sub, de, map_zero, sub_zero] at this
        linear_combination this
      rw [dp', dq', hd] at h7
      have h8 : a * (p - q) = 0 := by linear_combination h7 + (p + q) * h6 - (p + q) * h6 + (p + q) * h6
      have h9 := (mul_eq_zero.1 h8).resolve_left ha
      exact h23 (by rw [hd]; linear_combination 2 * h6 - h9)
    have two : ((2:ℕ):K) ≠ 0 := by norm_num
    by_cases hp : p = 0
    · refine ⟨hp, ?_⟩
      by_contra hq
      have h5 : val x tF2 = -(q * (a - (q+e))) * (2*q + d + 2*e) := by
        simp only [tF2, val, x, pt]; rw [hp]; push_cast; ring
      rw [hF2] at h5
      have h6 := (mul_eq_zero.1 h5.symm).resolve_left (neg_ne_zero.2 (mul_ne_zero hq h13))
      exact hq (cq (lin q 2 1 2 two (by push_cast; linear_combination h6)))
    · by_cases hq : q = 0
      · exfalso
        have h5 : val x tF2 = (p * (a - (p+d))) * (2*p + 2*d + e) := by
          simp only [tF2, val, x, pt]; rw [hq]; push_cast; ring
        rw [hF2] at h5
        have h6 := (mul_eq_zero.1 h5.symm).resolve_left (mul_ne_zero hp h12)
        exact hp (cp (lin p 2 2 1 two (by push_cast; linear_combination h6)))
      · exact (hp0 hp hq).elim
  · -- the determinant does not vanish: `δ = det * D`
    let δ : Derivation ℤ K K := (-2 * val x cDet) • D
    have hδ : ∀ y, δ y = -2 * val x cDet * D y := fun y => rfl
    have der : ∀ f : E, vb 5 f = true → val x (lie fl f 3) = -2 * val x cDet * D (val x f) := by
      intro f hf
      refine (val_lie3 δ x fl ?_ ?_ ?_ (by simp [fl, val]) (by simp [fl, val]) f hf).trans (hδ _)
      · intro i hi
        interval_cases i
        · rw [hδ, show x 0 = a from rfl, da]; exact hdet
        · rw [hδ, show x 1 = p from rfl, dp']; simp only [fl, val, vP, vA2]; push_cast; ring
        · rw [hδ, show x 2 = q from rfl, dq']; simp only [fl, val, vQ, vA3]; push_cast; ring
      · rw [hδ, show x 3 = d from rfl, dd, mul_zero]
      · rw [hδ, show x 4 = e from rfl, de, mul_zero]
    -- constant multiples
    have cz : ∀ (k : K) (f g : E), k ≠ 0 → vb 5 f = true → val x f = 0 →
        val x (lie fl f 3) + k * val x g = 0 → val x g = 0 := by
      intro k f g hk hf h1 h4
      rw [der f hf, h1, map_zero, mul_zero, zero_add] at h4
      exact (mul_eq_zero.1 h4).resolve_left hk
    have eQ : val x gQ = 0 := by
      have h1 := chkH_val _ _ _ _ _ cQ0 x
      simp only [val] at h1
      rw [der cNL (by decide +kernel), der cDet (by decide +kernel), ← hdL] at h1
      simp only [Derivation.leibniz, smul_eq_mul, dL] at h1
      have t : D (-2 : K) = 0 := by
        have := num 2; push_cast at this; rw [map_neg, this, neg_zero]
      rw [t, vP, vQ] at h1
      push_cast at h1
      have h4 : (4 * val x cDet * val x cS23 * (p + q)) * val x gQ = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) nS) hpq)
    have eR1 : val x gR1 = 0 := cz (-2) gQ gR1 (by norm_num) (by decide +kernel) eQ
      (by have := chkH_val _ _ _ _ _ cdR1 x; simp only [val] at this; push_cast at this; exact this)
    have eQt := cert_use x cert_Qt (by norm_num) (by simp [nA2, nA3, nA, h0]) (by simp [eQ, eR1])
    have eW1 : val x gW1 = 0 := cz (-2) gQt gW1 (by norm_num) (by decide +kernel) eQt
      (by have := chkH_val _ _ _ _ _ cdW1 x; simp only [val] at this; push_cast at this; exact this)
    have eT1 := cert_use x cert_T1 (by norm_num) (by simp [h0]) (by simp [eQ, eQt, eW1])
    have eT3 := cert_use x cert_T3 (by norm_num) (by simp [h0]) (by simp [eQ, eQt, eW1])
    have eT0 := cert_use x cert_T0 (by norm_num) (by simp [h0]) (by simp [eQ, eQt, eW1, eT1, eT3])
    have eT2 := cert_use x cert_T2 (by norm_num) (by simp [h0, n2, n3]) (by simp [eQ, eQt, eW1, eT1, eT3])
    have eT4 := cert_use x cert_T4 (by norm_num) (by simp [h0, n2, n3]) (by simp [eQ, eQt, eW1, eT1, eT3])
    have eW2 : val x gW2 = 0 := cz (-2) gT2 gW2 (by norm_num) (by decide +kernel) eT2
      (by have := chkH_val _ _ _ _ _ cdW2 x; simp only [val] at this; push_cast at this; exact this)
    have eW3 : val x gW3 = 0 := cz (-2) gT3 gW3 (by norm_num) (by decide +kernel) eT3
      (by have := chkH_val _ _ _ _ _ cdW3 x; simp only [val] at this; push_cast at this; exact this)
    by_cases hp : p = 0
    · refine ⟨hp, ?_⟩
      by_contra hq
      have nQ : val x cQ ≠ 0 := by rw [vQ]; exact hq
      have h5 := cert_use x cert_p0 (by norm_num) (by simp [nQ, nA3, nS])
        (by simp [eQ, eQt, eW1, eT0, eT1, eT2, eW2, vP, hp])
      refine hq (cq (lin q 26 19 30 (by norm_num) ?_))
      rw [← h5]; simp only [tP0, val, x, pt]; push_cast; ring
    by_cases hq : q = 0
    · exfalso
      have nP : val x cP ≠ 0 := by rw [vP]; exact hp
      have h5 := cert_use x cert_q0z (by norm_num) (by simp [nP, nA2, nS])
        (by simp [eQ, eQt, eW1, eT0, eT1, eT2, eW2, vQ, hq])
      refine hp (cp (lin p 26 30 19 (by norm_num) ?_))
      rw [← h5]; simp only [tQ0, val, x, pt]; push_cast; ring
    exfalso
    have nP : val x cP ≠ 0 := by rw [vP]; exact hp
    have nQ : val x cQ ≠ 0 := by rw [vQ]; exact hq
    have u3 := cert_use x cert_U3 (by norm_num) (by simp [nA, h0]) (by simp [eT0, eT1, eT2, eT3, eT4, eW2, eW3])
    have u6 := cert_use x cert_U6 (by norm_num) (by simp [nA, h0]) (by simp [eT0, eT1, eT2, eT3, eT4, eW2, eW3])
    have u7 := cert_use x cert_U7 (by norm_num) (by simp [nA, h0]) (by simp [eT0, eT1, eT2, eT3, eT4, eW2, eW3])
    have u8 := cert_use x cert_U8 (by norm_num) (by simp [nA, h0, nS]) (by simp [eT0, eT1, eT2, eT3, eT4, eW2, eW3])
    have q0 := cert_use x cert_q0 (by norm_num) (by simp [nP, nQ, nS]) (by simp [eT0, eT1, eT2, eT3, eT4, u3, u6, u7, u8])
    have q1 := cert_use x cert_q1 (by norm_num) (by simp [nP, nQ, nS]) (by simp [eT0, eT1, eT2, eT3, eT4, u3, u6, u7, u8])
    have q2 := cert_use x cert_q2 (by norm_num) (by simp [nP, nQ, nS]) (by simp [eT0, eT1, eT2, eT3, eT4, u3, u6, u7, u8])
    have q3 := cert_use x cert_q3 (by norm_num) (by simp [nP, nQ, nS]) (by simp [eT0, eT1, eT2, eT3, eT4, u3, u6, u7, u8])
    have q4 := cert_use x cert_q4 (by norm_num) (by simp [nP, nQ, nS]) (by simp [eT0, eT1, eT2, eT3, eT4, u3, u6, u7, u8])
    have eD : val x gDq = 0 := cz (-2) gq0 gDq (by norm_num) (by decide +kernel) q0
      (by have := chkH_val _ _ _ _ _ cdDq x; simp only [val] at this; push_cast at this; exact this)
    exact nA (cert_use x cert_fin (by norm_num) (by simp [nA]) (by simp [q0, q1, q2, q3, q4, eD]))

end Silent.Curve
