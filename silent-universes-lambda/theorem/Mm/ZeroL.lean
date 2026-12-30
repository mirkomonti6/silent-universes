import Mm.Setup
import Mm.ZeroLDer
import Mm.ZeroLCert
import Mm.ZeroLVac
set_option maxRecDepth 100000
/-! `Λ = 0`: the state moves only along its own flow and by scaling. -/
namespace Silent
open E
variable {K : Type*} [Field K] [CharZero K] {D E : Derivation ℤ K K} {k1 k2 k3 s1 s2 s3 c2 c3 : K}

/-- states of Kasner type, `k_a' = -(k₁+k₂+k₃) k_a` -/
theorem kasner (S : Sys D E k1 k2 k3 s1 s2 s3 0 c2 c3) (n1 : k1 ≠ 0)
    (h1 : D k1 = -(k1+k2+k3) * k1) (h2 : D k2 = -(k1+k2+k3) * k2) (h3 : D k3 = -(k1+k2+k3) * k3) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have e1 : s1 = (k1+k2+k3)*k1 - k1*k1 := by have := S.dk1; rw [h1] at this; linear_combination this
  have e2 : s2 = (k1+k2+k3)*k2 - k2*k2 := by have := S.dk2; rw [h2] at this; linear_combination this
  have e3 : s3 = (k1+k2+k3)*k3 - k3*k3 := by have := S.dk3; rw [h3] at this; linear_combination this
  have a2 := S.comm k2; have a3 := S.comm k3
  rw [h2, S.ek2] at a2; rw [h3, S.ek3] at a3
  simp only [Derivation.leibniz, map_sub, map_add, map_neg, smul_eq_mul, h1, h2, S.dc2, S.ek2, S.ek3] at a2
  simp only [Derivation.leibniz, map_sub, map_add, map_neg, smul_eq_mul, h1, h3, S.dc3, S.ek2, S.ek3] at a3
  obtain ⟨X, hX⟩ : ∃ X, X = E k1 := ⟨_, rfl⟩
  have g2 : (X + (k1-k2)*c2 + (k1-k3)*c3) * k2 + (k1-k2)^2*c2 = 0 := by rw [hX]; linear_combination a2
  have g3 : (X + (k1-k2)*c2 + (k1-k3)*c3) * k3 + (k1-k3)^2*c3 = 0 := by rw [hX]; linear_combination a3
  have hY : E s1 = (X + (k1-k2)*c2 + (k1-k3)*c3) * k1 + (k1+k2+k3)*X - 2*k1*X := by
    rw [e1]; simp only [Derivation.leibniz, map_sub, map_add, smul_eq_mul, S.ek2, S.ek3, ← hX]; ring
  have r := S.r0
  rw [hY, ← hX, e1, e2, e3] at r
  have e0 : X + (k1-k2)*c2 + (k1-k3)*c3 = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero n1 S.k23) (mul_ne_zero S.k12 S.k13)) ?_
    linear_combination (k1-k2)*(k1-k3)*r - (k2+k3)*(k1-k2)*(k1-k3)*g2 + (k2+k3)*(k1-k2)*(k1-k3)*g3
  rw [e0] at g2 g3 hY
  have z2 : c2 = 0 := mul_left_cancel₀ (pow_ne_zero 2 S.k12) (by linear_combination g2)
  have z3 : c3 = 0 := mul_left_cancel₀ (pow_ne_zero 2 S.k13) (by linear_combination g3)
  have x0 : X = 0 := by linear_combination e0 - (k1-k2)*z2 - (k1-k3)*z3
  exact ⟨by rw [← hX, x0], by rw [hY, x0]; ring, z2, z3⟩

/-- a fixed point of the flow up to scale is of Kasner type -/
theorem fixedPoint (S : Sys D E k1 k2 k3 s1 s2 s3 0 c2 c3) (n1 : k1 ≠ 0) (g : K)
    (h1 : D k1 = g * k1) (h2 : D k2 = g * k2) (h3 : D k3 = g * k3)
    (g1 : D s1 = 2 * g * s1) (g2 : D s2 = 2 * g * s2) (g3 : D s3 = 2 * g * s3) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have e1 : s1 = -k1^2 - g*k1 := by have := S.dk1; rw [h1] at this; linear_combination this
  have e2 : s2 = -k2^2 - g*k2 := by have := S.dk2; rw [h2] at this; linear_combination this
  have e3 : s3 = -k3^2 - g*k3 := by have := S.dk3; rw [h3] at this; linear_combination this
  have f1 := S.ds1; have f2 := S.ds2; have f3 := S.ds3
  rw [g1] at f1; rw [g2] at f2; rw [g3] at f3
  rw [e1, e2, e3] at f1 f2 f3
  have r2 : 2*g^2 + 3*g*k1 + 3*g*k2 + 4*g*k3 + k1^2 + k1*k2 + 2*k1*k3 + k2^2 + 2*k2*k3 + 2*k3^2 = 0 :=
    mul_left_cancel₀ S.k12 (by linear_combination f2 - f1)
  have r3 : 2*g^2 + 3*g*k1 + 4*g*k2 + 3*g*k3 + k1^2 + 2*k1*k2 + k1*k3 + 2*k2^2 + 2*k2*k3 + k3^2 = 0 :=
    mul_left_cancel₀ S.k13 (by linear_combination f3 - f1)
  have u : g + k1 + k2 + k3 = 0 := mul_left_cancel₀ S.k23 (by linear_combination r3 - r2)
  have hg : g = -(k1+k2+k3) := by linear_combination u
  rw [hg] at h1 h2 h3
  exact kasner S n1 h1 h2 h3

theorem det0 {τ σ a b c d : K} (h : ¬ (τ = 0 ∧ σ = 0)) (h1 : τ*a + σ*b = 0) (h2 : τ*c + σ*d = 0) : a*d - b*c = 0 := by
  by_cases t : τ = 0
  · have s : σ ≠ 0 := fun s => h ⟨t, s⟩
    rw [t] at h1 h2
    have b0 : b = 0 := (mul_eq_zero.1 (by linear_combination h1 : σ*b = 0)).resolve_left s
    have d0 : d = 0 := (mul_eq_zero.1 (by linear_combination h2 : σ*d = 0)).resolve_left s
    rw [b0, d0]; ring
  · exact mul_left_cancel₀ t (by linear_combination d*h1 - b*h2)

/-- the coordinates of the state -/
def pt6 (H b q c v m : K) : ℕ → K
  | 0 => H | 1 => b | 2 => q | 3 => c | 4 => v | _ => m

theorem step6 (δ : Derivation ℤ K K) (x : ℕ → K) (F : ∀ i < 6, δ (x i) = val x (ZeroL.fl i)) (e e' : Silent.E) (n : ℤ)
    (w : ℕ) (d wt : List ℕ) (he : vb 6 e = true) (hn : (n:K) ≠ 0)
    (h : chkH w d wt 0 (add (lie ZeroL.fl e 6) (mul (Silent.E.c (-n)) e')) = true) (h0 : val x e = 0) : val x e' = 0 := by
  have h1 := chkH_val w d wt 0 _ h x
  have h2 := val_lie δ x ZeroL.fl 6 F e he
  rw [h0, map_zero] at h2
  simp only [val, h2, zero_add] at h1
  push_cast at h1
  exact (mul_eq_zero.1 (by linear_combination -h1 : (n:K) * val x e' = 0)).resolve_left hn

set_option maxHeartbeats 4000000 in
/-- if the state moves along its flow and by scaling only, there is no gradient -/
theorem curve0 (S : Sys D E k1 k2 k3 s1 s2 s3 0 c2 c3) (n1 : k1 ≠ 0) (τ σ : K)
    (h1 : E k1 = τ * D k1 + σ * k1) (h2 : E k2 = τ * D k2 + σ * k2) (h3 : E k3 = τ * D k3 + σ * k3)
    (g1 : E s1 = τ * D s1 + 2 * σ * s1) (g2 : E s2 = τ * D s2 + 2 * σ * s2) (g3 : E s3 = τ * D s3 + 2 * σ * s3) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  by_cases t0 : τ = 0 ∧ σ = 0
  · obtain ⟨t, s⟩ := t0
    refine ⟨by rw [h1, t, s]; ring, by rw [g1, t, s]; ring, ?_, ?_⟩
    · have := S.ek2; rw [h2, t, s] at this; exact (mul_eq_zero.1 (by linear_combination -this : (k1-k2)*c2 = 0)).resolve_left S.k12
    · have := S.ek3; rw [h3, t, s] at this; exact (mul_eq_zero.1 (by linear_combination -this : (k1-k3)*c3 = 0)).resolve_left S.k13
  have r := S.r0
  have x2 := S.ek2; have x3 := S.ek3; have y2 := S.es2; have y3 := S.es3
  rw [h2] at x2; rw [h3] at x3; rw [g2] at y2; rw [g3] at y3; rw [h1, g1] at r
  have dk1 := S.dk1; have dk2 := S.dk2; have dk3 := S.dk3
  have ds1 := S.ds1; have ds2 := S.ds2; have ds3 := S.ds3
  obtain ⟨H, hH⟩ : ∃ H, H = (k1+k2+k3)/3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (k1-H)/2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (k2-k3)/2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (s1+s2+s3)/3 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (s1-m)/2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (s2-s3)/2 := ⟨_, rfl⟩
  have K1 : k1 = H+2*b := by rw [hb]; ring
  have K2 : k2 = H-b+q := by rw [hb, hq, hH]; ring
  have K3 : k3 = H-b-q := by rw [hb, hq, hH]; ring
  have S1 : s1 = m+2*c := by rw [hc]; ring
  have S2 : s2 = m-c+v := by rw [hc, hv, hm]; ring
  have S3 : s3 = m-c-v := by rw [hc, hv, hm]; ring
  have n12 := sub_ne_zero.2 S.s12; have n13 := sub_ne_zero.2 S.s13; have n23 := sub_ne_zero.2 S.s23
  have e2 : D (2:K) = 0 := by exact_mod_cast D.map_natCast 2
  have e3 : D (3:K) = 0 := by exact_mod_cast D.map_natCast 3
  have i2 : D (2:K)⁻¹ = 0 := by rw [Derivation.leibniz_inv, e2, smul_zero]
  have i3 : D (3:K)⁻¹ = 0 := by rw [Derivation.leibniz_inv, e3, smul_zero]
  have dH : D H = -H^2 - 2*b^2 - 2/3*q^2 - m := by
    rw [hH]; simp only [div_eq_mul_inv, Derivation.leibniz, map_add, dk1, dk2, dk3, i3, smul_eq_mul]
    rw [K1, K2, K3, S1, S2, S3]; field_simp; ring
  have dm : D m = -3*H*m := by
    rw [hm]; simp only [div_eq_mul_inv, Derivation.leibniz, map_add, ds1, ds2, ds3, i3, smul_eq_mul]
    rw [K1, K2, K3, S1, S2, S3]; field_simp; ring
  have db : D b = -2*H*b - b^2 - c + q^2/3 := by
    rw [hb]; simp only [div_eq_mul_inv, Derivation.leibniz, map_sub, dk1, dH, i2, smul_eq_mul]
    rw [K1, S1]; field_simp; ring
  have dq : D q = -2*H*q + 2*b*q - v := by
    rw [hq]; simp only [div_eq_mul_inv, Derivation.leibniz, map_sub, dk2, dk3, i2, smul_eq_mul]
    rw [K2, K3, S2, S3]; field_simp; ring
  have dc : D c = -3*H*c + 3*b*c - 3*b*m - q*v := by
    rw [hc]; simp only [div_eq_mul_inv, Derivation.leibniz, map_sub, ds1, dm, i2, smul_eq_mul]
    rw [K1, K2, K3, S1, S2, S3]; field_simp; ring
  have dv : D v = -3*H*v - 3*b*v - 3*c*q - 3*m*q := by
    rw [hv]; simp only [div_eq_mul_inv, Derivation.leibniz, map_sub, ds2, ds3, i2, smul_eq_mul]
    rw [K1, K2, K3, S1, S2, S3]; field_simp; ring
  have F : ∀ i < 6, (3 • D) (pt6 H b q c v m i) = val (pt6 H b q c v m) (ZeroL.fl i) := by
    intro i hi
    interval_cases i <;> simp only [pt6, ZeroL.fl, val, Derivation.smul_apply, dH, db, dq, dc, dv, dm] <;> (norm_num; try ring)
  have a2 : τ * ((k1-k2) * D s2 - (s1-s2) * D k2) + σ * ((k1-k2) * (2*s2) - (s1-s2) * k2) = 0 := by
    linear_combination (k1-k2)*y2 - (s1-s2)*x2
  have a3 : τ * ((k1-k3) * D s3 - (s1-s3) * D k3) + σ * ((k1-k3) * (2*s3) - (s1-s3) * k3) = 0 := by
    linear_combination (k1-k3)*y3 - (s1-s3)*x3
  have a1 : τ * ((s1-s2)*(s1-s3)*((s2-s3)*D k1 + (k2-k3)*D s1) + ((k1-k3)*(s1-s2)+(k1-k2)*(s1-s3)) * (D s2*(s1-s3) - D s3*(s1-s2)))
      + σ * ((s1-s2)*(s1-s3)*((s2-s3)*k1 + (k2-k3)*(2*s1)) + ((k1-k3)*(s1-s2)+(k1-k2)*(s1-s3)) * (2*s2*(s1-s3) - 2*s3*(s1-s2))) = 0 := by
    linear_combination (s1-s2)*(s1-s3)*r + ((k1-k3)*(s1-s2)+(k1-k2)*(s1-s3)) * ((s1-s3)*y2 - (s1-s2)*y3)
  have d1 := det0 t0 a2 a3
  have d2 := det0 t0 a2 a1
  have d3 := det0 t0 a3 a1
  rw [dk2, dk3, ds2, ds3, K1, K2, K3, S1, S2, S3] at d1
  rw [dk1, dk2, ds1, ds2, ds3, K1, K2, K3, S1, S2, S3] at d2
  rw [dk1, dk3, ds1, ds2, ds3, K1, K2, K3, S1, S2, S3] at d3
  rw [S1, S2] at n12; rw [S1, S3] at n13; rw [S2, S3] at n23
  have c1 : 3*c - v ≠ 0 := fun h => n12 (by linear_combination h)
  have c2 : 3*c + v ≠ 0 := fun h => n13 (by linear_combination h)
  have two : (2:K) ≠ 0 := two_ne_zero
  set x := pt6 H b q c v m with hx
  have w0 : val x ZeroL.g0 = 0 := by
    refine mul_left_cancel₀ two ?_
    simp only [ZeroL.g0, val, x, pt6]; push_cast; linear_combination d1
  have p1 : val x ZeroL.g5 + val x ZeroL.g10 = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero two c1) ?_
    simp only [ZeroL.g5, ZeroL.g10, val, x, pt6]; push_cast; linear_combination -d2
  have p2 : val x ZeroL.g5 - val x ZeroL.g10 = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero two c2) ?_
    simp only [ZeroL.g5, ZeroL.g10, val, x, pt6]; push_cast; linear_combination -d3
  have w5 : val x ZeroL.g5 = 0 := mul_left_cancel₀ two (by linear_combination p1 + p2)
  have w10 : val x ZeroL.g10 = 0 := by linear_combination p1 - w5
  -- the time derivatives
  have w1 : val x ZeroL.g1 = 0 := step6 (3 • D) x F ZeroL.g0 ZeroL.g1 6 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d0 w0
  have w2 : val x ZeroL.g2 = 0 := step6 (3 • D) x F ZeroL.g1 ZeroL.g2 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d1 w1
  have w3 : val x ZeroL.g3 = 0 := step6 (3 • D) x F ZeroL.g2 ZeroL.g3 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d2 w2
  have w4 : val x ZeroL.g4 = 0 := step6 (3 • D) x F ZeroL.g3 ZeroL.g4 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d3 w3
  have w6 : val x ZeroL.g6 = 0 := step6 (3 • D) x F ZeroL.g5 ZeroL.g6 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d5 w5
  have w7 : val x ZeroL.g7 = 0 := step6 (3 • D) x F ZeroL.g6 ZeroL.g7 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d6 w6
  have w8 : val x ZeroL.g8 = 0 := step6 (3 • D) x F ZeroL.g7 ZeroL.g8 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d7 w7
  have w9 : val x ZeroL.g9 = 0 := step6 (3 • D) x F ZeroL.g8 ZeroL.g9 6 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d8 w8
  have w11 : val x ZeroL.g11 = 0 := step6 (3 • D) x F ZeroL.g10 ZeroL.g11 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d10 w10
  have w12 : val x ZeroL.g12 = 0 := step6 (3 • D) x F ZeroL.g11 ZeroL.g12 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d11 w11
  have w13 : val x ZeroL.g13 = 0 := step6 (3 • D) x F ZeroL.g12 ZeroL.g13 3 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d12 w12
  have w14 : val x ZeroL.g14 = 0 := step6 (3 • D) x F ZeroL.g13 ZeroL.g14 6 _ _ _ (by decide +kernel) (by norm_num) ZeroL.d13 w13
  by_cases m0 : m = 0
  · have fin := cert_use x ZeroL.cert_v (by norm_num) (by simp) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [w0, w1, w2, w3, w4, w5, w6, w7, w10, w11, w12, w13, by simp only [ZeroL.tm, val, x, pt6]; exact m0])
    simp only [val, ZeroL.tu, ZeroL.tc, x, pt6] at fin
    have hv0 : v - q*(H+2*b) = 0 := by
      have h := (mul_eq_zero.1 fin).resolve_right (pow_ne_zero 3 (fun h => mul_ne_zero c1 c2 (by
        push_cast at h; linear_combination h)))
      have h' := pow_eq_zero_iff (two_ne_zero) |>.1 h
      push_cast at h'; linear_combination h'
    have v0 : v ≠ 0 := fun h => n23 (by linear_combination 2*h)
    have q0 : q ≠ 0 := by rintro rfl; exact v0 (by linear_combination hv0)
    have k0 : H + 2*b ≠ 0 := by rwa [← K1]
    have hc0 : c - (H^2 + H*b - 2*b^2) = 0 := by
      have h := congrArg D hv0
      simp only [map_sub, map_add, map_zero, Derivation.leibniz, smul_eq_mul, dH, db, dq, dv, e2] at h
      refine mul_left_cancel₀ q0 ?_
      linear_combination -h + (-2*H-b)*hv0 - 2*q*m0
    have vv : v = q*(H+2*b) := by linear_combination hv0
    have cc : c = H^2 + H*b - 2*b^2 := by linear_combination hc0
    have g0' := w0; have g10' := w10
    simp only [ZeroL.g0, val, x, pt6] at g0'
    simp only [ZeroL.g10, val, x, pt6] at g10'
    rw [vv, cc, m0] at g0' g10'
    have wz : q^2 - 3*H^2 + 3*b^2 = 0 := by
      by_contra wn
      have A0 : 3*H^2 - 9*H*b - 3*b^2 + q^2 = 0 := by
        refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two q0) (pow_ne_zero 2 k0)) wn) ?_
        push_cast at g0'; linear_combination g0'
      have A1 : (4*b - 7*H) * (2*b - H) = 0 := by
        refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 q0)) (pow_ne_zero 3 k0)) wn) ?_
        push_cast at g10'; linear_combination g10'
      rcases mul_eq_zero.1 A1 with h | h
      · have h7 := congrArg D h
        have e4 : D (4:K) = 0 := by exact_mod_cast D.map_natCast 4
        have e7 : D (7:K) = 0 := by exact_mod_cast D.map_natCast 7
        simp only [map_sub, map_zero, Derivation.leibniz, smul_eq_mul, dH, db, e4, e7] at h7
        have hb7 : b = 7/4*H := by linear_combination h/4
        rw [cc, m0, hb7] at h7; rw [hb7] at A0
        have H2 : H^2 = 0 := by linear_combination (4/675)*h7 - (24/675)*A0
        have H0 : H = 0 := pow_eq_zero_iff two_ne_zero |>.1 H2
        exact k0 (by rw [hb7, H0]; ring)
      · have hH2 : H = 2*b := by linear_combination -h
        apply mul_ne_zero c1 c2
        rw [vv, cc, hH2]; rw [hH2] at A0
        linear_combination (-16*b^2)*A0
    have q2 : q^2 = 3*H^2 - 3*b^2 := by linear_combination wz
    refine kasner S n1 ?_ ?_ ?_
    · rw [dk1, K1, K2, K3, S1, cc, m0]; ring
    · rw [dk2, K1, K2, K3, S2, cc, vv, m0]; linear_combination -q2
    · rw [dk3, K1, K2, K3, S3, cc, vv, m0]; linear_combination -q2
  exfalso
  have fin := cert_use x ZeroL.cert_b (by norm_num) (by simp) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14])
  simp only [val, ZeroL.tm, ZeroL.tv, ZeroL.tc, x, pt6] at fin
  have v0 : v ≠ 0 := fun h => n23 (by linear_combination 2*h)
  refine mul_ne_zero m0 (mul_ne_zero (pow_ne_zero 2 v0) (pow_ne_zero 3 (mul_ne_zero c1 c2))) ?_
  rw [← fin]; push_cast; ring
end Silent
