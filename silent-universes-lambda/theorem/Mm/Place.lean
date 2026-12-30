import Mm.Glob
import Mm.LocAll
import Mm.CertLC1
import Mm.CertLC2
import Mm.CertLC1i
import Mm.CertLC2i
import Mm.CertLE
import Mm.CertLF1
import Mm.CertLF23
import Mm.CertLF4
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option maxRecDepth 100000
/-! Near each family of limit points the conditions leave no room. -/
namespace Silent.Loc
open Silent.E
variable {O κ : Type*} [CommRing O] [IsDomain O] [Field κ]

/-- `y = s0 + t s1 + t^2 s2` at the parameters `P` -/
def Along (s0 s1 s2 : ℕ → E) (P : ℕ → O) (t : O) (y : ℕ → O) : Prop :=
  ∀ i, y i = val P (s0 i) + t * val P (s1 i) + t^2 * val P (s2 i)

theorem chk_eq {R : Type*} [CommRing R] {w d} {e q : E} (h : chk w d (add e (mul (c (-1)) q)) = true) (x : ℕ → R) :
    val x q = val x e := by
  have := chk_val w d _ h x
  simp only [val] at this; push_cast at this; linear_combination -this

theorem res1 (π : O →+* κ) (P : ℕ → O) (t : O) (ht : t ≠ 0) (πt : π t = 0) (y : ℕ → O) {s0 s1 s2 : ℕ → E}
    (hy : Along s0 s1 s2 P t y) (r : ℕ → E) (s : ℕ → κ) (hr : ∀ i, val s (r i) = π (P i)) {e q : E}
    (h : val y e = 0) {w d w' d'} (hz : chk w d (J0 s0 e) = true)
    (hx : chk w' d' (add (sub r (J1 s0 s1 e)) (mul (c (-1)) q)) = true) : val s q = 0 := by
  obtain ⟨a, ha⟩ := order1 P t ht s0 s1 s2 y hy e h (chk_val _ _ _ hz P)
  have h1 := congrArg π ha
  rw [map_mul, πt, zero_mul, map_val] at h1
  rw [chk_eq hx s, val_sub]
  simpa only [hr] using h1

theorem res2 (π : O →+* κ) (P : ℕ → O) (t : O) (ht : t ≠ 0) (πt : π t = 0) (y : ℕ → O) {s0 s1 s2 : ℕ → E}
    (hy : Along s0 s1 s2 P t y) (r : ℕ → E) (s : ℕ → κ) (hr : ∀ i, val s (r i) = π (P i)) {e q : E}
    (h : val y e = 0) {w d w' d' w'' d''} (hz : chk w d (J0 s0 e) = true)
    (hz' : chk w'' d'' (J1 s0 s1 e) = true)
    (hx : chk w' d' (add (sub r (J2 s0 s1 s2 e)) (mul (c (-1)) q)) = true) : val s q = 0 := by
  obtain ⟨a, ha⟩ := order2 P t ht s0 s1 s2 y hy e h (chk_val _ _ _ hz P) (chk_val _ _ _ hz' P)
  have h1 := congrArg π ha
  rw [map_mul, πt, zero_mul, map_val] at h1
  rw [chk_eq hx s, val_sub]
  simpa only [hr] using h1

variable (π : O →+* κ) (hp : (32003 : κ) = 0) (t : O) (ht : t ≠ 0) (πt : π t = 0) (y : ℕ → O)
include hp ht πt

theorem locC1 (H b u v G w L : O) (hy : Along C1s0 C1s1 C1s2 (pt7 H b u v G w L) t y)
    (hH : π H = 0) (hG : π G = 7) (hb : π b ≠ 0)
    (h0 : val y F0 = 0) (h1 : val y F1 = 0) (h2 : val y F2 = 0) (h3 : val y F3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 := by
  let s : ℕ → κ := pt7 0 (π b) (π u) (π v) 7 (π w) (π L)
  have hr : ∀ i, val s (C1r i) = π (pt7 H b u v G w L i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C1r, val, s, pt7, hH, hG]
  have q0 := res2 π _ t ht πt y hy C1r s hr h0 C1z0 C1y0 C1x0
  have q1 := res2 π _ t ht πt y hy C1r s hr h1 C1z1 C1y1 C1x1
  have q2 := res2 π _ t ht πt y hy C1r s hr h2 C1z2 C1y2 C1x2
  have q3 := res2 π _ t ht πt y hy C1r s hr h3 C1z3 C1y3 C1x3
  have hc := vcp hp s
  have sb : s 1 ≠ 0 := hb
  exact ⟨pw (cert_use' s cert_C1u one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C1v one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C1w one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]))⟩

theorem locC2 (H b u v G w L : O) (hy : Along C2s0 C2s1 C2s2 (pt7 H b u v G w L) t y)
    (hH : π H = 0) (hG : π G = 7) (hb : π b ≠ 0)
    (h0 : val y F0 = 0) (h1 : val y F1 = 0) (h2 : val y F2 = 0) (h3 : val y F3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 := by
  let s : ℕ → κ := pt7 0 (π b) (π u) (π v) 7 (π w) (π L)
  have hr : ∀ i, val s (C2r i) = π (pt7 H b u v G w L i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C2r, val, s, pt7, hH, hG]
  have q0 := res2 π _ t ht πt y hy C2r s hr h0 C2z0 C2y0 C2x0
  have q1 := res2 π _ t ht πt y hy C2r s hr h1 C2z1 C2y1 C2x1
  have q2 := res2 π _ t ht πt y hy C2r s hr h2 C2z2 C2y2 C2x2
  have q3 := res2 π _ t ht πt y hy C2r s hr h3 C2z3 C2y3 C2x3
  have hc := vcp hp s
  have sb : s 1 ≠ 0 := hb
  exact ⟨pw (cert_use' s cert_C2u one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C2v one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C2w one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]))⟩

theorem locC1i (H b u v G w l : O) (hy : Along C1s0 C1s1 C1s2 (pt7 H b u v G w l) t y)
    (hH : π H = 0) (hG : π G = 7) (hl : π l = 0) (hb : π b ≠ 0)
    (h0 : val y R0 = 0) (h1 : val y R1 = 0) (h2 : val y R2 = 0) (h3 : val y R3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 := by
  let s : ℕ → κ := pt7 0 (π b) (π u) (π v) 7 (π w) 0
  have hr : ∀ i, val s (C1ir i) = π (pt7 H b u v G w l i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C1ir, val, s, pt7, hH, hG, hl]
  have q0 := res2 π _ t ht πt y hy C1ir s hr h0 C1iz0 C1iy0 C1ix0
  have q1 := res2 π _ t ht πt y hy C1ir s hr h1 C1iz1 C1iy1 C1ix1
  have q2 := res2 π _ t ht πt y hy C1ir s hr h2 C1iz2 C1iy2 C1ix2
  have q3 := res2 π _ t ht πt y hy C1ir s hr h3 C1iz3 C1iy3 C1ix3
  have hc := vcp hp s
  have sb : s 1 ≠ 0 := hb
  exact ⟨pw (cert_use' s cert_C1iu one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C1iv one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C1iw one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]))⟩

theorem locC2i (H b u v G w l : O) (hy : Along C2s0 C2s1 C2s2 (pt7 H b u v G w l) t y)
    (hH : π H = 0) (hG : π G = 7) (hl : π l = 0) (hb : π b ≠ 0)
    (h0 : val y R0 = 0) (h1 : val y R1 = 0) (h2 : val y R2 = 0) (h3 : val y R3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 := by
  let s : ℕ → κ := pt7 0 (π b) (π u) (π v) 7 (π w) 0
  have hr : ∀ i, val s (C2ir i) = π (pt7 H b u v G w l i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C2ir, val, s, pt7, hH, hG, hl]
  have q0 := res2 π _ t ht πt y hy C2ir s hr h0 C2iz0 C2iy0 C2ix0
  have q1 := res2 π _ t ht πt y hy C2ir s hr h1 C2iz1 C2iy1 C2ix1
  have q2 := res2 π _ t ht πt y hy C2ir s hr h2 C2iz2 C2iy2 C2ix2
  have q3 := res2 π _ t ht πt y hy C2ir s hr h3 C2iz3 C2iy3 C2ix3
  have hc := vcp hp s
  have sb : s 1 ≠ 0 := hb
  exact ⟨pw (cert_use' s cert_C2iu one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C2iv one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_C2iw one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]))⟩

theorem locE (H b u v G w l : O) (hy : Along Es0 Es1 Es2 (pt7 H b u v G w l) t y)
    (hH : π H = 0) (hG : π G = 7) (hb : π b ≠ 0)
    (h0 : val y R0 = 0) (h1 : val y R1 = 0) (h2 : val y R2 = 0) (h3 : val y R3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 ∧ π l = 0 := by
  let s : ℕ → κ := pt7 0 (π b) (π u) (π v) 7 (π w) (π l)
  have hr : ∀ i, val s (Er i) = π (pt7 H b u v G w l i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [Er, val, s, pt7, hH, hG]
  have q0 := res1 π _ t ht πt y hy Er s hr h0 Ez0 Ex0
  have q1 := res1 π _ t ht πt y hy Er s hr h1 Ez1 Ex1
  have q2 := res1 π _ t ht πt y hy Er s hr h2 Ez2 Ex2
  have q3 := res1 π _ t ht πt y hy Er s hr h3 Ez3 Ex3
  have hc := vcp hp s
  have sb : s 1 ≠ 0 := hb
  exact ⟨cert_use' s cert_Eu one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_Ev one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_Ew one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_El one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])⟩

theorem locF1 (Z b u v G w L : O) (hy : Along F1s0 F1s1 F1s2 (pt7 Z b u v G w L) t y)
    (hb : π b = 0) (hG : π G = 7) (hL : π L ≠ 0)
    (h0 : val y F0 = 0) (h1 : val y F1 = 0) (h2 : val y F2 = 0) (h3 : val y F3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 ∧ π Z = 0 := by
  let s : ℕ → κ := pt7 (π Z) 0 (π u) (π v) 7 (π w) (π L)
  have hr : ∀ i, val s (F1r i) = π (pt7 Z b u v G w L i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [F1r, val, s, pt7, hb, hG]
  have q0 := res2 π _ t ht πt y hy F1r s hr h0 F1z0 F1y0 F1x0
  have q1 := res2 π _ t ht πt y hy F1r s hr h1 F1z1 F1y1 F1x1
  have q2 := res2 π _ t ht πt y hy F1r s hr h2 F1z2 F1y2 F1x2
  have q3 := res2 π _ t ht πt y hy F1r s hr h3 F1z3 F1y3 F1x3
  have hc := vcp hp s
  have sb : s 6 ≠ 0 := hL
  exact ⟨pw (cert_use' s cert_F1u one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_F1v one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_F1w one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])),
    pw (cert_use' s cert_F1H one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]))⟩

theorem locF4 (Z b u v G w L : O) (hy : Along F4s0 F4s1 F4s2 (pt7 Z b u v G w L) t y)
    (hb : π b = 0) (hG : π G = 7) (hL : π L ≠ 0)
    (h0 : val y F0 = 0) (h1 : val y F1 = 0) (h2 : val y F2 = 0) (h3 : val y F3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 ∧ π Z = 0 := by
  let s : ℕ → κ := pt7 (π Z) 0 (π u) (π v) 7 (π w) (π L)
  have hr : ∀ i, val s (F4r i) = π (pt7 Z b u v G w L i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [F4r, val, s, pt7, hb, hG]
  have q0 := res1 π _ t ht πt y hy F4r s hr h0 F4z0 F4x0
  have q1 := res1 π _ t ht πt y hy F4r s hr h1 F4z1 F4x1
  have q2 := res1 π _ t ht πt y hy F4r s hr h2 F4z2 F4x2
  have q3 := res1 π _ t ht πt y hy F4r s hr h3 F4z3 F4x3
  have hc := vcp hp s
  have sb : s 6 ≠ 0 := hL
  exact ⟨cert_use' s cert_F4u one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_F4v one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_F4w one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_F4H one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])⟩

theorem locF23 (Z b u v G w L : O) (σ : κ) (hy : Along F23s0 F23s1 F23s2 (pt7 Z b u v G w L) t y)
    (hb : π b = 3 * σ) (hG : π G = 7) (hL : π L = 2 * σ) (hσ : σ ≠ 0)
    (h0 : val y F0 = 0) (h1 : val y F1 = 0) (h2 : val y F2 = 0) (h3 : val y F3 = 0) :
    π u = 0 ∧ π v = 0 ∧ π w = 0 ∧ π Z = 0 := by
  let s : ℕ → κ := pt7 (π Z) σ (π u) (π v) 7 (π w) 0
  have hr : ∀ i, val s (F23r i) = π (pt7 Z b u v G w L i) := by
    intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [F23r, val, s, pt7, hb, hG, hL]
  have q0 := res1 π _ t ht πt y hy F23r s hr h0 F23z0 F23x0
  have q1 := res1 π _ t ht πt y hy F23r s hr h1 F23z1 F23x1
  have q2 := res1 π _ t ht πt y hy F23r s hr h2 F23z2 F23x2
  have q3 := res1 π _ t ht πt y hy F23r s hr h3 F23z3 F23x3
  have hc := vcp hp s
  have sb : s 1 ≠ 0 := hσ
  exact ⟨cert_use' s cert_F23u one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_F23v one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_F23w one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc]),
    cert_use' s cert_F23H one_ne (by simp [val, sb]) (by simp [q0, q1, q2, q3, hc])⟩

end Silent.Loc

set_option maxRecDepth 100000
/-! In a valuation ring of residue characteristic 32003 the conditions have no point with `G ≡ 7`, `H ≡ 0`. -/
namespace Silent.Loc
open Silent.E

section max
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]

theorem max2 (a b : O) : ∃ t u v, a = t * u ∧ b = t * v ∧ (u = 1 ∨ v = 1) := by
  rcases ValuationRing.dvd_total a b with ⟨c, h⟩ | ⟨c, h⟩
  · exact ⟨a, 1, c, by ring, h, Or.inl rfl⟩
  · exact ⟨b, c, 1, h, by ring, Or.inr rfl⟩

theorem max3 (a b d : O) : ∃ t u v w, a = t * u ∧ b = t * v ∧ d = t * w ∧ (u = 1 ∨ v = 1 ∨ w = 1) := by
  obtain ⟨t, u, v, h1, h2, h3⟩ := max2 a b
  rcases ValuationRing.dvd_total t d with ⟨c, h⟩ | ⟨c, h⟩
  · exact ⟨t, u, v, c, h1, h2, h, by tauto⟩
  · exact ⟨d, c * u, c * v, 1, by rw [h1, h]; ring, by rw [h2, h]; ring, by ring, by tauto⟩

theorem max4 (a b d e : O) : ∃ t u v w z, a = t * u ∧ b = t * v ∧ d = t * w ∧ e = t * z ∧
    (u = 1 ∨ v = 1 ∨ w = 1 ∨ z = 1) := by
  obtain ⟨t, u, v, w, h1, h2, h3, h4⟩ := max3 a b d
  rcases ValuationRing.dvd_total t e with ⟨c, h⟩ | ⟨c, h⟩
  · exact ⟨t, u, v, w, c, h1, h2, h3, h, by tauto⟩
  · exact ⟨e, c * u, c * v, c * w, 1, by rw [h1, h]; ring, by rw [h2, h]; ring, by rw [h3, h]; ring, by ring, by tauto⟩
end max

variable {O κ : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [Field κ]
variable (π : O →+* κ) (hp : (32003 : κ) = 0) (hU : ∀ a : O, π a ≠ 0 → IsUnit a) (hS : ∀ a : O, ∃ b, b^2 = a)

/-- the residue of the point -/
theorem res_pt (H b R B G m L : O) (hH : π H = 0) (hG : π G = 7) {e s : E} {w d}
    (hs : chk w d (add (sub sl e) (mul (c (-1)) s)) = true) (h : val (pt7 H b R B G m L) e = 0) :
    val (pt7 0 (π b) (π R) (π B) 7 (π m) (π L)) s = 0 := by
  rw [chk_eq hs, val_sub]
  have h1 := congrArg π h
  rw [map_val, map_zero] at h1
  rw [← h1]; congr 1; funext i
  rcases i with _|_|_|_|_|_|_|i <;> simp [sl, val, pt7, hH, hG]

theorem res_ptT (H b R B G m l : O) (hH : π H = 0) (hG : π G = 7) (hl : π l = 0) {e s : E} {w d}
    (hs : chk w d (add (sub slT e) (mul (c (-1)) s)) = true) (h : val (pt7 H b R B G m l) e = 0) :
    val (pt7 0 (π b) (π R) (π B) 7 (π m) 0) s = 0 := by
  rw [chk_eq hs, val_sub]
  have h1 := congrArg π h
  rw [map_val, map_zero] at h1
  rw [← h1]; congr 1; funext i
  rcases i with _|_|_|_|_|_|_|i <;> simp [slT, val, pt7, hH, hG, hl]

variable (H b R B G m L : O) (hH : π H = 0) (hG : π G = 7) (hR : R ≠ 0) (hP : 3 * b^2 - R ≠ 0)
  (hk : H + 2*b ≠ 0) (hk2 : (H - b)^2 - 3 * R ≠ 0)

include hp hU hS hH hG hR hP hk hk2 in
theorem noPoint (hn : ¬ (π b = 0 ∧ π R = 0 ∧ π B = 0 ∧ π m = 0))
    (h0 : val (pt7 H b R B G m L) F0 = 0) (h1 : val (pt7 H b R B G m L) F1 = 0)
    (h2 : val (pt7 H b R B G m L) F2 = 0) (h3 : val (pt7 H b R B G m L) F3 = 0)
    (h4 : val (pt7 H b R B G m L) F4 = 0) : False := by
  have g := glob hp _ (res_pt π H b R B G m L hH hG slice0 h0) (res_pt π H b R B G m L hH hG slice1 h1)
    (res_pt π H b R B G m L hH hG slice2 h2) (res_pt π H b R B G m L hH hG slice3 h3)
    (res_pt π H b R B G m L hH hG slice4 h4) hn
  simp only [pt7] at g
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast nz hp 2 (by norm_num)
  have n3 : (3 : κ) ≠ 0 := by exact_mod_cast nz hp 3 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast nz hp 7 (by norm_num)
  obtain ⟨i2, hi2⟩ := (hU 2 (by rw [map_ofNat]; exact n2)).exists_right_inv
  obtain ⟨i3, hi3⟩ := (hU 3 (by rw [map_ofNat]; exact n3)).exists_right_inv
  rcases g with ⟨b0, r0, m0, e⟩ | ⟨b0, r0, m0, e⟩ | ⟨b0, B0, r0, e1, e2⟩ | ⟨b0, r0, B0, e1, e2⟩ | ⟨b0, B0, e1, e2, e3⟩
  · obtain ⟨t, u, v, w, q1, q2, q3, q⟩ := max3 R (B + G * b) m
    have ht : t ≠ 0 := by rintro rfl; exact hR (by simpa using q1)
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3
      simp only [map_mul, map_add, hG, r0, m0, e] at a1 a2 a3
      rcases q with rfl | rfl | rfl
      · simpa using a1.symm
      · rw [map_one] at a2; linear_combination -a2
      · simpa using a3.symm
    have := locC1 π hp t ht πt (pt7 H b R B G m L) H b u v G w L (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C1s0, C1s1, C1s2, val, pt7]
      · linear_combination q1
      · linear_combination q2
      · linear_combination q3) hH hG b0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl <;> simp at this
  · -- t² u = G t v − 2 b t w − m
    obtain ⟨σ, hσ⟩ := hS (G * (i2 * (R - 3*b^2)) - 2 * b * (B - 2*G*b) - m)
    obtain ⟨t, u, v, w, q1, q2, q3, q⟩ := max3 σ (i2 * (R - 3*b^2)) (B - 2*G*b)
    have q2' : R - 3*b^2 = 2 * (t * v) := by linear_combination 2 * q2 - (R - 3*b^2) * hi2
    have ht : t ≠ 0 := by rintro rfl; exact hP (by linear_combination -q2')
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3; have a4 := congrArg π hσ
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hG, r0, m0, e] at a1 a2 a3 a4
      rcases q with rfl | rfl | rfl
      · rw [map_one, mul_one] at a1
        have : π σ ^ 2 = 0 := by linear_combination a4
        rw [← a1]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      · rw [map_one] at a2; linear_combination -a2
      · rw [map_one] at a3; linear_combination -a3
    have := locC2 π hp t ht πt (pt7 H b R B G m L) H b (u^2) v G w L (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C2s0, C2s1, C2s2, val, pt7]
      · linear_combination q2'
      · linear_combination q3
      · rw [q1, q2, q3] at hσ; linear_combination hσ) hH hG b0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl <;> simp at this
  · obtain ⟨t, u, v, w, z, q1, q2, q3, q4, q⟩ := max4 (H + 2*b) (B + G * b) (L - G^2 * R) (m - L - 2*G*R)
    have ht : t ≠ 0 := by rintro rfl; exact hk (by simpa using q1)
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3; have a4 := congrArg π q4
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hG, hH, b0, B0, e1, e2] at a1 a2 a3 a4
      rcases q with rfl | rfl | rfl | rfl
      · rw [map_one] at a1; linear_combination -a1
      · rw [map_one] at a2; linear_combination -a2
      · rw [map_one] at a3; linear_combination -a3
      · rw [map_one] at a4; linear_combination -a4
    have := locF1 π hp t ht πt (pt7 H b R B G m L) z b u v G w R (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [F1s0, F1s1, F1s2, val, pt7]
      · linear_combination q1
      · linear_combination q2
      · linear_combination q3 + q4
      · linear_combination q3) b0 hG r0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl | rfl <;> simp at this
  · -- γ = (B − 2Gb)/3
    set γ := i3 * (B - 2*G*b) with hγ
    have hγ3 : 3 * γ = B - 2*G*b := by rw [hγ]; linear_combination (B - 2*G*b) * hi3
    have pγ : 3 * π γ = π B := by
      have := congrArg π hγ3
      simp only [map_mul, map_sub, map_ofNat, b0] at this; linear_combination this
    have γ0 : π γ ≠ 0 := by intro h; rw [h] at pγ; exact B0 (by linear_combination -pγ)
    have eL : π L = 3 * π γ ^ 2 := mul_left_cancel₀ n3 (by linear_combination -e2 - (π B + 3 * π γ) * pγ)
    obtain ⟨t, u, v, w, z, q1, q2, q3, q4, q⟩ := max4 (R - 3*b^2) (H + 2*b) (L - 3*γ^2) (m - 3*γ^2 + 6*b*γ)
    have ht : t ≠ 0 := by rintro rfl; exact hk (by simpa using q2)
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3; have a4 := congrArg π q4
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hG, hH, b0, r0, e1, eL] at a1 a2 a3 a4
      rcases q with rfl | rfl | rfl | rfl
      · rw [map_one] at a1; linear_combination -a1
      · rw [map_one] at a2; linear_combination -a2
      · rw [map_one] at a3; linear_combination -a3
      · rw [map_one] at a4; linear_combination -a4
    have := locF4 π hp t ht πt (pt7 H b R B G m L) z b u v G w γ (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [F4s0, F4s1, F4s2, val, pt7]
      · linear_combination q2
      · linear_combination q1
      · linear_combination -hγ3
      · linear_combination q4
      · linear_combination q3) b0 hG γ0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl | rfl <;> simp at this
  · set g := i2 * i3 * (4*b - H) with hg
    have hg6 : 6 * g = 4*b - H := by rw [hg]; linear_combination (4*b-H) * (3 * i3 * hi2 + hi3)
    set σ := π b * π i3 with hσ
    have p3 : (3:κ) * π i3 = 1 := by have := congrArg π hi3; rwa [map_mul, map_ofNat, map_one] at this
    have hb : π b = 3 * σ := by rw [hσ]; linear_combination -π b * p3
    have hσ0 : σ ≠ 0 := by intro h; rw [h] at hb; exact b0 (by linear_combination hb)
    have hgσ : π g = 2 * σ := by
      have := congrArg π hg6
      simp only [map_mul, map_sub, map_ofNat, hH, hb] at this
      exact mul_left_cancel₀ (mul_ne_zero n2 n3) (by linear_combination this)
    have er : π R = 3 * σ^2 := mul_left_cancel₀ n3 (by rw [e1, hb]; ring)
    have eL : π L = 588 * σ^2 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero n2 n2) n3) (by
      linear_combination e2 + 784 * (π b + 3*σ) * hb)
    have em : π m = 756 * σ^2 := mul_left_cancel₀ (mul_ne_zero n2 n3) (by
      linear_combination e3 + 6 * eL + 112 * (π b + 3*σ) * hb)
    obtain ⟨t, u, v, w, z, q1, q2, q3, q4, q⟩ := max4 (R - 3*(b-2*g)^2) (B - G*(2*b-3*g)) (L - 3*G^2*g^2)
      (m - 3*G^2*g^2 - 6*G*g^2)
    have ht : t ≠ 0 := by
      rintro rfl; apply hk2
      linear_combination -3 * q1 + (H + 2*b - 6*g) * hg6
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3; have a4 := congrArg π q4
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hG, hb, hgσ, B0, er, eL, em] at a1 a2 a3 a4
      rcases q with rfl | rfl | rfl | rfl
      · rw [map_one] at a1; linear_combination -a1
      · rw [map_one] at a2; linear_combination -a2
      · rw [map_one] at a3; linear_combination -a3
      · rw [map_one] at a4; linear_combination -a4
    have := locF23 π hp t ht πt (pt7 H b R B G m L) z b u v G w g σ (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [F23s0, F23s1, F23s2, val, pt7]
      · linear_combination hg6
      · linear_combination q1
      · linear_combination q2
      · linear_combination q4
      · linear_combination q3) hb hG hgσ hσ0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl | rfl <;> simp at this

include hp hU hS hH hG hR hP in
/-- the same with `1/L` in the place of `L` -/
theorem noPointT (l : O) (hl : π l = 0) (hl0 : l ≠ 0) (hn : ¬ (π b = 0 ∧ π R = 0 ∧ π B = 0 ∧ π m = 0))
    (h0 : val (pt7 H b R B G m l) R0 = 0) (h1 : val (pt7 H b R B G m l) R1 = 0)
    (h2 : val (pt7 H b R B G m l) R2 = 0) (h3 : val (pt7 H b R B G m l) R3 = 0)
    (h4 : val (pt7 H b R B G m l) R4 = 0) : False := by
  have g := globT hp _ (res_ptT π H b R B G m l hH hG hl sliceT0 h0) (res_ptT π H b R B G m l hH hG hl sliceT1 h1)
    (res_ptT π H b R B G m l hH hG hl sliceT2 h2) (res_ptT π H b R B G m l hH hG hl sliceT3 h3)
    (res_ptT π H b R B G m l hH hG hl sliceT4 h4) hn
  simp only [pt7] at g
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast nz hp 2 (by norm_num)
  have n7 : (7 : κ) ≠ 0 := by exact_mod_cast nz hp 7 (by norm_num)
  obtain ⟨i2, hi2⟩ := (hU 2 (by rw [map_ofNat]; exact n2)).exists_right_inv
  rcases g with ⟨b0, r0, m0, e⟩ | ⟨b0, r0, m0, e⟩ | ⟨m0, b0, B0, e⟩
  · obtain ⟨t, u, v, w, q1, q2, q3, q⟩ := max3 R (B + G * b) m
    have ht : t ≠ 0 := by rintro rfl; exact hR (by simpa using q1)
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3
      simp only [map_mul, map_add, hG, r0, m0, e] at a1 a2 a3
      rcases q with rfl | rfl | rfl
      · simpa using a1.symm
      · rw [map_one] at a2; linear_combination -a2
      · simpa using a3.symm
    have := locC1i π hp t ht πt (pt7 H b R B G m l) H b u v G w l (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C1s0, C1s1, C1s2, val, pt7]
      · linear_combination q1
      · linear_combination q2
      · linear_combination q3) hH hG hl b0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl <;> simp at this
  · obtain ⟨σ, hσ⟩ := hS (G * (i2 * (R - 3*b^2)) - 2 * b * (B - 2*G*b) - m)
    obtain ⟨t, u, v, w, q1, q2, q3, q⟩ := max3 σ (i2 * (R - 3*b^2)) (B - 2*G*b)
    have q2' : R - 3*b^2 = 2 * (t * v) := by linear_combination 2 * q2 - (R - 3*b^2) * hi2
    have ht : t ≠ 0 := by rintro rfl; exact hP (by linear_combination -q2')
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3; have a4 := congrArg π hσ
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hG, r0, m0, e] at a1 a2 a3 a4
      rcases q with rfl | rfl | rfl
      · rw [map_one, mul_one] at a1
        have : π σ ^ 2 = 0 := by linear_combination a4
        rw [← a1]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      · rw [map_one] at a2; linear_combination -a2
      · rw [map_one] at a3; linear_combination -a3
    have := locC2i π hp t ht πt (pt7 H b R B G m l) H b (u^2) v G w l (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [C2s0, C2s1, C2s2, val, pt7]
      · linear_combination q2'
      · linear_combination q3
      · rw [q1, q2, q3] at hσ; linear_combination hσ) hH hG hl b0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl <;> simp at this
  · set s := i2 * R with hs
    have hs2 : 2 * s = R := by rw [hs]; linear_combination R * hi2
    have ps : 2 * π s = π R := by have := congrArg π hs2; rwa [map_mul, map_ofNat] at this
    have em : π m = 7 * π s := mul_left_cancel₀ n2 (by linear_combination -e - 7 * ps)
    have s0 : π s ≠ 0 := by intro h; rw [h] at em; exact m0 (by linear_combination em)
    obtain ⟨t, u, v, w, z, q1, q2, q3, q4, q⟩ := max4 b B (m - G * s) l
    have ht : t ≠ 0 := by rintro rfl; exact hl0 (by simpa using q4)
    have πt : π t = 0 := by
      have a1 := congrArg π q1; have a2 := congrArg π q2; have a3 := congrArg π q3; have a4 := congrArg π q4
      simp only [map_mul, map_add, map_sub, hG, b0, B0, em, hl] at a1 a2 a3 a4
      rcases q with rfl | rfl | rfl | rfl
      · rw [map_one] at a1; linear_combination -a1
      · rw [map_one] at a2; linear_combination -a2
      · rw [map_one] at a3; linear_combination -a3
      · rw [map_one] at a4; linear_combination -a4
    have := locE π hp t ht πt (pt7 H b R B G m l) H s u v G w z (by
      intro i; rcases i with _|_|_|_|_|_|_|i <;> simp [Es0, Es1, Es2, val, pt7]
      · linear_combination q1
      · linear_combination -hs2
      · linear_combination q2
      · linear_combination q3
      · linear_combination q4) hH hG s0 h0 h1 h2 h3
    rcases q with rfl | rfl | rfl | rfl <;> simp at this

end Silent.Loc

set_option maxRecDepth 100000
/-! The residue ring: a valuation ring where `32003`, `G - 7`, `H^2/q` are not units. -/
namespace Silent.Loc
open Silent.E

/-- evaluation of a polynomial in two variables with integer coefficients -/
noncomputable def ev {R : Type*} [CommRing R] (i : ℤ →+* R) (a b : R) : Polynomial (Polynomial ℤ) →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom i a) b

theorem exPlace {F : Type*} [Field F] (G t : F)
    (h : ∀ f : Polynomial (Polynomial ℤ), ev (Int.castRingHom F) G t f = 0 →
      ev (Int.castRingHom (ZMod 32003)) 7 0 f = 0) :
    ∃ A : ValuationSubring F, (32003 : F) ∈ A.nonunits ∧ G - 7 ∈ A.nonunits ∧ t ∈ A.nonunits := by
  set φ := ev (Int.castRingHom F) G t
  set ψ := ev (Int.castRingHom (ZMod 32003)) 7 0
  have hs : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  obtain ⟨A, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := φ.range) (Ideal.map φ.rangeRestrict (RingHom.ker ψ)) (by
      intro ht
      have h1 : (1 : φ.range) ∈ Ideal.map φ.rangeRestrict (RingHom.ker ψ) := by rw [ht]; trivial
      obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 h1
      have h2 : φ (f - 1) = 0 := by
        have := congrArg Subtype.val hf1
        rw [map_sub, map_one]; simpa [sub_eq_zero] using this
      have h3 := h _ h2
      rw [map_sub, map_one, RingHom.mem_ker.1 hf] at h3
      have : (1 : ZMod 32003) = 0 := by linear_combination -h3
      exact (by decide : (1 : ZMod 32003) ≠ 0) this)
  have key : ∀ f, ψ f = 0 → φ f ∈ A.nonunits := fun f hf =>
    h2 ⟨φ.rangeRestrict f, Ideal.mem_map_of_mem _ hf, rfl⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · have := key (Polynomial.C (Polynomial.C 32003)) (by simp only [ψ, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; decide)
    simpa [φ, ev] using this
  · have := key (Polynomial.C (Polynomial.X - Polynomial.C 7)) (by simp [ψ, ev])
    simpa [φ, ev] using this
  · have := key Polynomial.X (by simp [ψ, ev])
    simpa [φ, ev] using this

theorem isz_val {R : Type*} [CommRing R] (x : ℕ → R) (e : E) (h : isz e = true) : val x e = 0 := by
  rw [← val_mv, isz_mv e h, MvPolynomial.eval₂_zero]

theorem val_scale {R : Type*} [CommRing R] (wt : ℕ → ℕ) (x : ℕ → R) (μ : R) (e : E) (h : isH wt e = true) :
    val (fun i => μ^(wt i) * x i) e = μ^(dg wt e) * val x e := by
  induction e with
  | c k => simp [val, dg]
  | v i => simp [val, dg]
  | add a b iha ihb =>
    simp only [isH, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [val, dg, iha h1, ihb h2]
    by_cases ha : isz a = true
    · simp [ha, isz_val x a ha]
    · by_cases hb : isz b = true
      · simp [ha, isz_val x b hb]
      · have h3 := (h3.resolve_left ha).resolve_left hb
        simp [ha, ← Nat.eq_of_beq_eq_true h3]; ring
  | mul a b iha ihb =>
    simp only [isH, Bool.and_eq_true] at h
    simp only [val, dg, iha h.1, ihb h.2]; ring
  | pow a k iha =>
    simp only [isH] at h
    simp only [val, dg, iha h]; ring
  | sh a i k iha =>
    simp only [isH] at h
    simp only [val, dg, iha h]; ring

def wt7 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | _ => 0

theorem hF0 : isH wt7 F0 = true := by decide +kernel
theorem hF1 : isH wt7 F1 = true := by decide +kernel
theorem hF2 : isH wt7 F2 = true := by decide +kernel
theorem hF3 : isH wt7 F3 = true := by decide +kernel
theorem hF4 : isH wt7 F4 = true := by decide +kernel

theorem scale7 {F : Type*} [Field F] (H b R B G m L μ : F) (e : E) (h : isH wt7 e = true)
    (h0 : val (pt7 H b R B G m L) e = 0) :
    val (pt7 (μ*H) (μ*b) (μ^2*R) (μ*B) G (μ^2*m) (μ^2*L)) e = 0 := by
  have := val_scale wt7 (pt7 H b R B G m L) μ e h
  rw [h0, mul_zero] at this
  rw [← this]; congr 1; funext i
  rcases i with _|_|_|_|_|_|_|i <;> simp [wt7, pt7]

section rev
variable {F : Type*} [Field F] (H b R B G m L l : F) (hl : L * l = 1)
include hl

theorem indA {e : E} (h : deg 6 e = 0) : val (pt7 H b R B G m l) e = val (pt7 H b R B G m L) e :=
  val_indep 6 _ _ (by intro i hi; rcases i with _|_|_|_|_|_|_|i <;> simp [pt7] at *) e h

theorem rev0 (h : val (pt7 H b R B G m L) F0 = 0) : val (pt7 H b R B G m l) R0 = 0 := by
  have hs := chkH_val _ _ _ _ _ split0 (pt7 H b R B G m L)
  simp only [val, h] at hs
  simp only [R0, val, indA H b R B G m L l hl ind0_0, indA H b R B G m L l hl ind0_1]
  simp only [pt7] at *; push_cast at hs
  linear_combination (-l) * hs - val (pt7 H b R B G m L) A0_1 * hl
theorem rev1 (h : val (pt7 H b R B G m L) F1 = 0) : val (pt7 H b R B G m l) R1 = 0 := by
  have hs := chkH_val _ _ _ _ _ split1 (pt7 H b R B G m L)
  simp only [val, h] at hs
  simp only [R1, val, indA H b R B G m L l hl ind1_0, indA H b R B G m L l hl ind1_1]
  simp only [pt7] at *; push_cast at hs
  linear_combination (-l) * hs - val (pt7 H b R B G m L) A1_1 * hl
theorem rev2 (h : val (pt7 H b R B G m L) F2 = 0) : val (pt7 H b R B G m l) R2 = 0 := by
  have hs := chkH_val _ _ _ _ _ split2 (pt7 H b R B G m L)
  simp only [val, h] at hs
  simp only [R2, val, indA H b R B G m L l hl ind2_0, indA H b R B G m L l hl ind2_1, indA H b R B G m L l hl ind2_2]
  simp only [pt7] at *; push_cast at hs
  linear_combination (-l^2) * hs - (val (pt7 H b R B G m L) A2_1 * l + val (pt7 H b R B G m L) A2_2 * (L*l+1)) * hl
theorem rev3 (h : val (pt7 H b R B G m L) F3 = 0) : val (pt7 H b R B G m l) R3 = 0 := by
  have hs := chkH_val _ _ _ _ _ split3 (pt7 H b R B G m L)
  simp only [val, h] at hs
  simp only [R3, val, indA H b R B G m L l hl ind3_0, indA H b R B G m L l hl ind3_1, indA H b R B G m L l hl ind3_2]
  simp only [pt7] at *; push_cast at hs
  linear_combination (-l^2) * hs - (val (pt7 H b R B G m L) A3_1 * l + val (pt7 H b R B G m L) A3_2 * (L*l+1)) * hl
theorem rev4 (h : val (pt7 H b R B G m L) F4 = 0) : val (pt7 H b R B G m l) R4 = 0 := by
  have hs := chkH_val _ _ _ _ _ split4 (pt7 H b R B G m L)
  simp only [val, h] at hs
  simp only [R4, val, indA H b R B G m L l hl ind4_0, indA H b R B G m L l hl ind4_1, indA H b R B G m L l hl ind4_2,
    indA H b R B G m L l hl ind4_3]
  simp only [pt7] at *; push_cast at hs
  linear_combination (-l^3) * hs - (val (pt7 H b R B G m L) A4_1 * l^2 + val (pt7 H b R B G m L) A4_2 * l * (L*l+1)
    + val (pt7 H b R B G m L) A4_3 * (L^2*l^2 + L*l + 1)) * hl
end rev

theorem maxA {F : Type*} [Field F] (A : ValuationSubring F) (f : Fin 4 → F) (h : ∃ i, f i ≠ 0) :
    ∃ i, f i ≠ 0 ∧ ∀ j, (f i)⁻¹ * f j ∈ A := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => A.valuation (f i)) ⟨0, Finset.mem_univ _⟩
  have hi0 : f i ≠ 0 := by
    intro h0; obtain ⟨j, hj⟩ := h
    have := hi j (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hj ((map_eq_zero _).1 (le_antisymm this zero_le))
  refine ⟨i, hi0, fun j => ?_⟩
  rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
  have hp : A.valuation (f i) ≠ 0 := (map_ne_zero _).2 hi0
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_one₀ (zero_lt_iff.2 hp)).2 (hi j (Finset.mem_univ _))

theorem sqA {F : Type*} [Field F] (A : ValuationSubring F) {a : F} (h : a^2 ∈ A) : a ∈ A := by
  rw [← A.valuation_le_one_iff, map_pow] at h
  rw [← A.valuation_le_one_iff]
  exact (pow_le_one_iff (by norm_num)).1 h

theorem noGeneric {F : Type*} [Field F] [IsAlgClosed F] (H b R B G m L q : F) (hR : R ≠ 0)
    (hP : 3 * b^2 - R ≠ 0) (hk : H + 2*b ≠ 0) (hk2 : (H - b)^2 - 3 * R ≠ 0)
    (h0 : val (pt7 H b R B G m L) F0 = 0) (h1 : val (pt7 H b R B G m L) F1 = 0)
    (h2 : val (pt7 H b R B G m L) F2 = 0) (h3 : val (pt7 H b R B G m L) F3 = 0)
    (h4 : val (pt7 H b R B G m L) F4 = 0) (hq : q ≠ 0) (hq' : q = b^2 ∨ q = R ∨ q = B^2 ∨ q = m)
    (h : ∀ f : Polynomial (Polynomial ℤ), ev (Int.castRingHom F) G (H^2/q) f = 0 →
      ev (Int.castRingHom (ZMod 32003)) 7 0 f = 0) : False := by
  obtain ⟨A, a1, a2, a3⟩ := exPlace G (H^2/q) h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq R (n := 2) (by norm_num)
  obtain ⟨n, hn⟩ := IsAlgClosed.exists_pow_nat_eq m (n := 2) (by norm_num)
  obtain ⟨i, hi, hj⟩ := maxA A ![b, r, B, n] ⟨1, by
    show r ≠ 0
    rintro rfl; exact hR (by rw [← hr]; norm_num)⟩
  set lam := ![b, r, B, n] i with hlam
  set μ := lam⁻¹ with hμ
  have hμ0 : μ ≠ 0 := inv_ne_zero hi
  have ab : μ * b ∈ A := hj 0
  have ar : μ * r ∈ A := hj 1
  have aB : μ * B ∈ A := hj 2
  have an : μ * n ∈ A := hj 3
  have aR : μ^2 * R ∈ A := by rw [← hr, ← mul_pow]; exact pow_mem ar 2
  have am : μ^2 * m ∈ A := by rw [← hn, ← mul_pow]; exact pow_mem an 2
  have sub : ∀ a : F, a ∈ A.nonunits → a ∈ A := fun a ha => A.nonunits_subset ha
  have aG : G ∈ A := by
    have := add_mem (sub _ a2) (natCast_mem A 7); simpa using this
  have aq : μ^2 * q ∈ A := by
    rcases hq' with rfl | rfl | rfl | rfl
    · rw [← mul_pow]; exact pow_mem ab 2
    · exact aR
    · rw [← mul_pow]; exact pow_mem aB 2
    · exact am
  let π := IsLocalRing.residue A
  have pz : ∀ a : A, π a = 0 ↔ (a : F) ∈ A.nonunits := fun a => by
    rw [ValuationSubring.coe_mem_nonunits_iff]; exact IsLocalRing.residue_eq_zero_iff a
  have aH2 : (μ * H)^2 = H^2/q * (μ^2 * q) := by field_simp
  have aH : μ * H ∈ A := sqA A (by rw [aH2]; exact mul_mem (sub _ a3) aq)
  have hp : (32003 : IsLocalRing.ResidueField A) = 0 := by
    have := (pz (32003 : A)).2 (by rw [show ((32003 : A) : F) = 32003 from map_ofNat A.subtype _]; exact a1); rwa [map_ofNat] at this
  have hG : π ⟨G, aG⟩ = 7 := by
    have := (pz (⟨G, aG⟩ - 7)).2 (by
      show G - ((7 : A) : F) ∈ _
      rw [show ((7 : A) : F) = 7 from map_ofNat A.subtype _]; exact a2)
    rw [map_sub, map_ofNat] at this; linear_combination this
  have hH : π ⟨μ * H, aH⟩ = 0 := by
    have e : (⟨μ * H, aH⟩ : A)^2 = ⟨H^2/q, sub _ a3⟩ * ⟨μ^2 * q, aq⟩ := Subtype.ext aH2
    have := congrArg π e
    rw [map_pow, map_mul, (pz ⟨H^2/q, sub _ a3⟩).2 a3, zero_mul] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hU : ∀ a : A, π a ≠ 0 → IsUnit a := fun a ha => IsLocalRing.residue_ne_zero_iff_isUnit a |>.1 ha
  have hS : ∀ a : A, ∃ b, b^2 = a := fun a => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (a : F) (n := 2) (by norm_num)
    exact ⟨⟨x, sqA A (by rw [hx]; exact a.2)⟩, Subtype.ext hx⟩
  have hnz : ¬ (π ⟨μ*b, ab⟩ = 0 ∧ π ⟨μ^2*R, aR⟩ = 0 ∧ π ⟨μ*B, aB⟩ = 0 ∧ π ⟨μ^2*m, am⟩ = 0) := by
    rintro ⟨z1, z2, z3, z4⟩
    have hl1 : μ * lam = 1 := inv_mul_cancel₀ hi
    have o1 : ∀ a : A, (a : F) = 1 → π a ≠ 0 := fun a ha => by
      have : a = 1 := Subtype.ext ha
      rw [this, map_one]; exact one_ne_zero
    fin_cases i
    · exact o1 _ hl1 z1
    · exact o1 _ (by show μ^2*R = 1; rw [← hr, ← mul_pow]; have : μ * r = 1 := hl1; rw [this, one_pow]) z2
    · exact o1 _ hl1 z3
    · exact o1 _ (by show μ^2*m = 1; rw [← hn, ← mul_pow]; have : μ * n = 1 := hl1; rw [this, one_pow]) z4
  have s0 := scale7 _ _ _ _ _ _ _ μ _ hF0 h0
  have s1 := scale7 _ _ _ _ _ _ _ μ _ hF1 h1
  have s2 := scale7 _ _ _ _ _ _ _ μ _ hF2 h2
  have s3 := scale7 _ _ _ _ _ _ _ μ _ hF3 h3
  have s4 := scale7 _ _ _ _ _ _ _ μ _ hF4 h4
  have pull : ∀ (l : F) (al : l ∈ A) (e : E),
      val (pt7 (μ*H) (μ*b) (μ^2*R) (μ*B) G (μ^2*m) l) e = 0 →
      val (pt7 (⟨μ*H, aH⟩ : A) ⟨μ*b, ab⟩ ⟨μ^2*R, aR⟩ ⟨μ*B, aB⟩ ⟨G, aG⟩ ⟨μ^2*m, am⟩ ⟨l, al⟩) e = 0 := by
    intro l al e he
    apply Subtype.val_injective
    have := map_val A.subtype (pt7 (⟨μ*H, aH⟩ : A) ⟨μ*b, ab⟩ ⟨μ^2*R, aR⟩ ⟨μ*B, aB⟩ ⟨G, aG⟩ ⟨μ^2*m, am⟩ ⟨l, al⟩) e
    refine this.trans (Eq.trans ?_ he)
    congr 1; funext i
    rcases i with _|_|_|_|_|_|_|i <;> simp [pt7]
  have nR : (⟨μ^2*R, aR⟩ : A) ≠ 0 := by
    intro h; exact mul_ne_zero (pow_ne_zero 2 hμ0) hR (congrArg Subtype.val h)
  have nP : 3 * (⟨μ*b, ab⟩ : A)^2 - ⟨μ^2*R, aR⟩ ≠ 0 := by
    intro h; have h := congrArg Subtype.val h
    have c2 : ((2 : A) : F) = 2 := map_ofNat A.subtype _
    have c3 : ((3 : A) : F) = 3 := map_ofNat A.subtype _
    push_cast at h; try rw [c2] at h
    try rw [c3] at h
    exact mul_ne_zero (pow_ne_zero 2 hμ0) hP (by linear_combination h)
  have nk : (⟨μ*H, aH⟩ : A) + 2 * ⟨μ*b, ab⟩ ≠ 0 := by
    intro h; have h := congrArg Subtype.val h
    have c2 : ((2 : A) : F) = 2 := map_ofNat A.subtype _
    have c3 : ((3 : A) : F) = 3 := map_ofNat A.subtype _
    push_cast at h; try rw [c2] at h
    try rw [c3] at h
    exact mul_ne_zero hμ0 hk (by linear_combination h)
  have nk2 : ((⟨μ*H, aH⟩ : A) - ⟨μ*b, ab⟩)^2 - 3 * ⟨μ^2*R, aR⟩ ≠ 0 := by
    intro h; have h := congrArg Subtype.val h
    have c2 : ((2 : A) : F) = 2 := map_ofNat A.subtype _
    have c3 : ((3 : A) : F) = 3 := map_ofNat A.subtype _
    push_cast at h; try rw [c2] at h
    try rw [c3] at h
    exact mul_ne_zero (pow_ne_zero 2 hμ0) hk2 (by linear_combination h)
  by_cases aL : μ^2 * L ∈ A
  · exact noPoint π hp hU hS _ _ _ _ _ _ ⟨μ^2*L, aL⟩ hH hG nR nP nk nk2 hnz
      (pull _ aL _ s0) (pull _ aL _ s1) (pull _ aL _ s2) (pull _ aL _ s3) (pull _ aL _ s4)
  · have hL0 : μ^2 * L ≠ 0 := by intro h; rw [h] at aL; exact aL (zero_mem A)
    have il : (μ^2*L)⁻¹ ∈ A := (A.mem_or_inv_mem _).resolve_left aL
    have hl : (μ^2*L) * (μ^2*L)⁻¹ = 1 := mul_inv_cancel₀ hL0
    refine noPointT π hp hU hS _ _ _ _ _ _ hH hG nR nP ⟨(μ^2*L)⁻¹, il⟩ ?_ ?_ hnz
      (pull _ il _ (rev0 _ _ _ _ _ _ _ _ hl s0)) (pull _ il _ (rev1 _ _ _ _ _ _ _ _ hl s1))
      (pull _ il _ (rev2 _ _ _ _ _ _ _ _ hl s2)) (pull _ il _ (rev3 _ _ _ _ _ _ _ _ hl s3))
      (pull _ il _ (rev4 _ _ _ _ _ _ _ _ hl s4))
    · by_contra hne
      obtain ⟨c, hc⟩ := (hU _ hne).exists_right_inv
      apply aL
      have h5 : (μ^2*L)⁻¹ * (c : F) = 1 := congrArg Subtype.val hc
      have : μ^2 * L = c := by
        calc (μ^2*L : F) = (μ^2*L) * ((μ^2*L)⁻¹ * (c : F)) := by rw [h5, mul_one]
          _ = c := by rw [← mul_assoc, hl, one_mul]
      rw [this]; exact c.2
    · intro h; exact inv_ne_zero hL0 (congrArg Subtype.val h)

end Silent.Loc
