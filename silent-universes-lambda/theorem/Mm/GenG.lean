import Mm.Alg
import Mm.Place
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
set_option maxRecDepth 100000
/-! `G` transcendental: everything is algebraic over `ℚ(G)`, up to scale. -/
namespace Silent
open E
variable {K : Type*} [Field K] [CharZero K]

theorem evCond (G t : K) (hG : Transcendental ℚ G) (ht : t = 0 ∨ t ∉ Tcl 1 G)
    (f : Polynomial (Polynomial ℤ)) (h : Loc.ev (Int.castRingHom K) G t f = 0) :
    Loc.ev (Int.castRingHom (ZMod 32003)) 7 0 f = 0 := by
  have hZ : ∀ g : Polynomial ℤ, Polynomial.eval₂ (Int.castRingHom K) G g = 0 → g = 0 := by
    intro g hg
    by_contra hne
    apply hG
    refine ⟨g.map (Int.castRingHom ℚ), (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hg]; congr 1; exact RingHom.ext_int _ _
  rcases ht with rfl | ht
  · have h1 : f.coeff 0 = 0 := by
      apply hZ
      simpa [Loc.ev, Polynomial.eval₂_at_zero] using h
    simp [Loc.ev, Polynomial.eval₂_at_zero, h1]
  · let k := IntermediateField.adjoin ℚ ({1, G} : Set K)
    let g : k := ⟨G, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    let σ : Polynomial ℤ →+* k := Polynomial.eval₂RingHom (Int.castRingHom k) g
    have hσ : (algebraMap k K).comp σ = Polynomial.eval₂RingHom (Int.castRingHom K) G := by
      ext <;> simp [σ, g]
    have hinj : Function.Injective σ := by
      rw [injective_iff_map_eq_zero]; intro a ha
      apply hZ
      have := congrArg (fun r => r a) hσ
      simp only [RingHom.comp_apply, ha, map_zero] at this
      exact this.symm
    have h2 : f.map σ = 0 := by
      by_contra hne
      apply ht
      rw [Tcl, mem_algebraicClosure_iff]
      refine ⟨_, hne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hσ]; exact h
    rw [(Polynomial.map_eq_zero_iff hinj).1 h2, map_zero]

theorem ratio (H b R B G m L q : K) (hG : Transcendental ℚ G) (hR : R ≠ 0)
    (hP : 3 * b^2 - R ≠ 0) (hk : H + 2*b ≠ 0) (hk2 : (H - b)^2 - 3 * R ≠ 0)
    (h0 : val (Loc.pt7 H b R B G m L) F0 = 0) (h1 : val (Loc.pt7 H b R B G m L) F1 = 0)
    (h2 : val (Loc.pt7 H b R B G m L) F2 = 0) (h3 : val (Loc.pt7 H b R B G m L) F3 = 0)
    (h4 : val (Loc.pt7 H b R B G m L) F4 = 0) (hq : q ≠ 0) (hq' : q = b^2 ∨ q = R ∨ q = B^2 ∨ q = m) :
    H^2/q ≠ 0 ∧ H^2/q ∈ Tcl 1 G := by
  by_contra hcon
  have ht : H^2/q = 0 ∨ H^2/q ∉ Tcl 1 G := by tauto
  let j := algebraMap K (AlgebraicClosure K)
  have ji : Function.Injective j := j.injective
  have tr : ∀ e : E, val (Loc.pt7 H b R B G m L) e = 0 →
      val (Loc.pt7 (j H) (j b) (j R) (j B) (j G) (j m) (j L)) e = 0 := by
    intro e he
    have := map_val j (Loc.pt7 H b R B G m L) e
    rw [he, map_zero] at this
    rw [this]; congr 1; funext i
    rcases i with _|_|_|_|_|_|_|i <;> simp [Loc.pt7]
  have nz : ∀ a : K, a ≠ 0 → j a ≠ 0 := fun a ha => (map_ne_zero j).2 ha
  refine Loc.noGeneric (j H) (j b) (j R) (j B) (j G) (j m) (j L) (j q) (nz _ hR) ?_ ?_ ?_
    (tr _ h0) (tr _ h1) (tr _ h2) (tr _ h3) (tr _ h4) (nz _ hq) ?_ ?_
  · have := nz _ hP; simpa [show j 2 = 2 from map_ofNat j 2, show j 3 = 3 from map_ofNat j 3] using this
  · have := nz _ hk; simpa [show j 2 = 2 from map_ofNat j 2, show j 3 = 3 from map_ofNat j 3] using this
  · have := nz _ hk2; simpa [show j 2 = 2 from map_ofNat j 2, show j 3 = 3 from map_ofNat j 3] using this
  · rcases hq' with h | h | h | h <;> rw [h] <;> simp
  · intro f hf
    refine evCond G (H^2/q) hG ht f ?_
    apply ji
    rw [map_zero, ← hf]
    have : j.comp (Loc.ev (Int.castRingHom K) G (H^2/q)) = Loc.ev (Int.castRingHom _) (j G) (j H^2/j q) := by
      ext <;> simp [Loc.ev]
    exact congrArg (fun r => r f) this

variable {D E : Derivation ℤ K K} {k1 k2 k3 s1 s2 s3 L c2 c3 : K}

theorem caseGtrans (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) (n1 : k1 ≠ 0) (n2 : k2 ≠ 0) (n3 : k3 ≠ 0)
    {H b q B G m : K} (N : NF k1 k2 k3 s1 s2 s3 H b q B G m) (hG : Transcendental ℚ G) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  by_contra hV
  have F := N.isFlow S
  have h0 := N.tower S hV
  obtain ⟨h1, h2, h3, h4, -⟩ := F_all D _ F h0
  have hq : q ≠ 0 := by
    intro h; apply S.k23; rw [N.hk2, N.hk3, h]; ring
  have t3 : (3:K) ≠ 0 := three_ne_zero
  have hR : q^2/3 ≠ 0 := div_ne_zero (pow_ne_zero 2 hq) t3
  have hP : 3*b^2 - q^2/3 ≠ 0 := by
    have := mul_ne_zero S.k12 S.k13
    rw [N.hk1, N.hk2, N.hk3] at this
    intro h; apply this; linear_combination 3*h
  have hk : H + 2*b ≠ 0 := by rwa [← N.hk1]
  have hk2 : (H-b)^2 - 3*(q^2/3) ≠ 0 := by
    have := mul_ne_zero n2 n3
    rw [N.hk2, N.hk3] at this
    intro h; apply this; linear_combination h
  have rat := fun x hx hx' => ratio H b (q^2/3) B G m L x hG hR hP hk hk2 h0 h1 h2 h3 h4 hx hx'
  have H0 : H ≠ 0 := by
    have := (rat (q^2/3) hR (by simp)).1
    rintro rfl; apply this; simp
  have inv : ∀ x, (x = b^2 ∨ x = q^2/3 ∨ x = B^2 ∨ x = m) → x/H^2 ∈ Tcl 1 G := by
    intro x hx
    by_cases x0 : x = 0
    · rw [x0, zero_div]; exact zero_mem _
    · have := inv_mem (rat x x0 hx).2; rwa [inv_div] at this
  have sq : ∀ a : K, a^2/H^2 ∈ Tcl 1 G → a/H ∈ Tcl 1 G := by
    intro a ha
    rw [← div_pow] at ha
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 ha).of_pow (by norm_num))
  have ab := sq b (inv _ (by simp)); have aB := sq B (inv _ (by simp))
  have aR := inv (q^2/3) (by simp); have am := inv m (by simp)
  have aG : G ∈ Tcl 1 G := Tcl_u 1 G
  have n : ∀ k : ℕ, ((k:ℕ):K) ∈ Tcl (1:K) G := fun k => natCast_mem _ k
  have n2' : (2:K) ∈ Tcl (1:K) G := by exact_mod_cast n 2
  have n3' : (3:K) ∈ Tcl (1:K) G := by exact_mod_cast n 3
  have n4' : (4:K) ∈ Tcl (1:K) G := by exact_mod_cast n 4
  have DH : D H = val _ (flow 0) := F.hx 0 (by norm_num)
  have DR : D (q^2/3) = val _ (flow 2) := F.hx 2 (by norm_num)
  have DG : D G = val _ (flow 4) := F.hx 4 (by norm_num)
  simp [Loc.pt7, flow, val] at DH DR DG
  -- the derivation D/H preserves the closed field
  let V : Submodule (Tcl (1:K) G) K := LinearMap.range (Algebra.linearMap (Tcl (1:K) G) K)
  have hVm : ∀ x, x ∈ V ↔ x ∈ Tcl (1:K) G := by
    intro x; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  have aL : L/H^2 ∈ Tcl 1 G := by
    have d1 := derTcl (H⁻¹ • D) 1 G V (by simp) (by
      rw [hVm, Derivation.smul_apply, DG, smul_eq_mul]
      have : H⁻¹ * (4*B + (H + 3*B)*G) = 4*(B/H) + (1 + 3*(B/H))*G := by field_simp
      rw [this]
      exact add_mem (mul_mem n4' aB) (mul_mem (add_mem (one_mem _) (mul_mem n3' aB)) aG)) aR
    rw [hVm, Derivation.smul_apply, smul_eq_mul] at d1
    set r := q^2/3 with hr
    have e : L/H^2 = (-2 + 4*(b/H) - 2*(B/H) + 4*(b/H)*G + 4*(b/H)^2 + 4*(r/H^2) + 2*(m/H^2)
        - H⁻¹ * D (r/H^2) / (r/H^2)) / 2 := by
      rw [div_eq_mul_inv r, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow, DH, DR]
      simp only [smul_eq_mul, nsmul_eq_mul]
      field_simp
      push_cast; ring
    rw [e]
    refine div_mem (sub_mem ?_ (div_mem d1 aR)) n2'
    refine add_mem (add_mem (add_mem (add_mem (sub_mem (add_mem (neg_mem n2') (mul_mem n4' ab)) (mul_mem n2' aB)) ?_) ?_) ?_) ?_
    · exact mul_mem (mul_mem n4' ab) aG
    · exact mul_mem n4' (pow_mem ab 2)
    · exact mul_mem n4' aR
    · exact mul_mem n2' am
  have one : ∀ (Δ : Derivation ℤ K K), Δ (1:K) = 0 := fun Δ => Δ.map_one_eq_zero
  exact hV (oneParam S n1 n2 n3 N 1 G H (one D) (one E) H0 (by rw [div_self H0]; exact one_mem _) ab aR aB aG am aL)

end Silent
