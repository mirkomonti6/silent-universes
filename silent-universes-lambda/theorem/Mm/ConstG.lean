import Mm.Alg
set_option maxRecDepth 100000
/-! `G` constant. -/
namespace Silent
open E
variable {K : Type*} [Field K] [CharZero K] {D E : Derivation ℤ K K} {k1 k2 k3 s1 s2 s3 L c2 c3 : K}

theorem quadT {c u a b d x : K} (ha : a ∈ Tcl c u) (hb : b ∈ Tcl c u) (hd : d ∈ Tcl c u) (h : a*x^2 + b*x + d = 0)
    (hn : a ≠ 0 ∨ b ≠ 0) : x ∈ Tcl c u := by
  by_cases a0 : a = 0
  · have b0 := hn.resolve_left (fun h => h a0)
    have : x = -d/b := by field_simp; rw [a0] at h; linear_combination h
    rw [this]; exact div_mem (neg_mem hd) hb
  · have t2 : (2:K) ∈ Tcl c u := by exact_mod_cast natCast_mem (Tcl c u) 2
    have t4 : (4:K) ∈ Tcl c u := by exact_mod_cast natCast_mem (Tcl c u) 4
    have h1 : (2*a*x+b)^2 ∈ Tcl c u := by
      have : (2*a*x+b)^2 = b^2 - 4*a*d := by linear_combination 4*a*h
      rw [this]; exact sub_mem (pow_mem hb 2) (mul_mem (mul_mem t4 ha) hd)
    have h2 : 2*a*x+b ∈ Tcl c u :=
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h1).of_pow (by norm_num))
    have : x = ((2*a*x+b) - b)/(2*a) := by field_simp; ring
    rw [this]; exact div_mem (sub_mem h2 hb) (mul_mem t2 ha)

/-- the case `G = -1`: the slices are flat -/
theorem flat (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) (fa : s1 - s2 = k3*(k1-k2)) (fb : s1 - s3 = k2*(k1-k3))
    (fc : 2*s1 + L = k1*(k2+k3) - k2*k3) : E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have a1 : E s1 = k3 * E k1 + (k1-k2)*(k1-k3)*c3 := by
    have := congrArg E fa
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, S.ek2, S.ek3, S.es2] at this
    linear_combination this + c2 * fa
  have a2 : E s1 = k2 * E k1 + (k1-k2)*(k1-k3)*c2 := by
    have := congrArg E fb
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, S.ek2, S.ek3, S.es3] at this
    linear_combination this + c3 * fb
  have e2 : s2 = s1 - k3*(k1-k2) := by linear_combination -fa
  have e3 : s3 = s1 - k2*(k1-k3) := by linear_combination -fb
  have eL : L = k1*(k2+k3) - k2*k3 - 2*s1 := by linear_combination fc
  set X := E k1 with hX
  set Y := E s1 with hY
  have dXX : D X = -3*k1*X - Y := S.dX
  have b1 : Y = (k2+k3-k1) * X := by
    have := congrArg D a1
    rw [S.dY] at this
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, dXX, S.dc3, S.dk1, S.dk2, S.dk3] at this
    rw [← hX, ← hY] at this
    refine mul_left_cancel₀ S.k23 ?_
    rw [e2, e3, eL] at this
    linear_combination -this - (2*k1+k2+2*k3) * a1 + (k2+k3) * a2
  have b2 : X = 0 := by
    have := congrArg D b1
    rw [S.dY] at this
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, dXX, S.dk1, S.dk2, S.dk3] at this
    rw [← hX, ← hY] at this
    refine mul_left_cancel₀ (mul_ne_zero S.k12 S.k13) ?_
    rw [e2, e3, eL] at this
    linear_combination -this + (k2+k3) * (a1+a2) + (-2*k1-3*(k2+k3)+(k2+k3-k1)) * b1
  have b3 : Y = 0 := by rw [b1, b2, mul_zero]
  rw [b3, b2] at a1 a2
  exact ⟨b2, b3, mul_left_cancel₀ (mul_ne_zero S.k12 S.k13) (by linear_combination -a2),
    mul_left_cancel₀ (mul_ne_zero S.k12 S.k13) (by linear_combination -a1)⟩

set_option maxHeartbeats 1000000 in
theorem caseGconst (S : Sys D E k1 k2 k3 s1 s2 s3 L c2 c3) (n1 : k1 ≠ 0) (n2 : k2 ≠ 0) (n3 : k3 ≠ 0)
    {H b q B G m : K} (N : NF k1 k2 k3 s1 s2 s3 H b q B G m) (DG : D G = 0) (EG : E G = 0) :
    E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have F := N.isFlow S
  have hq : q ≠ 0 := by
    intro h; apply S.k23; rw [N.hk2, N.hk3, h]; ring
  have t3 : (3:K) ≠ 0 := three_ne_zero
  have c2' : D (2:K) = 0 := by exact_mod_cast D.map_natCast 2
  have cn : ∀ n : ℕ, D (n:K) = 0 := fun n => D.map_natCast n
  have DH : D H = val _ (flow 0) := F.hx 0 (by norm_num)
  have Db : D b = val _ (flow 1) := F.hx 1 (by norm_num)
  have DR : D (q^2/3) = val _ (flow 2) := F.hx 2 (by norm_num)
  have DB : D B = val _ (flow 3) := F.hx 3 (by norm_num)
  have G0 : D G = val _ (flow 4) := F.hx 4 (by norm_num)
  have Dm : D m = val _ (flow 5) := F.hx 5 (by norm_num)
  simp [Loc.pt7, flow, val] at DH Db DR DB G0 Dm
  rw [DG] at G0
  -- G = 0
  have G00 : G ≠ 0 := by
    intro g
    have B0 : B = 0 := by rw [g] at G0; refine mul_left_cancel₀ ((by norm_num : (4:K) ≠ 0)) ?_; linear_combination -G0
    rw [B0, map_zero, g] at DB
    have m0 : m = 0 := by refine mul_left_cancel₀ t3 ?_; linear_combination DB
    exact S.s12 (by rw [N.hs1, N.hs2, g, B0]; ring)
  have aG : ∀ u, G ∈ Tcl G u := fun u => Tcl_c G u
  have nt : ∀ (u : K) (n : ℕ), (n:K) ∈ Tcl G u := fun u n => natCast_mem _ n
  have q2 : ∀ x : K, (q^2/3)/q^2 = 1/3 := fun _ => by field_simp
  by_cases B0 : B = 0
  · -- B = 0, H = 0
    have H0 : H = 0 := by
      rw [B0] at G0; exact (mul_eq_zero.1 (show G * H = 0 by linear_combination -G0)).resolve_left G00
    rw [B0, map_zero, H0] at DB
    rw [H0, map_zero] at DH
    have hm : m = G*(2*G+5)/3*(b^2+q^2/3) := by field_simp; linear_combination 3*DB
    have hl : L = 2*(b^2+q^2/3) + m := by linear_combination -DH
    have n2' : (2:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 2
    have n3' : (3:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 3
    have n5' : (5:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 5
    have au := Tcl_u G (b/q)
    have aσ : (b/q)^2 + 1/3 ∈ Tcl G (b/q) := add_mem (pow_mem au 2) (div_mem (one_mem _) n3')
    have am : m/q^2 ∈ Tcl G (b/q) := by
      have : m/q^2 = G*(2*G+5)/3*((b/q)^2+1/3) := by rw [hm]; field_simp
      rw [this]
      exact mul_mem (div_mem (mul_mem (aG _) (add_mem (mul_mem n2' (aG _)) n5')) n3') aσ
    refine oneParam S n1 n2 n3 N G (b/q) q DG EG hq (by rw [H0, zero_div]; exact zero_mem _) au
      (by rw [q2 0]; exact div_mem (one_mem _) n3') (by rw [B0, zero_div]; exact zero_mem _) (aG _) am ?_
    have : L/q^2 = 2*((b/q)^2+1/3) + m/q^2 := by rw [hl]; field_simp
    rw [this]; exact add_mem (mul_mem n2' aσ) am
  by_cases G1 : G = -1
  · have hB : B = H := by rw [G1] at G0; linear_combination -G0
    have hD := congrArg D hB
    rw [DB, DH, hB, G1] at hD
    refine flat S ?_ ?_ ?_
    · rw [N.hs1, N.hs2, N.hk1, N.hk2, N.hk3, hB, G1]; ring
    · rw [N.hs1, N.hs3, N.hk1, N.hk2, N.hk3, hB, G1]; ring
    · rw [N.hs1, N.hk1, N.hk2, N.hk3, hB, G1]; linear_combination -hD
  by_cases G2 : 3*G+4 = 0
  · have H0 : H = 0 := (mul_eq_zero.1 (show G * H = 0 by linear_combination -G0 - B*G2)).resolve_left G00
    have g : G = -4/3 := by field_simp; linear_combination G2
    rw [H0, map_zero] at DH
    rw [H0, g] at Db DR DB
    rw [H0] at Dm
    set R := q^2/3 with hR
    have R0 : R ≠ 0 := div_ne_zero (pow_ne_zero 2 hq) t3
    have hq2 : q^2 = 3*R := by rw [hR]; field_simp
    have h1 : 3*B*(b^2+R) + b*(3*R-b^2) = 0 := by
      have := congrArg D DH
      simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, S.dL, c2', Db, DR, Dm] at this
      push_cast at this
      linear_combination -(3/4) * this
    have σ0 : b^2+R ≠ 0 := by
      intro h; rw [h] at h1
      have : b * (4*R) = 0 := by linear_combination h1 + b*h
      have b0 : b = 0 := (mul_eq_zero.1 this).resolve_right (mul_ne_zero (by norm_num) R0)
      rw [b0] at h; exact R0 (by linear_combination h)
    have h2 : m = (36*B^2 - 31*(b^2+R))/27 := by
      have := congrArg D h1
      simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, c2', show D (3:K) = 0 by exact_mod_cast cn 3, Db, DR, DB] at this
      push_cast at this
      field_simp
      refine mul_left_cancel₀ σ0 ?_
      linear_combination -3*this + (-15*B)*h1
    have hB : B/q = -(b/q)*(1-(b/q)^2)/(3*((b/q)^2+1/3)) := by
      have e : (b/q)^2 + 1/3 ≠ 0 := by
        intro h; apply σ0; rw [hR]; field_simp at h ⊢; linear_combination h
      rw [eq_div_iff (mul_ne_zero t3 e)]
      refine mul_left_cancel₀ (pow_ne_zero 3 hq) ?_
      rw [hR] at h1
      have e1 : B = (B/q)*q := by field_simp
      have e2 : b = (b/q)*q := by field_simp
      rw [e1, e2] at h1
      linear_combination h1
    have n1' : (1:K) ∈ Tcl G (b/q) := one_mem _
    have n3' : (3:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 3
    have n2' : (2:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 2
    have n36 : (36:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 36
    have n31 : (31:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 31
    have n27 : (27:K) ∈ Tcl G (b/q) := by exact_mod_cast nt _ 27
    have au := Tcl_u G (b/q)
    have aσ : (b/q)^2 + 1/3 ∈ Tcl G (b/q) := add_mem (pow_mem au 2) (div_mem n1' n3')
    have aB : B/q ∈ Tcl G (b/q) := by
      rw [hB]; exact div_mem (mul_mem (neg_mem au) (sub_mem n1' (pow_mem au 2))) (mul_mem n3' aσ)
    have am : m/q^2 ∈ Tcl G (b/q) := by
      have : m/q^2 = (36*(B/q)^2 - 31*((b/q)^2+1/3))/27 := by rw [h2, hR]; field_simp
      rw [this]; exact div_mem (sub_mem (mul_mem n36 (pow_mem aB 2)) (mul_mem n31 aσ)) n27
    refine oneParam S n1 n2 n3 N G (b/q) q DG EG hq (by rw [H0, zero_div]; exact zero_mem _) au
      (by rw [q2 0]; exact div_mem (one_mem _) n3') aB (aG _) am ?_
    have : L/q^2 = 2*((b/q)^2+1/3) + m/q^2 := by
      have hl : L = 2*(b^2+R) + m := by linear_combination -DH
      rw [hl, hR]; field_simp
    rw [this]; exact add_mem (mul_mem n2' aσ) am
  -- the generic constant value of G
  obtain ⟨y, hy⟩ : ∃ y, B = G*y := ⟨B/G, by field_simp⟩
  have y0 : y ≠ 0 := by rintro rfl; exact B0 (by rw [hy, mul_zero])
  have hH : H = -(3*G+4)*y := by refine mul_left_cancel₀ G00 ?_; rw [hy] at G0; linear_combination -G0
  set R := q^2/3 with hR
  have R0 : R ≠ 0 := div_ne_zero (pow_ne_zero 2 hq) t3
  have Dy : G * D y = D B := by rw [hy, Derivation.leibniz, DG]; simp
  have DH2 : D H = -(3*G+4) * D y := by
    rw [hH]; simp [Derivation.leibniz, DG, show D (3:K) = 0 by exact_mod_cast cn 3, show D (4:K) = 0 by exact_mod_cast cn 4]
  rw [DB] at Dy
  rw [DH] at DH2
  rw [hy] at Dy DR Db
  rw [hH] at Dy DH2 DR Db
  rw [hH] at Dm
  have cs : ∀ n : ℕ, D (OfNat.ofNat (n+2) : K) = 0 := fun n => D.map_natCast (n+2)
  have e1 : (6*G^3*R + 6*G^3*b^2 + 3*G^3*y^2 + 23*G^2*R + 23*G^2*b^2 + 4*G^2*y^2 + G*L + 18*G*R + 18*G*b^2 - 10*G*m - 12*m) = 0 := by linear_combination G*DH2 - (3*G+4)*Dy
  have e2 : (36*G^3*R*b + 72*G^3*R*y - 12*G^3*b^3 + 72*G^3*b^2*y + 24*G^3*y^3 + 138*G^2*R*b + 300*G^2*R*y - 46*G^2*b^3 + 300*G^2*b^2*y + 32*G^2*y^3 + 108*G*R*b + 288*G*R*y - 36*G*b^3 + 288*G*b^2*y - 108*G*m*y - 144*m*y) = 0 := by
    have := congrArg D e1
    simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, S.dL, DG, Db, DR, Dm, cs] at this
    push_cast at this
    refine mul_left_cancel₀ (mul_ne_zero G00 (fun h => G1 (by linear_combination h) : G + 1 ≠ 0)) ?_
    linear_combination G*this - (6*G^3*y + 8*G^2*y)*Dy
  have e3 : (180*G^5*R^2 + 360*G^5*R*b^2 + 972*G^5*R*b*y + 1152*G^5*R*y^2 + 180*G^5*b^4 - 324*G^5*b^3*y + 1152*G^5*b^2*y^2 + 288*G^5*y^4 + 1134*G^4*R^2 + 2268*G^4*R*b^2 + 5166*G^4*R*b*y + 6192*G^4*R*y^2 + 1134*G^4*b^4 - 1722*G^4*b^3*y + 6192*G^4*b^2*y^2 + 672*G^4*y^4 + 2322*G^3*R^2 + 4644*G^3*R*b^2 + 8460*G^3*R*b*y - 432*G^3*R*m + 10512*G^3*R*y^2 + 2322*G^3*b^4 - 2820*G^3*b^3*y - 432*G^3*b^2*m + 10512*G^3*b^2*y^2 - 1620*G^3*m*y^2 + 384*G^3*y^4 + 1548*G^2*R^2 + 3096*G^2*R*b^2 + 4320*G^2*R*b*y - 1728*G^2*R*m + 5760*G^2*R*y^2 + 1548*G^2*b^4 - 1440*G^2*b^3*y - 1728*G^2*b^2*m + 5760*G^2*b^2*y^2 - 3888*G^2*m*y^2 - 1584*G*R*m - 1584*G*b^2*m + 324*G*m^2 - 2304*G*m*y^2 + 432*m^2) = 0 := by
    have := congrArg D e2
    simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, S.dL, DG, Db, DR, Dm, cs] at this
    push_cast at this
    linear_combination G*this - (72*G^3*R + 72*G^3*b^2 + 72*G^3*y^2 + 300*G^2*R + 300*G^2*b^2 + 96*G^2*y^2 + 288*G*R + 288*G*b^2 - 108*G*m - 144*m)*Dy
  have e4 : (-324*G^4*R^2*b^2 - 324*G^4*R^2*y^2 + 216*G^4*R*b^4 - 648*G^4*R*b^2*y^2 - 4320*G^4*R*b*y^3 - 648*G^4*R*y^4 - 36*G^4*b^6 - 324*G^4*b^4*y^2 + 1440*G^4*b^3*y^3 - 648*G^4*b^2*y^4 + 504*G^4*y^6 - 2484*G^3*R^2*b^2 - 216*G^3*R^2*b*y - 1998*G^3*R^2*y^2 + 1656*G^3*R*b^4 - 144*G^3*R*b^3*y - 3996*G^3*R*b^2*y^2 - 30096*G^3*R*b*y^3 - 5868*G^3*R*y^4 - 276*G^3*b^6 + 72*G^3*b^5*y - 1998*G^3*b^4*y^2 + 10032*G^3*b^3*y^3 - 5868*G^3*b^2*y^4 + 2208*G^3*y^6 - 6705*G^2*R^2*b^2 - 1260*G^2*R^2*b*y - 4302*G^2*R^2*y^2 + 4470*G^2*R*b^4 - 840*G^2*R*b^3*y - 8604*G^2*R*b^2*y^2 - 75432*G^2*R*b*y^3 - 19488*G^2*R*y^4 - 745*G^2*b^6 + 420*G^2*b^5*y - 4302*G^2*b^4*y^2 + 25144*G^2*b^3*y^3 - 19488*G^2*b^2*y^4 + 3200*G^2*y^6 - 7452*G*R^2*b^2 - 2304*G*R^2*b*y - 3924*G*R^2*y^2 + 4968*G*R*b^4 - 1536*G*R*b^3*y - 7848*G*R*b^2*y^2 - 80640*G*R*b*y^3 - 27456*G*R*y^4 - 828*G*b^6 + 768*G*b^5*y - 3924*G*b^4*y^2 + 26880*G*b^3*y^3 - 27456*G*b^2*y^4 + 1536*G*y^6 - 2916*R^2*b^2 - 1296*R^2*b*y - 1296*R^2*y^2 + 1944*R*b^4 - 864*R*b^3*y - 2592*R*b^2*y^2 - 31104*R*b*y^3 - 13824*R*y^4 - 324*b^6 + 432*b^5*y - 1296*b^4*y^2 + 10368*b^3*y^3 - 13824*b^2*y^4) = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (432:K) ≠ 0) (pow_ne_zero 2 G00)) G2) ?_
    linear_combination -(36*y*(3*G+4))^2 * e3 + (-11664*G^4*R*b + 23328*G^4*R*y + 3888*G^4*b^3 + 23328*G^4*b^2*y + 167184*G^4*y^3 - 60264*G^3*R*b + 120528*G^3*R*y + 20088*G^3*b^3 + 120528*G^3*b^2*y + 632448*G^3*y^3 - 94608*G^2*R*b + 196992*G^2*R*y + 31536*G^2*b^3 + 196992*G^2*b^2*y - 34992*G^2*m*y + 794880*G^2*y^3 - 46656*G*R*b + 103680*G*R*y + 15552*G*b^3 + 103680*G*b^2*y - 93312*G*m*y + 331776*G*y^3 - 62208*m*y) * e2
  obtain ⟨β, hβ⟩ : ∃ β, β = b/y := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R/y^2 := ⟨_, rfl⟩
  have hb : b = β*y := by rw [hβ]; field_simp
  have hRρ : R = ρ*y^2 := by rw [hρ]; field_simp
  have key : (-324*G^4*β^2 - 324*G^4 - 2484*G^3*β^2 - 216*G^3*β - 1998*G^3 - 6705*G^2*β^2 - 1260*G^2*β - 4302*G^2 - 7452*G*β^2 - 2304*G*β - 3924*G - 2916*β^2 - 1296*β - 1296)*ρ^2 + (216*G^4*β^4 - 648*G^4*β^2 - 4320*G^4*β - 648*G^4 + 1656*G^3*β^4 - 144*G^3*β^3 - 3996*G^3*β^2 - 30096*G^3*β - 5868*G^3 + 4470*G^2*β^4 - 840*G^2*β^3 - 8604*G^2*β^2 - 75432*G^2*β - 19488*G^2 + 4968*G*β^4 - 1536*G*β^3 - 7848*G*β^2 - 80640*G*β - 27456*G + 1944*β^4 - 864*β^3 - 2592*β^2 - 31104*β - 13824)*ρ + (-36*G^4*β^6 - 324*G^4*β^4 + 1440*G^4*β^3 - 648*G^4*β^2 + 504*G^4 - 276*G^3*β^6 + 72*G^3*β^5 - 1998*G^3*β^4 + 10032*G^3*β^3 - 5868*G^3*β^2 + 2208*G^3 - 745*G^2*β^6 + 420*G^2*β^5 - 4302*G^2*β^4 + 25144*G^2*β^3 - 19488*G^2*β^2 + 3200*G^2 - 828*G*β^6 + 768*G*β^5 - 3924*G*β^4 + 26880*G*β^3 - 27456*G*β^2 + 1536*G - 324*β^6 + 432*β^5 - 1296*β^4 + 10368*β^3 - 13824*β^2) = 0 := by
    rw [hb, hRρ] at e4
    refine mul_left_cancel₀ (pow_ne_zero 6 y0) ?_
    linear_combination e4
  -- everything is algebraic once β and ρ are
  have fin : ∀ u, β ∈ Tcl G u → ρ ∈ Tcl G u → E k1 = 0 ∧ E s1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro u aβ aρ
    have g := aG u
    have co : ∀ n : ℕ, (OfNat.ofNat (n+2) : K) ∈ Tcl G u := fun n => nt u (n+2)
    have hm : m/y^2 = (-12*G^3*β^3 + 72*G^3*β^2 + 36*G^3*β*ρ + 72*G^3*ρ + 24*G^3 - 46*G^2*β^3 + 300*G^2*β^2 + 138*G^2*β*ρ + 300*G^2*ρ + 32*G^2 - 36*G*β^3 + 288*G*β^2 + 108*G*β*ρ + 288*G*ρ)/(36*(3*G+4)) := by
      rw [hb, hRρ] at e2
      rw [div_eq_div_iff (pow_ne_zero 2 y0) (mul_ne_zero (by norm_num) G2)]
      refine mul_left_cancel₀ y0 ?_
      linear_combination -e2
    have am : m/y^2 ∈ Tcl G u := by
      rw [hm]
      refine div_mem ?_ (by repeat' with_reducible first | exact g | exact co _ | apply mul_mem | apply add_mem)
      repeat' with_reducible first | exact g | exact aβ | exact aρ | exact co _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem
    have hl : L/y^2 = ((-6*G^3*β^2 - 6*G^3*ρ - 3*G^3 - 23*G^2*β^2 - 23*G^2*ρ - 4*G^2 - 18*G*β^2 - 18*G*ρ) + (10*G+12)*(m/y^2))/G := by
      rw [hb, hRρ] at e1
      have hm' : m = (m/y^2)*y^2 := by field_simp
      rw [div_eq_div_iff (pow_ne_zero 2 y0) G00]
      linear_combination e1 + (10*G+12)*hm'
    refine oneParam S n1 n2 n3 N G u y DG EG y0 ?_ (hβ ▸ aβ) (hρ ▸ aρ) ?_ g am ?_
    · have : H/y = -(3*G+4) := by rw [hH]; field_simp
      rw [this]
      repeat' with_reducible first | exact g | exact co _ | apply neg_mem | apply mul_mem | apply add_mem
    · have : B/y = G := by rw [hy]; field_simp
      rw [this]; exact g
    · rw [hl]
      refine div_mem ?_ g
      repeat' with_reducible first | exact g | exact aβ | exact aρ | exact am | exact co _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem
  by_cases hA : (-324*G^4*β^2 - 324*G^4 - 2484*G^3*β^2 - 216*G^3*β - 1998*G^3 - 6705*G^2*β^2 - 1260*G^2*β - 4302*G^2 - 7452*G*β^2 - 2304*G*β - 3924*G - 2916*β^2 - 1296*β - 1296) = 0 ∧ (216*G^4*β^4 - 648*G^4*β^2 - 4320*G^4*β - 648*G^4 + 1656*G^3*β^4 - 144*G^3*β^3 - 3996*G^3*β^2 - 30096*G^3*β - 5868*G^3 + 4470*G^2*β^4 - 840*G^2*β^3 - 8604*G^2*β^2 - 75432*G^2*β - 19488*G^2 + 4968*G*β^4 - 1536*G*β^3 - 7848*G*β^2 - 80640*G*β - 27456*G + 1944*β^4 - 864*β^3 - 2592*β^2 - 31104*β - 13824) = 0
  · -- then β is algebraic over ℚ(G)
    have g := aG ρ
    have co : ∀ n : ℕ, (OfNat.ofNat (n+2) : K) ∈ Tcl G ρ := fun n => nt ρ (n+2)
    refine fin ρ ?_ (Tcl_u G ρ)
    by_cases hQ : 6*G^2+23*G+18 = 0
    · have h1 : (90*G+108)*β + (37*G-18) = 0 := by linear_combination (hA.2 - (36*G^2*β^4 - 108*G^2*β^2 - 720*G^2*β - 108*G^2 + 138*G*β^4 - 24*G*β^3 - 252*G*β^2 - 2256*G*β - 564*G + 108*β^4 - 48*β^3 - 144*β^2 - 1764*β - 762)*hQ)/6
      have h2 : 90*G+108 ≠ 0 := by
        intro h
        have g' : G = -6/5 := by field_simp; linear_combination h/18
        rw [g'] at hQ; norm_num at hQ
      have : β = -(37*G-18)/(90*G+108) := by rw [eq_div_iff h2]; linear_combination h1
      rw [this]
      apply div_mem <;> (repeat' with_reducible first | exact g | exact co _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem)
    · have h1 : (6*G^2+23*G+18)*β^2 + (4*(G+2))*β + (6*G^2+14*G+8) = 0 := by
        refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (9:K) ≠ 0) hQ) ?_
        linear_combination -hA.1
      refine quadT ?_ ?_ ?_ h1 (Or.inl hQ) <;>
        (repeat' with_reducible first | exact g | exact co _ | apply add_mem | apply mul_mem | apply pow_mem)
  · have g := aG β
    have aβ := Tcl_u G β
    have co : ∀ n : ℕ, (OfNat.ofNat (n+2) : K) ∈ Tcl G β := fun n => nt β (n+2)
    refine fin β aβ (quadT ?_ ?_ ?_ key (by tauto)) <;>
      (repeat' with_reducible first | exact g | exact aβ | exact co _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem)
end Silent
