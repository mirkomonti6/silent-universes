import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Nilpotent.Defs
/-! The ring of smooth functions on an open set of `ℝ⁴` and its partial derivatives. -/
namespace Silent
open scoped ContDiff Topology

/-- points: coordinates `t, x₁, x₂, x₃` -/
abbrev Pt := Fin 4 → ℝ
/-- partial derivative -/
noncomputable def pd (i : Fin 4) (f : Pt → ℝ) (p : Pt) : ℝ := fderiv ℝ f p (Pi.single i 1)

variable {U : Set Pt}

theorem pd_congr (hU : IsOpen U) {f g : Pt → ℝ} (h : ∀ p ∈ U, f p = g p) (i : Fin 4) {p : Pt} (hp : p ∈ U) :
    pd i f p = pd i g p := by
  have : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h
  rw [pd, pd, this.fderiv_eq]

theorem pd_smooth (hU : IsOpen U) {f : Pt → ℝ} (h : ContDiffOn ℝ ∞ f U) (i : Fin 4) : ContDiffOn ℝ ∞ (pd i f) U := by
  have := h.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact this.clm_apply contDiffOn_const

theorem diffAt (hU : IsOpen U) {f : Pt → ℝ} (h : ContDiffOn ℝ ∞ f U) {p : Pt} (hp : p ∈ U) : DifferentiableAt ℝ f p :=
  (h.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)

theorem pd_comm (hU : IsOpen U) {f : Pt → ℝ} (h : ContDiffOn ℝ ∞ f U) (i j : Fin 4) {p : Pt} (hp : p ∈ U) :
    pd i (pd j f) p = pd j (pd i f) p := by
  have hs : IsSymmSndFDerivAt ℝ f p := (h.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((h.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have key : ∀ i j : Fin 4, pd i (pd j f) p = fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    show fderiv ℝ (fun q => fderiv ℝ f q (Pi.single j 1)) p (Pi.single i 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [key, key]; exact hs _ _

/-- extension by zero -/
noncomputable def ext0 (g : U → ℝ) : Pt → ℝ := by
  classical exact fun p => if h : p ∈ U then g ⟨p, h⟩ else 0
theorem ext0_eq (g : U → ℝ) (p : Pt) (h : p ∈ U) : ext0 g p = g ⟨p, h⟩ := by simp [ext0, h]

/-- smooth functions on `U`, as a subalgebra -/
def SmA (U : Set Pt) : Subalgebra ℝ (U → ℝ) where
  carrier := {g | ContDiffOn ℝ ∞ (ext0 g) U}
  mul_mem' {a b} ha hb := (ContDiffOn.mul ha hb).congr fun p hp => by simp [ext0_eq _ p hp]
  add_mem' {a b} ha hb := (ContDiffOn.add ha hb).congr fun p hp => by simp [ext0_eq _ p hp]
  algebraMap_mem' r := (contDiffOn_const (c := r)).congr fun p hp => by simp [ext0_eq _ p hp]

instance : IsReduced (SmA U) := isReduced_of_injective (SmA U).val Subtype.val_injective

/-- the ring of smooth functions on `U` -/
def Sm (U : Set Pt) : Type := SmA U
noncomputable instance : CommRing (Sm U) := inferInstanceAs (CommRing (SmA U))
noncomputable instance : Algebra ℝ (Sm U) := inferInstanceAs (Algebra ℝ (SmA U))
@[ext] theorem Sm.ext' {f g : Sm U} (h : ∀ p : U, f.1 p = g.1 p) : f = g := Subtype.ext (funext h)

/-- a smooth function as an element of the ring -/
def rs (f : Pt → ℝ) (h : ContDiffOn ℝ ∞ f U) : Sm U := ⟨fun p => f p, h.congr fun p hp => ext0_eq _ p hp⟩
theorem rs_apply (f : Pt → ℝ) (h : ContDiffOn ℝ ∞ f U) (p : U) : (rs f h).1 p = f p := rfl

theorem Sm_reduced : IsReduced (Sm U) := inferInstanceAs (IsReduced (SmA U))
instance : IsReduced (Sm U) := Sm_reduced
noncomputable instance : Algebra ℚ (Sm U) := ((algebraMap ℝ (Sm U)).comp (algebraMap ℚ ℝ)).toAlgebra

/-- partial derivatives as derivations of the ring -/
noncomputable def pdR (hU : IsOpen U) (i : Fin 4) : Derivation ℤ (Sm U) (Sm U) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun g => rs (pd i (ext0 g.1)) (pd_smooth hU g.2 i)
      map_zero' := by
        ext p; show pd i (ext0 0) p = 0
        rw [pd_congr hU (g := fun _ => 0) (fun p hp => by simp [ext0_eq _ p hp]) i p.2]; simp [pd]
      map_add' := by
        intro f g; ext p
        show pd i (ext0 (f.1 + g.1)) p = pd i (ext0 f.1) p + pd i (ext0 g.1) p
        rw [pd_congr hU (g := ext0 f.1 + ext0 g.1) (fun p hp => by simp [ext0_eq _ p hp]) i p.2]
        simp only [pd]; rw [fderiv_add (diffAt hU f.2 p.2) (diffAt hU g.2 p.2)]; rfl }) (by
    intro f g; ext p
    show pd i (ext0 (f.1 * g.1)) p = f.1 p * pd i (ext0 g.1) p + g.1 p * pd i (ext0 f.1) p
    rw [pd_congr hU (g := ext0 f.1 * ext0 g.1) (fun p hp => by simp [ext0_eq _ p hp]) i p.2]
    simp only [pd]; rw [fderiv_mul (diffAt hU f.2 p.2) (diffAt hU g.2 p.2)]
    show ext0 f.1 p * _ + ext0 g.1 p * _ = _
    rw [ext0_eq _ _ p.2, ext0_eq _ _ p.2]; rfl)

theorem pdR_rs (hU : IsOpen U) (i : Fin 4) (f : Pt → ℝ) (h : ContDiffOn ℝ ∞ f U) :
    pdR hU i (rs f h) = rs (pd i f) (pd_smooth hU h i) := by
  ext p
  exact pd_congr hU (fun q hq => ext0_eq _ q hq) i p.2

theorem pdR_comm (hU : IsOpen U) (i j : Fin 4) (g : Sm U) : pdR hU i (pdR hU j g) = pdR hU j (pdR hU i g) := by
  have hg : ContDiffOn ℝ ∞ (ext0 g.1) U := g.2
  have e : g = rs (ext0 g.1) hg := by ext p; exact (ext0_eq _ _ p.2).symm
  rw [e, pdR_rs, pdR_rs, pdR_rs, pdR_rs]; ext p; exact pd_comm hU g.2 i j p.2
end Silent
