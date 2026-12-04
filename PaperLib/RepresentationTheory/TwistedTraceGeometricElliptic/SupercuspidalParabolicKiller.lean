module

public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.ThetaStableParabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Topology.Algebra.PointTopology.Group

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Cocharacter Parabolic Twists and Supercuspidal Annihilation

This module develops local parabolic intertwining vanishing and unipotent matrix-coefficient
annihilation for supercuspidal representations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Dynamic Levi projections and twisted parabolic induction**:
   Defines the canonical retraction `AutomorphicForm.cocharacterLeviProj` from
   `TauCeti.Cocharacter.parabolic A l` onto `TauCeti.Cocharacter.levi A l`, constructs the induced
   Levi isomorphism `AutomorphicForm.cocharacterLeviEquiv` and twisted smooth parabolic induction
   equivalence `AutomorphicForm.smoothParabolicIndTwistEquiv`, defines
   `AutomorphicForm.IsCocharacterSupercuspidal`, and proves vanishing of intertwining maps from
   cocharacter-supercuspidal representations into twisted smooth parabolic induction
   (`intertwiningMap_to_smoothParabolicInd_comp_eq_zero_of_isCocharacterSupercuspidal`).
2. **Supercuspidal matrix-coefficient unipotent average vanishing**:
   Proves finite generation of coinvariant kernels in supercuspidal representations
   (`AutomorphicForm.exists_finset_unipotent_mem_coinvariantsKer`), derives vanishing of unipotent
   averages of smooth matrix coefficients (`AutomorphicForm.integral_unipotent_matrixCoeff_eq_zero`
   and `integral_unipotent_matrixCoeff_eq_zero_of_isCocharacterSupercuspidal`), and supplies a
   non-degenerate witness on `Multiplicative (ZMod 2)`
   (`AutomorphicForm.exists_supercuspidal_matrixCoeff_vanishing_witness`).
-/

public section

noncomputable section

namespace AutomorphicForm

/-! ### 1. Dynamic Levi Projections and Twisted Parabolic Induction Vanishing -/

section DynamicLeviProj

variable {R H : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]

/-- The canonical dynamic Levi retraction `P(l)(A) →* Z(l)(A)`,
`p ↦ lim_{t → 0} l(t) p l(t)⁻¹`, corestricting `TauCeti.Cocharacter.limit` onto
`TauCeti.Cocharacter.levi A l`. -/
def cocharacterLeviProj (A : Type*) [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    TauCeti.Cocharacter.parabolic A l →* TauCeti.Cocharacter.levi A l :=
  (TauCeti.Cocharacter.limit A l).codRestrict (TauCeti.Cocharacter.levi A l)
    (TauCeti.Cocharacter.limit_mem_levi (l := l))

/-- Definitional unfolding of `AutomorphicForm.cocharacterLeviProj`. -/
theorem cocharacterLeviProj_def (A : Type*) [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    cocharacterLeviProj A l =
      (TauCeti.Cocharacter.limit A l).codRestrict (TauCeti.Cocharacter.levi A l)
        (TauCeti.Cocharacter.limit_mem_levi (l := l)) := by
  rfl

/-- Coercion formula for `AutomorphicForm.cocharacterLeviProj`. -/
@[simp, grind =]
theorem coe_cocharacterLeviProj_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (p : TauCeti.Cocharacter.parabolic A l) :
    (cocharacterLeviProj A l p : WithConv (H →ₐ[R] A)) = TauCeti.Cocharacter.limit A l p := by
  rfl

/-- The dynamic Levi projection restricts to the identity on `TauCeti.Cocharacter.levi A l`. -/
@[simp, grind =]
theorem cocharacterLeviProj_incl_levi {A : Type*} [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (m : TauCeti.Cocharacter.levi A l) :
    cocharacterLeviProj A l ⟨m.1, TauCeti.Cocharacter.levi_le_parabolic m.2⟩ = m := by
  ext1
  exact TauCeti.Cocharacter.limit_of_mem_levi m.2

/-- The dynamic Levi projection `AutomorphicForm.cocharacterLeviProj A l` is surjective. -/
theorem cocharacterLeviProj_surjective (A : Type*) [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    Function.Surjective (cocharacterLeviProj A l) := fun m ↦
  ⟨⟨m.1, TauCeti.Cocharacter.levi_le_parabolic m.2⟩, cocharacterLeviProj_incl_levi l m⟩

/-- The unipotent kernel `Representation.unipotentRad` of `AutomorphicForm.cocharacterLeviProj A l`
coincides with `TauCeti.Cocharacter.unipotent A l`. -/
@[simp, grind =]
theorem unipotentRad_cocharacterLeviProj (A : Type*) [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    Representation.unipotentRad (TauCeti.Cocharacter.parabolic A l) (cocharacterLeviProj A l) =
      TauCeti.Cocharacter.unipotent A l := by
  ext g
  rw [Representation.mem_unipotentRad_iff, TauCeti.Cocharacter.mem_unipotent_iff]
  exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, congrArg Subtype.val h1⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, Subtype.ext h1⟩⟩

end DynamicLeviProj

section TwistedParabolicInduction

private theorem cocharacter_comp_symm_comp {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R) :
    (l.comp (α.symm : H₂ →ₐc[R] H₁)).comp (α : H₁ →ₐc[R] H₂) = l := by
  rw [BialgHom.comp_assoc, BialgEquiv.symm_comp, BialgHom.comp_id]

/-- Group isomorphism between dynamic Levi subgroups induced by a Hopf-algebra equivalence
`α : H₁ ≃ₐc[R] H₂`. -/
def cocharacterLeviEquiv {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] (A : Type*) [CommSemiring A]
    [Algebra R A] (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R) :
    TauCeti.Cocharacter.levi A (l.comp (α.symm : H₂ →ₐc[R] H₁)) ≃*
      TauCeti.Cocharacter.levi A l where
  toFun m := ⟨BialgEquiv.mapDomainMulEquiv (A := A) α m.1, by
    have h := mem_cocharacterLevi_mapDomainMulEquiv_iff (A := A) α
      (l.comp (α.symm : H₂ →ₐc[R] H₁)) m.1
    rw [cocharacter_comp_symm_comp] at h
    exact h.mpr m.2⟩
  invFun m := ⟨(BialgEquiv.mapDomainMulEquiv (A := A) α).symm m.1, by
    have h := mem_cocharacterLevi_mapDomainMulEquiv_iff (A := A) α
      (l.comp (α.symm : H₂ →ₐc[R] H₁))
      ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm m.1)
    rw [cocharacter_comp_symm_comp, MulEquiv.apply_symm_apply] at h
    exact h.mp m.2⟩
  left_inv m := Subtype.ext ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm_apply_apply m.1)
  right_inv m := Subtype.ext ((BialgEquiv.mapDomainMulEquiv (A := A) α).apply_symm_apply m.1)
  map_mul' m₁ m₂ :=
    Subtype.ext (map_mul (BialgEquiv.mapDomainMulEquiv (A := A) α) m₁.1 m₂.1)

/-- Coercion formula for `AutomorphicForm.cocharacterLeviEquiv`. -/
@[simp, grind =]
theorem coe_cocharacterLeviEquiv_apply {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A]
    [Algebra R A] (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (m : TauCeti.Cocharacter.levi A (l.comp (α.symm : H₂ →ₐc[R] H₁))) :
    (cocharacterLeviEquiv A α l m : WithConv (H₁ →ₐ[R] A)) =
      BialgEquiv.mapDomainMulEquiv (A := A) α m.1 := by
  rfl

/-- Inverse coercion formula for `AutomorphicForm.cocharacterLeviEquiv`. -/
@[simp, grind =]
theorem coe_cocharacterLeviEquiv_symm_apply {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A]
    [Algebra R A] (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (m : TauCeti.Cocharacter.levi A l) :
    ((cocharacterLeviEquiv A α l).symm m : WithConv (H₂ →ₐ[R] A)) =
      (BialgEquiv.mapDomainMulEquiv (A := A) α).symm m.1 := by
  rfl

private theorem cocharacterLeviProj_mapDomainMulEquiv {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    (l : H₁ →ₐc[R] LaurentPolynomial R)
    (p : TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
    (hp : BialgEquiv.mapDomainMulEquiv (A := A) α p.1 ∈ TauCeti.Cocharacter.parabolic A l) :
    cocharacterLeviProj A l ⟨BialgEquiv.mapDomainMulEquiv (A := A) α p.1, hp⟩ =
      cocharacterLeviEquiv A α l
        (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)) p) := by
  apply Subtype.ext
  rw [coe_cocharacterLeviProj_apply, coe_cocharacterLeviEquiv_apply,
    coe_cocharacterLeviProj_apply]
  exact limit_cocharacter_mapDomainMulEquiv_eq (A := A) α (cocharacter_comp_symm_comp α l) p.2 hp

private theorem continuous_mapDomainMulEquiv {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂] [CommSemiring A] [Algebra R A]
    [TopologicalSpace A] (α : H₁ ≃ₐc[R] H₂) :
    Continuous (BialgEquiv.mapDomainMulEquiv (A := A) α :
      WithConv (H₂ →ₐ[R] A) → WithConv (H₁ →ₐ[R] A)) := by
  have hfn : (BialgEquiv.mapDomainMulEquiv (A := A) α :
      WithConv (H₂ →ₐ[R] A) → WithConv (H₁ →ₐ[R] A)) =
      BialgHom.mapDomain (A := A) (α : H₁ →ₐc[R] H₂) :=
    funext fun g ↦ BialgEquiv.mapDomainMulEquiv_apply α g
  rw [hfn]
  exact BialgHom.continuous_mapDomain (R := A) (α : H₁ →ₐc[R] H₂)

private theorem continuous_mapDomainMulEquiv_symm {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] (α : H₁ ≃ₐc[R] H₂) :
    Continuous ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm :
      WithConv (H₁ →ₐ[R] A) → WithConv (H₂ →ₐ[R] A)) := by
  have hfn : ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm :
      WithConv (H₁ →ₐ[R] A) → WithConv (H₂ →ₐ[R] A)) =
      BialgHom.mapDomain (A := A) (α.symm : H₂ →ₐc[R] H₁) :=
    funext fun g ↦ BialgEquiv.mapDomainMulEquiv_symm_apply α g
  rw [hfn]
  exact BialgHom.continuous_mapDomain (R := A) (α.symm : H₂ →ₐc[R] H₁)

private theorem mem_parabolic_of_symm_mem {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A]
    [Algebra R A] (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H₂ →ₐ[R] A)}
    (hg : g ∈ TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁))) :
    BialgEquiv.mapDomainMulEquiv (A := A) α g ∈ TauCeti.Cocharacter.parabolic A l := by
  have h := mem_cocharacterParabolic_mapDomainMulEquiv_iff (A := A) α
    (l.comp (α.symm : H₂ →ₐc[R] H₁)) g
  rw [cocharacter_comp_symm_comp] at h
  exact h.mpr hg

private theorem symm_mem_parabolic_of_mem {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A]
    [Algebra R A] (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H₁ →ₐ[R] A)} (hg : g ∈ TauCeti.Cocharacter.parabolic A l) :
    (BialgEquiv.mapDomainMulEquiv (A := A) α).symm g ∈
      TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)) := by
  have h := mem_cocharacterParabolic_mapDomainMulEquiv_iff (A := A) α
    (l.comp (α.symm : H₂ →ₐc[R] H₁)) ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm g)
  rw [cocharacter_comp_symm_comp, MulEquiv.apply_symm_apply] at h
  exact h.mp hg

private theorem mem_smoothParabolicIndSubmodule_comp_mapDomainMulEquiv
    {k R H₁ H₂ A W : Type*} [CommRing k] [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A] [Algebra R A]
    [TopologicalSpace A] [AddCommGroup W] [Module k W]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (σ : Representation k (TauCeti.Cocharacter.levi A l) W)
    {f : WithConv (H₁ →ₐ[R] A) → W}
    (hf : f ∈ Representation.smoothParabolicIndSubmodule (TauCeti.Cocharacter.parabolic A l)
      (cocharacterLeviProj A l) δ σ) :
    (fun g ↦ f (BialgEquiv.mapDomainMulEquiv (A := A) α g)) ∈
      Representation.smoothParabolicIndSubmodule
        (TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
        (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
        (δ.comp (cocharacterLeviEquiv A α l : _ →* _))
        (σ.comp (cocharacterLeviEquiv A α l : _ →* _)) := by
  obtain ⟨hL, K, hR⟩ := Representation.mem_smoothParabolicIndSubmodule_iff.mp hf
  rw [Representation.mem_smoothParabolicIndSubmodule_iff]
  refine ⟨fun p g ↦ ?_,
    K.comap (BialgEquiv.mapDomainMulEquiv (A := A) α).toMonoidHom
      (continuous_mapDomainMulEquiv α),
    fun x hx g ↦ by rw [map_mul]; exact hR _ hx _⟩
  let p₀ : TauCeti.Cocharacter.parabolic A l :=
    ⟨BialgEquiv.mapDomainMulEquiv (A := A) α p.1, mem_parabolic_of_symm_mem α l p.2⟩
  have hproj := cocharacterLeviProj_mapDomainMulEquiv α l p (mem_parabolic_of_symm_mem α l p.2)
  rw [map_mul]
  change f ((p₀ : _) * BialgEquiv.mapDomainMulEquiv (A := A) α g) = _
  rw [hL p₀ _, hproj]
  rfl

private theorem mem_smoothParabolicIndSubmodule_comp_mapDomainMulEquiv_symm
    {k R H₁ H₂ A W : Type*} [CommRing k] [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A] [Algebra R A]
    [TopologicalSpace A] [AddCommGroup W] [Module k W]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (σ : Representation k (TauCeti.Cocharacter.levi A l) W)
    {f' : WithConv (H₂ →ₐ[R] A) → W}
    (hf' : f' ∈ Representation.smoothParabolicIndSubmodule
      (TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
      (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
      (δ.comp (cocharacterLeviEquiv A α l : _ →* _))
      (σ.comp (cocharacterLeviEquiv A α l : _ →* _))) :
    (fun g ↦ f' ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm g)) ∈
      Representation.smoothParabolicIndSubmodule (TauCeti.Cocharacter.parabolic A l)
        (cocharacterLeviProj A l) δ σ := by
  obtain ⟨hL', K', hR'⟩ := Representation.mem_smoothParabolicIndSubmodule_iff.mp hf'
  rw [Representation.mem_smoothParabolicIndSubmodule_iff]
  refine ⟨fun p g ↦ ?_,
    K'.comap (BialgEquiv.mapDomainMulEquiv (A := A) α).symm.toMonoidHom
      (continuous_mapDomainMulEquiv_symm α),
    fun x hx g ↦ by rw [map_mul]; exact hR' _ hx _⟩
  let θ := BialgEquiv.mapDomainMulEquiv (A := A) α
  let p' : TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)) :=
    ⟨θ.symm p.1, symm_mem_parabolic_of_mem α l p.2⟩
  have hpeq : p = ⟨θ p'.1, mem_parabolic_of_symm_mem α l p'.2⟩ :=
    Subtype.ext (θ.apply_symm_apply p.1).symm
  have hproj : cocharacterLeviProj A l p =
      cocharacterLeviEquiv A α l
        (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)) p') :=
    hpeq ▸ cocharacterLeviProj_mapDomainMulEquiv α l p' (mem_parabolic_of_symm_mem α l p'.2)
  rw [map_mul]
  change f' ((p' : _) * θ.symm g) = _
  rw [hL' p' _, hproj]
  rfl

private def smoothParabolicIndTwistLinearEquiv {k R H₁ H₂ A W : Type*} [CommRing k]
    [CommSemiring R] [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁]
    [_root_.HopfAlgebra R H₂] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [AddCommGroup W] [Module k W]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (σ : Representation k (TauCeti.Cocharacter.levi A l) W) :
    Representation.smoothParabolicIndSubmodule (TauCeti.Cocharacter.parabolic A l)
        (cocharacterLeviProj A l) δ σ ≃ₗ[k]
      Representation.smoothParabolicIndSubmodule
        (TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
        (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
        (δ.comp (cocharacterLeviEquiv A α l : _ →* _))
        (σ.comp (cocharacterLeviEquiv A α l : _ →* _)) where
  toFun f := ⟨fun g ↦ (f : WithConv (H₁ →ₐ[R] A) → W)
    (BialgEquiv.mapDomainMulEquiv (A := A) α g),
    mem_smoothParabolicIndSubmodule_comp_mapDomainMulEquiv α l δ σ f.2⟩
  invFun f' := ⟨fun g ↦ (f' : WithConv (H₂ →ₐ[R] A) → W)
    ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm g),
    mem_smoothParabolicIndSubmodule_comp_mapDomainMulEquiv_symm α l δ σ f'.2⟩
  left_inv f := Subtype.ext (funext fun g ↦
    congrArg (f : WithConv (H₁ →ₐ[R] A) → W)
      ((BialgEquiv.mapDomainMulEquiv (A := A) α).apply_symm_apply g))
  right_inv f' := Subtype.ext (funext fun g ↦
    congrArg (f' : WithConv (H₂ →ₐ[R] A) → W)
      ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm_apply_apply g))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Equivalence between the $\alpha$-twisted smooth dynamic parabolic induction
`(smoothParabolicInd (parabolic A l) (cocharacterLeviProj A l) δ σ).comp (mapDomainMulEquiv α)`
and the untwisted smooth parabolic induction attached to `l.comp α.symm`. -/
def smoothParabolicIndTwistEquiv {k R H₁ H₂ A W : Type*} [CommRing k] [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [AddCommGroup W] [Module k W]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (σ : Representation k (TauCeti.Cocharacter.levi A l) W) :
    Representation.Equiv
      ((Representation.smoothParabolicInd (TauCeti.Cocharacter.parabolic A l)
          (cocharacterLeviProj A l) δ σ).comp
        (BialgEquiv.mapDomainMulEquiv (A := A) α : _ →* _))
      (Representation.smoothParabolicInd
        (TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
        (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
        (δ.comp (cocharacterLeviEquiv A α l : _ →* _))
        (σ.comp (cocharacterLeviEquiv A α l : _ →* _))) :=
  Representation.Equiv.mk (smoothParabolicIndTwistLinearEquiv α l δ σ) fun g₀ ↦
    LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply]
      change ((smoothParabolicIndTwistLinearEquiv α l δ σ
          (Representation.smoothParabolicInd _ _ δ σ
            (BialgEquiv.mapDomainMulEquiv (A := A) α g₀) f) :
          WithConv (H₂ →ₐ[R] A) → W) g) =
        (Representation.smoothParabolicInd _ _ _ _ g₀
          (smoothParabolicIndTwistLinearEquiv α l δ σ f) : WithConv (H₂ →ₐ[R] A) → W) g
      rw [Representation.coe_smoothParabolicInd_apply]
      change (f : WithConv (H₁ →ₐ[R] A) → W)
        (BialgEquiv.mapDomainMulEquiv (A := A) α g *
          BialgEquiv.mapDomainMulEquiv (A := A) α g₀) = _
      rw [← map_mul]
      rfl)

/-- Pointwise forward evaluation of `AutomorphicForm.smoothParabolicIndTwistEquiv`. -/
@[simp, grind =]
theorem coe_smoothParabolicIndTwistEquiv_apply {k R H₁ H₂ A W : Type*} [CommRing k]
    [CommSemiring R] [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁]
    [_root_.HopfAlgebra R H₂] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [AddCommGroup W] [Module k W]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (σ : Representation k (TauCeti.Cocharacter.levi A l) W)
    (f : Representation.smoothParabolicIndSubmodule (TauCeti.Cocharacter.parabolic A l)
      (cocharacterLeviProj A l) δ σ)
    (g : WithConv (H₂ →ₐ[R] A)) :
    (smoothParabolicIndTwistEquiv α l δ σ f : WithConv (H₂ →ₐ[R] A) → W) g =
      (f : WithConv (H₁ →ₐ[R] A) → W) (BialgEquiv.mapDomainMulEquiv (A := A) α g) := by
  rfl

/-- Pointwise inverse evaluation of `AutomorphicForm.smoothParabolicIndTwistEquiv`. -/
@[simp, grind =]
theorem coe_smoothParabolicIndTwistEquiv_symm_apply {k R H₁ H₂ A W : Type*} [CommRing k]
    [CommSemiring R] [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁]
    [_root_.HopfAlgebra R H₂] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [AddCommGroup W] [Module k W]
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (σ : Representation k (TauCeti.Cocharacter.levi A l) W)
    (f : Representation.smoothParabolicIndSubmodule
      (TauCeti.Cocharacter.parabolic A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
      (cocharacterLeviProj A (l.comp (α.symm : H₂ →ₐc[R] H₁)))
      (δ.comp (cocharacterLeviEquiv A α l : _ →* _))
      (σ.comp (cocharacterLeviEquiv A α l : _ →* _)))
    (g : WithConv (H₁ →ₐ[R] A)) :
    ((smoothParabolicIndTwistEquiv α l δ σ).symm f : WithConv (H₁ →ₐ[R] A) → W) g =
      (f : WithConv (H₂ →ₐ[R] A) → W) ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm g) := by
  rfl

/-- A representation `ρ` of `WithConv (H →ₐ[R] A)` is **cocharacter-supercuspidal** when it is
smooth and its unipotent coinvariants vanish along every proper dynamic parabolic subgroup
`TauCeti.Cocharacter.parabolic A l ≠ ⊤`. -/
def IsCocharacterSupercuspidal {k R H A V : Type*} [CommRing k] [CommSemiring R]
    [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [AddCommGroup V] [Module k V] (ρ : Representation k (WithConv (H →ₐ[R] A)) V) : Prop :=
  ρ.IsSmooth ∧ ∀ l : H →ₐc[R] LaurentPolynomial R,
    TauCeti.Cocharacter.parabolic A l ≠ ⊤ →
      ρ.IsSupercuspidalAlong (TauCeti.Cocharacter.parabolic A l) (cocharacterLeviProj A l)

/-- Unfolding formula for `AutomorphicForm.IsCocharacterSupercuspidal`. -/
theorem isCocharacterSupercuspidal_def {k R H A V : Type*} [CommRing k] [CommSemiring R]
    [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [AddCommGroup V] [Module k V] (ρ : Representation k (WithConv (H →ₐ[R] A)) V) :
    IsCocharacterSupercuspidal ρ =
      (ρ.IsSmooth ∧ ∀ l : H →ₐc[R] LaurentPolynomial R,
        TauCeti.Cocharacter.parabolic A l ≠ ⊤ →
          ρ.IsSupercuspidalAlong (TauCeti.Cocharacter.parabolic A l)
            (cocharacterLeviProj A l)) := by
  rfl

/-- Equivalence characterization for `AutomorphicForm.IsCocharacterSupercuspidal`. -/
@[simp, grind =]
theorem isCocharacterSupercuspidal_iff {k R H A V : Type*} [CommRing k] [CommSemiring R]
    [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (H →ₐ[R] A)) V} :
    IsCocharacterSupercuspidal ρ ↔
      ρ.IsSmooth ∧ ∀ l : H →ₐc[R] LaurentPolynomial R,
        TauCeti.Cocharacter.parabolic A l ≠ ⊤ →
          ρ.IsSupercuspidalAlong (TauCeti.Cocharacter.parabolic A l)
            (cocharacterLeviProj A l) := by
  rfl

/-- **Twisted dynamic parabolic intertwining vanishing**: for any `IsCocharacterSupercuspidal`
representation `ρ` of `WithConv (H₂ →ₐ[R] A)`, any Hopf-algebra equivalence `α : H₁ ≃ₐc[R] H₂`,
and any proper dynamic parabolic `parabolic A l ≠ ⊤`, there is no nonzero intertwining map from
`ρ` into `(smoothParabolicInd (parabolic A l) (cocharacterLeviProj A l) δ τ).comp
(BialgEquiv.mapDomainMulEquiv α)`. -/
theorem intertwiningMap_to_smoothParabolicInd_comp_eq_zero_of_isCocharacterSupercuspidal
    {k R H₁ H₂ A V W : Type*} [CommRing k] [CommSemiring R] [Semiring H₁] [Semiring H₂]
    [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [CommSemiring A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalSemiring A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k (WithConv (H₂ →ₐ[R] A)) V}
    (hsc : IsCocharacterSupercuspidal ρ)
    (α : H₁ ≃ₐc[R] H₂) (l : H₁ →ₐc[R] LaurentPolynomial R)
    (hl_ne : TauCeti.Cocharacter.parabolic A l ≠ ⊤)
    (δ : TauCeti.Cocharacter.levi A l →* kˣ)
    (τ : Representation k (TauCeti.Cocharacter.levi A l) W)
    (Φ : Representation.IntertwiningMap ρ
      ((Representation.smoothParabolicInd (TauCeti.Cocharacter.parabolic A l)
          (cocharacterLeviProj A l) δ τ).comp
        (BialgEquiv.mapDomainMulEquiv (A := A) α : _ →* _))) :
    Φ = 0 := by
  let l' := l.comp (α.symm : H₂ →ₐc[R] H₁)
  have hl'_ne : TauCeti.Cocharacter.parabolic A l' ≠ ⊤ := fun htop ↦ hl_ne <| by
    rw [eq_top_iff]
    intro g _
    have heq := (mem_cocharacterParabolic_mapDomainMulEquiv_iff (A := A) α l'
      ((BialgEquiv.mapDomainMulEquiv (A := A) α).symm g)).mpr (by rw [htop]; trivial)
    rwa [cocharacter_comp_symm_comp, MulEquiv.apply_symm_apply] at heq
  obtain ⟨hρ, hsc_all⟩ := isCocharacterSupercuspidal_iff.mp hsc
  let eqv := smoothParabolicIndTwistEquiv α l δ τ
  have hcomp : eqv.toIntertwiningMap.comp Φ = 0 :=
    (hsc_all l' hl'_ne).intertwiningMap_eq_zero (cocharacterLeviProj_surjective A l') hρ
      (eqv.toIntertwiningMap.comp Φ)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hv := congrArg (fun Ψ : Representation.IntertwiningMap ρ _ ↦ Ψ v) hcomp
  rw [Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply] at hv
  apply eqv.toLinearEquiv.injective
  change eqv.toIntertwiningMap (Φ v) =
    eqv.toIntertwiningMap ((0 : Representation.IntertwiningMap _ _) v)
  rw [hv, Representation.IntertwiningMap.coe_zero, Pi.zero_apply, map_zero]

end TwistedParabolicInduction

/-! ### 2. Supercuspidal Matrix-Coefficient Unipotent Average Vanishing -/

section SupercuspidalMatrixCoeff

/-- Finite generation of any vector in `Coinvariants.ker` of a representation supercuspidal along
`(P, π)`: every `w : V` lies in the `k`-span of differences `ρ(u)x - x` with `u` in a finite
subset `s` of `unipotentRad P π`. -/
theorem exists_finset_unipotent_mem_coinvariantsKer
    {k G M V : Type*} [CommRing k] [Group G] [Group M] {P : Subgroup G} {π : P →* M}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hsc : ρ.IsSupercuspidalAlong P π) (w : V) :
    ∃ s : Finset (Representation.unipotentRad P π),
      w ∈ Submodule.span k {y : V | ∃ u ∈ s, ∃ x : V, ρ (u : G) x - x = y} := by
  classical
  have hj : w ∈ Representation.jacquetSubmodule P π ρ := by
    rw [(Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top P π ρ).mp hsc]
    trivial
  rw [Representation.jacquetSubmodule_def, Representation.Coinvariants.ker] at hj
  refine Submodule.span_induction
    (p := fun z _ ↦ ∃ s : Finset (Representation.unipotentRad P π),
      z ∈ Submodule.span k {y : V | ∃ u ∈ s, ∃ x : V, ρ (u : G) x - x = y})
    ?_ ?_ ?_ ?_ hj
  · rintro _ ⟨⟨u, x⟩, rfl⟩
    exact ⟨{u}, Submodule.subset_span ⟨u, Finset.mem_singleton_self u, x, rfl⟩⟩
  · exact ⟨∅, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ ∪ s₂, Submodule.add_mem _ (Submodule.span_mono ?_ hs₁)
      (Submodule.span_mono ?_ hs₂)⟩
    · rintro z ⟨u, hu, a, h⟩
      exact ⟨u, Finset.mem_union_left s₂ hu, a, h⟩
    · rintro z ⟨u, hu, a, h⟩
      exact ⟨u, Finset.mem_union_right s₁ hu, a, h⟩
  · rintro c x _ ⟨s, hs⟩
    exact ⟨s, Submodule.smul_mem _ c hs⟩

/-- **Unipotent average vanishing for supercuspidal matrix coefficients (integrable version)**:
for a supercuspidal representation `ρ` along `(P, π)`, any `v : V`, `φ : Module.Dual ℂ V`, and
`g₁ g₂ : G`, there is a finite subset `s` of `unipotentRad P π` such that the average of
`φ (ρ (g₁ * u * g₂) v)` over any subgroup `U ≤ G` containing `s` and carrying a right-invariant
measure `μU` vanishes whenever the orbit functionals `u ↦ φ (ρ (g₁ * u) x)` are `μU`-integrable. -/
theorem integral_unipotent_matrixCoeff_eq_zero_of_integrable
    {G M V : Type*} [Group G] [Group M] {P : Subgroup G} {π : P →* M}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hsc : ρ.IsSupercuspidalAlong P π) (v : V) (φ : Module.Dual ℂ V) (g₁ g₂ : G) :
    ∃ s : Finset (Representation.unipotentRad P π),
      ∀ (U : Subgroup G), (∀ u ∈ s, (u : G) ∈ U) →
        ∀ [MeasurableSpace U] [MeasurableMul U] (μU : MeasureTheory.Measure U)
          [μU.IsMulRightInvariant],
          (∀ x : V, MeasureTheory.Integrable (fun u : U ↦ φ (ρ (g₁ * (u : G)) x)) μU) →
          ∫ u : U, φ (ρ (g₁ * (u : G) * g₂) v) ∂μU = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_unipotent_mem_coinvariantsKer hsc (ρ g₂ v)
  refine ⟨s, fun U hUs _ _ μU _ h_int ↦ ?_⟩
  have hvan : ∀ w : V,
      w ∈ Submodule.span ℂ {y : V | ∃ u ∈ s, ∃ x : V, ρ (u : G) x - x = y} →
        ∫ u : U, φ (ρ (g₁ * (u : G)) w) ∂μU = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u₀, hu₀s, x, rfl⟩ := hy
      let u₀' : U := ⟨(u₀ : G), hUs u₀ hu₀s⟩
      let F : U → ℂ := fun u ↦ φ (ρ (g₁ * (u : G)) x)
      have hsub : (fun u : U ↦ φ (ρ (g₁ * (u : G)) (ρ (u₀ : G) x - x))) =
          fun u : U ↦ F (u * u₀') - F u := funext fun u ↦ by
        dsimp [F]
        rw [map_sub, map_sub]
        congr 1
        simp only [u₀', map_mul, mul_apply_eq_comp]
      rw [hsub, MeasureTheory.integral_sub ((h_int x).comp_mul_right u₀') (h_int x),
        MeasureTheory.integral_mul_right_eq_self F u₀', sub_self]
    | zero => simp only [map_zero, MeasureTheory.integral_zero]
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      have hadd : (fun u : U ↦ φ (ρ (g₁ * (u : G)) (w₁ + w₂))) =
          fun u : U ↦ φ (ρ (g₁ * (u : G)) w₁) + φ (ρ (g₁ * (u : G)) w₂) :=
        funext fun u ↦ by rw [map_add, map_add]
      rw [hadd, MeasureTheory.integral_add (h_int w₁) (h_int w₂), ih₁, ih₂, add_zero]
    | smul c w₁ _ ih =>
      have hsmul : (fun u : U ↦ φ (ρ (g₁ * (u : G)) (c • w₁))) =
          fun u : U ↦ c * φ (ρ (g₁ * (u : G)) w₁) :=
        funext fun u ↦ by rw [map_smul, map_smul, smul_eq_mul]
      rw [hsmul, MeasureTheory.integral_const_mul, ih, mul_zero]
  have hmc : (fun u : U ↦ φ (ρ (g₁ * (u : G) * g₂) v)) =
      fun u : U ↦ φ (ρ (g₁ * (u : G)) (ρ g₂ v)) := funext fun u ↦ by
    rw [map_mul, mul_apply_eq_comp]
  rw [hmc]
  exact hvan (ρ g₂ v) hs

private lemma continuous_matrixCoeff_of_isSmooth {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ρ.IsSmooth) (φ : Module.Dual ℂ V) (x : V) :
    Continuous (fun g : G ↦ φ (ρ g x)) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨K, hK⟩ := Representation.isSmooth_iff.mp hρ x
  have hmem : (g * ·) '' (K : Set G) ∈ nhds g :=
    ((Homeomorph.mulLeft g).isOpenMap _ K.isOpen).mem_nhds ⟨1, K.one_mem, mul_one g⟩
  refine tendsto_const_nhds.congr' (Filter.eventually_of_mem hmem ?_)
  rintro _ ⟨k, hk, rfl⟩
  dsimp only
  rw [map_mul, mul_apply_eq_comp, hK k hk]

/-- **Unipotent average vanishing for supercuspidal smooth matrix coefficients**: for a smooth
representation `ρ` that is supercuspidal along `(P, π)`, any `v : V`, `φ : ρ.dual.smoothSubmodule`,
and `g₁ g₂ : G`, there exists a finite subset `s` of `unipotentRad P π` such that for every
compact Borel subgroup `U ≤ unipotentRad P π` containing `s` and carrying a finite
right-invariant measure `μU`, `∫ u : U, (φ : Module.Dual ℂ V) (ρ (g₁ * u * g₂) v) ∂μU = 0`. -/
theorem integral_unipotent_matrixCoeff_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type*} [Group M] {P : Subgroup G} {π : P →* M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ρ.IsSmooth) (hsc : ρ.IsSupercuspidalAlong P π)
    (v : V) (φ : ρ.dual.smoothSubmodule) (g₁ g₂ : G) :
    ∃ s : Finset (Representation.unipotentRad P π),
      ∀ (U : Subgroup G), U ≤ Representation.unipotentRad P π →
        (∀ u ∈ s, (u : G) ∈ U) →
        ∀ [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
          (μU : MeasureTheory.Measure U) [MeasureTheory.IsFiniteMeasure μU]
          [μU.IsMulRightInvariant],
          ∫ u : U, (φ : Module.Dual ℂ V) (ρ (g₁ * (u : G) * g₂) v) ∂μU = 0 := by
  obtain ⟨s, hs⟩ :=
    integral_unipotent_matrixCoeff_eq_zero_of_integrable hsc v (φ : Module.Dual ℂ V) g₁ g₂
  refine ⟨s, fun U _ hUs _ _ _ μU _ _ ↦ hs U hUs μU fun x ↦ ?_⟩
  have hcont : Continuous (fun u : U ↦ (φ : Module.Dual ℂ V) (ρ (g₁ * (u : G)) x)) :=
    (continuous_matrixCoeff_of_isSmooth hρ (φ : Module.Dual ℂ V) x).comp
      (continuous_const.mul continuous_subtype_val)
  exact MeasureTheory.integrableOn_univ.mp
    (ContinuousOn.integrableOn_of_subset_isCompact hcont.continuousOn isCompact_univ
      MeasurableSet.univ Set.Subset.rfl (MeasureTheory.measure_ne_top μU Set.univ))

/-- Specialization of `AutomorphicForm.integral_unipotent_matrixCoeff_eq_zero` to a
cocharacter-supercuspidal representation of `WithConv (H →ₐ[R] A)` and any proper cocharacter
`l`. -/
theorem integral_unipotent_matrixCoeff_eq_zero_of_isCocharacterSupercuspidal
    {R H A V : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (WithConv (H →ₐ[R] A)) V}
    (hsc : IsCocharacterSupercuspidal ρ)
    (l : H →ₐc[R] LaurentPolynomial R)
    (hl_ne : TauCeti.Cocharacter.parabolic A l ≠ ⊤)
    (v : V) (φ : ρ.dual.smoothSubmodule) (g₁ g₂ : WithConv (H →ₐ[R] A)) :
    ∃ s : Finset (TauCeti.Cocharacter.unipotent A l),
      ∀ (U : Subgroup (WithConv (H →ₐ[R] A))),
        U ≤ TauCeti.Cocharacter.unipotent A l →
        (∀ u ∈ s, (u : WithConv (H →ₐ[R] A)) ∈ U) →
        ∀ [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
          (μU : MeasureTheory.Measure U) [MeasureTheory.IsFiniteMeasure μU]
          [μU.IsMulRightInvariant],
          ∫ u : U, (φ : Module.Dual ℂ V) (ρ (g₁ * (u : _) * g₂) v) ∂μU = 0 := by
  obtain ⟨hρ, hsc_all⟩ := isCocharacterSupercuspidal_iff.mp hsc
  obtain ⟨s, hs⟩ := integral_unipotent_matrixCoeff_eq_zero hρ (hsc_all l hl_ne) v φ g₁ g₂
  have hunip : Representation.unipotentRad (TauCeti.Cocharacter.parabolic A l)
      (cocharacterLeviProj A l) = TauCeti.Cocharacter.unipotent A l :=
    unipotentRad_cocharacterLeviProj A l
  let e : Representation.unipotentRad (TauCeti.Cocharacter.parabolic A l)
      (cocharacterLeviProj A l) ≃* TauCeti.Cocharacter.unipotent A l :=
    MulEquiv.subgroupCongr hunip
  refine ⟨s.map ⟨e, e.injective⟩, fun U hU hUs _ _ _ μU _ _ ↦ ?_⟩
  refine hs U (by rw [hunip]; exact hU) (fun u hu ↦ ?_) μU
  rw [← MulEquiv.subgroupCongr_apply hunip u]
  exact hUs (e u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz : z.val = 0 ∨ z.val = 1 := by have := ZMod.val_lt z; omega
  rcases hz with h | h
  · left; exact ZMod.val_injective 2 (h.trans (by decide : (0 : ZMod 2).val = 0).symm)
  · right; exact ZMod.val_injective 2 (h.trans (by decide : (1 : ZMod 2).val = 1).symm)

private lemma zmod2_sign_mul (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℂˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (0 : ZMod 2) + 0 = 0) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 2) + 1 ≠ 0)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : ZMod 2) ≠ 0)), one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : ZMod 2) + 0 ≠ 0)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : ZMod 2) ≠ 0)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (1 : ZMod 2) + 1 = 0) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : ZMod 2) ≠ 0))]
    norm_num

/-- Non-degenerate witness for `AutomorphicForm.integral_unipotent_matrixCoeff_eq_zero`: on
discrete `Multiplicative (ZMod 2)` with the nontrivial sign character on `ℂ` and counting measure,
the matrix coefficient is nonzero at `1` yet its unipotent average vanishes. -/
theorem exists_supercuspidal_matrixCoeff_vanishing_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (P : Subgroup G) (M : Type) (_ : Group M) (π : P →* M)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Nontrivial V)
      (ρ : Representation ℂ G V) (v : V) (φ : ρ.dual.smoothSubmodule)
      (U : Subgroup G) (_ : U ≤ Representation.unipotentRad P π)
      (_ : CompactSpace U) (_ : MeasurableSpace U) (_ : BorelSpace U)
      (μU : MeasureTheory.Measure U) (_ : MeasureTheory.IsFiniteMeasure μU)
      (_ : μU.IsMulRightInvariant),
      ρ.IsSmooth ∧ ρ.IsSupercuspidalAlong P π ∧ ¬ ρ.IsTrivial ∧
        (φ : Module.Dual ℂ V) (ρ 1 v) ≠ 0 ∧ μU ≠ 0 ∧
        ∫ u : U, (φ : Module.Dual ℂ V) (ρ (1 * (u : G) * 1) v) ∂μU = 0 := by
  let G := Multiplicative (ZMod 2)
  let tG : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have htopG : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let χ : G →* ℂˣ :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = (0 : ZMod 2) then 1 else -1
      map_one' := by
        change (if Multiplicative.toAdd (1 : G) = (0 : ZMod 2) then (1 : ℂˣ) else -1) = 1
        rw [toAdd_one]
        exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      map_mul' := fun x y ↦ by
        change (if Multiplicative.toAdd (x * y) = (0 : ZMod 2) then (1 : ℂˣ) else -1) =
          (if Multiplicative.toAdd x = (0 : ZMod 2) then 1 else -1) *
            (if Multiplicative.toAdd y = (0 : ZMod 2) then 1 else -1)
        rw [toAdd_mul]
        exact zmod2_sign_mul _ _ }
  let ρ : Representation ℂ G ℂ :=
    { toFun := fun g ↦ (χ g : ℂ) • LinearMap.id
      map_one' := by rw [map_one, Units.val_one, one_smul]; rfl
      map_mul' := fun x y ↦ LinearMap.ext fun z ↦ by
        rw [map_mul, Units.val_mul]
        change (χ x : ℂ) * (χ y : ℂ) * z = (χ x : ℂ) * ((χ y : ℂ) * z)
        rw [mul_assoc] }
  have hsm : ρ.IsSmooth := Representation.isSmooth_of_discreteTopology ρ
  let P : Subgroup G := ⊤
  let π : P →* Unit := 1
  have hunip_top : Representation.unipotentRad P π = ⊤ := by
    ext g
    rw [Representation.mem_unipotentRad_iff]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, rfl⟩⟩
  have hg₁_val : (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) = -1 := by
    change ((if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = (0 : ZMod 2)
      then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = -1
    rw [toAdd_ofAdd, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : ZMod 2) ≠ 0))]
    rfl
  have hsc : ρ.IsSupercuspidalAlong P π := by
    rw [Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top, Submodule.eq_top_iff']
    intro w
    let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
    have hdiff : ρ g₁ w - w = (-2 : ℂ) • w := by
      change ((χ g₁ : ℂ) • LinearMap.id) w - w = (-2 : ℂ) • w
      rw [hg₁_val]
      change (-1 : ℂ) * w - w = (-2 : ℂ) • w
      rw [smul_eq_mul]
      ring
    rw [show w = (-1 / 2 : ℂ) • (ρ g₁ w - w) by rw [hdiff, smul_smul]; norm_num]
    exact Submodule.smul_mem _ _
      (Representation.sub_mem_jacquetSubmodule ρ (by rw [hunip_top]; trivial) w)
  have hdual_sm : ρ.dual.IsSmooth := Representation.isSmooth_of_discreteTopology ρ.dual
  let φ : ρ.dual.smoothSubmodule :=
    ⟨LinearMap.id, Representation.mem_smoothSubmodule_iff.mpr
      (Representation.isSmooth_iff.mp hdual_sm _)⟩
  let U : Subgroup G := ⊤
  have hU_le : U ≤ Representation.unipotentRad P π := by rw [hunip_top]
  have _ : Finite G := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hfinU : Finite U := Subtype.finite
  let hcU : CompactSpace U := ⟨Set.finite_univ.isCompact⟩
  let mU : MeasurableSpace U := ⊤
  have hmU : BorelSpace U := ⟨borel_eq_top_of_discrete.symm⟩
  let μU : MeasureTheory.Measure U := @MeasureTheory.Measure.count U mU
  have hfin_meas : MeasureTheory.IsFiniteMeasure μU :=
    @MeasureTheory.Measure.count.isFiniteMeasure U mU hfinU
  have hinv_meas : μU.IsMulRightInvariant := ⟨fun u₀ ↦ by
    let e : U ≃ᵐ U := ⟨Equiv.mulRight u₀, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
    refine le_antisymm ((Equiv.mulRight u₀).injective.map_count_le e.measurable) ?_
    calc μU = (μU.map e.symm).map e := by
          rw [MeasureTheory.Measure.map_map e.measurable e.symm.measurable,
            show (e : U → U) ∘ e.symm = id from funext fun x ↦ e.apply_symm_apply x,
            MeasureTheory.Measure.map_id]
      _ ≤ μU.map e :=
          MeasureTheory.Measure.map_mono (e.symm.injective.map_count_le e.symm.measurable)
            e.measurable⟩
  refine ⟨G, inferInstance, tG, htopG, P, Unit, inferInstance, π, ℂ, inferInstance,
    inferInstance, inferInstance, ρ, (1 : ℂ), φ, U, hU_le, hcU, mU, hmU, μU,
    hfin_meas, hinv_meas, hsm, hsc, ?_, ?_, ?_, ?_⟩
  · intro htriv
    have hact := LinearMap.congr_fun (htriv.out (Multiplicative.ofAdd (1 : ZMod 2))) (1 : ℂ)
    change ((χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) • LinearMap.id) (1 : ℂ) = 1 at hact
    rw [hg₁_val] at hact
    norm_num at hact
  · simp only [map_one, one_apply_eq_self, φ, LinearMap.id_coe, id_eq]
    exact one_ne_zero
  · exact @MeasureTheory.Measure.count_ne_zero'' U mU inferInstance
  · obtain ⟨_, hs⟩ := integral_unipotent_matrixCoeff_eq_zero hsm hsc (1 : ℂ) φ 1 1
    exact hs U hU_le (fun _ _ ↦ Subgroup.mem_top _) μU

section GL2ZMod3Cuspidal

private def q8IdxMul (a b : Fin 4) : Bool × Fin 4 :=
  match a.1, b.1 with
  | 0, _ => (false, b)
  | _, 0 => (false, a)
  | 1, 1 => (true, 0)
  | 2, 2 => (true, 0)
  | 3, 3 => (true, 0)
  | 1, 2 => (false, 3)
  | 2, 3 => (false, 1)
  | 3, 1 => (false, 2)
  | 2, 1 => (true, 3)
  | 3, 2 => (true, 1)
  | 1, 3 => (true, 2)
  | _, _ => (false, 0)

private def q8Mul (a b : Bool × Fin 4) : Bool × Fin 4 :=
  let p := q8IdxMul a.2 b.2
  (xor (xor a.1 b.1) p.1, p.2)

private def q8ActU (q : Bool × Fin 4) : Bool × Fin 4 :=
  (q.1, match q.2.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1)

private def q8ActD (q : Bool × Fin 4) : Bool × Fin 4 :=
  (match q.2.1 with | 0 => q.1 | _ => !q.1,
    match q.2.1 with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2)

private def q8ActH (k : Fin 3) (e : Bool) (q : Bool × Fin 4) : Bool × Fin 4 :=
  q8ActU^[k.1] (if e then q8ActD q else q)

private def gl2ZMod3PairMul (a b : (Bool × Fin 4) × (Fin 3 × Bool)) :
    (Bool × Fin 4) × (Fin 3 × Bool) :=
  let k₂' : Fin 3 := if a.2.2 then -b.2.1 else b.2.1
  (q8Mul a.1 (q8ActH a.2.1 a.2.2 b.1), (a.2.1 + k₂', xor a.2.2 b.2.2))

private lemma semidirect_eval_mul {M : Type*} [Monoid M]
    (neg1 U D : M) (q0 : Fin 4 → M)
    (hneg_sq : neg1 * neg1 = 1) (hneg_comm : ∀ x, neg1 * x = x * neg1)
    (hq_mul : ∀ i j, q0 i * q0 j = (if (q8IdxMul i j).1 then neg1 else 1) * q0 (q8IdxMul i j).2)
    (hu3 : U ^ 3 = 1) (hd2 : D * D = 1) (hdu : D * U = U ^ 2 * D)
    (huq : ∀ i, U * q0 i = q0 (q8ActU (false, i)).2 * U)
    (hdq : ∀ i, D * q0 i = (if (q8ActD (false, i)).1 then neg1 else 1) *
      q0 (q8ActD (false, i)).2 * D) :
    let evalQ : Bool × Fin 4 → M := fun q ↦ (if q.1 then neg1 else 1) * q0 q.2
    let evalH : Fin 3 × Bool → M := fun h ↦ U ^ h.1.1 * (if h.2 then D else 1)
    let evalP : (Bool × Fin 4) × (Fin 3 × Bool) → M := fun p ↦ evalQ p.1 * evalH p.2
    ∀ a b, evalP a * evalP b = evalP (gl2ZMod3PairMul a b) := by
  intro evalQ evalH evalP
  have hevalQ_mul : ∀ a b, evalQ a * evalQ b = evalQ (q8Mul a b) := by
    rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩
    dsimp only [evalQ, q8Mul]
    have hc2 : q0 i₁ * (if s₂ then neg1 else 1) = (if s₂ then neg1 else 1) * q0 i₁ := by
      cases s₂ <;> simp [hneg_comm]
    calc ((if s₁ then neg1 else 1) * q0 i₁) * ((if s₂ then neg1 else 1) * q0 i₂)
        = (if s₁ then neg1 else 1) * ((q0 i₁ * (if s₂ then neg1 else 1)) * q0 i₂) := by
            simp only [mul_assoc]
      _ = (if s₁ then neg1 else 1) * (((if s₂ then neg1 else 1) * q0 i₁) * q0 i₂) := by
            rw [hc2]
      _ = ((if s₁ then neg1 else 1) * (if s₂ then neg1 else 1)) * (q0 i₁ * q0 i₂) := by
            simp only [mul_assoc]
      _ = (if xor s₁ s₂ then neg1 else 1) *
            ((if (q8IdxMul i₁ i₂).1 then neg1 else 1) * q0 (q8IdxMul i₁ i₂).2) := by
            rw [hq_mul]; cases s₁ <;> cases s₂ <;> simp [hneg_sq]
      _ = (if xor (xor s₁ s₂) (q8IdxMul i₁ i₂).1 then neg1 else 1) * q0 (q8IdxMul i₁ i₂).2 := by
            rw [← mul_assoc]; cases xor s₁ s₂ <;> cases (q8IdxMul i₁ i₂).1 <;> simp [hneg_sq]
  have hu_evalQ : ∀ q, U * evalQ q = evalQ (q8ActU q) * U := by
    rintro ⟨s, i⟩; dsimp only [evalQ, q8ActU]
    have hUc : U * (if s then neg1 else 1) = (if s then neg1 else 1) * U := by
      cases s <;> simp [hneg_comm]
    rw [← mul_assoc, hUc, mul_assoc, huq, ← mul_assoc]
    fin_cases i <;> rfl
  have hd_evalQ : ∀ q, D * evalQ q = evalQ (q8ActD q) * D := by
    rintro ⟨s, i⟩; dsimp only [evalQ]
    have hDc : D * (if s then neg1 else 1) = (if s then neg1 else 1) * D := by
      cases s <;> simp [hneg_comm]
    rw [← mul_assoc, hDc, mul_assoc, hdq]
    simp only [← mul_assoc]
    congr 1
    cases s <;> fin_cases i <;> simp [q8ActD, hneg_sq]
  have huk_evalQ : ∀ (k : ℕ) (q : Bool × Fin 4),
      U ^ k * evalQ q = evalQ (q8ActU^[k] q) * U ^ k := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hu_evalQ, mul_assoc, ← pow_succ',
        Function.iterate_succ_apply']
  have hevalH_evalQ : ∀ (k : Fin 3) (e : Bool) (q : Bool × Fin 4),
      evalH (k, e) * evalQ q = evalQ (q8ActH k e q) * evalH (k, e) := by
    intro k e q; dsimp only [evalH, q8ActH]
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; exact huk_evalQ k.1 q
    · simp only [↓reduceIte, mul_assoc, hd_evalQ]; rw [← mul_assoc, huk_evalQ, mul_assoc]
  have hu_pow_fin : ∀ (k : Fin 3) (m : ℕ), k.1 = m % 3 → U ^ k.1 = U ^ m := by
    intro k m hm
    have hpow : ∀ n : ℕ, U ^ n = U ^ (n % 3) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hu3, one_pow, one_mul]
    rw [hpow m, hm]
  have hdu_pow : ∀ (k : ℕ), D * U ^ k = U ^ (2 * k) * D := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hdu, ← mul_assoc, ← pow_add,
        show 2 * (k + 1) = 2 * k + 2 by ring]
  have hevalH_mul : ∀ k₁ e₁ k₂ e₂,
      evalH (k₁, e₁) * evalH (k₂, e₂) =
        evalH (k₁ + (if e₁ then -k₂ else k₂), xor e₁ e₂) := by
    intro k₁ e₁ k₂ e₂; dsimp only [evalH]
    cases e₁
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Bool.false_xor]
      rw [← mul_assoc, ← pow_add, hu_pow_fin (k₁ + k₂) (k₁.1 + k₂.1) (by simp [Fin.val_add])]
    · simp only [↓reduceIte]
      calc U ^ k₁.1 * D * (U ^ k₂.1 * if e₂ then D else 1)
          = U ^ k₁.1 * ((D * U ^ k₂.1) * (if e₂ then D else 1)) := by simp only [mul_assoc]
        _ = U ^ k₁.1 * (U ^ (2 * k₂.1) * (D * if e₂ then D else 1)) := by
            rw [hdu_pow]; simp only [mul_assoc]
        _ = (U ^ k₁.1 * U ^ (2 * k₂.1)) * (if xor true e₂ then D else 1) := by
            have hd_e₂ : D * (if e₂ then D else 1) = if xor true e₂ then D else 1 := by
              cases e₂ <;> simp [hd2]
            rw [hd_e₂]; simp only [mul_assoc]
        _ = U ^ (k₁ + -k₂).1 * (if xor true e₂ then D else 1) := by
            rw [← pow_add]; symm; congr 1
            apply hu_pow_fin
            fin_cases k₁ <;> fin_cases k₂ <;> rfl
  rintro ⟨q₁, k₁, e₁⟩ ⟨q₂, k₂, e₂⟩
  change (evalQ q₁ * evalH (k₁, e₁)) * (evalQ q₂ * evalH (k₂, e₂)) =
    evalQ (q8Mul q₁ (q8ActH k₁ e₁ q₂)) * evalH (k₁ + (if e₁ then -k₂ else k₂), xor e₁ e₂)
  calc (evalQ q₁ * evalH (k₁, e₁)) * (evalQ q₂ * evalH (k₂, e₂))
      = evalQ q₁ * (evalH (k₁, e₁) * evalQ q₂) * evalH (k₂, e₂) := by simp only [mul_assoc]
    _ = (evalQ q₁ * evalQ (q8ActH k₁ e₁ q₂)) * (evalH (k₁, e₁) * evalH (k₂, e₂)) := by
          rw [hevalH_evalQ]; simp only [mul_assoc]
    _ = evalQ (q8Mul q₁ (q8ActH k₁ e₁ q₂)) *
          evalH (k₁ + (if e₁ then -k₂ else k₂), xor e₁ e₂) := by rw [hevalQ_mul, hevalH_mul]

private def gl2ZMod3NegI : GL (Fin 2) (ZMod 3) :=
  ⟨!![2, 0; 0, 2], !![2, 0; 0, 2], by decide, by decide⟩

private def gl2ZMod3Q0 : Fin 4 → GL (Fin 2) (ZMod 3)
  | 0 => 1
  | 1 => ⟨!![0, 2; 1, 0], !![0, 1; 2, 0], by decide, by decide⟩
  | 2 => ⟨!![1, 1; 1, 2], !![2, 2; 2, 1], by decide, by decide⟩
  | 3 => ⟨!![2, 1; 1, 1], !![1, 2; 2, 2], by decide, by decide⟩

private def gl2ZMod3U : GL (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩

private def gl2ZMod3D : GL (Fin 2) (ZMod 3) :=
  ⟨!![2, 0; 0, 1], !![2, 0; 0, 1], by decide, by decide⟩

private def gl2ZMod3EvalQ (q : Bool × Fin 4) : GL (Fin 2) (ZMod 3) :=
  (if q.1 then gl2ZMod3NegI else 1) * gl2ZMod3Q0 q.2

private def gl2ZMod3EvalH (h : Fin 3 × Bool) : GL (Fin 2) (ZMod 3) :=
  gl2ZMod3U ^ h.1.1 * (if h.2 then gl2ZMod3D else 1)

private def gl2ZMod3EvalGL (p : (Bool × Fin 4) × (Fin 3 × Bool)) : GL (Fin 2) (ZMod 3) :=
  gl2ZMod3EvalQ p.1 * gl2ZMod3EvalH p.2

private lemma gl2ZMod3EvalGL_mul (a b : (Bool × Fin 4) × (Fin 3 × Bool)) :
    gl2ZMod3EvalGL a * gl2ZMod3EvalGL b = gl2ZMod3EvalGL (gl2ZMod3PairMul a b) :=
  semidirect_eval_mul gl2ZMod3NegI gl2ZMod3U gl2ZMod3D gl2ZMod3Q0
    (by decide) (fun x ↦ Units.ext (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [gl2ZMod3NegI, Matrix.mul_apply, Fin.sum_univ_two] <;> ring))
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (by decide) (by decide) (by decide)
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) a b

private lemma gl2ZMod3EvalGL_injective : Function.Injective gl2ZMod3EvalGL := by
  have hQ_inj : ∀ q₁ q₂ : Bool × Fin 4, gl2ZMod3EvalQ q₁ = gl2ZMod3EvalQ q₂ → q₁ = q₂ := by
    decide
  have hH_inj : ∀ h₁ h₂ : Fin 3 × Bool, gl2ZMod3EvalH h₁ = gl2ZMod3EvalH h₂ → h₁ = h₂ := by
    decide
  have hQ_eq_H : ∀ (q₁ q₂ : Bool × Fin 4) (h₁ h₂ : Fin 3 × Bool),
      gl2ZMod3EvalQ q₁ = gl2ZMod3EvalQ q₂ * gl2ZMod3EvalH h₂ * (gl2ZMod3EvalH h₁)⁻¹ →
        q₁ = q₂ := by
    have hQH : ∀ (q : Bool × Fin 4) (h : Fin 3 × Bool),
        gl2ZMod3EvalQ q = gl2ZMod3EvalH h → q = (false, 0) ∧ h = (0, false) := by decide
    have hQ_inv_mul : ∀ q₁ q₂ : Bool × Fin 4,
        ∃ q : Bool × Fin 4, (gl2ZMod3EvalQ q₂)⁻¹ * gl2ZMod3EvalQ q₁ = gl2ZMod3EvalQ q := by
      decide
    have hH_mul_inv : ∀ h₁ h₂ : Fin 3 × Bool,
        ∃ h : Fin 3 × Bool, gl2ZMod3EvalH h₂ * (gl2ZMod3EvalH h₁)⁻¹ = gl2ZMod3EvalH h := by
      decide
    intro q₁ q₂ h₁ h₂ heq
    obtain ⟨q, hq⟩ := hQ_inv_mul q₁ q₂
    obtain ⟨h, hh⟩ := hH_mul_inv h₁ h₂
    have hrel : gl2ZMod3EvalQ q = gl2ZMod3EvalH h := by
      rw [← hq, ← hh]; calc (gl2ZMod3EvalQ q₂)⁻¹ * gl2ZMod3EvalQ q₁
          = (gl2ZMod3EvalQ q₂)⁻¹ * (gl2ZMod3EvalQ q₂ * gl2ZMod3EvalH h₂ *
              (gl2ZMod3EvalH h₁)⁻¹) := by rw [heq]
        _ = gl2ZMod3EvalH h₂ * (gl2ZMod3EvalH h₁)⁻¹ := by group
    have hq0 := (hQH q h hrel).1
    rw [hq0, show gl2ZMod3EvalQ (false, 0) = 1 from by decide] at hq
    exact (hQ_inj q₁ q₂ (eq_of_inv_mul_eq_one hq).symm)
  rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
  have h1' : gl2ZMod3EvalQ q₁ = gl2ZMod3EvalQ q₂ * gl2ZMod3EvalH h₂ * (gl2ZMod3EvalH h₁)⁻¹ := by
    have heq' : gl2ZMod3EvalQ q₁ * gl2ZMod3EvalH h₁ = gl2ZMod3EvalQ q₂ * gl2ZMod3EvalH h₂ := heq
    calc gl2ZMod3EvalQ q₁
        = (gl2ZMod3EvalQ q₁ * gl2ZMod3EvalH h₁) * (gl2ZMod3EvalH h₁)⁻¹ := by group
      _ = gl2ZMod3EvalQ q₂ * gl2ZMod3EvalH h₂ * (gl2ZMod3EvalH h₁)⁻¹ := by rw [heq']
  have hq : q₁ = q₂ := hQ_eq_H q₁ q₂ h₁ h₂ h1'
  subst hq
  exact Prod.ext rfl (hH_inj h₁ h₂ (mul_left_cancel heq))

private def q8OfCol (c₀ c₁ : ZMod 3) : Bool × Fin 4 :=
  match c₀.val, c₁.val with
  | 1, 0 => (false, 0)
  | 2, 0 => (true, 0)
  | 0, 1 => (false, 1)
  | 0, 2 => (true, 1)
  | 1, 1 => (false, 2)
  | 2, 2 => (true, 2)
  | 2, 1 => (false, 3)
  | 1, 2 => (true, 3)
  | _, _ => (false, 0)

private def mat3Q0 (i : Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  match i.1 with
  | 0 => 1
  | 1 => !![0, 2; 1, 0]
  | 2 => !![1, 1; 1, 2]
  | _ => !![2, 1; 1, 1]

private def mat3EvalQ (q : Bool × Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  (if q.1 then !![2, 0; 0, 2] else 1) * mat3Q0 q.2

private def mat3InvQ0 (i : Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  match i.1 with
  | 0 => 1
  | 1 => !![0, 1; 2, 0]
  | 2 => !![2, 2; 2, 1]
  | _ => !![1, 2; 2, 2]

private def mat3InvQ (q : Bool × Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  (if q.1 then !![2, 0; 0, 2] else 1) * mat3InvQ0 q.2

private def mat3U : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 0, 1]

private def mat3EvalH (h : Fin 3 × Bool) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  (match h.1.1 with
  | 0 => (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
  | 1 => mat3U
  | _ => mat3U * mat3U) *
    (if h.2 then !![2, 0; 0, 1] else (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)))

private def mat3Eval (p : (Bool × Fin 4) × (Fin 3 × Bool)) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  mat3EvalQ p.1 * mat3EvalH p.2

private lemma gl2ZMod3EvalGL_val (p : (Bool × Fin 4) × (Fin 3 × Bool)) :
    (gl2ZMod3EvalGL p).val = mat3Eval p := by
  have hQ : ∀ q : Bool × Fin 4, (gl2ZMod3EvalQ q).val = mat3EvalQ q := by
    rintro ⟨s, i⟩; cases s <;> fin_cases i <;> decide
  have hH : ∀ h : Fin 3 × Bool, (gl2ZMod3EvalH h).val = mat3EvalH h := by
    rintro ⟨k, e⟩; fin_cases k <;> cases e <;> decide
  exact (Matrix.GeneralLinearGroup.coe_mul _ _).trans (congrArg₂ (· * ·) (hQ p.1) (hH p.2))

private def fin3ToZMod (k : Fin 3) : ZMod 3 :=
  match k.1 with | 0 => 0 | 1 => 1 | _ => 2

private lemma fin3ToZMod_val (x : ZMod 3) : fin3ToZMod ⟨x.val, x.val_lt⟩ = x := by
  have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by have := x.val_lt; omega
  rcases hx with h | h | h
  · exact (show fin3ToZMod ⟨x.val, x.val_lt⟩ = 0 by simp [fin3ToZMod, h]).trans
      (ZMod.val_injective 3 ((by decide : (0 : ZMod 3).val = 0).trans h.symm))
  · exact (show fin3ToZMod ⟨x.val, x.val_lt⟩ = 1 by simp [fin3ToZMod, h]).trans
      (ZMod.val_injective 3 ((by decide : (1 : ZMod 3).val = 1).trans h.symm))
  · exact (show fin3ToZMod ⟨x.val, x.val_lt⟩ = 2 by simp [fin3ToZMod, h]).trans
      (ZMod.val_injective 3 ((by decide : (2 : ZMod 3).val = 2).trans h.symm))

private def gl2ZMod3DecomMat (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    (Bool × Fin 4) × (Fin 3 × Bool) :=
  let e : Bool := decide (M 0 0 * M 1 1 - M 0 1 * M 1 0 = 2)
  let M' : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    if e then M * !![2, 0; 0, 1] else M
  let q : Bool × Fin 4 := q8OfCol (M' 0 0) (M' 1 0)
  let kVal : ZMod 3 := (mat3InvQ q * M') 0 1
  let k : Fin 3 := ⟨kVal.val, kVal.val_lt⟩
  (q, (k, e))

private lemma gl2ZMod3EvalGL_surjective : Function.Surjective gl2ZMod3EvalGL := by
  have hmat : ∀ (a b c d : Fin 3),
      let A := !![fin3ToZMod a, fin3ToZMod b; fin3ToZMod c, fin3ToZMod d]
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 →
      mat3Eval (gl2ZMod3DecomMat A) = A := by decide
  intro g
  refine ⟨gl2ZMod3DecomMat g.val, Units.ext ?_⟩
  let a : Fin 3 := ⟨(g.val 0 0).val, (g.val 0 0).val_lt⟩
  let b : Fin 3 := ⟨(g.val 0 1).val, (g.val 0 1).val_lt⟩
  let c : Fin 3 := ⟨(g.val 1 0).val, (g.val 1 0).val_lt⟩
  let d : Fin 3 := ⟨(g.val 1 1).val, (g.val 1 1).val_lt⟩
  have hg : g.val = !![fin3ToZMod a, fin3ToZMod b; fin3ToZMod c, fin3ToZMod d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, fin3ToZMod_val]
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact (Matrix.GeneralLinearGroup.det g).isUnit.ne_zero
  rw [gl2ZMod3EvalGL_val, hg]
  exact hmat a b c d (hg ▸ hdet)

private def gl2ZMod3DecomEquiv : (Bool × Fin 4) × (Fin 3 × Bool) ≃ GL (Fin 2) (ZMod 3) :=
  Equiv.ofBijective gl2ZMod3EvalGL ⟨gl2ZMod3EvalGL_injective, gl2ZMod3EvalGL_surjective⟩

private def matC2NegI : Matrix (Fin 2) (Fin 2) ℂ := -1

private def matC2Q0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![Complex.I, 0; 0, -Complex.I]
  | 2 => !![0, 1; -1, 0]
  | 3 => !![0, Complex.I; Complex.I, 0]

private def matC2U : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![-1 - Complex.I, -1 - Complex.I; 1 - Complex.I, -1 + Complex.I]

private def matC2D : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I / (Real.sqrt 2 : ℂ)) • !![0, 1 - Complex.I; -1 - Complex.I, 0]

private def gl2ZMod3EvalMat (p : (Bool × Fin 4) × (Fin 3 × Bool)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((if p.1.1 then matC2NegI else 1) * matC2Q0 p.1.2) *
    (matC2U ^ p.2.1.1 * (if p.2.2 then matC2D else 1))

private lemma sqrt2_complex_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt2_complex_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private lemma matC2_sq_I : Complex.I ^ 2 = -1 := Complex.I_sq

private lemma gl2ZMod3EvalMat_mul (a b : (Bool × Fin 4) × (Fin 3 × Bool)) :
    gl2ZMod3EvalMat a * gl2ZMod3EvalMat b = gl2ZMod3EvalMat (gl2ZMod3PairMul a b) := by
  refine semidirect_eval_mul matC2NegI matC2U matC2D matC2Q0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matC2NegI]
  · intro x; simp [matC2NegI]
  · intro i j; fin_cases i <;> fin_cases j <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [matC2Q0, matC2NegI, q8IdxMul, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.I_mul_I]
  · rw [pow_three]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [matC2U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [matC2D, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [sqrt2_complex_ne_zero] <;>
      ring_nf <;> simp [Complex.I_sq, sqrt2_complex_sq] <;> norm_num
  · rw [pow_two]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [matC2D, matC2U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [sqrt2_complex_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro i; fin_cases i <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [matC2U, matC2Q0, q8ActU, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro i; fin_cases i <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [matC2D, matC2Q0, matC2NegI, q8ActD, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [sqrt2_complex_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Explicit $2$-dimensional complex supercuspidal representation of $\mathrm{GL}_2(\mathbb{F}_3)$
built from the $Q_8 \rtimes S_3$ quaternion-octahedral splitting. -/
def gl2ZMod3CuspidalRep : Representation ℂ (GL (Fin 2) (ZMod 3)) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (gl2ZMod3EvalMat (gl2ZMod3DecomEquiv.symm g))
  map_one' := by
    have h1 : gl2ZMod3DecomEquiv.symm (1 : GL (Fin 2) (ZMod 3)) = ((false, 0), (0, false)) := by
      apply gl2ZMod3DecomEquiv.injective
      rw [gl2ZMod3DecomEquiv.apply_symm_apply]
      decide
    rw [h1]
    have hmat : gl2ZMod3EvalMat ((false, 0), (0, false)) = 1 := by
      simp [gl2ZMod3EvalMat, matC2Q0]
    rw [hmat, Matrix.toLin'_one]; rfl
  map_mul' g₁ g₂ := by
    have hmul : gl2ZMod3DecomEquiv.symm (g₁ * g₂) =
        gl2ZMod3PairMul (gl2ZMod3DecomEquiv.symm g₁) (gl2ZMod3DecomEquiv.symm g₂) := by
      apply gl2ZMod3DecomEquiv.injective
      rw [gl2ZMod3DecomEquiv.apply_symm_apply]
      change g₁ * g₂ = gl2ZMod3EvalGL (gl2ZMod3PairMul _ _)
      rw [← gl2ZMod3EvalGL_mul]
      exact congrArg₂ (· * ·) (gl2ZMod3DecomEquiv.apply_symm_apply g₁).symm
        (gl2ZMod3DecomEquiv.apply_symm_apply g₂).symm
    rw [hmul, ← gl2ZMod3EvalMat_mul, Matrix.toLin'_mul]
    rfl

/-- `gl2ZMod3CuspidalRep` is genuinely supercuspidal along the standard Borel parabolic
`(blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3), blockLeviProj ...)`. -/
theorem isSupercuspidalAlong_gl2ZMod3CuspidalRep :
    gl2ZMod3CuspidalRep.IsSupercuspidalAlong
      (blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3))
      (blockLeviProj borelBlockPartitionTwo (ZMod 3)) := by
  rw [Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top, Submodule.eq_top_iff']
  have hu1 : gl2ZMod3U ∈ Representation.unipotentRad
      (blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3))
      (blockLeviProj borelBlockPartitionTwo (ZMod 3)) := by
    rw [Representation.mem_unipotentRad_iff]
    refine ⟨?_, (blockLeviProj_eq_one_iff borelBlockPartitionTwo).mpr ?_⟩
    · rw [mem_blockParabolicSubgroup_iff, borelBlockPartitionTwo_blockOf]
      constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · rw [mem_blockUnipotentSubgroup_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
        revert hij <;> decide
  have hu2 : gl2ZMod3U ^ 2 ∈ Representation.unipotentRad
      (blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3))
      (blockLeviProj borelBlockPartitionTwo (ZMod 3)) :=
    Subgroup.pow_mem _ hu1 2
  have hdecom1 : gl2ZMod3DecomEquiv.symm gl2ZMod3U = ((false, 0), (1, false)) := by
    apply gl2ZMod3DecomEquiv.injective; rw [gl2ZMod3DecomEquiv.apply_symm_apply]; decide
  have hdecom2 : gl2ZMod3DecomEquiv.symm (gl2ZMod3U ^ 2) = ((false, 0), (2, false)) := by
    apply gl2ZMod3DecomEquiv.injective; rw [gl2ZMod3DecomEquiv.apply_symm_apply]; decide
  have hmat1 : gl2ZMod3EvalMat ((false, 0), (1, false)) = matC2U := by
    simp [gl2ZMod3EvalMat, matC2Q0]
  have hmat2 : gl2ZMod3EvalMat ((false, 0), (2, false)) = matC2U ^ 2 := by
    simp [gl2ZMod3EvalMat, matC2Q0]
  have hpoly : 1 + matC2U + matC2U ^ 2 = 0 := by
    rw [pow_two]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [matC2U] <;> ring_nf <;> simp [Complex.I_sq]
  intro w
  have hid : ((3 : ℂ) • w) =
      -((gl2ZMod3CuspidalRep gl2ZMod3U w - w) +
        (gl2ZMod3CuspidalRep (gl2ZMod3U ^ 2) w - w)) := by
    ext i
    have h1 : (gl2ZMod3CuspidalRep gl2ZMod3U w) i = (matC2U.mulVec w) i := by
      simp [gl2ZMod3CuspidalRep, hdecom1, hmat1]
    have h2 : (gl2ZMod3CuspidalRep (gl2ZMod3U ^ 2) w) i = ((matC2U ^ 2).mulVec w) i := by
      dsimp only [gl2ZMod3CuspidalRep, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hdecom2, hmat2, Matrix.toLin'_apply]
    have h0 := congrFun (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.mulVec w) hpoly) i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Pi.add_apply,
      Pi.zero_apply] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, h1, h2]
    linear_combination h0
  rw [show w = (1 / 3 : ℂ) • ((3 : ℂ) • w) by rw [smul_smul]; norm_num, hid]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
    (Representation.sub_mem_jacquetSubmodule gl2ZMod3CuspidalRep hu1 w)
    (Representation.sub_mem_jacquetSubmodule gl2ZMod3CuspidalRep hu2 w)))

/-- Concrete supercuspidal matrix-coefficient vanishing witness on $\mathrm{GL}_2(\mathbb{F}_3)$:
with `ρ = gl2ZMod3CuspidalRep`, `v = ![1, 0]`, `φ w = w 0`, and counting measure on
$N_B(\mathbb{F}_3)$, we have `φ (ρ 1 v) = 1 ≠ 0` while every two-sided $N_B$-average
`∑_{n ∈ N_B} φ (ρ (x * n * y) v)` vanishes identically. -/
theorem exists_gl2ZMod3_supercuspidal_witness :
    let B := blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3)
    let N := blockUnipotentSubgroup borelBlockPartitionTwo (ZMod 3)
    let v : Fin 2 → ℂ := ![1, 0]
    let φ : Module.Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 0
    gl2ZMod3CuspidalRep.IsSmooth ∧
      gl2ZMod3CuspidalRep.IsSupercuspidalAlong B (blockLeviProj borelBlockPartitionTwo (ZMod 3)) ∧
      ¬ gl2ZMod3CuspidalRep.IsTrivial ∧
      φ (gl2ZMod3CuspidalRep 1 v) ≠ 0 ∧
      ∀ (x y : GL (Fin 2) (ZMod 3)),
        @MeasureTheory.integral N ℂ _ _ (⊤ : MeasurableSpace N)
          (@MeasureTheory.Measure.count N ⊤)
          (fun n : N ↦ φ (gl2ZMod3CuspidalRep (x * (n : GL (Fin 2) (ZMod 3)) * y) v)) = 0 := by
  have _ : DiscreteTopology (GL (Fin 2) (ZMod 3)) := inferInstance
  have hsm : gl2ZMod3CuspidalRep.IsSmooth :=
    Representation.isSmooth_of_discreteTopology gl2ZMod3CuspidalRep
  have hdual_sm : gl2ZMod3CuspidalRep.dual.IsSmooth :=
    Representation.isSmooth_of_discreteTopology gl2ZMod3CuspidalRep.dual
  let φsm : gl2ZMod3CuspidalRep.dual.smoothSubmodule :=
    ⟨LinearMap.proj 0, Representation.mem_smoothSubmodule_iff.mpr
      (Representation.isSmooth_iff.mp hdual_sm _)⟩
  let B := blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3)
  let N := blockUnipotentSubgroup borelBlockPartitionTwo (ZMod 3)
  let v : Fin 2 → ℂ := ![1, 0]
  have hunip_eq :
      Representation.unipotentRad B (blockLeviProj borelBlockPartitionTwo (ZMod 3)) = N :=
    Subgroup.ext fun u ↦ by
      rw [Representation.mem_unipotentRad_iff]
      refine ⟨fun ⟨_, h1⟩ ↦ (blockLeviProj_eq_one_iff borelBlockPartitionTwo).mp h1,
        fun hu ↦ ⟨blockUnipotentSubgroup_le_parabolic borelBlockPartitionTwo (ZMod 3) hu,
          (blockLeviProj_eq_one_iff borelBlockPartitionTwo).mpr hu⟩⟩
  let _ : MeasurableSpace N := ⊤
  have hmN : BorelSpace N := ⟨borel_eq_top_of_discrete.symm⟩
  have _ : CompactSpace N := ⟨Set.finite_univ.isCompact⟩
  have hfin_meas :
      MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count : MeasureTheory.Measure N) :=
    MeasureTheory.Measure.count.isFiniteMeasure
  have hinv_meas : (MeasureTheory.Measure.count : MeasureTheory.Measure N).IsMulRightInvariant :=
    ⟨fun u₀ ↦ by
      let e : N ≃ᵐ N := ⟨Equiv.mulRight u₀, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
      refine le_antisymm ((Equiv.mulRight u₀).injective.map_count_le e.measurable) ?_
      calc (MeasureTheory.Measure.count : MeasureTheory.Measure N)
          = (MeasureTheory.Measure.count.map e.symm).map e := by
              rw [MeasureTheory.Measure.map_map e.measurable e.symm.measurable,
                show (e : N → N) ∘ e.symm = id from funext fun x ↦ e.apply_symm_apply x,
                MeasureTheory.Measure.map_id]
        _ ≤ MeasureTheory.Measure.count.map e :=
              MeasureTheory.Measure.map_mono (e.symm.injective.map_count_le e.symm.measurable)
                e.measurable⟩
  refine ⟨hsm, isSupercuspidalAlong_gl2ZMod3CuspidalRep, ?_, ?_, ?_⟩
  · intro htriv
    have hact := LinearMap.congr_fun (htriv.out gl2ZMod3U) v
    have hdecom1 : gl2ZMod3DecomEquiv.symm gl2ZMod3U = ((false, 0), (1, false)) := by
      apply gl2ZMod3DecomEquiv.injective; rw [gl2ZMod3DecomEquiv.apply_symm_apply]; decide
    have hmat1 : gl2ZMod3EvalMat ((false, 0), (1, false)) = matC2U := by
      simp [gl2ZMod3EvalMat, matC2Q0]
    have h0 := congrFun hact 0
    simp only [gl2ZMod3CuspidalRep, MonoidHom.coe_mk, OneHom.coe_mk, hdecom1, hmat1,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matC2U, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, v, smul_eq_mul, mul_one,
      mul_zero, add_zero] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  · simp only [map_one, LinearMap.proj_apply]
    change (![1, 0] : Fin 2 → ℂ) 0 ≠ 0
    simp
  · intro x y
    obtain ⟨_, hs⟩ := integral_unipotent_matrixCoeff_eq_zero hsm
      isSupercuspidalAlong_gl2ZMod3CuspidalRep v φsm x y
    exact hs N (by rw [hunip_eq]) (fun u _ ↦ hunip_eq ▸ u.2) MeasureTheory.Measure.count

/-- Non-vanishing of the regular-elliptic orbital sum of the supercuspidal matrix coefficient
`gl2ZMod3CuspidalRep` over the 6 right cosets of the centralizer of `![1, 2; 1, 1]` in
$\mathrm{GL}_2(\mathbb{F}_3)$. -/
theorem gl2ZMod3CuspidalRep_elliptic_matrixCoeff_sum_ne_zero :
    let γ : GL (Fin 2) (ZMod 3) := ⟨!![1, 2; 1, 1], !![2, 2; 1, 2], by decide, by decide⟩
    let u : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
    let d : GL (Fin 2) (ZMod 3) := ⟨!![2, 0; 0, 1], !![2, 0; 0, 1], by decide, by decide⟩
    let c : Fin 6 → GL (Fin 2) (ZMod 3) := ![1, u, u ^ 2, d, d * u, d * u ^ 2]
    (∑ i : Fin 6, (gl2ZMod3CuspidalRep ((c i)⁻¹ * γ * c i) ![1, 0]) 0) ≠ 0 := by
  intro γ u d c
  have hdec (i : Fin 6) (p : (Bool × Fin 4) × (Fin 3 × Bool))
      (hp : gl2ZMod3EvalGL p = (c i)⁻¹ * γ * c i) :
      gl2ZMod3DecomEquiv.symm ((c i)⁻¹ * γ * c i) = p := by
    apply gl2ZMod3DecomEquiv.injective
    rw [gl2ZMod3DecomEquiv.apply_symm_apply]
    exact hp.symm
  have hd0 : gl2ZMod3DecomEquiv.symm ((c 0)⁻¹ * γ * c 0) = ((true, 2), (0, true)) :=
    hdec 0 _ (by decide)
  have hd1 : gl2ZMod3DecomEquiv.symm ((c 1)⁻¹ * γ * c 1) = ((true, 1), (1, true)) :=
    hdec 1 _ (by decide)
  have hd2 : gl2ZMod3DecomEquiv.symm ((c 2)⁻¹ * γ * c 2) = ((true, 3), (2, true)) :=
    hdec 2 _ (by decide)
  have hd3 : gl2ZMod3DecomEquiv.symm ((c 3)⁻¹ * γ * c 3) = ((false, 3), (0, true)) :=
    hdec 3 _ (by decide)
  have hd4 : gl2ZMod3DecomEquiv.symm ((c 4)⁻¹ * γ * c 4) = ((false, 2), (1, true)) :=
    hdec 4 _ (by decide)
  have hd5 : gl2ZMod3DecomEquiv.symm ((c 5)⁻¹ * γ * c 5) = ((false, 1), (2, true)) :=
    hdec 5 _ (by decide)
  have heval (p : (Bool × Fin 4) × (Fin 3 × Bool)) (g : GL (Fin 2) (ZMod 3))
      (hg : gl2ZMod3DecomEquiv.symm g = p) :
      (gl2ZMod3CuspidalRep g ![1, 0]) 0 = gl2ZMod3EvalMat p 0 0 := by
    simp only [gl2ZMod3CuspidalRep, MonoidHom.coe_mk, OneHom.coe_mk, hg, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero]
  have hfv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
  have h01 : ((0 : Fin 2) ≠ (1 : Fin 2)) := by decide
  have h0 : gl2ZMod3EvalMat ((true, 2), (0, true)) 0 0 =
      (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp only [gl2ZMod3EvalMat, Fin.val_zero, pow_zero, mul_one, one_mul, matC2NegI, matC2Q0,
      matC2D, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  have h1 : gl2ZMod3EvalMat ((true, 1), (1, true)) 0 0 =
      Complex.I / (Real.sqrt 2 : ℂ) := by
    simp only [gl2ZMod3EvalMat, Fin.val_one, pow_one, matC2NegI, matC2Q0, matC2U, matC2D,
      ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne h01, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring
  have h2 : gl2ZMod3EvalMat ((true, 3), (2, true)) 0 0 =
      Complex.I / (Real.sqrt 2 : ℂ) := by
    simp only [gl2ZMod3EvalMat, hfv2, pow_two, matC2NegI, matC2Q0, matC2U, matC2D, ↓reduceIte,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne h01, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [hI3, hI5]; ring
  have h3 : gl2ZMod3EvalMat ((false, 3), (0, true)) 0 0 =
      (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp only [gl2ZMod3EvalMat, Fin.val_zero, pow_zero, one_mul, matC2Q0, matC2D,
      Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq, hI3]; ring
  have h4 : gl2ZMod3EvalMat ((false, 2), (1, true)) 0 0 =
      Complex.I / (Real.sqrt 2 : ℂ) := by
    simp only [gl2ZMod3EvalMat, Fin.val_one, pow_one, one_mul, matC2Q0, matC2U, matC2D,
      Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [hI3]; ring
  have h5 : gl2ZMod3EvalMat ((false, 1), (2, true)) 0 0 =
      Complex.I / (Real.sqrt 2 : ℂ) := by
    simp only [gl2ZMod3EvalMat, hfv2, pow_two, one_mul, matC2Q0, matC2U, matC2D,
      Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring
  rw [Fin.sum_univ_six, heval _ _ hd0, heval _ _ hd1, heval _ _ hd2,
    heval _ _ hd3, heval _ _ hd4, heval _ _ hd5, h0, h1, h2, h3, h4, h5]
  have hsum : (-1 + Complex.I) / (Real.sqrt 2 : ℂ) + Complex.I / (Real.sqrt 2 : ℂ) +
      Complex.I / (Real.sqrt 2 : ℂ) + (1 + Complex.I) / (Real.sqrt 2 : ℂ) +
      Complex.I / (Real.sqrt 2 : ℂ) + Complex.I / (Real.sqrt 2 : ℂ) =
      (6 : ℂ) * Complex.I / (Real.sqrt 2 : ℂ) := by ring
  rw [hsum]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) sqrt2_complex_ne_zero

end GL2ZMod3Cuspidal

end SupercuspidalMatrixCoeff

end AutomorphicForm
