module

public import PaperLib.AlgebraicGeometry.AnalyticSpace.AnalyticSpaces
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RegularLocalRing.Defs
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Cotangent
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Dimension
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hyperplane
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Rechart
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Regularity, Normality, and Reducedness Loci of Complex Analytic Spaces

This module defines the reduced, normal, regular, and singular loci of a complex analytic space
(`reducedLocus`, `normalLocus`, `regularLocus`, `singularLocus`), proves the strict inclusions
`regularLocus ⊆ normalLocus ⊆ reducedLocus` under standard Lean axioms, establishes stalk
regularity for complex manifolds (`isRegularLocalRing_stalk_ofManifold`), and exhibits separation
witnesses on `fatPoint` and `planeNode`.

## Main declarations
* `AlgebraicGeometry.ComplexAnalyticSpace.reducedLocus`, `IsReducedSpace`, `normalLocus`,
  `IsNormalSpace`, `regularLocus`, `IsSmoothSpace`, `singularLocus`: point regularity loci.
* `AlgebraicGeometry.ComplexAnalyticSpace.regularLocus_subset_normalLocus`,
  `normalLocus_subset_reducedLocus`: inclusions among regular, normal, and reduced loci.
* `AlgebraicGeometry.ComplexAnalyticSpace.isRegularLocalRing_stalk_ofManifold`,
  `regularLocus_ofManifold`, `singularLocus_ofManifold`: smoothness of complex manifolds.
* `AlgebraicGeometry.ComplexAnalyticSpace.reducedLocus_fatPoint`, `not_isReducedSpace_fatPoint`,
  `mem_singularLocus_planeNodeOrigin`, `mem_regularLocus_planeNodeSmoothPt`,
  `normalLocus_ssubset_reducedLocus_planeNode`: non-degenerate separation witnesses.
-/

public noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite Filter
open scoped Topology ContDiff Manifold
open TauCeti.holomorphicStructureSheaf

namespace AlgebraicGeometry
namespace ComplexAnalyticSpace

section RegularityLoci
/-- The reduced locus `{x ∈ X | IsReduced 𝒪_{X,x}}` of a complex analytic space `X`. -/
def reducedLocus (X : ComplexAnalyticSpace) : Set X :=
  { x | _root_.IsReduced (X.presheaf.stalk x) }

/-- Definitional unfolding of `ComplexAnalyticSpace.reducedLocus`. -/
theorem reducedLocus_def (X : ComplexAnalyticSpace) :
    X.reducedLocus = { x | _root_.IsReduced (X.presheaf.stalk x) } := by rfl

/-- Membership characterization for `ComplexAnalyticSpace.reducedLocus`. -/
@[simp, grind =] theorem mem_reducedLocus_iff (X : ComplexAnalyticSpace) (x : X) :
    x ∈ X.reducedLocus ↔ _root_.IsReduced (X.presheaf.stalk x) := Iff.rfl

/-- A complex analytic space `X` is reduced if its reduced locus equals `Set.univ`. -/
def IsReducedSpace (X : ComplexAnalyticSpace) : Prop := X.reducedLocus = Set.univ

/-- Definitional unfolding of `ComplexAnalyticSpace.IsReducedSpace`. -/
theorem isReducedSpace_def (X : ComplexAnalyticSpace) :
    X.IsReducedSpace ↔ X.reducedLocus = Set.univ := Iff.rfl

/-- Characterization of `IsReducedSpace` in terms of stalk reducedness. -/
@[simp, grind =] theorem isReducedSpace_iff (X : ComplexAnalyticSpace) :
    X.IsReducedSpace ↔ ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := Set.eq_univ_iff_forall

/-- The normal locus `{x ∈ X | IsDomain 𝒪_{X,x} ∧ IsIntegrallyClosed 𝒪_{X,x}}` of `X`. -/
def normalLocus (X : ComplexAnalyticSpace) : Set X :=
  { x | IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) }

/-- Definitional unfolding of `ComplexAnalyticSpace.normalLocus`. -/
theorem normalLocus_def (X : ComplexAnalyticSpace) : X.normalLocus =
    { x | IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) } := by rfl

/-- Membership characterization for `ComplexAnalyticSpace.normalLocus`. -/
@[simp, grind =] theorem mem_normalLocus_iff (X : ComplexAnalyticSpace) (x : X) :
    x ∈ X.normalLocus ↔
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := Iff.rfl

/-- A complex analytic space `X` is normal if its normal locus equals `Set.univ`. -/
def IsNormalSpace (X : ComplexAnalyticSpace) : Prop := X.normalLocus = Set.univ

/-- Definitional unfolding of `ComplexAnalyticSpace.IsNormalSpace`. -/
theorem isNormalSpace_def (X : ComplexAnalyticSpace) :
    X.IsNormalSpace ↔ X.normalLocus = Set.univ := Iff.rfl

/-- Characterization of `IsNormalSpace` in terms of stalk normality. -/
@[simp, grind =] theorem isNormalSpace_iff (X : ComplexAnalyticSpace) :
    X.IsNormalSpace ↔
      ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) :=
  Set.eq_univ_iff_forall

/-- The regular (nonsingular) locus `{x ∈ X | IsRegularLocalRing 𝒪_{X,x}}` of `X`. -/
def regularLocus (X : ComplexAnalyticSpace) : Set X :=
  { x | IsRegularLocalRing (X.presheaf.stalk x) }

/-- Definitional unfolding of `ComplexAnalyticSpace.regularLocus`. -/
theorem regularLocus_def (X : ComplexAnalyticSpace) :
    X.regularLocus = { x | IsRegularLocalRing (X.presheaf.stalk x) } := by rfl

/-- Membership characterization for `ComplexAnalyticSpace.regularLocus`. -/
@[simp, grind =] theorem mem_regularLocus_iff (X : ComplexAnalyticSpace) (x : X) :
    x ∈ X.regularLocus ↔ IsRegularLocalRing (X.presheaf.stalk x) := Iff.rfl

/-- A complex analytic space `X` is smooth (nonsingular) if its regular locus equals `Set.univ`. -/
def IsSmoothSpace (X : ComplexAnalyticSpace) : Prop := X.regularLocus = Set.univ

/-- Definitional unfolding of `ComplexAnalyticSpace.IsSmoothSpace`. -/
theorem isSmoothSpace_def (X : ComplexAnalyticSpace) :
    X.IsSmoothSpace ↔ X.regularLocus = Set.univ := Iff.rfl

/-- Characterization of `IsSmoothSpace` in terms of regular stalks. -/
@[simp, grind =] theorem isSmoothSpace_iff (X : ComplexAnalyticSpace) :
    X.IsSmoothSpace ↔ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := Set.eq_univ_iff_forall

/-- The singular locus `X \ X.regularLocus` of a complex analytic space `X`. -/
def singularLocus (X : ComplexAnalyticSpace) : Set X := X.regularLocusᶜ

/-- Definitional unfolding of `ComplexAnalyticSpace.singularLocus`. -/
theorem singularLocus_def (X : ComplexAnalyticSpace) : X.singularLocus = X.regularLocusᶜ := by rfl

/-- Membership characterization for `ComplexAnalyticSpace.singularLocus`. -/
@[simp, grind =] theorem mem_singularLocus_iff (X : ComplexAnalyticSpace) (x : X) :
    x ∈ X.singularLocus ↔ ¬ IsRegularLocalRing (X.presheaf.stalk x) := Iff.rfl

/-- Every regular stalk of a complex analytic space is an integrally closed domain. -/
theorem regularLocus_subset_normalLocus (X : ComplexAnalyticSpace) :
    X.regularLocus ⊆ X.normalLocus := fun x hx ↦ by
  have : IsRegularLocalRing (X.presheaf.stalk x) := hx
  have : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    IsRegularLocalRing.uniqueFactorizationMonoid (X.presheaf.stalk x)
  exact ⟨inferInstance, inferInstance⟩

/-- Every normal stalk of a complex analytic space is reduced. -/
theorem normalLocus_subset_reducedLocus (X : ComplexAnalyticSpace) :
    X.normalLocus ⊆ X.reducedLocus := fun x ⟨hdom, _⟩ ↦ by
  rw [mem_reducedLocus_iff]; have := hdom; infer_instance

/-- Every stalk of the complex analytic space `M^an` of a boundaryless finite-dimensional complex
manifold `M` is a regular local ring. -/
theorem isRegularLocalRing_stalk_ofManifold (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] (x : M) :
    IsRegularLocalRing ((ofManifold E M).presheaf.stalk x) := by
  have : IsManifold 𝓘(ℂ, E) ω M := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  let eS := (smoothStalkIso 𝓘(ℂ, E) M x).commRingCatIsoToRingEquiv
  have : IsNoetherianRing ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) M).presheaf.stalk x) :=
    isNoetherianRing_of_surjective _ _ eS.symm.toRingHom eS.symm.surjective
  have hspan : (IsLocalRing.maximalIdeal
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) M).presheaf.stalk x)).spanFinrank =
      Module.finrank ℂ E :=
    (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _).trans
      ((chartAt E x).finrank_cotangentSpace_holomorphicStalk x (mem_chart_source E x)
        (IsManifold.chart_mem_maximalAtlas x))
  have : IsRegularLocalRing ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) M).presheaf.stalk x) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ <| by
      rw [hspan]; exact finrank_le_ringKrullDim_stalk x
  exact IsRegularLocalRing.of_ringEquiv eS

/-- The regular locus of a boundaryless finite-dimensional complex manifold `M^an` is `Set.univ`. -/
@[simp] theorem regularLocus_ofManifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] :
    (ofManifold E M).regularLocus = Set.univ :=
  Set.eq_univ_of_forall (isRegularLocalRing_stalk_ofManifold E M)

/-- The singular locus of a boundaryless finite-dimensional complex manifold `M^an` is empty. -/
@[simp] theorem singularLocus_ofManifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] :
    (ofManifold E M).singularLocus = ∅ := by
  rw [singularLocus_def, regularLocus_ofManifold, Set.compl_univ]

/-- The reduced locus of the fat point `V(z₀²) ⊆ ℂ¹` is empty. -/
@[simp] theorem reducedLocus_fatPoint :
    LocalModelSpace.fatPoint.toComplexAnalyticSpace.reducedLocus = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hsub : Subsingleton LocalModelSpace.fatPoint.toComplexAnalyticSpace :=
      inferInstanceAs (Subsingleton LocalModelSpace.fatPoint.toLocallyRingedSpace.carrier)
    rw [hsub.elim x LocalModelSpace.fatPointOrigin] at hx
    exact LocalModelSpace.not_isReduced_stalk_fatPointOrigin hx

/-- The fat point `V(z₀²) ⊆ ℂ¹` is not a reduced complex analytic space. -/
theorem not_isReducedSpace_fatPoint :
    ¬ LocalModelSpace.fatPoint.toComplexAnalyticSpace.IsReducedSpace := by
  rw [isReducedSpace_iff, not_forall]
  exact ⟨LocalModelSpace.fatPointOrigin, LocalModelSpace.not_isReduced_stalk_fatPointOrigin⟩

/-- The nodal origin `(0, 0)` of the plane node `V(z₀ z₁) ⊆ ℂ²` lies in the singular locus. -/
theorem mem_singularLocus_planeNodeOrigin :
    LocalModelSpace.planeNodeOrigin ∈
      LocalModelSpace.planeNode.toComplexAnalyticSpace.singularLocus :=
  fun hreg ↦ LocalModelSpace.not_isDomain_stalk_planeNodeOrigin
    (regularLocus_subset_normalLocus _ hreg).1

/-- The smooth branch point `(1, 0)` of the plane node `V(z₀ z₁) ⊆ ℂ²` lies in the regular locus. -/
theorem mem_regularLocus_planeNodeSmoothPt :
    LocalModelSpace.planeNodeSmoothPt ∈
      LocalModelSpace.planeNode.toComplexAnalyticSpace.regularLocus := by
  let z₀ := LocalModelSpace.planeNodeSmoothPt
  let U₂ := ↥(⊤ : Opens (Fin 2 → ℂ))
  let eDiff : (ℂ × ℂ) ≃ₘ^ω⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, Fin 2 → ℂ)⟯ U₂ :=
    { toFun := fun p ↦ ⟨![p.1, p.2], trivial⟩
      invFun := fun z ↦ (z.1 0, z.1 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (funext fun j ↦ by fin_cases j <;> rfl)
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (⊤ : Opens (Fin 2 → ℂ)) _).mp <|
        contMDiff_pi_module_iff.mpr fun j ↦ by
          fin_cases j; exacts [contDiff_fst.contMDiff, contDiff_snd.contMDiff]
      contMDiff_invFun := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).prod
        (ContinuousLinearMap.proj 1)).contDiff.contMDiff).comp contMDiff_subtype_val }
  let eAmb : LocalModelSpace.planeNode.ambientSpace.presheaf.stalk z₀.1 ≃+*
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, ℂ × ℂ) (ℂ × ℂ)).presheaf.stalk ((1 : ℂ), (0 : ℂ)) :=
    (smoothStalkIso 𝓘(ℂ, Fin 2 → ℂ) U₂ z₀.1).symm.commRingCatIsoToRingEquiv.trans
      (eDiff.holomorphicStalkEquiv ((1 : ℂ), (0 : ℂ)))
  let ζ₁ := germOfContMDiff (Prod.fst : ℂ × ℂ → ℂ) contDiff_fst.contMDiff ((1 : ℂ), (0 : ℂ))
  let ζ₂ := hyperplaneCoordinateGerm (1 : ℂ) (0 : ℂ)
  let i₀ : Fin LocalModelSpace.planeNode.numEqs := ⟨0, Nat.zero_lt_one⟩
  have hmap : eAmb (LocalModelSpace.planeNode.ambientSpace.presheaf.germ ⊤ z₀.1
      (Opens.mem_top z₀.1) (LocalModelSpace.planeNode.equations i₀)) = ζ₁ * ζ₂ := by
    apply toFilterGerm_nhds_injective ((1 : ℂ), (0 : ℂ))
    rw [map_mul, toFilterGerm_germOfContMDiff _ _ le_rfl,
      OpenPartialHomeomorph.toFilterGerm_holomorphicLinearCoordinateGerm]
    change toFilterGerm 𝓘(ℂ, ℂ × ℂ) (ℂ × ℂ) (1, 0) (𝓝 (1, 0)) le_rfl
      (eDiff.holomorphicStalkEquiv (1, 0)
        ((smoothStalkIso 𝓘(ℂ, Fin 2 → ℂ) U₂ (eDiff (1, 0))).inv
          ((smoothSheafCommRing 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) U₂ ℂ).presheaf.germ ⊤ (eDiff (1, 0))
            (Opens.mem_top _) (LocalModelSpace.planeNode.equations i₀)))) = _
    rw [Diffeomorph.holomorphicStalkEquiv_apply, smoothStalkIso_inv_germ, stalkPrecomp_germ]
    refine (toFilterGerm_germ (I := 𝓘(ℂ, ℂ × ℂ)) (X := ℂ × ℂ) le_rfl
      (Opens.mem_top (eDiff (1, 0))) _ (fun p : ℂ × ℂ ↦ p.1 * p.2) fun y ↦ ?_).trans ?_
    · refine (precomp_apply 𝓘(ℂ, ℂ × ℂ) (ℂ × ℂ) eDiff eDiff.contMDiff (op ⊤) _ y).trans <|
        (smoothSectionsEquiv_symm_apply (I := 𝓘(ℂ, Fin 2 → ℂ)) (X := U₂) ⊤ _ _).trans ?_
      exact (LocalModelSpace.ofMvPolynomials_equations_apply
        ![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)] i₀ _).trans
        (by simp [eDiff]; rfl)
    · rw [← Germ.coe_mul]; congr 1; ext p; simp
  have hunit : IsUnit ζ₁ :=
    (isUnit_stalk_iff 𝓘(ℂ, ℂ × ℂ) (ℂ × ℂ) ζ₁).mpr (by rw [eval_germOfContMDiff]; exact one_ne_zero)
  have hIdeal : Ideal.map eAmb (LocalModelSpace.planeNode.idealSheaf.stalkIdeal z₀.1) =
      Ideal.span {ζ₂} := by
    have hsub : Subsingleton (Fin LocalModelSpace.planeNode.numEqs) :=
      inferInstanceAs (Subsingleton (Fin 1))
    change Ideal.map eAmb ((LocallyRingedSpace.IdealSheaf.ofSections _).stalkIdeal z₀.1) = _
    rw [LocallyRingedSpace.IdealSheaf.stalkIdeal_ofSections, Ideal.map_span]
    refine Eq.trans ?_ (Ideal.span_singleton_eq_span_singleton.mpr
      (associated_unit_mul_left ζ₂ ζ₁ hunit))
    congr 1; ext s; simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hs⟩ ↦ hs ▸ (hsub.elim i i₀ ▸ hmap),
      fun hs ↦ ⟨_, ⟨i₀, rfl⟩, hmap.trans hs.symm⟩⟩
  let eTot : LocalModelSpace.planeNode.toLocallyRingedSpace.presheaf.stalk z₀ ≃+*
      (ofManifold ℂ ℂ).presheaf.stalk (1 : ℂ) :=
    ((LocalModelSpace.planeNode.idealSheaf.subspaceStalkEquiv z₀).trans
      (Ideal.quotientEquiv _ _ eAmb hIdeal.symm)).trans <|
        (hyperplaneQuotientEquiv (1 : ℂ) (0 : ℂ)).trans
          (smoothStalkIso 𝓘(ℂ, ℂ) ℂ (1 : ℂ)).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing ((ofManifold ℂ ℂ).presheaf.stalk (1 : ℂ)) :=
    isRegularLocalRing_stalk_ofManifold ℂ ℂ (1 : ℂ)
  exact IsRegularLocalRing.of_ringEquiv eTot.symm

/-- On the plane node `V(z₀ z₁) ⊆ ℂ²`, the normal locus is a strict subset of the reduced locus. -/
theorem normalLocus_ssubset_reducedLocus_planeNode :
    LocalModelSpace.planeNode.toComplexAnalyticSpace.normalLocus ⊂
      LocalModelSpace.planeNode.toComplexAnalyticSpace.reducedLocus :=
  ⟨normalLocus_subset_reducedLocus _, fun hsub ↦
    LocalModelSpace.not_isDomain_stalk_planeNodeOrigin
      (hsub LocalModelSpace.isReduced_stalk_planeNodeOrigin).1⟩
end RegularityLoci

end ComplexAnalyticSpace
end AlgebraicGeometry
