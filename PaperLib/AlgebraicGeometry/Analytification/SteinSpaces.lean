module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.HigherDirectImage
public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.SteinGermRing
public import PaperLib.AlgebraicGeometry.Analytification.ComplexAnalyticSpace
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import PaperLib.AlgebraicGeometry.AnalyticSpace.CoherenceTransfer
import PaperLib.AlgebraicGeometry.Analytification.CartanReduction
import PaperLib.AlgebraicGeometry.Analytification.HolomorphicRigidity
import PaperLib.Topology.Sheaves.LocallyFree.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Stein Complex Analytic Spaces and Cartan's Theorems A and B

This module develops the theory of Stein complex analytic spaces on `ComplexAnalyticSpace`,
proves unconditional base cases, one-dimensional Oka coherence, and projective sharpness
witnesses under standard Lean axioms, and states Cartan's Theorems A and B together with
their cohomological consequences.

## Main declarations
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.holomorphicHull`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.IsSteinSpace`: holomorphic hull, Stein complex
  analytic spaces, bridges to `AlgebraicGeometry.IsSteinManifold`, closure under closed analytic
  subspaces, local model examples, and compactness / Hartogs obstructions.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.cartan_theorem_a_subsingleton`,
  `cartan_theorem_b_subsingleton`, `isOkaCoherent_holomorphic_complex`,
  `isOkaCoherent_projectiveLine`, `not_cartan_a_projectiveLine_pointIdeal`: unconditional
  subsingleton base cases and `ℂℙ¹` sharpness under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.cartan_theorem_a`,
  `cartan_theorem_b`, `surjective_globalSections_of_shortExact_of_isSteinSpace`,
  `surjective_subspace_globalSections_of_isSteinSpace`: Cartan's Theorems A and B and
  global-section exactness on Stein spaces.

## References
* H. Cartan (1951–1952), *Séminaire Henri Cartan*, t. 4, Exposés XVIII–XIX.
* H. Grauert & R. Remmert (1979), *Theory of Stein Spaces*, Grundlehren math. Wiss. 236,
  Springer-Verlag, Chapter IV, §§1–2.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Filter
open AlgebraicGeometry ComplexAnalyticSpace
open scoped Topology ContDiff Manifold LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ComplexAnalyticSpace

/-! ### 1. Stein Complex Analytic Spaces -/

section SteinSpace

/-- The **holomorphic hull** of a subset `K ⊆ X` in a complex analytic space `X`, defined as the
uniform hull with respect to all global holomorphic sections `Γ(X, 𝒪_X)`. -/
@[expose]
def holomorphicHull (X : ComplexAnalyticSpace) (K : Set X) : Set X :=
  uniformHolomorphicHull
    (Set.range fun f : X.presheaf.obj (op ⊤) ↦ fun x : X ↦ X.evalAt ⊤ x (Opens.mem_top x) f) K

/-- Definitional unfolding of `holomorphicHull`. -/
theorem holomorphicHull_def (X : ComplexAnalyticSpace) (K : Set X) :
    holomorphicHull X K = uniformHolomorphicHull
      (Set.range fun f : X.presheaf.obj (op ⊤) ↦
        fun x : X ↦ X.evalAt ⊤ x (Opens.mem_top x) f) K := rfl

/-- Pointwise membership characterization of `holomorphicHull`. -/
@[grind =]
theorem mem_holomorphicHull_iff {X : ComplexAnalyticSpace} {K : Set X} {x : X} :
    x ∈ holomorphicHull X K ↔ ∀ f : X.presheaf.obj (op ⊤), ∀ M : ℝ,
      (∀ y ∈ K, ‖X.evalAt ⊤ y (Opens.mem_top y) f‖ ≤ M) →
        ‖X.evalAt ⊤ x (Opens.mem_top x) f‖ ≤ M := by
  simp only [holomorphicHull_def, mem_uniformHolomorphicHull_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- Every subset `K ⊆ X` is contained in its holomorphic hull. -/
theorem subset_holomorphicHull (X : ComplexAnalyticSpace) (K : Set X) :
    K ⊆ holomorphicHull X K := subset_uniformHolomorphicHull _ K

/-- The holomorphic hull is monotone under set inclusion. -/
theorem holomorphicHull_mono (X : ComplexAnalyticSpace) {K₁ K₂ : Set X} (hK : K₁ ⊆ K₂) :
    holomorphicHull X K₁ ⊆ holomorphicHull X K₂ := uniformHolomorphicHull_mono hK

/-- Taking the holomorphic hull is idempotent. -/
theorem holomorphicHull_idem (X : ComplexAnalyticSpace) (K : Set X) :
    holomorphicHull X (holomorphicHull X K) = holomorphicHull X K :=
  uniformHolomorphicHull_idem _ K

/-- Evaluation `x ↦ X.evalAt ⊤ x _ f` of any global holomorphic section `f ∈ Γ(X, 𝒪_X)` is
continuous on `X`. -/
theorem continuous_evalAt_top (X : ComplexAnalyticSpace) (f : X.presheaf.obj (op ⊤)) :
    Continuous (fun x : X ↦ X.evalAt ⊤ x (Opens.mem_top x) f) := by
  classical
  rw [continuous_iff_continuousAt]; intro x
  obtain ⟨U, hxU, n, M, e, he⟩ :=
    (LocallyRingedSpace.isComplexAnalytic_iff _ _).mp X.isComplexAnalytic x
  let jLRS := X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
  let XR : ComplexAnalyticSpace := ⟨_, jLRS ≫ X.toSpecComplex, M.isComplexAnalytic.of_iso e he⟩
  let j : XR ⟶ X := ⟨jLRS, rfl⟩; let eAn : XR ≅ M.toComplexAnalyticSpace := isoOfLRSIso e he
  let ιM : M.toComplexAnalyticSpace ⟶ ofManifold (Fin n → ℂ) M.domain := ⟨M.ambientι, rfl⟩
  let m₀ : M.toComplexAnalyticSpace := eAn.hom.toLRSHom.base ⟨x, hxU⟩
  let s₀ := eAn.inv.toLRSHom.c.app (op ⊤) (j.toLRSHom.c.app (op ⊤) f)
  obtain ⟨gGerm, hgGerm⟩ := (M.ambientι_def ▸ M.idealSheaf.surjective_subspaceι_stalkMap m₀)
    (M.toLocallyRingedSpace.presheaf.germ ⊤ m₀ (Opens.mem_top m₀) s₀)
  obtain ⟨W, hm₀W, g, hg⟩ := TopCat.Presheaf.exists_germ_eq M.ambientSpace.presheaf gGerm
  have hgermEq : M.toLocallyRingedSpace.presheaf.germ ((Opens.map M.ambientι.base).obj W) m₀
      hm₀W (M.ambientι.c.app (op W) g) =
      M.toLocallyRingedSpace.presheaf.germ ⊤ m₀ (Opens.mem_top m₀) s₀ := by
    rw [← LocallyRingedSpace.stalkMap_germ_apply M.ambientι W m₀ hm₀W g, hg, hgGerm]
  obtain ⟨V, hm₀V, iW, iT, hresEq⟩ :=
    TopCat.Presheaf.germ_eq M.toLocallyRingedSpace.presheaf m₀ hm₀W (Opens.mem_top m₀) _ _ hgermEq
  let V_XR := (Opens.map eAn.hom.toLRSHom.base).obj V
  let VX : Opens X.carrier :=
    ⟨Subtype.val '' (V_XR : Set XR), U.isOpen.isOpenMap_subtype_val _ V_XR.isOpen⟩
  have hVX_le_U : VX ≤ U := Subtype.coe_image_subset _ _
  let φ : VX → W := fun z ↦ ⟨M.ambientι.base (eAn.hom.toLRSHom.base ⟨z.1, hVX_le_U z.2⟩),
    let ⟨y, hy, hyz⟩ := z.2
    iW.le ((show (⟨z.1, hVX_le_U z.2⟩ : XR) = y from Subtype.ext hyz.symm) ▸ hy)⟩
  have hφCont : Continuous φ := (M.ambientι.base.hom.continuous.comp
    (eAn.hom.toLRSHom.base.hom.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hCont : ContinuousOn (fun y : X ↦ X.evalAt ⊤ y (Opens.mem_top y) f) VX := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (VX : Set X).domRestrict (fun y : X ↦ X.evalAt ⊤ y (Opens.mem_top y) f) =
        fun z : VX ↦ g (φ z) := by
      ext z; let yU : XR := ⟨z.1, hVX_le_U z.2⟩
      have hmV : eAn.hom.toLRSHom.base yU ∈ V :=
        let ⟨w, hw, hwy⟩ := z.2; (show yU = w from Subtype.ext hwy.symm) ▸ hw
      have hb : eAn.hom.toLRSHom.c.app (op ⊤) s₀ = j.toLRSHom.c.app (op ⊤) f := by
        change (eAn.hom ≫ eAn.inv).toLRSHom.c.app (op ⊤) _ = _; rw [eAn.hom_inv_id]; rfl
      have hs₀_ev : M.toComplexAnalyticSpace.evalAt ⊤ (eAn.hom.toLRSHom.base yU)
          (Opens.mem_top _) s₀ = X.evalAt ⊤ z.1 (Opens.mem_top z.1) f :=
        (evalAt_c_app eAn.hom ⊤ yU (Opens.mem_top _) s₀).symm.trans <|
          (congrArg (XR.evalAt ⊤ yU (Opens.mem_top yU)) hb).trans
            (evalAt_c_app j ⊤ yU (Opens.mem_top z.1) f)
      change X.evalAt ⊤ z.1 (Opens.mem_top z.1) f = g (φ z)
      rw [← evalAt_ofManifold (Fin n → ℂ) M.domain W _ (φ z).2 g,
        ← evalAt_c_app ιM W (eAn.hom.toLRSHom.base yU) (iW.le hmV) g,
        ← evalAt_res M.toComplexAnalyticSpace iW _ hmV (M.ambientι.c.app (op W) g),
        show M.toComplexAnalyticSpace.presheaf.map iW.op (M.ambientι.c.app (op W) g) =
          M.toComplexAnalyticSpace.presheaf.map iT.op s₀ from hresEq,
        evalAt_res M.toComplexAnalyticSpace iT _ hmV s₀, hs₀_ev]
    exact hEq ▸ (mdifferentiable_section_holomorphicLocallyRingedSpace W g).continuous.comp hφCont
  exact hCont.continuousAt (VX.isOpen.mem_nhds ⟨⟨x, hxU⟩, hm₀V, rfl⟩)

/-- The holomorphic hull `holomorphicHull X K` is closed for every `K : Set X`. -/
theorem isClosed_holomorphicHull (X : ComplexAnalyticSpace) (K : Set X) :
    IsClosed (holomorphicHull X K) :=
  isClosed_uniformHolomorphicHull (by rintro _ ⟨f, rfl⟩; exact continuous_evalAt_top X f) K

/-- A complex analytic space `X` is **Stein** if it is Hausdorff and second countable,
holomorphically convex (`holomorphicHull X K` is compact for every compact `K ⊆ X`), and its
global holomorphic sections `Γ(X, 𝒪_X)` separate points of `X`. -/
class IsSteinSpace (X : ComplexAnalyticSpace) : Prop where
  /-- A Stein complex analytic space is Hausdorff. -/
  t2 : T2Space X.carrier
  /-- A Stein complex analytic space has a second-countable topology. -/
  secondCountable : SecondCountableTopology X.carrier
  /-- Holomorphic convexity: the holomorphic hull of every compact subset is compact. -/
  holomorphicallyConvex : ∀ K : Set X, IsCompact K → IsCompact (holomorphicHull X K)
  /-- Global holomorphic sections separate distinct points of `X`. -/
  separatesPoints : ∀ ⦃x y : X⦄, x ≠ y → ∃ f : X.presheaf.obj (op ⊤),
    X.evalAt ⊤ x (Opens.mem_top x) f ≠ X.evalAt ⊤ y (Opens.mem_top y) f

/-- Definitional unfolding of `IsSteinSpace`. -/
theorem isSteinSpace_def (X : ComplexAnalyticSpace) :
    IsSteinSpace X ↔ T2Space X.carrier ∧ SecondCountableTopology X.carrier ∧
      (∀ K : Set X, IsCompact K → IsCompact (holomorphicHull X K)) ∧
      (∀ ⦃x y : X⦄, x ≠ y → ∃ f : X.presheaf.obj (op ⊤),
        X.evalAt ⊤ x (Opens.mem_top x) f ≠ X.evalAt ⊤ y (Opens.mem_top y) f) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `IsSteinSpace` in terms of its four defining axioms. -/
@[grind =]
theorem isSteinSpace_iff (X : ComplexAnalyticSpace) :
    IsSteinSpace X ↔ T2Space X.carrier ∧ SecondCountableTopology X.carrier ∧
      (∀ K : Set X, IsCompact K → IsCompact (holomorphicHull X K)) ∧
      (∀ ⦃x y : X⦄, x ≠ y → ∃ f : X.presheaf.obj (op ⊤),
        X.evalAt ⊤ x (Opens.mem_top x) f ≠ X.evalAt ⊤ y (Opens.mem_top y) f) :=
  isSteinSpace_def X

private def homeomorphOfIso {X Y : ComplexAnalyticSpace} (e : X ≅ Y) : X ≃ₜ Y where
  toFun := e.hom.toLRSHom.base; invFun := e.inv.toLRSHom.base
  left_inv x := congrArg (fun φ : X ⟶ X ↦ φ.toLRSHom.base x) e.hom_inv_id
  right_inv y := congrArg (fun φ : Y ⟶ Y ↦ φ.toLRSHom.base y) e.inv_hom_id
  continuous_toFun := e.hom.toLRSHom.base.hom.continuous
  continuous_invFun := e.inv.toLRSHom.base.hom.continuous

private theorem isSteinSpace_of_closedEmbedding {Y X : ComplexAnalyticSpace} [hX : IsSteinSpace X]
    (ι : Y ⟶ X) (hcl : Topology.IsClosedEmbedding ι.toLRSHom.base) : IsSteinSpace Y := by
  have _ := hX.t2; have _ := hX.secondCountable
  have hev (w : Y) (s : X.presheaf.obj (op ⊤)) :
      Y.evalAt ⊤ w (Opens.mem_top w) (ι.toLRSHom.c.app (op ⊤) s) =
        X.evalAt ⊤ (ι.toLRSHom.base w) (Opens.mem_top _) s :=
    evalAt_c_app ι ⊤ w (Opens.mem_top _) s
  refine ⟨hcl.isEmbedding.t2Space, hcl.isEmbedding.secondCountableTopology, fun K hK ↦ ?_,
    fun x y hxy ↦ ?_⟩
  · refine (hcl.isProperMap.isCompact_preimage (hX.holomorphicallyConvex _
      (hK.image ι.toLRSHom.base.hom.continuous))).of_isClosed_subset
      (isClosed_holomorphicHull Y K) fun z hz ↦ ?_
    rw [Set.mem_preimage, mem_holomorphicHull_iff]; intro g M hM; rw [← hev z g]
    exact mem_holomorphicHull_iff.mp hz (ι.toLRSHom.c.app (op ⊤) g) M fun w hw ↦ by
      rw [hev w g]; exact hM _ ⟨w, hw, rfl⟩
  · obtain ⟨g, hg⟩ := hX.separatesPoints (hcl.injective.ne hxy)
    exact ⟨ι.toLRSHom.c.app (op ⊤) g, fun heq ↦ hg <| by rwa [← hev x g, ← hev y g]⟩

/-- Being a Stein complex analytic space is invariant under isomorphism. -/
theorem IsSteinSpace.of_iso {X Y : ComplexAnalyticSpace} (e : X ≅ Y) [hY : IsSteinSpace Y] :
    IsSteinSpace X :=
  isSteinSpace_of_closedEmbedding e.hom (homeomorphOfIso e).isClosedEmbedding

/-- Isomorphic complex analytic spaces are simultaneously Stein. -/
theorem isSteinSpace_iff_of_iso {X Y : ComplexAnalyticSpace} (e : X ≅ Y) :
    IsSteinSpace X ↔ IsSteinSpace Y :=
  ⟨fun h ↦ @IsSteinSpace.of_iso Y X e.symm h, fun h ↦ @IsSteinSpace.of_iso X Y e h⟩

private lemma holomorphicHull_ofManifold_eq (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] (K : Set (ofManifold E M)) :
    holomorphicHull (ofManifold E M) K =
      uniformHolomorphicHull (globalHolomorphicFunctions E M) K := by
  have hrange : Set.range (fun s : (ofManifold E M).presheaf.obj (op ⊤) ↦
      fun x : ofManifold E M ↦ (ofManifold E M).evalAt ⊤ x (Opens.mem_top x) s) =
      globalHolomorphicFunctions E M := by
    ext f; simp only [Set.mem_range, mem_globalHolomorphicFunctions_iff_exists_section]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, fun x ↦ hs ▸ (evalAt_ofManifold E M ⊤ x (Opens.mem_top x) s).symm⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, funext fun x ↦
        (evalAt_ofManifold E M ⊤ x (Opens.mem_top x) s).trans (hs x)⟩⟩
  rw [holomorphicHull_def, hrange]

/-- A boundaryless finite-dimensional complex manifold `ofManifold E M` is a Stein complex
analytic space if and only if it is Hausdorff, second countable, holomorphically convex for
`globalHolomorphicFunctions E M`, and point-separated by global holomorphic functions. -/
theorem isSteinSpace_ofManifold_iff (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] :
    IsSteinSpace (ofManifold E M) ↔ T2Space M ∧ SecondCountableTopology M ∧
      (∀ K : Set M, IsCompact K →
        IsCompact (uniformHolomorphicHull (globalHolomorphicFunctions E M) K)) ∧
      (globalHolomorphicFunctions E M).SeparatesPoints := by
  rw [isSteinSpace_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun K _ ↦ by rw [holomorphicHull_ofManifold_eq]) ⟨?_, ?_⟩
  · intro hsep x y hxy; obtain ⟨s, hs⟩ := hsep hxy
    exact ⟨fun z ↦ s ⟨z, trivial⟩,
      (mem_globalHolomorphicFunctions_iff_exists_section (E := E) (M := M)).mpr ⟨s, fun _ ↦ rfl⟩,
      fun h ↦ hs <| by simpa only [evalAt_ofManifold] using h⟩
  · intro hsep x y hxy; obtain ⟨f, hf, hfxy⟩ := hsep hxy
    obtain ⟨s, hs⟩ := (mem_globalHolomorphicFunctions_iff_exists_section (E := E) (M := M)).mp hf
    exact ⟨s, fun heq ↦ hfxy <| by
      simp only [evalAt_ofManifold] at heq; rw [← hs x, ← hs y]; exact heq⟩

/-- Every Stein complex manifold (`IsSteinManifold E M`) yields a Stein complex analytic space
`ofManifold E M`. -/
theorem isSteinSpace_of_isSteinManifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [hM : IsSteinManifold E M] : IsSteinSpace (ofManifold E M) :=
  (isSteinSpace_ofManifold_iff E M).mpr
    ⟨hM.t2, hM.secondCountable, hM.isCompact_uniformHolomorphicHull, hM.separatesPoints⟩

/-- Complex affine space `ℂⁿ` (`ofManifold (Fin n → ℂ) (Fin n → ℂ)`) is a Stein space. -/
instance isSteinSpace_ofManifold_pi_complex (n : ℕ) :
    IsSteinSpace (ofManifold (Fin n → ℂ) (Fin n → ℂ)) :=
  let _ := isSteinManifold_pi_complex n; isSteinSpace_of_isSteinManifold (Fin n → ℂ) (Fin n → ℂ)

/-- Every open polydisc `Metric.ball z₀ r` (`0 < r`) in `ℂⁿ` is a Stein space. -/
theorem isSteinSpace_ofManifold_openBall_pi_complex (n : ℕ) (z₀ : Fin n → ℂ) {r : ℝ}
    (hr : 0 < r) :
    IsSteinSpace
      (ofManifold (Fin n → ℂ) (⟨Metric.ball z₀ r, Metric.isOpen_ball⟩ : Opens (Fin n → ℂ))) :=
  let _ := isSteinManifold_openBall_pi_complex n z₀ hr; isSteinSpace_of_isSteinManifold _ _

/-- Every closed analytic subspace of a Stein complex analytic space is Stein. -/
theorem IsSteinSpace.closedSubspace {X : ComplexAnalyticSpace} [hX : IsSteinSpace X]
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) : IsSteinSpace (X.closedSubspace I hI) :=
  isSteinSpace_of_closedEmbedding (X.closedSubspaceι I hI)
    (X.isClosedEmbedding_closedSubspaceι_base I hI)

/-- Any local analytic model space `M : LocalModelSpace n` whose ambient domain `M.domain` is
Stein yields a Stein complex analytic space `M.toComplexAnalyticSpace`. -/
theorem LocalModelSpace.isSteinSpace_of_domain {n : ℕ} (M : LocalModelSpace n)
    (hD : IsSteinSpace (ofManifold (Fin n → ℂ) M.domain)) :
    IsSteinSpace M.toComplexAnalyticSpace :=
  let ιM : M.toComplexAnalyticSpace ⟶ ofManifold (Fin n → ℂ) M.domain := ⟨M.ambientι, rfl⟩
  @isSteinSpace_of_closedEmbedding _ _ hD ιM M.idealSheaf.isClosedEmbedding_subspaceι_base

/-- The one-point complex analytic space `specComplexAnalytic` is Stein. -/
instance isSteinSpace_specComplexAnalytic : IsSteinSpace specComplexAnalytic :=
  isSteinSpace_ofManifold_pi_complex 0

private lemma locallyRingedSpaceMap_eq_id {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → M}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) (h : f = id) :
    ChartedSpace.locallyRingedSpaceMap f hf = 𝟙 (holomorphicLocallyRingedSpace E M) := by
  subst h; exact ChartedSpace.locallyRingedSpace_id 𝓘(ℂ, E) M

private theorem isSteinSpace_ofManifold_opens_top (n : ℕ) :
    IsSteinSpace (ofManifold (Fin n → ℂ) (⊤ : Opens (Fin n → ℂ))) :=
  let E := Fin n → ℂ
  let hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : (⊤ : Opens E) → E) := contMDiff_subtype_val
  let hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : E ↦ (⟨x, trivial⟩ : (⊤ : Opens E))) :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens E) _).mp contMDiff_id
  IsSteinSpace.of_iso (Y := ofManifold (Fin n → ℂ) (Fin n → ℂ)) <| isoOfLRSIso
    { hom := ChartedSpace.locallyRingedSpaceMap _ hf
      inv := ChartedSpace.locallyRingedSpaceMap _ hg
      hom_inv_id := (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ, E) hf hg).symm.trans
        (locallyRingedSpaceMap_eq_id _ rfl)
      inv_hom_id := (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ, E) hg hf).symm.trans
        (locallyRingedSpaceMap_eq_id _ rfl) }
    (locallyRingedSpaceMap_comp_holomorphicToSpecComplex _ hf)

/-- Every polynomial local model `LocalModelSpace.ofMvPolynomials P` is a Stein complex analytic
space. -/
theorem isSteinSpace_ofMvPolynomials {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) :
    IsSteinSpace (LocalModelSpace.ofMvPolynomials P).toComplexAnalyticSpace :=
  LocalModelSpace.isSteinSpace_of_domain _ (isSteinSpace_ofManifold_opens_top n)

/-- The non-reduced fat point `LocalModelSpace.fatPoint` is a Stein complex analytic space. -/
instance isSteinSpace_fatPoint : IsSteinSpace LocalModelSpace.fatPoint.toComplexAnalyticSpace :=
  LocalModelSpace.isSteinSpace_of_domain _ (isSteinSpace_ofManifold_opens_top 1)

/-- The singular plane node `LocalModelSpace.planeNode` (`V(xy) ⊂ ℂ²`) is a Stein complex
analytic space. -/
instance isSteinSpace_planeNode : IsSteinSpace LocalModelSpace.planeNode.toComplexAnalyticSpace :=
  LocalModelSpace.isSteinSpace_of_domain _ (isSteinSpace_ofManifold_opens_top 2)

/-- If `X` has at least two distinct points and every global holomorphic section evaluates
identically at all points, then `X` is not a Stein space. -/
theorem not_isSteinSpace_of_const_globalSections (X : ComplexAnalyticSpace) [Nontrivial X.carrier]
    (hconst : ∀ (f : X.presheaf.obj (op ⊤)) (x y : X),
      X.evalAt ⊤ x (Opens.mem_top x) f = X.evalAt ⊤ y (Opens.mem_top y) f) :
    ¬ IsSteinSpace X := fun hStein ↦
  let ⟨x, y, hxy⟩ := exists_pair_ne X.carrier
  let ⟨f, hf⟩ := hStein.separatesPoints hxy; hf (hconst f x y)

/-- No nontrivial compact preconnected boundaryless complex manifold is Stein: global holomorphic
sections are constant by the maximum modulus principle, violating point separation. -/
theorem not_isSteinSpace_of_compact_manifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [CompactSpace M] [PreconnectedSpace M] [Nontrivial M] : ¬ IsSteinSpace (ofManifold E M) := by
  have _ : Nontrivial (ofManifold E M).carrier := ‹Nontrivial M›
  refine not_isSteinSpace_of_const_globalSections (ofManifold E M) fun f x y ↦ ?_
  have hmd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : M ↦ f ⟨z, trivial⟩) :=
    (mem_globalHolomorphicFunctions_iff_exists_section (E := E) (M := M)).mpr ⟨f, fun _ ↦ rfl⟩
  have _ : ConnectedSpace M := ⟨inferInstance⟩
  simpa only [evalAt_ofManifold] using eq_const_of_mdifferentiable_of_compactSpace hmd x y

/-- The complex projective line `ℂℙ¹` (`ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))`) is not a
Stein space. -/
theorem not_isSteinSpace_projectiveLine :
    ¬ IsSteinSpace (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) :=
  not_isSteinSpace_of_compact_manifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))

private lemma mfderiv_opens_subtypeVal_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (U : Opens E) (x : U) :
    Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) x) := by
  have hf' : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) x
      (((tangentSpaceCastModel 𝓘(ℂ, E) x.1).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) x.1) ∘L
        (tangentSpaceCastModel 𝓘(ℂ, E) x : TangentSpace 𝓘(ℂ, E) x →L[ℂ] E)) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have hlin : ((tangentSpaceCastModel 𝓘(ℂ, E) x.1 : TangentSpace 𝓘(ℂ, E) x.1 →L[ℂ] E) ∘L
        (((tangentSpaceCastModel 𝓘(ℂ, E) x.1).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) x.1) ∘L
          (tangentSpaceCastModel 𝓘(ℂ, E) x : TangentSpace 𝓘(ℂ, E) x →L[ℂ] E)) ∘L
        ((tangentSpaceCastModel 𝓘(ℂ, E) x).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) x)) =
        ContinuousLinearMap.id ℂ E := by ext v; simp
    rw [hlin, modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ]
    have h2 : extChartAt 𝓘(ℂ, E) x x = chartAt E x.1 x.1 := by simp [extChartAt, Opens.chartAt_eq]
    exact (hasFDerivAt_id _).congr_of_eventuallyEq <|
      h2 ▸ (Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) U (x := x)).symm.trans
        (Filter.EventuallyEq.of_eq (funext fun y ↦ by rw [chartAt_self_eq]; rfl))
  rw [hf'.mfderiv]
  exact (tangentSpaceCastModel 𝓘(ℂ, E) x.1).symm.injective.comp
    (tangentSpaceCastModel 𝓘(ℂ, E) x).injective

/-- The punctured plane `ℂ² \ {0}` (`ofManifold (Fin 2 → ℂ) puncturedComplexPlane2`) is not a
Stein space (Hartogs / Kontinuitätssatz obstruction). -/
theorem not_isSteinSpace_puncturedComplexPlane2 :
    ¬ IsSteinSpace (ofManifold (Fin 2 → ℂ) puncturedComplexPlane2) := by
  intro hStein
  have hm := (isSteinSpace_ofManifold_iff (Fin 2 → ℂ) puncturedComplexPlane2).mp hStein
  exact not_isSteinManifold_puncturedComplexPlane2
    ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
      fun x ↦ ⟨2, Subtype.val, (contMDiff_subtype_val (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero,
        mfderiv_opens_subtypeVal_injective puncturedComplexPlane2 x⟩⟩

end SteinSpace

/-! ### 2. Cartan's Theorems A and B, Base Cases, and `ℂℙ¹` Sharpness -/

section CartanBaseCases

private lemma epi_of_iso_equiv_aux {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) (G : B ⥤ A) (eFG : F ⋙ G ≅ 𝟭 A) (eGF : G ⋙ F ≅ 𝟭 B)
    {X Y : B} (φ : X ⟶ Y) [Epi φ] : Epi (G.map φ) := ⟨fun {Z} u v huv ↦ by
  have h1 : F.map (G.map φ) ≫ F.map u = F.map (G.map φ) ≫ F.map v := by
    simpa only [Functor.map_comp] using congrArg F.map huv
  have hnat : φ ≫ eGF.inv.app Y = eGF.inv.app X ≫ F.map (G.map φ) := eGF.inv.naturality φ
  have h2 : φ ≫ (eGF.inv.app Y ≫ F.map u) = φ ≫ (eGF.inv.app Y ≫ F.map v) := by
    rw [← Category.assoc, hnat, Category.assoc, h1, ← Category.assoc, ← hnat, Category.assoc]
  have h4 := congrArg G.map ((cancel_epi (eGF.inv.app Y)).mp ((cancel_epi φ).mp h2))
  simp only [Functor.comp_obj] at h4; rw [← cancel_epi (eFG.hom.app (G.obj Y))]
  exact (eFG.hom.naturality u).symm.trans
    ((congrArg (· ≫ eFG.hom.app Z) h4).trans (eFG.hom.naturality v))⟩

/-- Unconditional base case of Cartan's Theorem A under standard Lean axioms: on any complex
analytic space `X` with at most one point (`[Subsingleton X.carrier]`), every coherent
`𝒪_X`-module is generated by finitely many global sections at every stalk. -/
theorem cartan_theorem_a_subsingleton (X : ComplexAnalyticSpace) [Subsingleton X.carrier]
    (ℱ : X.toLocallyRingedSpace.Modules)
    [hℱ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ] :
    ∀ x : X, ∃ (k : ℕ)
      (φ : SheafOfModules.free (R := X.toLocallyRingedSpace.ringCatSheaf) (Fin k) ⟶ ℱ),
      Function.Surjective (LocallyRingedSpace.moduleStalkMap φ x) := by
  intro x; obtain ⟨σ, hσ⟩ := hℱ.toIsFiniteType.exists_localGeneratorsData
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff X.carrier σ.X).mp σ.coversTop).exists_mem x
  let U : Opens X.carrier := σ.X i
  have hUtop : U = ⊤ :=
    Opens.ext <| Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z x ▸ hxi
  let G := σ.generators i; have _ : Finite G.I := (hσ.isFiniteType i).finite
  let _ : Fintype G.I := Fintype.ofFinite G.I
  let eFin : Fin (Fintype.card G.I) ≃ G.I := (Fintype.equivFin G.I).symm
  let Z := X.toLocallyRingedSpace; let j := Z.ofRestrict U.isOpenEmbedding
  have _ : Epi j.base := (TopCat.epi_iff_surjective j.base).mpr fun z ↦ ⟨⟨z, hUtop ▸ trivial⟩, rfl⟩
  have _ : IsIso j := LocallyRingedSpace.IsOpenImmersion.to_iso j
  have hEpiOver : Epi ((LocallyRingedSpace.Modules.overEquiv Z U).functor.map G.π) :=
    @Functor.PreservesEpimorphisms.preserves _ _ _ _ _
      (Functor.preservesEpimorphisms_of_adjunction
        (LocallyRingedSpace.Modules.overEquiv Z U).toAdjunction) _ _ G.π G.epi
  let φU : SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) G.I ⟶
      ℱ.restrict j :=
    (LocallyRingedSpace.Modules.overEquivFunctorObjFreeIso Z U G.I).inv ≫
      (LocallyRingedSpace.Modules.overEquiv Z U).functor.map G.π ≫
      (LocallyRingedSpace.Modules.overFunctorEquiv Z U).hom.app ℱ
  have hIso3 : IsIso ((LocallyRingedSpace.Modules.overFunctorEquiv Z U).hom.app ℱ) :=
    ⟨⟨(LocallyRingedSpace.Modules.overFunctorEquiv Z U).inv.app ℱ,
      NatTrans.congr_app (LocallyRingedSpace.Modules.overFunctorEquiv Z U).hom_inv_id ℱ,
      NatTrans.congr_app (LocallyRingedSpace.Modules.overFunctorEquiv Z U).inv_hom_id ℱ⟩⟩
  have hEpiφU : Epi φU := @epi_comp _ _ _ _ _ _ (IsIso.epi_of_iso _) _
    (@epi_comp _ _ _ _ _ _ hEpiOver _ (@IsIso.epi_of_iso _ _ _ _ _ hIso3))
  let F := LocallyRingedSpace.Modules.restrictFunctor j
  let Rinv := LocallyRingedSpace.Modules.restrictFunctor (inv j)
  have eFG : F ⋙ Rinv ≅ 𝟭 Z.Modules :=
    (LocallyRingedSpace.Modules.restrictFunctorComp (inv j) j).symm ≪≫
      LocallyRingedSpace.Modules.restrictFunctorCongr (IsIso.inv_hom_id j) ≪≫
      LocallyRingedSpace.Modules.restrictFunctorId Z
  have hEpiRinv : Epi (Rinv.map φU) := @epi_of_iso_equiv_aux _ _ _ _ F Rinv eFG
    (LocallyRingedSpace.Modules.restrictFunctorInvCompHomIso (asIso j)) _ _ φU hEpiφU
  let φ : SheafOfModules.free (R := Z.ringCatSheaf) (Fin (Fintype.card G.I)) ⟶ ℱ :=
    (SheafOfModules.freeEquivIso (R := Z.ringCatSheaf) eFin).hom ≫
      (LocallyRingedSpace.Modules.restrictFreeIso (inv j) G.I).inv ≫ Rinv.map φU ≫ eFG.hom.app ℱ
  have hEpiφ : Epi φ := @epi_comp _ _ _ _ _ _ (IsIso.epi_of_iso _) _
    (@epi_comp _ _ _ _ _ _ (IsIso.epi_of_iso _) _
      (@epi_comp _ _ _ _ _ _ hEpiRinv _ (IsIso.epi_of_iso _)))
  exact ⟨_, φ, @LocallyRingedSpace.surjective_moduleStalkMap_of_epi _ _ _ φ hEpiφ x⟩

/-- Unconditional base case of Cartan's Theorem B under standard Lean axioms: on any complex
analytic space `X` with at most one point (`[Subsingleton X.carrier]`), every `𝒪_X`-module has
vanishing positive sheaf cohomology `H^q(X, ℱ) = 0` (`q > 0`). -/
theorem cartan_theorem_b_subsingleton (X : ComplexAnalyticSpace) [Subsingleton X.carrier]
    (ℱ : X.toLocallyRingedSpace.Modules) (q : ℕ) (hq : 0 < q) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).obj ℱ) q) := by
  let J := Opens.grothendieckTopology X.carrier
  let P : TopCat.Sheaf AddCommGrpCat.{0} X.carrier :=
    (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0, 0} ℤ))
  have hProj : Projective P := Projective.mk fun {E Y} f e he ↦ by
    have hLoc := (TopCat.Sheaf.isLocallySurjective_iff_epi e).mpr he
    rw [TopCat.Presheaf.isLocallySurjective_iff] at hLoc
    have hSurjTop : Function.Surjective (e.hom.app (op (⊤ : Opens X.carrier))) := by
      intro y; by_cases hne : Nonempty X.carrier
      · obtain ⟨x₀⟩ := hne; obtain ⟨V, _, ⟨s, hs⟩, hx₀⟩ := hLoc ⊤ y x₀ (Opens.mem_top x₀)
        have hVtop : V = ⊤ :=
          Opens.ext <| Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z x₀ ▸ hx₀
        subst hVtop
        exact ⟨s, by simpa [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] using hs⟩
      · exact ⟨0, TopCat.Presheaf.section_ext Y ⊤ _ _ fun x _ ↦ absurd ⟨x⟩ hne⟩
    let adj := constantSheafAdj J AddCommGrpCat.{0} Limits.isTerminalTop
    let f₀ := adj.homEquiv _ _ f; obtain ⟨x, hx⟩ := hSurjTop (f₀ (ULift.up 1))
    let f₀' : AddCommGrpCat.of (ULift.{0, 0} ℤ) ⟶ E.obj.obj (op ⊤) :=
      (AddCommGrpCat.uliftZMultiplesAddEquiv (E.obj.obj (op ⊤))).symm x
    have hf₀' : f₀' ≫ e.hom.app (op ⊤) = f₀ :=
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun ⟨n⟩ ↦ by
        have hn : (ULift.up n : ULift.{0, 0} ℤ) = n • ULift.up 1 := by
          change ULift.up n = ULift.up (n • (1 : ℤ)); simp
        change (e.hom.app (op ⊤)) (f₀' (ULift.up n)) = f₀ (ULift.up n)
        rw [hn, map_zsmul, map_zsmul, map_zsmul, show f₀' (ULift.up 1) = x from one_zsmul x, hx]
    refine ⟨(adj.homEquiv _ _).symm f₀', (adj.homEquiv _ _).injective ?_⟩
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]; exact hf₀'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact Abelian.Ext.subsingleton_of_projective P _ n

end CartanBaseCases
section OneDimOkaCoherence

private abbrev holoC := holomorphicLocallyRingedSpace ℂ ℂ

private abbrev holoCRing := (holomorphicLocallyRingedSpace ℂ ℂ).ringCatSheaf

private lemma analyticAt_holomorphic_section (U : Opens ℂ) (s : holoC.presheaf.obj (op U))
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z₀ ∧ ∀ z, ∀ hz : z ∈ U, f z = s ⟨z, hz⟩ := by
  let c : OpenPartialHomeomorph U ℂ := chartAt ℂ (⟨z₀, hz₀⟩ : U)
  have hce : c = (chartAt ℂ z₀).subtypeRestr ⟨⟨z₀, hz₀⟩⟩ := Opens.chartAt_eq
  have hMemT : ∀ z ∈ U, z ∈ c.target := fun z hz ↦ by
    rw [hce]; simpa [chartAt_self_eq] using
      (chartAt ℂ z₀).map_subtype_source (s := U) ⟨⟨z₀, hz₀⟩⟩ (x := ⟨z, hz⟩) (mem_chart_source ℂ z)
  have hcCont := (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (x := (⟨z₀, hz₀⟩ : U)) (n := ω)).contMDiffAt
    (c.open_target.mem_nhds (hMemT z₀ hz₀))
  have hs := (mdifferentiable_section_holomorphicLocallyRingedSpace U s).contMDiff (n := ω)
  refine ⟨fun z ↦ s (c.symm z),
    (contMDiffAt_iff_contDiffAt.mp (hs.contMDiffAt.comp z₀ hcCont)).analyticAt, fun z hz ↦ ?_⟩
  exact congrArg (s : U → ℂ) (Subtype.ext <| by
    change (Subtype.val ∘ c.symm) z = z
    rw [hce, (chartAt ℂ z₀).subtypeRestr_symm_apply ⟨⟨z₀, hz₀⟩⟩ (hce ▸ hMemT z hz),
      chartAt_self_eq]; rfl)

private lemma holomorphic_section_eq_zero_of_eq_zero_ne (W : Opens ℂ) (z₀ : ℂ)
    (s : holoC.presheaf.obj (op W)) (hs : ∀ z, ∀ hz : z ∈ W, z ≠ z₀ → s ⟨z, hz⟩ = 0) :
    s = 0 := by
  refine Subtype.ext <| funext fun ⟨z, hz⟩ ↦ ?_
  change s ⟨z, hz⟩ = (0 : ℂ); by_cases hne : z = z₀
  · subst hne; obtain ⟨f, hfAna, hfs⟩ := analyticAt_holomorphic_section W s z hz
    rw [← hfs z hz]
    have hEv : ∀ᶠ w in 𝓝[≠] z, f w = 0 := by
      filter_upwards [inter_mem_nhdsWithin {z}ᶜ (W.isOpen.mem_nhds hz)] with w hw
      rw [hfs w hw.2]; exact hs w hw.2 hw.1
    exact tendsto_nhds_unique (hfAna.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hEv.mono fun _ h ↦ h.symm))
  · exact hs z hz hne

private lemma coversTop_over_opens (U : Opens ℂ) {ι : Type} (V : ι → Opens ℂ)
    (hVU : ∀ i, V i ≤ U) (hcov : U ≤ ⨆ i, V i) :
    ((Opens.grothendieckTopology ℂ).over U).CoversTop (fun i ↦ Over.mk (homOfLE (hVU i))) := by
  intro X; rw [CategoryTheory.GrothendieckTopology.mem_over_iff]; intro x hx
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov (X.hom.le hx))
  refine ⟨X.left ⊓ V i, homOfLE inf_le_left, ?_, hx, hxi⟩
  rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]; exact ⟨i, ⟨Over.homMk (homOfLE inf_le_right)⟩⟩

section SiteKernelHelpers

variable {C : Type*} [Category C] {J : GrothendieckTopology C}

private noncomputable def overFunctorPreservesKernelIso (R : Sheaf J RingCat.{0}) (V₀ : C)
    {M N : SheafOfModules.{0} R} (φ : M ⟶ N)
    {c : Limits.Fork ((SheafOfModules.overFunctor R V₀).map φ) 0} (hc : Limits.IsLimit c) :
    ((Limits.kernel φ).over V₀) ≅ c.pt :=
  have hLim : IsLimit ((SheafOfModules.overFunctor R V₀).mapCone (Limits.Fork.ofι
      (Limits.kernel.ι φ) ((Limits.kernel.condition φ).trans Limits.comp_zero.symm))) :=
    Limits.isLimitOfReflects (SheafOfModules.forget _) <|
      PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun W ↦
        isLimitOfPreserves (SheafOfModules.forget R ⋙
          PresheafOfModules.evaluation R.obj (op ((Over.forget V₀).obj W.unop)))
          (Limits.kernelIsKernel φ)
  let _ : PreservesLimit (parallelPair φ 0) (SheafOfModules.overFunctor R V₀) :=
    preservesLimit_of_preserves_limit_cone (Limits.kernelIsKernel φ) hLim
  PreservesKernel.iso (SheafOfModules.overFunctor R V₀) φ ≪≫
    (Limits.kernelIsKernel ((SheafOfModules.overFunctor R V₀).map φ)).conePointUniqueUpToIso hc

private lemma cast_eqToHom_val_app_apply {R : Sheaf J RingCat.{0}}
    {M₁ M₂ N₁ N₂ : SheafOfModules.{0} R} (h₁ : M₁ = M₂) (h₂ : N₁ = N₂) (f : M₂ ⟶ N₁) (W : Cᵒᵖ)
    (x : M₁.val.obj W) (y : M₂.val.obj W) (hxy : HEq x y) (z : N₂.val.obj W)
    (hz : HEq (f.val.app W y) z) : ((eqToHom h₁ ≫ f ≫ eqToHom h₂).val.app W) x = z := by
  subst h₁; subst h₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [eq_of_heq hxy]; exact eq_of_heq hz

private lemma free_hom_ext {R : Sheaf J RingCat.{0}} [HasWeakSheafify J AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}] {I : Type} {M : SheafOfModules.{0} R}
    {f g : SheafOfModules.free (R := R) I ⟶ M}
    (h : ∀ i : I, SheafOfModules.ιFree i ≫ f = SheafOfModules.ιFree i ≫ g) : f = g :=
  Limits.Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) f g h

private lemma isFiniteType_free_univ [HasBinaryProducts C] (R : Sheaf J RingCat.{0})
    [HasSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{0}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}] (I : Type) [Finite I] :
    (SheafOfModules.free (R := R) I).IsFiniteType :=
  let _ : (SheafOfModules.free (R := R) I).IsFinitePresentation := inferInstance
  SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _

private lemma unit_end_map_elem {R' : Sheaf J RingCat.{0}}
    (f : SheafOfModules.unit R' ⟶ SheafOfModules.unit R') (W : Cᵒᵖ) (a : R'.obj.obj W) :
    f.val.app W a = a * (show R'.obj.obj W from f.val.app W (1 : R'.obj.obj W)) :=
  (congrArg (f.val.app W).hom (mul_one a).symm).trans ((f.val.app W).hom.map_smul a _)

private noncomputable def unitEndOfSection (R : Sheaf J RingCat.{0}) (V₀ : C)
    (s : R.obj.obj (op V₀)) : SheafOfModules.unit (R.over V₀) ⟶ SheafOfModules.unit (R.over V₀) :=
  (SheafOfModules.unit (R.over V₀)).unitHomEquiv.symm <|
    PresheafOfModules.sectionsMk (R := (R.over V₀).obj)
      (M := (SheafOfModules.unit (R.over V₀)).val)
      (fun W : (Over V₀)ᵒᵖ ↦ R.obj.map W.unop.hom.op s) fun {W₁ W₂ : (Over V₀)ᵒᵖ} f ↦ by
        change R.obj.map f.unop.left.op (R.obj.map W₁.unop.hom.op s) = R.obj.map W₂.unop.hom.op s
        rw [← Functor.map_comp_apply, ← op_comp, Over.w f.unop]

private lemma unitEndOfSection_app_one (R : Sheaf J RingCat.{0}) (V₀ : C) (s : R.obj.obj (op V₀))
    (W : (Over V₀)ᵒᵖ) :
    ((unitEndOfSection R V₀ s).val.app W) (1 : (R.over V₀).obj.obj W) =
      R.obj.map W.unop.hom.op s :=
  (TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (R := R.over V₀) _ W _).trans
    (one_smul ((R.over V₀).obj.obj W) _)

private noncomputable def iso_over_kernel_of_retract [HasBinaryProducts C] {R : Sheaf J RingCat.{0}}
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}] (V₀ : C)
    [HasWeakSheafify (J.over V₀) AddCommGrpCat.{0}]
    [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{0}]
    {I J₀ : Type} (φ : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R)
    (ψ : SheafOfModules.free (R := R.over V₀) I ⟶ SheafOfModules.unit (R.over V₀))
    (hψ : ψ = (SheafOfModules.overFreeIso V₀ I).inv ≫
      (SheafOfModules.overFunctor R V₀).map φ ≫ eqToHom (SheafOfModules.over_unit V₀))
    (ιK p_ret : _) (hιK_ψ : (ιK : SheafOfModules.free (R := R.over V₀) J₀ ⟶ _) ≫ ψ = 0)
    (hιKp : ιK ≫ (p_ret : SheafOfModules.free (R := R.over V₀) I ⟶ _) = 𝟙 _)
    (hpιK_eval : ∀ (W : (Over V₀)ᵒᵖ) (s : (SheafOfModules.free (R := R.over V₀) I).val.obj W),
      ψ.val.app W s = 0 → ιK.val.app W (p_ret.val.app W s) = s) :
    (Limits.kernel φ).over V₀ ≅ SheafOfModules.free (R := R.over V₀) J₀ := by
  let κMap := ιK ≫ (SheafOfModules.overFreeIso V₀ I).inv
  have hκMap : κMap ≫ (SheafOfModules.overFunctor R V₀).map φ = 0 := by
    have hψc : ψ ≫ eqToHom (SheafOfModules.over_unit V₀).symm =
        (SheafOfModules.overFreeIso V₀ I).inv ≫ (SheafOfModules.overFunctor R V₀).map φ := by
      subst hψ; rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [Category.assoc, ← hψc, ← Category.assoc, hιK_ψ, Limits.zero_comp]
  refine overFunctorPreservesKernelIso R V₀ φ (Limits.Fork.IsLimit.mk
    (Limits.Fork.ofι κMap (hκMap.trans Limits.comp_zero.symm))
    (fun s ↦ Limits.Fork.ι s ≫ (SheafOfModules.overFreeIso V₀ I).hom ≫ p_ret)
    (fun s ↦ ?_) (fun s m hm ↦ ?_))
  · apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W; ext t
    have hψ0 : (Limits.Fork.ι s ≫ (SheafOfModules.overFreeIso V₀ I).hom) ≫ ψ = 0 := by
      rw [Category.assoc, hψ, Iso.hom_inv_id_assoc, ← Category.assoc, Limits.Fork.condition s,
        Limits.comp_zero, Limits.zero_comp]
    let u := ((Limits.Fork.ι s ≫ (SheafOfModules.overFreeIso V₀ I).hom).val.app W) t
    have hs0 : ψ.val.app W u = 0 :=
      (congrArg (fun α : s.pt ⟶ SheafOfModules.unit (R.over V₀) ↦ α.val.app W t) hψ0).trans rfl
    change ((SheafOfModules.overFreeIso V₀ I).inv.val.app W)
      (ιK.val.app W (p_ret.val.app W u)) = (s.ι.val.app W) t
    rw [hpιK_eval W u hs0]
    change (((SheafOfModules.overFreeIso V₀ I).hom ≫
      (SheafOfModules.overFreeIso V₀ I).inv).val.app W) ((s.ι.val.app W) t) = _
    rw [Iso.hom_inv_id]; rfl
  · change m ≫ κMap = s.ι at hm
    have hinv : κMap ≫ ((SheafOfModules.overFreeIso V₀ I).hom ≫ p_ret) = 𝟙 _ := by
      dsimp only [κMap]; rw [Category.assoc, Iso.inv_hom_id_assoc, hιKp]
    calc m = m ≫ 𝟙 _ := (Category.comp_id m).symm
      _ = m ≫ κMap ≫ (SheafOfModules.overFreeIso V₀ I).hom ≫ p_ret := congrArg (m ≫ ·) hinv.symm
      _ = s.ι ≫ (SheafOfModules.overFreeIso V₀ I).hom ≫ p_ret := by rw [← Category.assoc, hm]

section OverKernelFactorization

variable [HasFiniteLimits C] (R : Sheaf J RingCat.{0}) [HasSheafify J AddCommGrpCat.{0}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{0}] (V₀ : C)
  [HasSheafify (J.over V₀) AddCommGrpCat.{0}]
  [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [∀ X : Over V₀, HasSheafify ((J.over V₀).over X) AddCommGrpCat.{0}]
  [∀ X : Over V₀, ((J.over V₀).over X).WEqualsLocallyBijective AddCommGrpCat.{0}]

private lemma isFiniteType_over_kernel_of_factorization {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R)
    (ψ : SheafOfModules.free (R := R.over V₀) I ⟶ SheafOfModules.unit (R.over V₀))
    (hψ : ψ = (SheafOfModules.overFreeIso V₀ I).inv ≫
      (SheafOfModules.overFunctor R V₀).map φ ≫ eqToHom (SheafOfModules.over_unit V₀))
    (i₀ : I) (qMult : I → (SheafOfModules.unit (R.over V₀) ⟶ SheafOfModules.unit (R.over V₀)))
    (hq₀ : qMult i₀ = 𝟙 _)
    (hfact : ∀ i, SheafOfModules.ιFree i ≫ ψ = qMult i ≫ SheafOfModules.ιFree i₀ ≫ ψ)
    (hinj : ∀ (W : (Over V₀)ᵒᵖ) (r : (SheafOfModules.unit (R.over V₀)).val.obj W),
      ((SheafOfModules.ιFree i₀ ≫ ψ).val.app W) r = 0 → r = 0) :
    ((Limits.kernel φ).over V₀).IsFiniteType := by
  classical
  let J₀ : Type := { j : I // j ≠ i₀ }
  let π₀ : SheafOfModules.free (R := R.over V₀) I ⟶ SheafOfModules.unit (R.over V₀) :=
    Limits.Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := R.over V₀) I) qMult
  have hπ₀_comp (i : I) : SheafOfModules.ιFree i ≫ π₀ = qMult i :=
    Limits.Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := R.over V₀) I) qMult i
  have hπ₀_ψ : π₀ ≫ SheafOfModules.ιFree i₀ ≫ ψ = ψ :=
    free_hom_ext fun i ↦ by rw [← Category.assoc, hπ₀_comp, ← hfact i]
  let ιK : SheafOfModules.free (R := R.over V₀) J₀ ⟶ SheafOfModules.free (R := R.over V₀) I :=
    Limits.Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := R.over V₀) J₀)
      fun j ↦ SheafOfModules.ιFree j.1 - qMult j.1 ≫ SheafOfModules.ιFree i₀
  have hιK_comp (j : J₀) : SheafOfModules.ιFree j ≫ ιK =
      SheafOfModules.ιFree j.1 - qMult j.1 ≫ SheafOfModules.ιFree i₀ :=
    Limits.Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := R.over V₀) J₀) _ j
  have hιK_ψ : ιK ≫ ψ = 0 := free_hom_ext fun j ↦ by
    rw [Limits.comp_zero, ← Category.assoc, hιK_comp, Preadditive.sub_comp, Category.assoc,
      hfact j.1, sub_self]
  let p : SheafOfModules.free (R := R.over V₀) I ⟶ SheafOfModules.free (R := R.over V₀) J₀ :=
    Limits.Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := R.over V₀) I)
      fun i ↦ if hi : i = i₀ then 0 else SheafOfModules.ιFree (⟨i, hi⟩ : J₀)
  have hp_comp (i : I) : SheafOfModules.ιFree i ≫ p =
      if hi : i = i₀ then 0 else SheafOfModules.ιFree (⟨i, hi⟩ : J₀) :=
    Limits.Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := R.over V₀) I) _ i
  have hιKp : ιK ≫ p = 𝟙 _ := free_hom_ext fun j ↦ by
    rw [← Category.assoc, hιK_comp, Preadditive.sub_comp, hp_comp, Category.assoc, hp_comp]
    simp only [↓reduceDIte, Limits.comp_zero, sub_zero, j.2, Category.comp_id]; rfl
  have hid_sub : 𝟙 _ - p ≫ ιK = π₀ ≫ SheafOfModules.ιFree i₀ := free_hom_ext fun i ↦ by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hp_comp, ← Category.assoc,
      hπ₀_comp]
    split_ifs with hi
    · subst hi; rw [Limits.zero_comp, sub_zero, hq₀, Category.id_comp]
    · rw [hιK_comp ⟨i, hi⟩, sub_sub_cancel]
  have hpιK_eval (W : (Over V₀)ᵒᵖ) (s : _) (hs : ψ.val.app W s = 0) :
      ιK.val.app W (p.val.app W s) = s := by
    have hr0 : π₀.val.app W s = 0 := hinj W (π₀.val.app W s) <| by
      change ((π₀ ≫ SheafOfModules.ιFree i₀ ≫ ψ).val.app W) s = 0; rw [hπ₀_ψ]; exact hs
    have hsub0 : s - ιK.val.app W (p.val.app W s) = 0 := by
      change ((𝟙 _ - p ≫ ιK).val.app W) s = 0; rw [hid_sub]
      change (SheafOfModules.ιFree i₀).val.app W (π₀.val.app W s) = 0; rw [hr0, map_zero]
    exact (sub_eq_zero.mp hsub0).symm
  let _ : Finite J₀ := Subtype.finite
  exact SheafOfModules.IsFiniteType.of_iso
    (iso_over_kernel_of_retract V₀ φ ψ hψ ιK p hιK_ψ hιKp hpιK_eval).symm

private lemma isFiniteType_over_kernel_of_zero {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R)
    (ψ : SheafOfModules.free (R := R.over V₀) I ⟶ SheafOfModules.unit (R.over V₀))
    (hψ : ψ = (SheafOfModules.overFreeIso V₀ I).inv ≫
      (SheafOfModules.overFunctor R V₀).map φ ≫ eqToHom (SheafOfModules.over_unit V₀))
    (hψ0 : ψ = 0) : ((Limits.kernel φ).over V₀).IsFiniteType :=
  let idFree : SheafOfModules.free (R := R.over V₀) I ⟶ _ := 𝟙 _
  let _ : (SheafOfModules.free (R := R.over V₀) I).IsFiniteType :=
    isFiniteType_free_univ (R.over V₀) I
  SheafOfModules.IsFiniteType.of_iso (iso_over_kernel_of_retract V₀ φ ψ hψ idFree idFree
    ((Category.id_comp ψ).trans hψ0) (Category.id_comp idFree) fun _ _ _ ↦ rfl).symm

end OverKernelFactorization
end SiteKernelHelpers

private noncomputable def overFreeToUnit {U V : Opens ℂ} (hVU : V ≤ U) {I : Type}
    (φ : SheafOfModules.free (R := holoCRing.over U) I ⟶ SheafOfModules.unit (holoCRing.over U)) :
    SheafOfModules.free (R := (holoCRing.over U).over (Over.mk (homOfLE hVU))) I ⟶
      SheafOfModules.unit ((holoCRing.over U).over (Over.mk (homOfLE hVU))) :=
  (SheafOfModules.overFreeIso (Over.mk (homOfLE hVU)) I).inv ≫
    (SheafOfModules.overFunctor (holoCRing.over U) (Over.mk (homOfLE hVU))).map φ ≫
    eqToHom (SheafOfModules.over_unit (Over.mk (homOfLE hVU)))

private lemma over_free_unit_ιFree_apply {U V : Opens ℂ} (hVU : V ≤ U) {I : Type}
    (φ : SheafOfModules.free (R := holoCRing.over U) I ⟶ SheafOfModules.unit (holoCRing.over U))
    (i : I) (W : (Over (Over.mk (homOfLE hVU)))ᵒᵖ) :
    (((SheafOfModules.ιFree (R := (holoCRing.over U).over (Over.mk (homOfLE hVU))) i ≫
      overFreeToUnit hVU φ).val.app W) (1 : holoC.presheaf.obj (op W.unop.left.left))) =
      holoC.presheaf.map (W.unop.hom.left ≫ homOfLE hVU).op
        (((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i).1
          (op (Over.mk (𝟙 U)))) := by
  let R := holoCRing.over U; let V₀ : Over U := Over.mk (homOfLE hVU)
  have hrew : SheafOfModules.ιFree (R := R.over V₀) i ≫ overFreeToUnit hVU φ =
      eqToHom (SheafOfModules.over_unit (R := R) V₀).symm ≫
        ((SheafOfModules.ιFree (R := R) i ≫ φ).over V₀) ≫
        eqToHom (SheafOfModules.over_unit (R := R) V₀) := by
    rw [overFreeToUnit, ← Category.assoc, SheafOfModules.ιFree_overFreeIso_inv, Category.assoc]
    change eqToHom _ ≫ ((SheafOfModules.overFunctor R V₀).map (SheafOfModules.ιFree i) ≫
        (SheafOfModules.overFunctor R V₀).map φ ≫ eqToHom _) =
      eqToHom _ ≫ ((SheafOfModules.overFunctor R V₀).map (SheafOfModules.ιFree i ≫ φ) ≫ eqToHom _)
    rw [Functor.map_comp, Category.assoc]
  rw [hrew]
  refine cast_eqToHom_val_app_apply (SheafOfModules.over_unit (R := R) V₀).symm
    (SheafOfModules.over_unit (R := R) V₀) _ W (1 : (R.over V₀).obj.obj W)
    (1 : (R.over V₀).obj.obj W) HEq.rfl _ (heq_of_eq ?_)
  exact (((SheafOfModules.unit R).freeHomEquiv φ i).property (Over.homMk
    (W.unop.hom.left ≫ V₀.hom) : Over.mk (W.unop.hom.left ≫ V₀.hom) ⟶ Over.mk (𝟙 U)).op).symm

private lemma holomorphic_map_apply {U V : Opens ℂ} (hVU : V ⟶ U)
    (s : holoC.presheaf.obj (op U)) (z : V) :
    (holoC.presheaf.map hVU.op s) z = s ⟨z.1, hVU.le z.2⟩ := by
  rw [← evalAt_ofManifold ℂ ℂ V z.1 z.2, ← evalAt_ofManifold ℂ ℂ U z.1 (hVU.le z.2)]
  exact ComplexAnalyticSpace.evalAt_res (ofManifold ℂ ℂ) hVU z.1 z.2 s

private lemma exists_analytic_factorization_ball {I : Type} [Finite I] (z₀ : ℂ) (U : Opens ℂ)
    (hz₀ : z₀ ∈ U) (fFn : I → ℂ → ℂ) (hfAna : ∀ i, AnalyticAt ℂ (fFn i) z₀)
    (hne : ∃ i, ∃ᶠ z in 𝓝 z₀, fFn i z ≠ 0) :
    ∃ (i₀ : I) (n₀ : ℕ) (h₀ : ℂ → ℂ) (q : I → ℂ → ℂ) (r : ℝ),
      0 < r ∧ (∀ z ∈ Metric.ball z₀ r, z ∈ U) ∧
      (∀ z ∈ Metric.ball z₀ r, fFn i₀ z = (z - z₀) ^ n₀ * h₀ z) ∧
      (∀ z ∈ Metric.ball z₀ r, h₀ z ≠ 0) ∧ (∀ i, ∀ z ∈ Metric.ball z₀ r, AnalyticAt ℂ (q i) z) ∧
      (∀ i, ∀ z ∈ Metric.ball z₀ r, q i z * fFn i₀ z = fFn i z) ∧
      (∀ z ∈ Metric.ball z₀ r, q i₀ z = 1) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset I := Finset.univ.filter fun i ↦ ∃ᶠ z in 𝓝 z₀, fFn i z ≠ 0
  have hSne : S.Nonempty := let ⟨i, hi⟩ := hne; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hPow : ∀ i : S, ∃ n : ℕ, ∃ h : ℂ → ℂ,
      AnalyticAt ℂ h z₀ ∧ h z₀ ≠ 0 ∧ fFn i.1 =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ n * h z := fun ⟨i, hi⟩ ↦
    (hfAna i).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
      (Filter.not_eventually.mpr (Finset.mem_filter.mp hi).2)
  choose nSub hSub hSubSpec using hPow
  let nFn (i : I) : ℕ := if hi : i ∈ S then nSub ⟨i, hi⟩ else 0
  let hFn (i : I) : ℂ → ℂ := if hi : i ∈ S then hSub ⟨i, hi⟩ else 1
  have hSpec (i : I) (hi : i ∈ S) : AnalyticAt ℂ (hFn i) z₀ ∧ hFn i z₀ ≠ 0 ∧
      fFn i =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ nFn i * hFn i z := by
    simp only [nFn, hFn, hi, ↓reduceDIte]; exact hSubSpec ⟨i, hi⟩
  obtain ⟨i₀, hi₀S, hi₀Min⟩ := S.exists_min_image nFn hSne
  obtain ⟨hh₀Ana, hh₀Ne, hh₀Eq⟩ := hSpec i₀ hi₀S
  let q (i : I) (z : ℂ) : ℂ :=
    if i ∈ S then (z - z₀) ^ (nFn i - nFn i₀) * (hFn i z / hFn i₀ z) else 0
  have hqAna (i : I) : AnalyticAt ℂ (q i) z₀ := by
    by_cases hi : i ∈ S
    · simp only [q, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      exact (analyticAt_id.sub analyticAt_const).pow _ |>.mul ((hSpec i hi).1.div hh₀Ana hh₀Ne)
    · simp only [q, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; exact analyticAt_const
  have hh₀ContNe : ∀ᶠ z in 𝓝 z₀, hFn i₀ z ≠ 0 := hh₀Ana.continuousAt.eventually_ne hh₀Ne
  have hqMul (i : I) : ∀ᶠ z in 𝓝 z₀, q i z * fFn i₀ z = fFn i z := by
    by_cases hi : i ∈ S
    · filter_upwards [hh₀Eq, (hSpec i hi).2.2, hh₀ContNe] with z hz₀eq hzieq hh0z
      simp only [q, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hz₀eq, hzieq]
      rw [mul_assoc, mul_left_comm (hFn i z / hFn i₀ z), ← mul_assoc ((z - z₀) ^ _),
        ← pow_add, Nat.sub_add_cancel (hi₀Min i hi), div_mul_cancel₀ _ hh0z]
    · have hzero : ∀ᶠ z in 𝓝 z₀, fFn i z = 0 := by_contra fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Filter.not_eventually.mp h⟩)
      filter_upwards [hzero] with z hzi; simp [q, hi, hzi]
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.mp <|
    Filter.inter_mem (U.isOpen.mem_nhds hz₀) <| hh₀Eq.and <| hh₀ContNe.and <|
      Filter.eventually_all.mpr fun i ↦ (hqAna i).eventually_analyticAt.and (hqMul i)
  exact ⟨i₀, nFn i₀, hFn i₀, q, r, hr, fun z hz ↦ (hrsub z hz).1, fun z hz ↦ (hrsub z hz).2.1,
    fun z hz ↦ (hrsub z hz).2.2.1, fun i z hz ↦ ((hrsub z hz).2.2.2 i).1,
    fun i z hz ↦ ((hrsub z hz).2.2.2 i).2,
    fun z hz ↦ by simp [q, hi₀S, div_self (hrsub z hz).2.2.1]⟩

private lemma exists_holomorphic_factorization_on_ball {U : Opens ℂ} {I : Type} [Finite I]
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (g₀ : I → holoC.presheaf.obj (op U)) :
    ∃ (V : Opens ℂ) (hVU : V ≤ U) (_ : z₀ ∈ V),
      (∀ i, holoC.presheaf.map (homOfLE hVU).op (g₀ i) = 0) ∨
      ∃ (i₀ : I) (qSec : I → holoC.presheaf.obj (op V)), qSec i₀ = 1 ∧
        (∀ i, qSec i * holoC.presheaf.map (homOfLE hVU).op (g₀ i₀) =
          holoC.presheaf.map (homOfLE hVU).op (g₀ i)) ∧
        (∀ (W : Opens ℂ) (hWV : W ≤ V) (r : holoC.presheaf.obj (op W)),
          r * holoC.presheaf.map (homOfLE (hWV.trans hVU)).op (g₀ i₀) = 0 → r = 0) := by
  classical
  choose fFn hfAna hfEq using fun i : I ↦ analyticAt_holomorphic_section U (g₀ i) z₀ hz₀
  by_cases hAllZero : ∀ i : I, ∀ᶠ z in 𝓝 z₀, fFn i z = 0
  · obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (U.isOpen.mem_nhds hz₀) (Filter.eventually_all.mpr hAllZero))
    let V : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    have hVU : V ≤ U := fun z hz ↦ (hrsub hz).1
    refine ⟨V, hVU, Metric.mem_ball_self hr, Or.inl fun i ↦ Subtype.ext <| funext fun ⟨w, hw⟩ ↦ ?_⟩
    change (holoC.presheaf.map (homOfLE hVU).op (g₀ i)) ⟨w, hw⟩ = (0 : ℂ)
    rw [holomorphic_map_apply, ← hfEq i w (hVU hw)]; exact (hrsub hw).2 i
  · have hne : ∃ i : I, ∃ᶠ z in 𝓝 z₀, fFn i z ≠ 0 := by
      simpa only [not_forall, Filter.not_eventually] using hAllZero
    obtain ⟨i₀, n₀, _, q, r, hr, hVU_ball, hf₀_eq, hh₀_ne, hq_ana, hq_mul, hq_i₀⟩ :=
      exists_analytic_factorization_ball z₀ U hz₀ fFn hfAna hne
    let V : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    have hVU : V ≤ U := fun z hz ↦ hVU_ball z hz
    let qSec (i : I) : holoC.presheaf.obj (op V) :=
      (holomorphicSectionEquiv (E := ℂ) (M := ℂ) V).symm ⟨fun z ↦ q i z.1, fun z ↦
        ((hq_ana i z.1 z.2).differentiableAt.mdifferentiableAt).comp z
          ((contMDiff_subtype_val (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero z)⟩
    refine ⟨V, hVU, Metric.mem_ball_self hr, Or.inr ⟨i₀, qSec, ?_, ?_, ?_⟩⟩
    · refine Subtype.ext <| funext fun ⟨z, hz⟩ ↦ ?_
      change (qSec i₀) ⟨z, hz⟩ = (1 : ℂ)
      exact (holomorphicSectionEquiv_symm_apply_coe (E := ℂ) (M := ℂ) V _ ⟨z, hz⟩).trans
        (hq_i₀ z hz)
    · refine fun i ↦ Subtype.ext <| funext fun ⟨z, hz⟩ ↦ ?_
      change qSec i ⟨z, hz⟩ * (holoC.presheaf.map (homOfLE hVU).op (g₀ i₀)) ⟨z, hz⟩ =
        (holoC.presheaf.map (homOfLE hVU).op (g₀ i)) ⟨z, hz⟩
      rw [holomorphicSectionEquiv_symm_apply_coe, holomorphic_map_apply, holomorphic_map_apply,
        ← hfEq i₀ z (hVU hz), ← hfEq i z (hVU hz)]
      exact hq_mul i z hz
    · intro W hWV rS hrs
      refine holomorphic_section_eq_zero_of_eq_zero_ne W z₀ rS fun z hz hne ↦ ?_
      have hpt := congrArg (fun f : holoC.presheaf.obj (op W) ↦ f ⟨z, hz⟩) hrs
      change rS ⟨z, hz⟩ * (holoC.presheaf.map (homOfLE (hWV.trans hVU)).op (g₀ i₀)) ⟨z, hz⟩ =
        (0 : ℂ) at hpt
      rw [holomorphic_map_apply, ← hfEq i₀ z (hVU (hWV hz)), hf₀_eq z (hWV hz)] at hpt
      exact (mul_eq_zero.mp hpt).resolve_right
        (mul_ne_zero (pow_ne_zero n₀ (sub_ne_zero.mpr hne)) (hh₀_ne z (hWV hz)))

private lemma over_kernel_free_isFiniteType_zero {U V : Opens ℂ} (hVU : V ≤ U)
    {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := holoCRing.over U) I ⟶ SheafOfModules.unit (holoCRing.over U))
    (hZero : ∀ i, holoC.presheaf.map (homOfLE hVU).op
      (((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i).1 (op (Over.mk (𝟙 U)))) = 0) :
    ((Limits.kernel φ).over (Over.mk (homOfLE hVU))).IsFiniteType := by
  let V₀ : Over U := Over.mk (homOfLE hVU); let R := holoCRing.over U
  have hψ0 : overFreeToUnit hVU φ = 0 := free_hom_ext fun i ↦ by
    rw [Limits.comp_zero]; apply (SheafOfModules.unit (R.over V₀)).unitHomEquiv.injective
    ext W; change ((SheafOfModules.ιFree i ≫ overFreeToUnit hVU φ).val.app W)
      (1 : holoC.presheaf.obj (op W.unop.left.left)) = 0
    rw [over_free_unit_ιFree_apply hVU φ i W]
    let si : holoC.presheaf.obj (op U) :=
      ((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i).1 (op (Over.mk (𝟙 U)))
    change holoC.presheaf.map (W.unop.hom.left ≫ homOfLE hVU).op si = 0
    rw [op_comp, Functor.map_comp_apply, hZero i, map_zero]
  exact isFiniteType_over_kernel_of_zero R V₀ φ (overFreeToUnit hVU φ) rfl hψ0

private lemma over_kernel_free_isFiniteType_nonzero {U V : Opens ℂ} (hVU : V ≤ U)
    {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := holoCRing.over U) I ⟶ SheafOfModules.unit (holoCRing.over U))
    (i₀ : I) (qSec : I → holoC.presheaf.obj (op V)) (hqi₀ : qSec i₀ = 1)
    (hqMul : ∀ i, qSec i * holoC.presheaf.map (homOfLE hVU).op
        (((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i₀).1 (op (Over.mk (𝟙 U)))) =
      holoC.presheaf.map (homOfLE hVU).op
        (((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i).1 (op (Over.mk (𝟙 U)))))
    (hCancel : ∀ (W : Opens ℂ) (hWV : W ≤ V) (r : holoC.presheaf.obj (op W)),
      r * holoC.presheaf.map (homOfLE (hWV.trans hVU)).op
        (((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i₀).1
          (op (Over.mk (𝟙 U)))) = 0 → r = 0) :
    ((Limits.kernel φ).over (Over.mk (homOfLE hVU))).IsFiniteType := by
  let V₀ : Over U := Over.mk (homOfLE hVU); let R := holoCRing.over U
  let ψ := overFreeToUnit hVU φ
  let qMult (i : I) : SheafOfModules.unit (R.over V₀) ⟶ SheafOfModules.unit (R.over V₀) :=
    unitEndOfSection R V₀ (qSec i : R.obj.obj (op V₀))
  have hqMult_i₀ : qMult i₀ = 𝟙 _ := by
    apply (SheafOfModules.unit (R.over V₀)).unitHomEquiv.injective; ext W
    refine (unitEndOfSection_app_one R V₀ (qSec i₀ : R.obj.obj (op V₀)) W).trans ?_
    change holoC.presheaf.map W.unop.hom.left.op (qSec i₀) = 1; rw [hqi₀, map_one]
  have hιFree_eq (i : I) :
      SheafOfModules.ιFree i ≫ ψ = qMult i ≫ SheafOfModules.ιFree i₀ ≫ ψ := by
    apply (SheafOfModules.unit (R.over V₀)).unitHomEquiv.injective; ext W
    let qW : holoC.presheaf.obj (op W.unop.left.left) :=
      ((qMult i).val.app W) (1 : holoC.presheaf.obj (op W.unop.left.left))
    change ((SheafOfModules.ιFree i ≫ ψ).val.app W) (1 : holoC.presheaf.obj _) =
      ((SheafOfModules.ιFree i₀ ≫ ψ).val.app W) qW
    rw [unit_end_map_elem (SheafOfModules.ιFree i₀ ≫ ψ) W qW]
    change ((SheafOfModules.ιFree i ≫ ψ).val.app W) (1 : holoC.presheaf.obj _) =
      qW * (show holoC.presheaf.obj (op W.unop.left.left) from
        ((SheafOfModules.ιFree i₀ ≫ ψ).val.app W) (1 : holoC.presheaf.obj _))
    rw [over_free_unit_ιFree_apply hVU φ i W, over_free_unit_ιFree_apply hVU φ i₀ W,
      show qW = holoC.presheaf.map W.unop.hom.left.op (qSec i) from
        unitEndOfSection_app_one R V₀ (qSec i : R.obj.obj (op V₀)) W]
    let si : holoC.presheaf.obj (op U) :=
      ((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i).1 (op (Over.mk (𝟙 U)))
    let si₀ : holoC.presheaf.obj (op U) :=
      ((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i₀).1 (op (Over.mk (𝟙 U)))
    change holoC.presheaf.map (W.unop.hom.left ≫ homOfLE hVU).op si =
      holoC.presheaf.map W.unop.hom.left.op (qSec i) *
        holoC.presheaf.map (W.unop.hom.left ≫ homOfLE hVU).op si₀
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← map_mul, hqMul i]
  have hinj (W : (Over V₀)ᵒᵖ) (rS : (SheafOfModules.unit (R.over V₀)).val.obj W)
      (hs : ((SheafOfModules.ιFree i₀ ≫ ψ).val.app W) rS = 0) : rS = 0 := by
    let rSec : holoC.presheaf.obj (op W.unop.left.left) := rS
    have hmul_zero : rSec * (show holoC.presheaf.obj (op W.unop.left.left) from
        ((SheafOfModules.ιFree i₀ ≫ ψ).val.app W) (1 : holoC.presheaf.obj _)) = 0 :=
      (unit_end_map_elem (SheafOfModules.ιFree i₀ ≫ ψ) W rSec).symm.trans hs
    rw [over_free_unit_ιFree_apply hVU φ i₀ W] at hmul_zero
    exact hCancel W.unop.left.left W.unop.hom.left.le rSec hmul_zero
  exact isFiniteType_over_kernel_of_factorization R V₀ φ ψ rfl i₀ qMult hqMult_i₀ hιFree_eq hinj

private lemma over_kernel_free_isFiniteType {U : Opens ℂ} {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := holoCRing.over U) I ⟶ SheafOfModules.unit (holoCRing.over U))
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ (V : Opens ℂ) (hVU : V ≤ U) (_ : z₀ ∈ V),
      ((Limits.kernel φ).over (Over.mk (homOfLE hVU))).IsFiniteType := by
  let g₀ : I → holoC.presheaf.obj (op U) := fun i ↦
    ((SheafOfModules.unit (holoCRing.over U)).freeHomEquiv φ i).1 (op (Over.mk (𝟙 U)))
  obtain ⟨V, hVU, hz₀V, hZero | ⟨i₀, qSec, hqi₀, hqMul, hCancel⟩⟩ :=
    exists_holomorphic_factorization_on_ball z₀ hz₀ g₀
  · exact ⟨V, hVU, hz₀V, over_kernel_free_isFiniteType_zero hVU φ hZero⟩
  · exact ⟨V, hVU, hz₀V, over_kernel_free_isFiniteType_nonzero hVU φ i₀ qSec hqi₀ hqMul hCancel⟩

/-- Under standard Lean axioms, the holomorphic sheaf of rings `𝒪_ℂ` on the complex line `ℂ` is
Oka-coherent (`PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent`). -/
theorem isOkaCoherent_holomorphic_complex :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (holomorphicLocallyRingedSpace ℂ ℂ) := by
  rw [PaperLib.AlgebraicGeometry.LocallyRingedSpace.isOkaCoherent_iff,
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_iff]
  refine ⟨@SheafOfModules.IsFiniteType.of_iso _ _ _ _ _ _ _ _
    (TauCeti.SheafOfModules.freePUnitIsoUnit holoCRing)
    (isFiniteType_free_univ holoCRing PUnit.{1}), fun U I _ φ ↦ ?_⟩
  choose V hVU hzV hVFt using fun x : U ↦ over_kernel_free_isFiniteType φ x.1 x.2
  exact @SheafOfModules.IsFiniteType.of_coversTop _ _ _ _ _ _ _ _ _ _ _
    (fun x : U ↦ Over.mk (homOfLE (hVU x)))
    (coversTop_over_opens U V hVU fun z hz ↦ Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩) hVFt

end OneDimOkaCoherence
section ProjectiveLineSharpness

private abbrev p1An := ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))

private abbrev p1AffineOpen (i : Fin 2) : Opens (ℙ ℂ (Fin 2 → ℂ)) :=
  ⟨Projectivization.affineOpen i, Projectivization.isOpen_affineOpen i⟩

private lemma iSup_p1AffineOpen : ⨆ i : Fin 2, p1AffineOpen i = ⊤ :=
  Opens.ext <| Set.eq_univ_iff_forall.mpr fun x ↦
    Opens.mem_iSup.mpr (Projectivization.exists_mem_affineOpen x)

private lemma p1AffineChart_fin0_inv (i : Fin 2) {w : ℙ ℂ (Fin 2 → ℂ)}
    (hw : w ∈ Projectivization.affineOpen i) :
    (Projectivization.affineChart (K := ℂ) i).symm
        (fun _ : Fin 1 ↦ Projectivization.affineChart (K := ℂ) i w 0) = w := by
  have hvec : (fun _ : Fin 1 ↦ Projectivization.affineChart (K := ℂ) i w 0) =
      Projectivization.affineChart (K := ℂ) i w := funext fun k ↦ by rw [Fin.eq_zero k]
  rw [hvec, (Projectivization.affineChart (K := ℂ) i).left_inv
    (by rw [Projectivization.affineChart_source]; exact hw)]

private noncomputable def p1AffineChartIso (i : Fin 2) :
    (holomorphicLocallyRingedSpace (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).restrict
        (p1AffineOpen i).isOpenEmbedding ≅
      holomorphicLocallyRingedSpace ℂ ℂ := by
  let f : p1AffineOpen i → ℂ := fun x ↦ Projectivization.affineChart (K := ℂ) i x.1 0
  let g : ℂ → p1AffineOpen i := fun z ↦
    ⟨(Projectivization.affineChart (K := ℂ) i).symm (fun _ ↦ z), by
      change (Projectivization.affineChart (K := ℂ) i).symm (fun _ ↦ z) ∈
        Projectivization.affineOpen i
      rw [← Projectivization.affineChart_source (K := ℂ) i]
      exact (Projectivization.affineChart (K := ℂ) i).map_target (by
        rw [Projectivization.affineChart_target (K := ℂ) i]; exact Set.mem_univ _)⟩
  have hf : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ∞ f :=
    (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 1) (φ := fun _ ↦ ℂ) 0).contDiff.contMDiff.comp
      (contMDiffOn_univ.mp <| (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ∞).comp
        contMDiff_subtype_val.contMDiffOn fun x _ ↦ x.2)
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff (p1AffineOpen i) g).mp
      ((Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) i ∞).comp
        (contMDiff_pi_module_iff.mpr fun _ ↦ contMDiff_id))
  let φ := ChartedSpace.locallyRingedSpaceMap f hf; let ψ := ChartedSpace.locallyRingedSpaceMap g hg
  have h1 : φ ≫ ψ = 𝟙 _ := (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ, Fin 1 → ℂ) hf hg).symm.trans
    (locallyRingedSpaceMap_eq_id _ (funext fun x ↦ Subtype.ext (p1AffineChart_fin0_inv i x.2)))
  have h2 : ψ ≫ φ = 𝟙 _ := (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ) hg hf).symm.trans
    (locallyRingedSpaceMap_eq_id _ (funext fun z ↦ congrArg (· 0)
      ((Projectivization.affineChart (K := ℂ) i).right_inv (by
        rw [Projectivization.affineChart_target (K := ℂ) i]; exact Set.mem_univ _))))
  exact ChartedSpace.restrictLocallyRingedSpaceIso (p1AffineOpen i) ≪≫ ⟨φ, ψ, h1, h2⟩

/-- Under standard Lean axioms, the structure sheaf of the complex projective line `ℂℙ¹` is
Oka-coherent. -/
theorem isOkaCoherent_projectiveLine :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (holomorphicLocallyRingedSpace (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) :=
  LocallyRingedSpace.IsOkaCoherent.of_iSup_eq_top p1AffineOpen iSup_p1AffineOpen fun i ↦
    @LocallyRingedSpace.IsOkaCoherent.of_iso _ _ (p1AffineChartIso i)
      isOkaCoherent_holomorphic_complex

/-- The ideal submodule of `𝒪_X` consisting of sections vanishing at a point `p : X`. -/
def pointIdealSubmodule (X : ComplexAnalyticSpace) (p : X) :
    (SheafOfModules.unit X.toLocallyRingedSpace.ringCatSheaf).Submodule where
  obj U :=
    { carrier := { f : X.presheaf.obj U | ∀ hp : p ∈ U.unop, X.evalAt U.unop p hp f = 0 }
      zero_mem' _ := map_zero _
      add_mem' {f g} hf hg hp := by
        let f' : X.presheaf.obj U := f; let g' : X.presheaf.obj U := g
        change X.evalAt U.unop p hp (f' + g') = 0; rw [map_add, hf hp, hg hp, add_zero]
      smul_mem' c {f} hf hp := by
        let c' : X.presheaf.obj U := c; let f' : X.presheaf.obj U := f
        change X.evalAt U.unop p hp (c' * f') = 0; rw [map_mul, hf hp, mul_zero] }
  map {U V} g {f} hf hp := by
    let f' : X.presheaf.obj U := f; change X.evalAt V.unop p hp (X.presheaf.map g.unop.op f') = 0
    rw [X.evalAt_res g.unop p hp f']; exact hf (g.unop.le hp)
  isSheaf U s hs hp := by
    obtain ⟨V, iVU, hsV, hpV⟩ := (Opens.mem_grothendieckTopology _).mp hs p hp
    let s' : X.presheaf.obj U := s; change X.evalAt U.unop p hp s' = 0
    rw [← X.evalAt_res iVU p hpV s']; exact hsV hpV

/-- Unfolding lemma for the underlying section set of `pointIdealSubmodule`. -/
theorem pointIdealSubmodule_def (X : ComplexAnalyticSpace) (p : X) (U : Opens X.carrier) :
    ((pointIdealSubmodule X p).obj (op U)).carrier =
      { f : X.presheaf.obj (op U) | ∀ hp : p ∈ U, X.evalAt U p hp f = 0 } := by
  rfl

/-- A section lies in `pointIdealSubmodule X p` over `U` iff it vanishes at `p` when `p ∈ U`. -/
@[grind =]
theorem mem_pointIdealSubmodule_obj_iff (X : ComplexAnalyticSpace) (p : X) (U : Opens X.carrier)
    (f : X.presheaf.obj (op U)) :
    f ∈ (pointIdealSubmodule X p).obj (op U) ↔ ∀ hp : p ∈ U, X.evalAt U p hp f = 0 := by
  rfl

/-- The ideal sheaf `ℐ_{p} ⊆ 𝒪_X` of a point `p : X` as an `𝒪_X`-module. -/
abbrev pointIdealSheaf (X : ComplexAnalyticSpace) (p : X) : X.toLocallyRingedSpace.Modules :=
  (pointIdealSubmodule X p).toSheafOfModules

/-- The ideal submodule of the point `p` on `ℂℙ¹`. -/
abbrev projectiveLinePointIdealSubmodule (p : ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) :
    (SheafOfModules.unit
      (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).toLocallyRingedSpace.ringCatSheaf).Submodule :=
  pointIdealSubmodule _ p

/-- The ideal sheaf `ℐ_{p}` of a point `p` on `ℂℙ¹` as an `𝒪_{ℂℙ¹}`-module. -/
abbrev projectiveLinePointIdealSheaf (p : ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) :
    (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).toLocallyRingedSpace.Modules :=
  pointIdealSheaf _ p

private noncomputable def p1PointIdealOverIsoUnit (p : p1An) (i : Fin 2) :
    (SheafOfModules.unit p1An.toLocallyRingedSpace.ringCatSheaf).over (p1AffineOpen i) ≅
      (projectiveLinePointIdealSheaf p).over (p1AffineOpen i) := by
  classical
  let U := p1AffineOpen i; let R := p1An.toLocallyRingedSpace.ringCatSheaf.over U
  let M₁ := (SheafOfModules.unit p1An.toLocallyRingedSpace.ringCatSheaf).over U
  let M₂ := (projectiveLinePointIdealSheaf p).over U
  by_cases hpU : p ∈ U
  · let z₀ : ℂ := Projectivization.affineChart (K := ℂ) i p 0
    let πF : U → ℂ := fun w ↦ Projectivization.affineChart (K := ℂ) i w.1 0 - z₀
    have hπCont : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ∞ πF :=
      ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 1) (φ := fun _ ↦ ℂ) 0).contDiff.contMDiff.comp
        (contMDiffOn_univ.mp <| (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ∞).comp
          contMDiff_subtype_val.contMDiffOn fun w _ ↦ w.2)).sub contMDiff_const
    let hU : p1An.presheaf.obj (op U) :=
      (holomorphicSectionEquiv (E := Fin 1 → ℂ) (M := ℙ ℂ (Fin 2 → ℂ)) U).symm
        ⟨πF, hπCont.mdifferentiable (by simp)⟩
    let σ : ℂ → ℙ ℂ (Fin 2 → ℂ) := fun z ↦ (Projectivization.affineChart (K := ℂ) i).symm fun _ ↦ z
    have hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ σ :=
      (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) i ∞).comp
        (contMDiff_pi_module_iff.mpr fun _ ↦ contMDiff_id)
    let φW (W : (Over U)ᵒᵖ) : let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
        M₁.val.obj W →ₗ[R.obj.obj W] M₂.val.obj W :=
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      { toFun := fun s ↦ let s' : p1An.presheaf.obj (op W.unop.left) := s
          ⟨p1An.presheaf.map W.unop.hom.op hU * s', fun hpW ↦ by
            change p1An.evalAt W.unop.left p hpW (p1An.presheaf.map W.unop.hom.op hU * s') = 0
            rw [map_mul, p1An.evalAt_res W.unop.hom p hpW hU, evalAt_ofManifold,
              holomorphicSectionEquiv_symm_apply_coe]; simp [πF, z₀]⟩
        map_add' := fun a b ↦ Subtype.ext <| mul_add (p1An.presheaf.map W.unop.hom.op hU)
          (a : p1An.presheaf.obj (op W.unop.left)) (b : p1An.presheaf.obj (op W.unop.left))
        map_smul' := fun r a ↦ Subtype.ext <| mul_left_comm (p1An.presheaf.map W.unop.hom.op hU)
          (r : p1An.presheaf.obj (op W.unop.left)) (a : p1An.presheaf.obj (op W.unop.left)) }
    let app (W : (Over U)ᵒᵖ) : M₁.val.obj W ≅ M₂.val.obj W := by
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      let WL : Opens (ℙ ℂ (Fin 2 → ℂ)) := ⟨W.unop.left, W.unop.left.isOpen⟩
      let W' : Opens ℂ := ⟨σ ⁻¹' (WL : Set (ℙ ℂ (Fin 2 → ℂ))), WL.isOpen.preimage hσ.continuous⟩
      have hσ_mem : ∀ w ∈ W.unop.left, Projectivization.affineChart (K := ℂ) i w 0 ∈ W' :=
        fun w hw ↦ by
          change σ (Projectivization.affineChart (K := ℂ) i w 0) ∈ W.unop.left
          dsimp only [σ]; rw [p1AffineChart_fin0_inv i (W.unop.hom.le hw)]; exact hw
      have hσ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (fun z : W' ↦ (⟨σ z.1, z.2⟩ : WL)) :=
        ((ContMDiff.subtypeVal_comp_iff WL _).mp
          (hσ.comp contMDiff_subtype_val)).mdifferentiable (by simp)
      have hW'_eq (z : ℂ) (hz : z ∈ W') :
          (p1An.presheaf.map W.unop.hom.op hU) ⟨σ z, hz⟩ = z - z₀ := by
        have hres := p1An.evalAt_res W.unop.hom (σ z) hz hU
        rw [evalAt_ofManifold, evalAt_ofManifold, holomorphicSectionEquiv_symm_apply_coe] at hres
        rw [hres]; dsimp [πF, σ]
        rw [(Projectivization.affineChart (K := ℂ) i).right_inv (by
          rw [Projectivization.affineChart_target (K := ℂ) i]; exact Set.mem_univ _)]
      refine LinearEquiv.toModuleIso (LinearEquiv.ofBijective (φW W) ⟨fun a b hab ↦ ?_,
        fun y ↦ ?_⟩)
      · let a' : p1An.presheaf.obj (op W.unop.left) := a
        let b' : p1An.presheaf.obj (op W.unop.left) := b
        have h0 : p1An.presheaf.map W.unop.hom.op hU * (a' - b') = 0 := by
          rw [mul_sub, sub_eq_zero]; exact congrArg Subtype.val hab
        let ab : p1An.presheaf.obj (op W.unop.left) := a' - b'
        let s' : holoC.presheaf.obj (op W') :=
          (holomorphicSectionEquiv (E := ℂ) (M := ℂ) W').symm ⟨fun z ↦ ab ⟨σ z.1, z.2⟩,
            (mdifferentiable_section_holomorphicLocallyRingedSpace W.unop.left ab).comp hσ_mdiff⟩
        have hs' : s' = 0 := holomorphic_section_eq_zero_of_eq_zero_ne W' z₀ s' fun z hz hne ↦ by
          have hpt := congrArg (fun f : p1An.presheaf.obj (op W.unop.left) ↦ f ⟨σ z, hz⟩) h0
          change (p1An.presheaf.map W.unop.hom.op hU * ab) ⟨σ z, hz⟩ =
            (0 : p1An.presheaf.obj (op W.unop.left)) ⟨σ z, hz⟩ at hpt
          rw [← evalAt_ofManifold _ _ W.unop.left _ hz, map_mul, evalAt_ofManifold,
            evalAt_ofManifold, hW'_eq z hz, ← evalAt_ofManifold _ _ W.unop.left _ hz 0,
            map_zero] at hpt
          dsimp only [s']; rw [holomorphicSectionEquiv_symm_apply_coe]
          exact (mul_eq_zero.mp hpt).resolve_left (sub_ne_zero.mpr hne)
        change a' = b'; apply sub_eq_zero.mp
        apply (holomorphicSectionEquiv (E := Fin 1 → ℂ) (M := ℙ ℂ (Fin 2 → ℂ))
          W.unop.left).injective; ext ⟨w, hw⟩
        rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe]
        have hpt := congrArg (fun f : holoC.presheaf.obj (op W') ↦
          f ⟨Projectivization.affineChart (K := ℂ) i w 0, hσ_mem w hw⟩) hs'
        rw [holomorphicSectionEquiv_symm_apply_coe, ← evalAt_ofManifold ℂ ℂ W' _ _ 0, map_zero]
          at hpt
        have hsw : (⟨σ (Projectivization.affineChart (K := ℂ) i w 0), hσ_mem w hw⟩ : WL) =
            ⟨w, hw⟩ := Subtype.ext (p1AffineChart_fin0_inv i (W.unop.hom.le hw))
        change ab ⟨w, hw⟩ = (0 : p1An.presheaf.obj (op W.unop.left)) ⟨w, hw⟩
        rw [← evalAt_ofManifold _ _ W.unop.left _ hw 0, map_zero, ← hsw, ← hpt]
      · let g : p1An.presheaf.obj (op W.unop.left) := y.1
        have hg : ∀ hpW : p ∈ W.unop.left, p1An.evalAt W.unop.left p hpW g = 0 := y.2
        let g' : holoC.presheaf.obj (op W') :=
          (holomorphicSectionEquiv (E := ℂ) (M := ℂ) W').symm ⟨fun z ↦ g ⟨σ z.1, z.2⟩,
            (mdifferentiable_section_holomorphicLocallyRingedSpace W.unop.left g).comp hσ_mdiff⟩
        let G : ℂ → ℂ := fun z ↦ if hz : z ∈ W' then g' ⟨z, hz⟩ else 0
        have hG_ana : ∀ z ∈ W', AnalyticAt ℂ G z := fun z hz ↦ by
          obtain ⟨f, hf, hfeq⟩ := analyticAt_holomorphic_section W' g' z hz
          exact hf.congr (Filter.eventually_of_mem (W'.isOpen.mem_nhds hz) fun w hw ↦ by
            have hGw : G w = g' ⟨w, hw⟩ := by simp [G, show w ∈ W' from hw]
            rw [hGw, hfeq w hw])
        have hGz₀ : G z₀ = 0 := by
          by_cases hz₀ : z₀ ∈ W'
          · have hσp : σ z₀ = p := p1AffineChart_fin0_inv i hpU
            have hpW : p ∈ W.unop.left := hσp ▸ hz₀
            simp only [G, hz₀, ↓reduceDIte, g', holomorphicSectionEquiv_symm_apply_coe]
            rw [show (⟨σ z₀, hz₀⟩ : WL) = ⟨p, hpW⟩ from Subtype.ext hσp]
            have hgp := hg hpW; rwa [evalAt_ofManifold] at hgp
          · simp [G, hz₀]
        have hqMdiff : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ)
            (fun w : W.unop.left ↦ dslope G z₀ (Projectivization.affineChart (K := ℂ) i w.1 0)) :=
          fun w ↦ (((hG_ana _ (hσ_mem w.1 w.2)).dslope z₀).differentiableAt.mdifferentiableAt).comp
            w <| ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 1) (φ := fun _ ↦ ℂ)
              0).contDiff.contMDiff.comp <| contMDiffOn_univ.mp <|
              (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ∞).comp
                contMDiff_subtype_val.contMDiffOn fun x _ ↦ W.unop.hom.le x.2).mdifferentiable
                (by simp) w
        let q : p1An.presheaf.obj (op W.unop.left) :=
          (holomorphicSectionEquiv (E := Fin 1 → ℂ) (M := ℙ ℂ (Fin 2 → ℂ)) W.unop.left).symm
            ⟨_, hqMdiff⟩
        refine ⟨q, Subtype.ext ?_⟩
        change p1An.presheaf.map W.unop.hom.op hU * q = g
        apply (holomorphicSectionEquiv (E := Fin 1 → ℂ) (M := ℙ ℂ (Fin 2 → ℂ))
          W.unop.left).injective; ext ⟨w, hw⟩
        rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe]
        have hsw : (⟨σ (Projectivization.affineChart (K := ℂ) i w 0), hσ_mem w hw⟩ : WL) =
            ⟨w, hw⟩ := Subtype.ext (p1AffineChart_fin0_inv i (W.unop.hom.le hw))
        have hhWw : (p1An.presheaf.map W.unop.hom.op hU) ⟨w, hw⟩ =
            Projectivization.affineChart (K := ℂ) i w 0 - z₀ := by
          have hres := p1An.evalAt_res W.unop.hom w hw hU
          rwa [evalAt_ofManifold, evalAt_ofManifold, holomorphicSectionEquiv_symm_apply_coe] at hres
        change (p1An.presheaf.map W.unop.hom.op hU * q) ⟨w, hw⟩ = g ⟨w, hw⟩
        rw [← evalAt_ofManifold _ _ W.unop.left _ hw (p1An.presheaf.map W.unop.hom.op hU * q),
          map_mul, evalAt_ofManifold, evalAt_ofManifold, hhWw,
          holomorphicSectionEquiv_symm_apply_coe]
        have hdsl := sub_smul_dslope G z₀ (Projectivization.affineChart (K := ℂ) i w 0)
        rw [smul_eq_mul, hGz₀, sub_zero] at hdsl
        rw [hdsl]; simp only [G, hσ_mem w hw, ↓reduceDIte, g',
          holomorphicSectionEquiv_symm_apply_coe, hsw]
    refine (SheafOfModules.fullyFaithfulForget _).preimageIso <|
      PresheafOfModules.isoMk app fun {W₁ W₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
        Subtype.ext ?_
    let s' : p1An.presheaf.obj (op W₁.unop.left) := s
    change p1An.presheaf.map W₂.unop.hom.op hU * p1An.presheaf.map g.unop.left.op s' =
      p1An.presheaf.map g.unop.left.op (p1An.presheaf.map W₁.unop.hom.op hU * s')
    rw [map_mul, ← Functor.map_comp_apply, ← op_comp]; congr 2
  · let eW (W : (Over U)ᵒᵖ) : let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
        M₁.val.obj W ≃ₗ[R.obj.obj W] M₂.val.obj W :=
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      { toFun := fun s ↦ ⟨s, fun hpW ↦ absurd (W.unop.hom.le hpW) hpU⟩, invFun := fun s ↦ s.1
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let app (W : (Over U)ᵒᵖ) : M₁.val.obj W ≅ M₂.val.obj W :=
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      LinearEquiv.toModuleIso (eW W)
    exact (SheafOfModules.fullyFaithfulForget _).preimageIso <|
      PresheafOfModules.isoMk app fun {_ _} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Under standard Lean axioms, the ideal sheaf of any point `p` on `ℂℙ¹` is coherent. -/
instance instIsCoherentProjectiveLinePointIdealSheaf
    (p : ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (projectiveLinePointIdealSheaf p) := by
  have _ :
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent p1An.toLocallyRingedSpace :=
    isOkaCoherent_projectiveLine
  refine LocallyRingedSpace.Modules.IsCoherent.of_iSup_eq_top _ p1AffineOpen
    iSup_p1AffineOpen fun i ↦ ?_
  have hOka :
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
        (p1An.toLocallyRingedSpace.restrict (p1AffineOpen i).isOpenEmbedding) :=
    LocallyRingedSpace.IsOkaCoherent.restrict
      (p1An.toLocallyRingedSpace.ofRestrict (p1AffineOpen i).isOpenEmbedding)
  let e1 := ((LocallyRingedSpace.Modules.overFunctorEquiv p1An.toLocallyRingedSpace
    (p1AffineOpen i)).app (projectiveLinePointIdealSheaf p)).symm
  let e2 := (LocallyRingedSpace.Modules.overEquiv p1An.toLocallyRingedSpace
    (p1AffineOpen i)).functor.mapIso (p1PointIdealOverIsoUnit p i).symm
  let e3 := (LocallyRingedSpace.Modules.overFunctorEquiv p1An.toLocallyRingedSpace
    (p1AffineOpen i)).app (SheafOfModules.unit p1An.toLocallyRingedSpace.ringCatSheaf)
  let e4 := LocallyRingedSpace.Modules.restrictUnitIso
    (p1An.toLocallyRingedSpace.ofRestrict (p1AffineOpen i).isOpenEmbedding)
  exact @PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso _ _ _
    (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).symm hOka.isCoherent_unit

/-- Global holomorphic sections on `ℂℙ¹` fail to separate distinct points. -/
theorem not_separatesPoints_projectiveLine :
    ∃ x y : ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)), x ≠ y ∧
      ∀ f : (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).presheaf.obj (op ⊤),
        (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).evalAt ⊤ x (Opens.mem_top x) f =
          (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).evalAt ⊤ y (Opens.mem_top y) f := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (ℙ ℂ (Fin 2 → ℂ))
  refine ⟨x, y, hxy, fun f ↦ ?_⟩
  have hmd : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (fun z : ℙ ℂ (Fin 2 → ℂ) ↦ f ⟨z, trivial⟩) :=
    (mem_globalHolomorphicFunctions_iff_exists_section
      (E := Fin 1 → ℂ) (M := ℙ ℂ (Fin 2 → ℂ))).mpr ⟨f, fun _ ↦ rfl⟩
  simpa only [evalAt_ofManifold] using eq_const_of_mdifferentiable_of_compactSpace hmd x y

private lemma eq_zero_of_evalAt_compact (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [CompactSpace M] [ConnectedSpace M] (p : ofManifold E M)
    (f : (ofManifold E M).presheaf.obj (op ⊤))
    (hf : (ofManifold E M).evalAt ⊤ p (Opens.mem_top p) f = 0) : f = 0 := by
  rw [evalAt_ofManifold] at hf
  apply (holomorphicSectionEquiv (E := E) (M := M) ⊤).injective; ext ⟨w, hw⟩
  rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe,
    holomorphicSection_top_apply_eq f ⟨w, hw⟩ ⟨p, Opens.mem_top p⟩, hf,
    ← evalAt_ofManifold E M ⊤ w hw 0, map_zero]

private lemma eq_zero_of_unitHom_pointIdealSheaf_compact (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] [CompactSpace M] [ConnectedSpace M] (p : ofManifold E M)
    (f : SheafOfModules.unit (ofManifold E M).toLocallyRingedSpace.ringCatSheaf ⟶
      pointIdealSheaf (ofManifold E M) p) : f = 0 := by
  apply (pointIdealSheaf (ofManifold E M) p).unitHomEquiv.injective; ext U
  let σ := (pointIdealSheaf (ofManifold E M) p).unitHomEquiv f
  have hTop0 : σ.1 (op ⊤) = 0 := Subtype.ext <|
    eq_zero_of_evalAt_compact E M p (σ.1 (op ⊤)).1 ((σ.1 (op ⊤)).2 (Opens.mem_top p))
  have hU := σ.property (homOfLE (le_top : U.unop ≤ ⊤)).op; rw [hTop0] at hU
  exact hU.symm.trans (map_zero
    ((pointIdealSheaf (ofManifold E M) p).val.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom)

private lemma pointIdealSheaf_germ_ne_zero (X : ComplexAnalyticSpace) [T1Space X.carrier]
    {p q : X} (hqp : q ≠ p) :
    ∃ s : X.toLocallyRingedSpace.moduleStalk (pointIdealSheaf X p) q, s ≠ 0 := by
  let V : Opens X.carrier := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩
  let s₁ : (pointIdealSheaf X p).val.obj (op V) :=
    ⟨(1 : X.presheaf.obj (op V)), fun hpV ↦ absurd rfl hpV⟩
  let c : Cocone ((OpenNhds.inclusion q).op ⋙
      LocallyRingedSpace.modulePresheaf (pointIdealSheaf X p)) :=
    { pt := AddCommGrpCat.of ℂ
      ι :=
        { app := fun W ↦ AddCommGrpCat.ofHom
            { toFun := fun f ↦ X.evalAt (unop W).1 q (unop W).2 f.1
              map_zero' := map_zero _, map_add' := fun _ _ ↦ map_add _ _ _ }
          naturality := fun {W₁ W₂} f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
            X.evalAt_res ((OpenNhds.inclusion q).map f.unop) q (unop W₂).2 s.1 } }
  let evHom : X.toLocallyRingedSpace.moduleStalk (pointIdealSheaf X p) q ⟶
      AddCommGrpCat.of ℂ := colimit.desc _ c
  refine ⟨(LocallyRingedSpace.modulePresheaf (pointIdealSheaf X p)).germ V q hqp s₁,
    fun hzero ↦ ?_⟩
  have h1 : evHom ((LocallyRingedSpace.modulePresheaf
      (pointIdealSheaf X p)).germ V q hqp s₁) = 1 :=
    (congrArg (fun k ↦ k s₁) (colimit.ι_desc c (op ⟨V, hqp⟩))).trans
      (map_one (X.evalAt V q hqp))
  exact one_ne_zero (h1.symm.trans ((congrArg evHom hzero).trans (map_zero evHom.hom)))

private lemma not_surjective_moduleStalkMap_of_zero {Z : LocallyRingedSpace.{0}}
    {M N : Z.Modules} {x : Z} (φ : M ⟶ N) (hφ : φ = 0)
    (hne : ∃ s : Z.moduleStalk N x, s ≠ 0) :
    ¬ Function.Surjective (Z.moduleStalkMap φ x) := by
  subst hφ; rintro hsurj; obtain ⟨s, hs⟩ := hne; obtain ⟨g, hg⟩ := hsurj s
  rw [Z.moduleStalkMap_zero] at hg; exact hs hg.symm

/-- Sharpness witness for Cartan's Theorem A on non-Stein `ℂℙ¹`: for every point `p : ℂℙ¹`, the
coherent ideal sheaf `ℐ_p` is not generated at the stalk of any other point `q ≠ p` by global
sections (every morphism `𝒪_{ℂℙ¹}^{\oplus k} ⟶ ℐ_p` vanishes). -/
theorem not_cartan_a_projectiveLine_pointIdeal
    (p : ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) :
    ∃ q : ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)), ¬ ∃ (k : ℕ)
      (φ : SheafOfModules.free
        (R := (ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))).toLocallyRingedSpace.ringCatSheaf)
        (Fin k) ⟶ projectiveLinePointIdealSheaf p),
      Function.Surjective (LocallyRingedSpace.moduleStalkMap φ q) := by
  let P1An := ofManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))
  let p' : ℙ ℂ (Fin 2 → ℂ) := p; obtain ⟨q, hqp⟩ := exists_ne p'
  refine ⟨q, fun ⟨k, φ, hsurj⟩ ↦ ?_⟩
  have hφ0 : φ = 0 := free_hom_ext fun i ↦ by
    rw [Limits.comp_zero]
    exact eq_zero_of_unitHom_pointIdealSheaf_compact (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) p
      (SheafOfModules.ιFree i ≫ φ)
  have _ : T1Space P1An.carrier := inferInstanceAs (T1Space (ℙ ℂ (Fin 2 → ℂ)))
  exact not_surjective_moduleStalkMap_of_zero φ hφ0 (pointIdealSheaf_germ_ne_zero P1An hqp) hsurj

end ProjectiveLineSharpness
section CartanTheorems

private lemma unitToPushforwardObjUnit_subspaceι_app (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace) (U : Opens X.carrier)
    (s : X.presheaf.obj (op U)) :
    ((SheafOfModules.unitToPushforwardObjUnit I.subspaceι.toRingCatSheafHom).val.app (op U)) s =
      I.subspaceι.c.app (op U) s :=
  (SheafOfModules.unitToPushforwardObjUnit_val_app_apply I.subspaceι.toRingCatSheafHom
    (X := op U) (s : X.toLocallyRingedSpace.ringCatSheaf.obj.obj (op U))).trans <|
    congrArg (fun φ : X.toLocallyRingedSpace.ringCatSheaf.obj.obj (op U) ⟶ _ ↦ φ s)
      (NatTrans.congr_app (LocallyRingedSpace.Hom.toRingCatSheafHom_hom I.subspaceι) (op U))

/-- For any ideal sheaf `I` on a complex analytic space `X`, the canonical quotient map
`𝒪_X ⟶ ι_* 𝒪_{V(I)}` of `𝒪_X`-modules along `I.subspaceι` is an epimorphism. -/
theorem epi_unitToPushforward_subspaceι (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace) :
    Epi (SheafOfModules.unitToPushforwardObjUnit I.subspaceι.toRingCatSheafHom) := by
  refine (SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).epi_of_epi_map ?_
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi, TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  let t' : I.subspace.presheaf.obj (op ((Opens.map I.subspaceι.base).obj U)) := t
  by_cases hxS : x ∈ I.support
  · let z : I.subspace := ⟨x, hxS⟩
    have hzU : z ∈ (Opens.map I.subspaceι.base).obj U := hx
    obtain ⟨gGerm, hgGerm⟩ := I.surjective_subspaceι_stalkMap z
      (I.subspace.presheaf.germ ((Opens.map I.subspaceι.base).obj U) z hzU t')
    obtain ⟨W, hxW, s₀, hs₀⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf gGerm
    have hgerm : I.subspace.presheaf.germ ((Opens.map I.subspaceι.base).obj W) z hxW
        (I.subspaceι.c.app (op W) s₀) =
        I.subspace.presheaf.germ ((Opens.map I.subspaceι.base).obj U) z hzU t' := by
      rw [← LocallyRingedSpace.stalkMap_germ_apply I.subspaceι W z hxW s₀, hs₀]; exact hgGerm
    obtain ⟨VY, hzVY, iW, iU, hres⟩ :=
      TopCat.Presheaf.germ_eq I.subspace.presheaf z hxW hzU _ _ hgerm
    obtain ⟨W', hW'o, hW'eq⟩ := isOpen_induced_iff.mp VY.isOpen
    have hxW' : x ∈ W' := by change z.1 ∈ W'; rwa [← Set.mem_preimage, hW'eq]
    let V : Opens X.carrier := U ⊓ W ⊓ ⟨W', hW'o⟩
    have hVU : V ≤ U := inf_le_left.trans inf_le_left
    have hVW : V ≤ W := inf_le_left.trans inf_le_right
    have hV_VY : (Opens.map I.subspaceι.base).obj V ⟶ VY := homOfLE fun y hy ↦ by
      have hyW' : y.1 ∈ W' := I.subspaceι_base_apply y ▸ hy.2
      change y ∈ (VY : Set I.subspace.carrier); rwa [← hW'eq]
    refine ⟨V, hVU, ⟨X.presheaf.map (homOfLE hVW).op s₀, ?_⟩, ⟨⟨hx, hxW⟩, hxW'⟩⟩
    change ((SheafOfModules.unitToPushforwardObjUnit I.subspaceι.toRingCatSheafHom).val.app
        (op V)) (X.presheaf.map (homOfLE hVW).op s₀) =
      I.subspace.presheaf.map ((Opens.map I.subspaceι.base).map (homOfLE hVU)).op t'
    rw [unitToPushforwardObjUnit_subspaceι_app]
    have hnat : I.subspaceι.c.app (op V) (X.presheaf.map (homOfLE hVW).op s₀) =
        I.subspace.presheaf.map ((Opens.map I.subspaceι.base).map (homOfLE hVW)).op
          (I.subspaceι.c.app (op W) s₀) :=
      congrArg (fun f : X.presheaf.obj (op W) ⟶
          I.subspace.presheaf.obj (op ((Opens.map I.subspaceι.base).obj V)) ↦ f s₀)
        (I.subspaceι.c.naturality (homOfLE hVW).op)
    rw [hnat]
    have h1 := congrArg (I.subspace.presheaf.map hV_VY.op) hres; dsimp only at h1
    rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h1
  · let V : Opens X.carrier := U ⊓ ⟨I.supportᶜ, I.isClosed_support.isOpen_compl⟩
    refine ⟨V, inf_le_left, ⟨0, ?_⟩, ⟨hx, hxS⟩⟩
    exact TopCat.Presheaf.section_ext I.subspace.sheaf _ _ _ fun y hy ↦ absurd y.2 hy.2

/-- Surjectivity on global sections for any short exact sequence `0 → ℱ₁ → ℱ₂ → ℱ₃ → 0` of
`𝒪_X`-modules with `H¹(X, ℱ₁) = 0`. -/
theorem surjective_globalSections_of_shortExact_of_subsingleton_h1 (X : ComplexAnalyticSpace)
    (S : ShortComplex X.toLocallyRingedSpace.Modules) (hS : S.ShortExact)
    (hH1 : Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).obj S.X₁) 1)) :
    Function.Surjective (S.g.val.app (op ⊤)) := fun y ↦
  let _ : Subsingleton
      ((S.map (SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf)).X₁.H 1) := hH1
  CategoryTheory.Sheaf.H.longSequence_equiv₀_exact₃
    (TauCeti.SheafOfModules.shortExact_map_toSheaf hS) Limits.isTerminalTop y
    (Subsingleton.elim _ 0)

/-- Surjectivity of restriction `Γ(X, 𝒪_X) → Γ(V(I), 𝒪_{V(I)})` on global holomorphic sections
for any ideal sheaf `I` whose sheaf-of-modules kernel `𝒥` has `H¹(X, 𝒥) = 0`. -/
theorem surjective_subspace_globalSections_of_subsingleton_h1 (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hH1 : Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).obj
        (Limits.kernel (SheafOfModules.unitToPushforwardObjUnit
          I.subspaceι.toRingCatSheafHom))) 1)) :
    Function.Surjective (I.subspaceι.c.app (op ⊤)) := fun y ↦ by
  let π := SheafOfModules.unitToPushforwardObjUnit I.subspaceι.toRingCatSheafHom
  let S : ShortComplex X.toLocallyRingedSpace.Modules :=
    { X₁ := Limits.kernel π, X₂ := SheafOfModules.unit X.toLocallyRingedSpace.ringCatSheaf,
      X₃ := (I.subspaceι.pushforwardModule).obj (SheafOfModules.unit I.subspace.ringCatSheaf),
      f := Limits.kernel.ι π, g := π, zero := Limits.kernel.condition π }
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π)
    (inferInstance : Mono (Limits.kernel.ι π)) (epi_unitToPushforward_subspaceι X I)
  obtain ⟨s, hs⟩ := surjective_globalSections_of_shortExact_of_subsingleton_h1 X S hS hH1 y
  exact ⟨s, (unitToPushforwardObjUnit_subspaceι_app X I ⊤ s).symm.trans hs⟩

/-- **Cartan's Theorem B** (H. Cartan, *Séminaire Henri Cartan*, t. 4, 1951–1952, Exposé
XVIII–XIX; H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
Wissenschaften 236, Springer-Verlag, Berlin–Heidelberg–New York, 1979, Chapter IV, §1,
Theorem B): every coherent `𝒪_X`-module `ℱ` on a Stein complex analytic space `X` has
vanishing positive sheaf cohomology `H^q(X, ℱ) = 0` for all `q > 0`. -/
megatheorem cartan_theorem_b (X : ComplexAnalyticSpace) [IsSteinSpace X]
    (ℱ : X.toLocallyRingedSpace.Modules)
    [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ]
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).obj ℱ) q)

/-- **Cartan's Theorem A** (H. Cartan, *Séminaire Henri Cartan*, t. 4, 1951–1952, Exposé XVIII;
H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
Wissenschaften 236, Springer-Verlag, Berlin–Heidelberg–New York, 1979, Chapter IV, §2,
Theorem A): every coherent `𝒪_X`-module `ℱ` on a Stein complex analytic space `X` is generated
at every stalk `ℱ_x` as an `𝒪_{X,x}`-module by finitely many global sections `Γ(X, ℱ)`.
Deduced from Cartan's Theorem B via the maximal-ideal submodule `𝔪_x ℱ` and Nakayama's lemma. -/
@[megatheorem_corollary]
theorem cartan_theorem_a (X : ComplexAnalyticSpace) [IsSteinSpace X]
    (ℱ : X.toLocallyRingedSpace.Modules)
    [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ] :
    ∀ x : X, ∃ (k : ℕ)
      (φ : SheafOfModules.free (R := X.toLocallyRingedSpace.ringCatSheaf) (Fin k) ⟶ ℱ),
      Function.Surjective (LocallyRingedSpace.moduleStalkMap φ x) := by
  have _ : T1Space X.carrier := (‹IsSteinSpace X›).t2.t1Space
  exact exists_free_surjective_moduleStalkMap_of_subsingleton_h1 X
    (fun 𝒢 _ ↦ cartan_theorem_b X 𝒢 1 one_pos) ℱ

/-- Every short exact sequence `0 → ℱ₁ → ℱ₂ → ℱ₃ → 0` of `𝒪_X`-modules on a Stein space `X`
with `ℱ₁` coherent induces a surjection `Γ(X, ℱ₂) ↠ Γ(X, ℱ₃)` on global sections. -/
@[megatheorem_corollary]
theorem surjective_globalSections_of_shortExact_of_isSteinSpace (X : ComplexAnalyticSpace)
    [IsSteinSpace X] (S : ShortComplex X.toLocallyRingedSpace.Modules) (hS : S.ShortExact)
    [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent S.X₁] :
    Function.Surjective (S.g.val.app (op ⊤)) :=
  surjective_globalSections_of_shortExact_of_subsingleton_h1 X S hS
    (cartan_theorem_b X S.X₁ 1 one_pos)

/-- Every closed subspace `V(I) ↪ X` of a Stein space `X` whose ideal sheaf kernel is coherent
has surjective restriction `Γ(X, 𝒪_X) ↠ Γ(V(I), 𝒪_{V(I)})` on global holomorphic functions. -/
@[megatheorem_corollary]
theorem surjective_subspace_globalSections_of_isSteinSpace (X : ComplexAnalyticSpace)
    [IsSteinSpace X] (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    [hJ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (Limits.kernel (SheafOfModules.unitToPushforwardObjUnit I.subspaceι.toRingCatSheafHom))] :
    Function.Surjective (I.subspaceι.c.app (op ⊤)) :=
  surjective_subspace_globalSections_of_subsingleton_h1 X I
    (@cartan_theorem_b X _ _ hJ 1 one_pos)

end CartanTheorems
end PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
