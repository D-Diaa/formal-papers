module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stereotype Dual Spaces, Biduality, and the Self-Dual Category of Stereotype Spaces

For a topological vector space `X` over `𝕜` (`[RCLike 𝕜]`), the **stereotype dual** `Stereotype.Dual
𝕜 X` is the space of continuous `𝕜`-linear functionals `X →L[𝕜] 𝕜` endowed with the topology of
uniform convergence on totally bounded subsets of `X`. A space `X` is a **stereotype space**
(`Stereotype.IsStereotypeSpace 𝕜 X`) if the canonical evaluation map `x ↦ (f ↦ f x)` lifts to a
topological linear isomorphism `X ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X)`.

## Main declarations

* `Stereotype.totallyBoundedSets`: the bornology-like family of totally bounded subsets of a
  topological additive group `X` (with respect to its canonical right uniformity), together with
  covering, directedness, von Neumann boundedness, and continuous-linear image stability.
* `Stereotype.Dual`, `Stereotype.Dual.toUniformCLMEquiv`, `Stereotype.Dual.map`,
  `Stereotype.Dual.congr`: the stereotype dual `X⋆`, its locally convex Hausdorff topological
  module structure, and contravariant functoriality.
* `Stereotype.polar`, `Stereotype.prepolar`: polar and prepolar operations between `X` and `Dual 𝕜
  X`, with union-to-intersection, scalar-inversion, convexity, balancedness, and closedness laws.
* `Stereotype.evalDual`, `Stereotype.evalLinear`, `Stereotype.IsStereotypeSpace`,
  `Stereotype.bidualEquiv`, `Stereotype.dualProdEquiv`, `Stereotype.dualPiEquiv`: canonical
  evaluation into the stereotype bidual, the stereotype space class, automatic Hausdorffness and
  local convexity, reflexivity of `Dual 𝕜 X`, ground-field instance `IsStereotypeSpace 𝕜 𝕜`,
  stability under continuous linear equivalences, binary products, finite products, and all
  finite-dimensional Hausdorff topological vector spaces.
* `Stereotype.StereotypeCat`, `Stereotype.dualFunctor`, `Stereotype.dualityEquivalence`: the
  bundled category `Ste_𝕜` of stereotype spaces and its contravariant Pontryagin-type self-duality
  `(StereotypeCat 𝕜)ᵒᵖ ≌ StereotypeCat 𝕜`.
-/

public section

open Filter Function Set Topology
open scoped Pointwise UniformConvergenceCLM

universe u v w

namespace Stereotype

section TotallyBoundedFamily

/-- The family of **totally bounded subsets** of a topological additive group `X` with respect to
its canonical right uniformity. -/
def totallyBoundedSets (X : Type v) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] : Set (Set X) :=
  Set.ofPred (@TotallyBounded X (IsTopologicalAddGroup.rightUniformSpace X))

/-- Definitional unfolding of `Stereotype.totallyBoundedSets`. -/
theorem totallyBoundedSets_def (X : Type v) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] :
    totallyBoundedSets X =
      Set.ofPred (@TotallyBounded X (IsTopologicalAddGroup.rightUniformSpace X)) := by
  rfl

variable {𝕜 : Type u} [NormedField 𝕜]
variable {X : Type v} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
variable {Y : Type w} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- On a uniform additive group, membership in `totallyBoundedSets Z` agrees with `TotallyBounded`.
-/
@[simp]
theorem mem_totallyBoundedSets_iff_of_uniform {Z : Type v} [AddCommGroup Z] [UniformSpace Z]
    [IsUniformAddGroup Z] {S : Set Z} :
    S ∈ totallyBoundedSets Z ↔ TotallyBounded S := by
  change @TotallyBounded Z (IsTopologicalAddGroup.rightUniformSpace Z) S ↔ TotallyBounded S
  rw [IsUniformAddGroup.rightUniformSpace_eq]

/-- The empty set belongs to `totallyBoundedSets X`. -/
@[simp]
theorem empty_mem_totallyBoundedSets : (∅ : Set X) ∈ totallyBoundedSets X :=
  @totallyBounded_empty X (IsTopologicalAddGroup.rightUniformSpace X)

/-- Every singleton `{x}` belongs to `totallyBoundedSets X`. -/
@[simp]
theorem singleton_mem_totallyBoundedSets (x : X) : ({x} : Set X) ∈ totallyBoundedSets X :=
  @totallyBounded_singleton X (IsTopologicalAddGroup.rightUniformSpace X) x

/-- Every finite subset belongs to `totallyBoundedSets X`. -/
theorem finite_mem_totallyBoundedSets {S : Set X} (hS : S.Finite) : S ∈ totallyBoundedSets X :=
  @Set.Finite.totallyBounded X (IsTopologicalAddGroup.rightUniformSpace X) S hS

/-- Every compact subset belongs to `totallyBoundedSets X`. -/
theorem isCompact_mem_totallyBoundedSets {S : Set X} (hS : IsCompact S) :
    S ∈ totallyBoundedSets X := by
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  exact hS.totallyBounded

/-- `totallyBoundedSets X` is nonempty. -/
theorem nonempty_totallyBoundedSets : (totallyBoundedSets X).Nonempty :=
  ⟨∅, empty_mem_totallyBoundedSets⟩

/-- `totallyBoundedSets X` is closed under binary unions. -/
theorem union_mem_totallyBoundedSets {S T : Set X}
    (hS : S ∈ totallyBoundedSets X) (hT : T ∈ totallyBoundedSets X) :
    S ∪ T ∈ totallyBoundedSets X :=
  @TotallyBounded.union X (IsTopologicalAddGroup.rightUniformSpace X) S T hS hT

/-- `totallyBoundedSets X` is upward directed under inclusion. -/
theorem directedOn_totallyBoundedSets : DirectedOn (· ⊆ ·) (totallyBoundedSets X) :=
  directedOn_of_sup_mem fun _ _ ↦ union_mem_totallyBoundedSets

/-- The union of all sets in `totallyBoundedSets X` covers `X`. -/
@[simp]
theorem sUnion_totallyBoundedSets : ⋃₀ totallyBoundedSets X = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x ↦ ⟨{x}, singleton_mem_totallyBoundedSets x, rfl⟩

/-- Every subset in `totallyBoundedSets X` is von Neumann bounded when scalar multiplication is
continuous. -/
theorem isVonNBounded_of_mem_totallyBoundedSets [Module 𝕜 X] [ContinuousSMul 𝕜 X]
    {S : Set X} (hS : S ∈ totallyBoundedSets X) : Bornology.IsVonNBounded 𝕜 S := by
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  exact hS.isVonNBounded 𝕜

/-- Continuous linear maps send totally bounded sets to totally bounded sets. -/
theorem mapsTo_image_totallyBoundedSets [Module 𝕜 X] [Module 𝕜 Y] (L : X →L[𝕜] Y) :
    MapsTo (L '' ·) (totallyBoundedSets X) (totallyBoundedSets Y) := by
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have _ : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have huc : UniformContinuous L :=
    uniformContinuous_addMonoidHom_of_continuous L.continuous
  intro S hS
  exact hS.image huc

end TotallyBoundedFamily

section DualSpace

/-- The **stereotype dual** `X⋆` of a topological `𝕜`-module `X`, consisting of continuous
`𝕜`-linear functionals `X →L[𝕜] 𝕜` endowed with the topology of uniform convergence on totally
bounded subsets of `X`. -/
structure Dual (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] where
  /-- Construct an element of the stereotype dual from a continuous linear functional. -/
  ofCLM ::
  /-- Underlying continuous `𝕜`-linear functional `X →L[𝕜] 𝕜`. -/
  toCLM : X →L[𝕜] 𝕜

section BasicInstances

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
variable {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- Coercion of `Dual 𝕜 X` to functions `X → 𝕜`. -/
instance Dual.instFunLike : FunLike (Dual 𝕜 X) X 𝕜 where
  coe f := f.toCLM
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- Extensionality for `Dual 𝕜 X`. -/
@[ext]
theorem Dual.ext {f g : Dual 𝕜 X} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Continuous linear map class instance for `Dual 𝕜 X`. -/
instance Dual.instContinuousLinearMapClass : ContinuousLinearMapClass (Dual 𝕜 X) 𝕜 X 𝕜 where
  map_add f := f.toCLM.map_add
  map_smulₛₗ f := f.toCLM.map_smul
  map_continuous f := f.toCLM.cont

@[simp]
theorem Dual.coe_ofCLM (f : X →L[𝕜] 𝕜) : ⇑(Dual.ofCLM f) = ⇑f := by rfl

@[simp]
theorem Dual.ofCLM_apply (f : X →L[𝕜] 𝕜) (x : X) : (Dual.ofCLM f) x = f x := by rfl

@[simp]
theorem Dual.toCLM_apply (f : Dual 𝕜 X) (x : X) : f.toCLM x = f x := by rfl

@[simp]
theorem Dual.ofCLM_toCLM (f : Dual 𝕜 X) : Dual.ofCLM f.toCLM = f := by rfl

/-- Zero functional in `Dual 𝕜 X`. -/
instance Dual.instZero : Zero (Dual 𝕜 X) := ⟨⟨0⟩⟩

/-- Addition of functionals in `Dual 𝕜 X`. -/
instance Dual.instAdd : Add (Dual 𝕜 X) := ⟨fun f g ↦ ⟨f.toCLM + g.toCLM⟩⟩

/-- Negation of functionals in `Dual 𝕜 X`. -/
instance Dual.instNeg : Neg (Dual 𝕜 X) := ⟨fun f ↦ ⟨-f.toCLM⟩⟩

/-- Subtraction of functionals in `Dual 𝕜 X`. -/
instance Dual.instSub : Sub (Dual 𝕜 X) := ⟨fun f g ↦ ⟨f.toCLM - g.toCLM⟩⟩

/-- Scalar multiplication on `Dual 𝕜 X` by any scalar `M` acting continuously on `𝕜`. -/
instance Dual.instSMul {M : Type*} [Monoid M] [DistribMulAction M 𝕜] [SMulCommClass 𝕜 M 𝕜]
    [ContinuousConstSMul M 𝕜] : SMul M (Dual 𝕜 X) :=
  ⟨fun c f ↦ ⟨c • f.toCLM⟩⟩

@[simp] theorem Dual.zero_apply (x : X) : (0 : Dual 𝕜 X) x = 0 := by rfl

@[simp] theorem Dual.add_apply (f g : Dual 𝕜 X) (x : X) : (f + g) x = f x + g x := by rfl

@[simp] theorem Dual.neg_apply (f : Dual 𝕜 X) (x : X) : (-f) x = -f x := by rfl

@[simp] theorem Dual.sub_apply (f g : Dual 𝕜 X) (x : X) : (f - g) x = f x - g x := by rfl

@[simp]
theorem Dual.smul_apply {M : Type*} [Monoid M] [DistribMulAction M 𝕜] [SMulCommClass 𝕜 M 𝕜]
    [ContinuousConstSMul M 𝕜] (c : M) (f : Dual 𝕜 X) (x : X) :
    (c • f) x = c • f x := by rfl

/-- Additive commutative group structure on `Dual 𝕜 X`. -/
instance Dual.instAddCommGroup : AddCommGroup (Dual 𝕜 X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `R`-module structure on `Dual 𝕜 X` for any semiring `R` commuting with `𝕜` on `𝕜`. -/
instance Dual.instModule {R : Type*} [Semiring R] [Module R 𝕜] [SMulCommClass 𝕜 R 𝕜]
    [ContinuousConstSMul R 𝕜] : Module R (Dual 𝕜 X) where
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

/-- Scalar tower `ℝ → 𝕜 → Dual 𝕜 X`. -/
instance Dual.instIsScalarTowerReal : IsScalarTower ℝ 𝕜 (Dual 𝕜 X) :=
  ⟨fun r c f ↦ by ext x; exact smul_assoc r c (f x)⟩

@[simp]
theorem Dual.sum_apply {α : Type*} (s : Finset α) (F : α → Dual 𝕜 X) (x : X) :
    (∑ a ∈ s, F a) x = ∑ a ∈ s, F a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Topology on `Dual 𝕜 X` induced from `X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜`. -/
instance Dual.instTopologicalSpace : TopologicalSpace (Dual 𝕜 X) :=
  TopologicalSpace.induced
    (fun f : Dual 𝕜 X ↦
      ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜 (totallyBoundedSets X) f.toCLM)
    inferInstance

variable (𝕜 X) in
/-- Canonical topological linear isomorphism between `Dual 𝕜 X` and
`X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜`. -/
def Dual.toUniformCLMEquiv :
    Dual 𝕜 X ≃L[𝕜] (X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) where
  toFun f :=
    ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜 (totallyBoundedSets X) f.toCLM
  invFun g :=
    ⟨(ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜 (totallyBoundedSets X)).symm g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem Dual.toUniformCLMEquiv_apply (f : Dual 𝕜 X) (x : X) :
    Dual.toUniformCLMEquiv 𝕜 X f x = f x := by rfl

@[simp]
theorem Dual.toUniformCLMEquiv_symm_apply (g : X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) (x : X) :
    (Dual.toUniformCLMEquiv 𝕜 X).symm g x = g x := by rfl

/-- `Dual 𝕜 X` is a topological additive group. -/
instance Dual.instIsTopologicalAddGroup : IsTopologicalAddGroup (Dual 𝕜 X) where
  continuous_add := by
    rw [(Dual.toUniformCLMEquiv 𝕜 X).toHomeomorph.isInducing.continuous_iff]
    exact (((Dual.toUniformCLMEquiv 𝕜 X).continuous.comp continuous_fst).add
      ((Dual.toUniformCLMEquiv 𝕜 X).continuous.comp continuous_snd))
  continuous_neg := by
    rw [(Dual.toUniformCLMEquiv 𝕜 X).toHomeomorph.isInducing.continuous_iff]
    exact (Dual.toUniformCLMEquiv 𝕜 X).continuous.neg

/-- `Dual 𝕜 X` is Hausdorff (`T2Space`) because singletons cover `X`. -/
instance Dual.instT2Space : T2Space (Dual 𝕜 X) :=
  have _ : T2Space (X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) :=
    UniformConvergenceCLM.t2Space (RingHom.id 𝕜) 𝕜 (totallyBoundedSets X) sUnion_totallyBoundedSets
  (Dual.toUniformCLMEquiv 𝕜 X).toHomeomorph.isEmbedding.t2Space

/-- Pointwise evaluation `f ↦ f x` is continuous on `Dual 𝕜 X` for every `x : X`. -/
theorem Dual.continuous_eval (x : X) : Continuous (fun f : Dual 𝕜 X ↦ f x) := by
  have _ : ContinuousEvalConst (X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) X 𝕜 :=
    UniformConvergenceCLM.continuousEvalConst (RingHom.id 𝕜) 𝕜 (totallyBoundedSets X)
      sUnion_totallyBoundedSets
  simpa [Function.comp_def] using
    (continuous_eval_const (F := X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) x).comp
      (Dual.toUniformCLMEquiv 𝕜 X).continuous

/-- `Dual 𝕜 X` has continuous scalar multiplication by `𝕜` whenever `X` has continuous scalar
multiplication by `𝕜`. -/
instance Dual.instContinuousSMul [ContinuousSMul 𝕜 X] : ContinuousSMul 𝕜 (Dual 𝕜 X) :=
  have _ : ContinuousSMul 𝕜 (X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) :=
    UniformConvergenceCLM.continuousSMul (RingHom.id 𝕜) 𝕜 (totallyBoundedSets X)
      fun _ hS ↦ isVonNBounded_of_mem_totallyBoundedSets hS
  (Dual.toUniformCLMEquiv 𝕜 X).toHomeomorph.isInducing.continuousSMul continuous_id
    (by intro c f; rfl)

/-- `Dual 𝕜 X` has continuous real scalar multiplication whenever `X` has continuous `𝕜`-scalar
multiplication. -/
instance Dual.instContinuousSMulReal [ContinuousSMul 𝕜 X] : ContinuousSMul ℝ (Dual 𝕜 X) :=
  IsScalarTower.continuousSMul 𝕜

/-- `Dual 𝕜 X` is a locally convex real topological vector space. -/
instance Dual.instLocallyConvexSpace : LocallyConvexSpace ℝ (Dual 𝕜 X) := by
  have _ : LocallyConvexSpace ℝ (X →Lᵤ[𝕜, totallyBoundedSets X] 𝕜) :=
    UniformConvergenceCLM.locallyConvexSpace ℝ (totallyBoundedSets X)
      nonempty_totallyBoundedSets directedOn_totallyBoundedSets
  exact Topology.IsInducing.locallyConvexSpace
    (f := (Dual.toUniformCLMEquiv 𝕜 X).toLinearEquiv.toLinearMap.restrictScalars ℝ)
    (Dual.toUniformCLMEquiv 𝕜 X).toHomeomorph.isInducing

/-- **Contravariant stereotype dual map** `L⋆ : Dual 𝕜 Y →L[𝕜] Dual 𝕜 X` induced by a continuous
linear map `L : X →L[𝕜] Y`. -/
def Dual.map (L : X →L[𝕜] Y) : Dual 𝕜 Y →L[𝕜] Dual 𝕜 X :=
  ((Dual.toUniformCLMEquiv 𝕜 X).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.precompUniformConvergenceCLM 𝕜 (totallyBoundedSets X)
      (totallyBoundedSets Y) L (mapsTo_image_totallyBoundedSets L))).comp
    (Dual.toUniformCLMEquiv 𝕜 Y).toContinuousLinearMap

@[simp]
theorem Dual.map_apply (L : X →L[𝕜] Y) (f : Dual 𝕜 Y) (x : X) :
    Dual.map L f x = f (L x) := by rfl

@[simp]
theorem Dual.map_id : Dual.map (ContinuousLinearMap.id 𝕜 X) = ContinuousLinearMap.id 𝕜 (Dual 𝕜 X) :=
  by ext f x; rfl

theorem Dual.map_comp {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] (M : Y →L[𝕜] Z) (L : X →L[𝕜] Y) :
    Dual.map (M.comp L) = (Dual.map L).comp (Dual.map M) := by
  ext f x; rfl

/-- **Stereotype dual equivalence** `e⋆ : Dual 𝕜 Y ≃L[𝕜] Dual 𝕜 X` induced by a continuous linear
equivalence `e : X ≃L[𝕜] Y`. -/
def Dual.congr (e : X ≃L[𝕜] Y) : Dual 𝕜 Y ≃L[𝕜] Dual 𝕜 X where
  toFun := Dual.map e.toContinuousLinearMap
  invFun := Dual.map e.symm.toContinuousLinearMap
  map_add' := (Dual.map e.toContinuousLinearMap).map_add
  map_smul' := (Dual.map e.toContinuousLinearMap).map_smul
  left_inv f := by ext y; simp
  right_inv f := by ext x; simp
  continuous_toFun := (Dual.map e.toContinuousLinearMap).continuous
  continuous_invFun := (Dual.map e.symm.toContinuousLinearMap).continuous

@[simp]
theorem Dual.congr_apply (e : X ≃L[𝕜] Y) (f : Dual 𝕜 Y) (x : X) :
    Dual.congr e f x = f (e x) := by rfl

@[simp]
theorem Dual.congr_symm_apply (e : X ≃L[𝕜] Y) (f : Dual 𝕜 X) (y : Y) :
    (Dual.congr e).symm f y = f (e.symm y) := by rfl

end BasicInstances

end DualSpace

section Polars

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]

/-- The **polar** `A° = {f ∈ Dual 𝕜 X | ∀ x ∈ A, ‖f x‖ ≤ 1}` of a subset `A ⊆ X`. -/
def polar (A : Set X) : Set (Dual 𝕜 X) :=
  {f : Dual 𝕜 X | ∀ x ∈ A, ‖f x‖ ≤ 1}

/-- Membership characterization for `Stereotype.polar`. -/
@[simp, grind =]
theorem mem_polar_iff {A : Set X} {f : Dual 𝕜 X} :
    f ∈ polar (𝕜 := 𝕜) A ↔ ∀ x ∈ A, ‖f x‖ ≤ 1 := Iff.rfl

/-- The **prepolar** `°F = {x ∈ X | ∀ f ∈ F, ‖f x‖ ≤ 1}` of a subset `F ⊆ Dual 𝕜 X`. -/
def prepolar (F : Set (Dual 𝕜 X)) : Set X :=
  {x : X | ∀ f ∈ F, ‖f x‖ ≤ 1}

/-- Membership characterization for `Stereotype.prepolar`. -/
@[simp, grind =]
theorem mem_prepolar_iff {F : Set (Dual 𝕜 X)} {x : X} :
    x ∈ prepolar F ↔ ∀ f ∈ F, ‖f x‖ ≤ 1 := Iff.rfl

/-- `(A ∪ B)° = A° ∩ B°`. -/
@[simp]
theorem polar_union (A B : Set X) :
    polar (𝕜 := 𝕜) (A ∪ B) = polar (𝕜 := 𝕜) A ∩ polar (𝕜 := 𝕜) B := by
  ext f; simp [or_imp, forall_and]

/-- `(c • A)° = c⁻¹ • A°` for every nonzero scalar `c : 𝕜`. -/
theorem polar_smul {c : 𝕜} (hc : c ≠ 0) (A : Set X) :
    polar (𝕜 := 𝕜) (c • A) = c⁻¹ • polar (𝕜 := 𝕜) A := by
  ext f
  constructor
  · intro hf
    refine ⟨c • f, fun x hx ↦ ?_, inv_smul_smul₀ hc f⟩
    simpa [map_smul] using hf (c • x) ⟨x, hx, rfl⟩
  · rintro ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    calc
      ‖(c⁻¹ • g) (c • x)‖ = ‖c⁻¹ • (c • g x)‖ := by rw [Dual.smul_apply, map_smul]
      _ = ‖(c⁻¹ * c) • g x‖ := by rw [smul_smul]
      _ = ‖g x‖ := by rw [inv_mul_cancel₀ hc, one_smul]
      _ ≤ 1 := hg x hx

/-- Every polar `A°` is convex over `ℝ`. -/
theorem convex_polar (A : Set X) : Convex ℝ (polar (𝕜 := 𝕜) A) := by
  intro f hf g hg a b ha hb hab x hx
  calc
    ‖(a • f + b • g) x‖ = ‖a • f x + b • g x‖ := rfl
    _ ≤ ‖a • f x‖ + ‖b • g x‖ := norm_add_le _ _
    _ = a * ‖f x‖ + b * ‖g x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hf x hx; exact hg x hx]
    _ = 1 := by linarith

/-- Every polar `A°` is balanced over `𝕜`. -/
theorem balanced_polar (A : Set X) : Balanced 𝕜 (polar (𝕜 := 𝕜) A) := by
  rintro c hc _ ⟨f, hf, rfl⟩ x hx
  calc
    ‖(c • f) x‖ = ‖c‖ * ‖f x‖ := norm_smul c (f x)
    _ ≤ 1 * 1 := mul_le_mul hc (hf x hx) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every polar `A°` is closed in `Dual 𝕜 X`. -/
theorem isClosed_polar (A : Set X) : IsClosed (polar (𝕜 := 𝕜) A) := by
  have heq : polar (𝕜 := 𝕜) A = ⋂ x ∈ A, {f : Dual 𝕜 X | ‖f x‖ ≤ 1} := by
    ext f; simp
  rw [heq]
  exact isClosed_biInter fun x _ ↦ isClosed_le (continuous_norm.comp (Dual.continuous_eval x))
    continuous_const

/-- `A ⊆ °(A°)` for every subset `A ⊆ X`. -/
theorem subset_prepolar_polar (A : Set X) : A ⊆ prepolar (polar (𝕜 := 𝕜) A) :=
  fun x hx _ hf ↦ hf x hx

end Polars

section StereotypeClass

section EvaluationAndClass

variable (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [IsTopologicalAddGroup X]

/-- Pointwise evaluation `f ↦ f x` packaged as an element of the stereotype bidual
`Dual 𝕜 (Dual 𝕜 X)`. -/
def evalDual (x : X) : Dual 𝕜 (Dual 𝕜 X) :=
  ⟨{ toFun := fun f ↦ f x
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     cont := Dual.continuous_eval x }⟩

@[simp]
theorem evalDual_apply (x : X) (f : Dual 𝕜 X) : evalDual 𝕜 X x f = f x := by rfl

/-- Canonical `𝕜`-linear evaluation map `i_X : X →ₗ[𝕜] Dual 𝕜 (Dual 𝕜 X)`. -/
def evalLinear : X →ₗ[𝕜] Dual 𝕜 (Dual 𝕜 X) where
  toFun := evalDual 𝕜 X
  map_add' x y := by ext f; exact map_add f x y
  map_smul' c x := by ext f; exact map_smul f c x

@[simp]
theorem evalLinear_apply (x : X) (f : Dual 𝕜 X) : evalLinear 𝕜 X x f = f x := by rfl

/-- A topological `𝕜`-module `X` is a **stereotype space** (`(X⋆)⋆ ≅ X`) if the canonical
evaluation map `x ↦ (f ↦ f x)` lifts to a topological linear isomorphism
`X ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X)`. -/
class IsStereotypeSpace [ContinuousSMul 𝕜 X] : Prop where
  /-- Existence of a topological linear equivalence `X ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X)` realizing
  pointwise evaluation. -/
  exists_bidualEquiv : ∃ e : X ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X), ∀ (x : X) (f : Dual 𝕜 X), e x f = f x

end EvaluationAndClass

section GroundField

/-- Canonical isomorphism `Dual 𝕜 𝕜 ≃L[𝕜] 𝕜` evaluating a functional at `1 : 𝕜`. -/
def dualSelfEquiv (𝕜 : Type u) [RCLike 𝕜] : Dual 𝕜 𝕜 ≃L[𝕜] 𝕜 where
  toFun f := f 1
  invFun c := c • ⟨ContinuousLinearMap.id 𝕜 𝕜⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    calc
      (f 1 • (⟨ContinuousLinearMap.id 𝕜 𝕜⟩ : Dual 𝕜 𝕜)) x = f 1 * x := by simp [smul_eq_mul]
      _ = x * f 1 := mul_comm _ _
      _ = x • f 1 := (smul_eq_mul x (f 1)).symm
      _ = f (x • 1) := (map_smul f x 1).symm
      _ = f x := by rw [smul_eq_mul, mul_one]
  right_inv c := by simp
  continuous_toFun := Dual.continuous_eval 1
  continuous_invFun :=
    ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (⟨ContinuousLinearMap.id 𝕜 𝕜⟩ : Dual 𝕜 𝕜)).continuous

@[simp]
theorem dualSelfEquiv_apply {𝕜 : Type u} [RCLike 𝕜] (f : Dual 𝕜 𝕜) :
    dualSelfEquiv 𝕜 f = f 1 := by rfl

@[simp]
theorem dualSelfEquiv_symm_apply {𝕜 : Type u} [RCLike 𝕜] (c x : 𝕜) :
    (dualSelfEquiv 𝕜).symm c x = c * x :=
  smul_eq_mul c x

/-- **Ground field instance**: every `RCLike` scalar field `𝕜` (such as `ℝ` or `ℂ`) is a stereotype
space over itself. -/
instance instIsStereotypeSpaceSelf (𝕜 : Type u) [RCLike 𝕜] : IsStereotypeSpace 𝕜 𝕜 where
  exists_bidualEquiv := by
    refine ⟨(dualSelfEquiv 𝕜).symm.trans (Dual.congr (dualSelfEquiv 𝕜)), fun x f ↦ ?_⟩
    calc
      ((dualSelfEquiv 𝕜).symm.trans (Dual.congr (dualSelfEquiv 𝕜))) x f
        = (dualSelfEquiv 𝕜).symm x (f 1) := by simp
      _ = x * f 1 := dualSelfEquiv_symm_apply x (f 1)
      _ = x • f 1 := (smul_eq_mul x (f 1)).symm
      _ = f (x • 1) := (map_smul f x 1).symm
      _ = f x := by rw [smul_eq_mul, mul_one]

end GroundField

section Permanence

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]

variable (𝕜 X) in
/-- Canonical bidual topological linear isomorphism `X ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X)` of a stereotype
space `X`. -/
noncomputable def bidualEquiv [ContinuousSMul 𝕜 X] [IsStereotypeSpace 𝕜 X] :
    X ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X) :=
  (IsStereotypeSpace.exists_bidualEquiv (𝕜 := 𝕜) (X := X)).choose

@[simp]
theorem bidualEquiv_apply [ContinuousSMul 𝕜 X] [IsStereotypeSpace 𝕜 X]
    (x : X) (f : Dual 𝕜 X) : bidualEquiv 𝕜 X x f = f x :=
  (IsStereotypeSpace.exists_bidualEquiv (𝕜 := 𝕜) (X := X)).choose_spec x f

/-- Every stereotype space is Hausdorff (`T2Space`). -/
theorem IsStereotypeSpace.t2Space [ContinuousSMul 𝕜 X] [IsStereotypeSpace 𝕜 X] : T2Space X :=
  (bidualEquiv 𝕜 X).toHomeomorph.isEmbedding.t2Space

/-- Every stereotype space is locally convex over `ℝ`. -/
theorem IsStereotypeSpace.locallyConvexSpace [ContinuousSMul 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [IsStereotypeSpace 𝕜 X] : LocallyConvexSpace ℝ X :=
  Topology.IsInducing.locallyConvexSpace
    (f := (bidualEquiv 𝕜 X).toLinearEquiv.toLinearMap.restrictScalars ℝ)
    (bidualEquiv 𝕜 X).toHomeomorph.isInducing

/-- **Duality permanence**: if `X` is a stereotype space, then its stereotype dual `Dual 𝕜 X` is
also a stereotype space. -/
instance instIsStereotypeSpaceDual [ContinuousSMul 𝕜 X] [IsStereotypeSpace 𝕜 X] :
    IsStereotypeSpace 𝕜 (Dual 𝕜 X) where
  exists_bidualEquiv := by
    refine ⟨(Dual.congr (bidualEquiv 𝕜 X)).symm, fun f Φ ↦ ?_⟩
    calc
      (Dual.congr (bidualEquiv 𝕜 X)).symm f Φ
        = f ((bidualEquiv 𝕜 X).symm Φ) := Dual.congr_symm_apply (bidualEquiv 𝕜 X) f Φ
      _ = bidualEquiv 𝕜 X ((bidualEquiv 𝕜 X).symm Φ) f := (bidualEquiv_apply _ f).symm
      _ = Φ f := by rw [(bidualEquiv 𝕜 X).apply_symm_apply]

/-- **Isomorphism invariance**: `IsStereotypeSpace` transfers across continuous `𝕜`-linear
equivalences. -/
theorem IsStereotypeSpace.of_continuousLinearEquiv {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 X] [ContinuousSMul 𝕜 Y]
    (e : X ≃L[𝕜] Y) [IsStereotypeSpace 𝕜 X] : IsStereotypeSpace 𝕜 Y where
  exists_bidualEquiv := by
    refine ⟨(e.symm.trans (bidualEquiv 𝕜 X)).trans (Dual.congr (Dual.congr e)), fun y f ↦ ?_⟩
    simp

/-- Canonical stereotype dual decomposition `Dual 𝕜 (X × Y) ≃L[𝕜] Dual 𝕜 X × Dual 𝕜 Y`. -/
def dualProdEquiv {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] : Dual 𝕜 (X × Y) ≃L[𝕜] (Dual 𝕜 X × Dual 𝕜 Y) :=
  let fwd :=
    (Dual.map (ContinuousLinearMap.inl 𝕜 X Y)).prod (Dual.map (ContinuousLinearMap.inr 𝕜 X Y))
  let bwd :=
    (Dual.map (ContinuousLinearMap.fst 𝕜 X Y)).coprod (Dual.map (ContinuousLinearMap.snd 𝕜 X Y))
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    left_inv := fun f ↦ by
      ext ⟨x, y⟩
      calc
        f (x, 0) + f (0, y) = f ((x, 0) + (0, y)) := (map_add f _ _).symm
        _ = f (x, y) := by simp
    right_inv := fun fg ↦ by ext <;> simp [fwd, bwd]
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem dualProdEquiv_apply_fst {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] (f : Dual 𝕜 (X × Y)) (x : X) :
    (dualProdEquiv f).1 x = f (x, 0) := by rfl

@[simp]
theorem dualProdEquiv_apply_snd {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] (f : Dual 𝕜 (X × Y)) (y : Y) :
    (dualProdEquiv f).2 y = f (0, y) := by rfl

@[simp]
theorem dualProdEquiv_symm_apply {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] (fg : Dual 𝕜 X × Dual 𝕜 Y) (p : X × Y) :
    (dualProdEquiv.symm fg) p = fg.1 p.1 + fg.2 p.2 := by rfl

/-- **Binary product permanence**: the product of two stereotype spaces is a stereotype space. -/
instance instIsStereotypeSpaceProd {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 X] [ContinuousSMul 𝕜 Y]
    [IsStereotypeSpace 𝕜 X] [IsStereotypeSpace 𝕜 Y] : IsStereotypeSpace 𝕜 (X × Y) where
  exists_bidualEquiv := by
    let e₁ : (X × Y) ≃L[𝕜] (Dual 𝕜 (Dual 𝕜 X) × Dual 𝕜 (Dual 𝕜 Y)) :=
      { toFun := fun p ↦ (bidualEquiv 𝕜 X p.1, bidualEquiv 𝕜 Y p.2)
        invFun := fun q ↦ ((bidualEquiv 𝕜 X).symm q.1, (bidualEquiv 𝕜 Y).symm q.2)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp
        continuous_toFun := ((bidualEquiv 𝕜 X).continuous.comp continuous_fst).prodMk
          ((bidualEquiv 𝕜 Y).continuous.comp continuous_snd)
        continuous_invFun := ((bidualEquiv 𝕜 X).symm.continuous.comp continuous_fst).prodMk
          ((bidualEquiv 𝕜 Y).symm.continuous.comp continuous_snd) }
    let e₂ : (Dual 𝕜 (Dual 𝕜 X) × Dual 𝕜 (Dual 𝕜 Y)) ≃L[𝕜] Dual 𝕜 (Dual 𝕜 X × Dual 𝕜 Y) :=
      dualProdEquiv.symm
    let e₃ : Dual 𝕜 (Dual 𝕜 X × Dual 𝕜 Y) ≃L[𝕜] Dual 𝕜 (Dual 𝕜 (X × Y)) :=
      Dual.congr dualProdEquiv
    refine ⟨(e₁.trans e₂).trans e₃, fun ⟨x, y⟩ f ↦ ?_⟩
    calc
      ((e₁.trans e₂).trans e₃) (x, y) f
        = f (x, 0) + f (0, y) := by simp [e₁, e₂, e₃]
      _ = f ((x, 0) + (0, y)) := (map_add f _ _).symm
      _ = f (x, y) := by simp

/-- Every `Subsingleton` topological `𝕜`-module is trivially a stereotype space. -/
theorem IsStereotypeSpace.of_subsingleton [ContinuousSMul 𝕜 X] [Subsingleton X] :
    IsStereotypeSpace 𝕜 X where
  exists_bidualEquiv := by
    have hD : Subsingleton (Dual 𝕜 X) :=
      ⟨fun f g ↦ by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    have hDD : Subsingleton (Dual 𝕜 (Dual 𝕜 X)) :=
      ⟨fun Φ Ψ ↦ by ext f; rw [Subsingleton.elim f 0, map_zero, map_zero]⟩
    exact ⟨
      { toFun := 0
        invFun := 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun Φ ↦ Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const },
      fun x f ↦ by
        have hf : f = 0 := Subsingleton.elim f 0
        subst hf; simp⟩

/-- Canonical stereotype dual decomposition `Dual 𝕜 (∀ i, E i) ≃L[𝕜] ∀ i, Dual 𝕜 (E i)` for any
finite index type `ι`. -/
noncomputable def dualPiEquiv {ι : Type*} [Finite ι] {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] :
    Dual 𝕜 (∀ i, E i) ≃L[𝕜] ∀ i, Dual 𝕜 (E i) :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : Fintype ι := Fintype.ofFinite ι
  let singleCLM : ∀ i : ι, E i →L[𝕜] ∀ j, E j := fun i ↦
    { LinearMap.single 𝕜 E i with
      cont := continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simpa using continuous_id'
        · simpa [Pi.single_eq_of_ne h] using continuous_const }
  let fwd : Dual 𝕜 (∀ i, E i) →L[𝕜] ∀ i, Dual 𝕜 (E i) :=
    ContinuousLinearMap.pi fun i ↦ Dual.map (singleCLM i)
  let bwd : (∀ i, Dual 𝕜 (E i)) →L[𝕜] Dual 𝕜 (∀ i, E i) :=
    ∑ i : ι, (Dual.map (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i)).comp
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun j ↦ Dual 𝕜 (E j)) i)
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    left_inv := fun f ↦ by
      ext v
      have hsum : (∑ i : ι, f (Pi.single i (v i))) = f v := by
        rw [← map_sum, Finset.univ_sum_single]
      have hlhs : bwd (fwd f) v = ∑ i : ι, f (Pi.single i (v i)) := by
        simp [fwd, bwd, singleCLM, LinearMap.single_apply]
      exact hlhs.trans hsum
    right_inv := fun g ↦ by
      ext i x
      have hsum : (∑ j : ι, g j (Pi.single i x j)) = g i x := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hlhs : fwd (bwd g) i x = ∑ j : ι, g j (Pi.single i x j) := by
        simp [fwd, bwd, singleCLM, LinearMap.single_apply]
      exact hlhs.trans hsum
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem dualPiEquiv_symm_apply {ι : Type*} [Fintype ι] {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] (g : ∀ i, Dual 𝕜 (E i)) (v : ∀ i, E i) :
    (dualPiEquiv.symm g) v = ∑ i : ι, g i (v i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hv : v = ∑ i : ι, Pi.single i (v i) := (Finset.univ_sum_single v).symm
  have heval : ∀ i : ι,
      (dualPiEquiv.symm g) (Pi.single i (v i)) =
        dualPiEquiv (dualPiEquiv.symm g) i (v i) :=
    fun _ ↦ rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [heval i, dualPiEquiv.apply_symm_apply]

/-- **Finite product permanence**: any finite product `∀ i : ι, E i` of stereotype spaces is a
stereotype space. -/
instance instIsStereotypeSpacePi {ι : Type*} [Finite ι] {E : ι → Type v}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
    [∀ i, IsStereotypeSpace 𝕜 (E i)] : IsStereotypeSpace 𝕜 (∀ i, E i) where
  exists_bidualEquiv := by
    classical
    have _ : Fintype ι := Fintype.ofFinite ι
    let e₁ : (∀ i, E i) ≃L[𝕜] (∀ i, Dual 𝕜 (Dual 𝕜 (E i))) :=
      { toFun := fun v i ↦ bidualEquiv 𝕜 (E i) (v i)
        invFun := fun w i ↦ (bidualEquiv 𝕜 (E i)).symm (w i)
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun w ↦ by ext i; simp
        continuous_toFun := continuous_pi fun i ↦
          (bidualEquiv 𝕜 (E i)).continuous.comp (continuous_apply i)
        continuous_invFun := continuous_pi fun i ↦
          (bidualEquiv 𝕜 (E i)).symm.continuous.comp (continuous_apply i) }
    let e₂ : (∀ i, Dual 𝕜 (Dual 𝕜 (E i))) ≃L[𝕜] Dual 𝕜 (∀ i, Dual 𝕜 (E i)) :=
      dualPiEquiv.symm
    let e₃ : Dual 𝕜 (∀ i, Dual 𝕜 (E i)) ≃L[𝕜] Dual 𝕜 (Dual 𝕜 (∀ i, E i)) :=
      Dual.congr dualPiEquiv
    refine ⟨(e₁.trans e₂).trans e₃, fun v f ↦ ?_⟩
    have hf : ∀ i : ι, dualPiEquiv f i (v i) = f (Pi.single i (v i)) := fun i ↦ by
      simp [dualPiEquiv, LinearMap.single_apply]
    calc
      ((e₁.trans e₂).trans e₃) v f
        = dualPiEquiv.symm (e₁ v) (dualPiEquiv f) := by simp [e₂, e₃]
      _ = ∑ i : ι, e₁ v i (dualPiEquiv f i) := dualPiEquiv_symm_apply _ _
      _ = ∑ i : ι, dualPiEquiv f i (v i) := by simp [e₁]
      _ = ∑ i : ι, f (Pi.single i (v i)) := Finset.sum_congr rfl fun i _ ↦ hf i
      _ = f v := by rw [← map_sum, Finset.univ_sum_single]

/-- **Finite-dimensional theorem**: every Hausdorff finite-dimensional topological vector space over
`𝕜` (`[RCLike 𝕜]`) is a stereotype space. -/
theorem IsStereotypeSpace.of_finiteDimensional [ContinuousSMul 𝕜 X] [T2Space X]
    [FiniteDimensional 𝕜 X] : IsStereotypeSpace 𝕜 X := by
  let b := Module.Basis.ofVectorSpace 𝕜 X
  exact IsStereotypeSpace.of_continuousLinearEquiv b.equivFun.toContinuousLinearEquiv.symm

end Permanence

end StereotypeClass

section CategoryAndDuality

open CategoryTheory Opposite

/-- Bundled category `Ste_𝕜` of stereotype spaces over `𝕜` with continuous `𝕜`-linear maps as
morphisms. -/
structure StereotypeCat (𝕜 : Type u) [RCLike 𝕜] where
  /-- Underlying carrier type. -/
  carrier : Type (max u v)
  [addCommGroup : AddCommGroup carrier]
  [module : Module 𝕜 carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]
  [continuousSMul : ContinuousSMul 𝕜 carrier]
  [isStereotype : IsStereotypeSpace 𝕜 carrier]

attribute [instance] StereotypeCat.addCommGroup StereotypeCat.module
  StereotypeCat.topologicalSpace StereotypeCat.isTopologicalAddGroup
  StereotypeCat.continuousSMul StereotypeCat.isStereotype

instance StereotypeCat.instCoeSort (𝕜 : Type u) [RCLike 𝕜] :
    CoeSort (StereotypeCat.{u, v} 𝕜) (Type (max u v)) :=
  ⟨StereotypeCat.carrier⟩

/-- Morphisms in `StereotypeCat 𝕜`, wrapping continuous `𝕜`-linear maps `X →L[𝕜] Y`. -/
structure StereotypeCat.Hom {𝕜 : Type u} [RCLike 𝕜] (X Y : StereotypeCat.{u, v} 𝕜) where
  /-- Construct a morphism in `StereotypeCat 𝕜` from a continuous linear map. -/
  ofCLM ::
  /-- Underlying continuous `𝕜`-linear map. -/
  toCLM : X →L[𝕜] Y

/-- Category instance on `StereotypeCat 𝕜` with morphisms `StereotypeCat.Hom X Y`. -/
instance StereotypeCat.instCategory (𝕜 : Type u) [RCLike 𝕜] :
    CategoryTheory.Category.{max u v} (StereotypeCat.{u, v} 𝕜) where
  Hom X Y := StereotypeCat.Hom X Y
  id X := ⟨ContinuousLinearMap.id 𝕜 X⟩
  comp f g := ⟨g.toCLM.comp f.toCLM⟩

@[ext]
theorem StereotypeCat.hom_ext {𝕜 : Type u} [RCLike 𝕜] {X Y : StereotypeCat.{u, v} 𝕜}
    {f g : X ⟶ Y} (h : ∀ x : X, f.toCLM x = g.toCLM x) : f = g := by
  cases f; cases g; congr 1; exact ContinuousLinearMap.ext h

@[simp]
theorem StereotypeCat.id_toCLM {𝕜 : Type u} [RCLike 𝕜] (X : StereotypeCat.{u, v} 𝕜) :
    (𝟙 X : X ⟶ X).toCLM = ContinuousLinearMap.id 𝕜 X := by rfl

@[simp]
theorem StereotypeCat.comp_toCLM {𝕜 : Type u} [RCLike 𝕜] {X Y Z : StereotypeCat.{u, v} 𝕜}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).toCLM = g.toCLM.comp f.toCLM := by rfl

/-- Bundle a stereotype space `X` into `StereotypeCat 𝕜`. -/
def StereotypeCat.of (𝕜 : Type u) (X : Type (max u v)) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [IsStereotypeSpace 𝕜 X] :
    StereotypeCat.{u, v} 𝕜 :=
  ⟨X⟩

/-- Contravariant stereotype dual functor `(StereotypeCat 𝕜)ᵒᵖ ⥤ StereotypeCat 𝕜`. -/
def dualFunctor (𝕜 : Type u) [RCLike 𝕜] :
    (StereotypeCat.{u, v} 𝕜)ᵒᵖ ⥤ StereotypeCat.{u, v} 𝕜 where
  obj X := StereotypeCat.of 𝕜 (Dual 𝕜 X.unop)
  map f := ⟨Dual.map f.unop.toCLM⟩
  map_id X := by
    ext f
    exact Dual.ext fun x ↦ rfl
  map_comp f g := by
    ext h
    exact Dual.ext fun x ↦ rfl

/-- Naturality of the inverse bidual isomorphism with respect to double dual maps `L⋆⋆`. -/
theorem bidualEquiv_symm_dualMap_dualMap {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} {Y : Type w} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [IsStereotypeSpace 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 Y] [IsStereotypeSpace 𝕜 Y]
    (L : X →L[𝕜] Y) (Φ : Dual 𝕜 (Dual 𝕜 X)) :
    (bidualEquiv 𝕜 Y).symm (Dual.map (Dual.map L) Φ) = L ((bidualEquiv 𝕜 X).symm Φ) := by
  apply (bidualEquiv 𝕜 Y).injective
  ext g
  rw [(bidualEquiv 𝕜 Y).apply_symm_apply]
  calc
    Dual.map (Dual.map L) Φ g = Φ (Dual.map L g) := by simp
    _ = bidualEquiv 𝕜 X ((bidualEquiv 𝕜 X).symm Φ) (Dual.map L g) :=
      congrArg (fun Ψ : Dual 𝕜 (Dual 𝕜 X) ↦ Ψ (Dual.map L g))
        ((bidualEquiv 𝕜 X).apply_symm_apply Φ).symm
    _ = g (L ((bidualEquiv 𝕜 X).symm Φ)) := by rw [bidualEquiv_apply, Dual.map_apply]
    _ = bidualEquiv 𝕜 Y (L ((bidualEquiv 𝕜 X).symm Φ)) g := (bidualEquiv_apply _ _).symm

/-- **Categorical Pontryagin-type self-duality of `StereotypeCat 𝕜`**: the contravariant stereotype
dual functor `(StereotypeCat 𝕜)ᵒᵖ ⥤ StereotypeCat 𝕜` is an equivalence of categories. -/
noncomputable def dualityEquivalence (𝕜 : Type u) [RCLike 𝕜] :
    (StereotypeCat.{u, v} 𝕜)ᵒᵖ ≌ StereotypeCat.{u, v} 𝕜 where
  functor := dualFunctor 𝕜
  inverse := (dualFunctor 𝕜).rightOp
  unitIso := CategoryTheory.NatIso.ofComponents
    (fun X ↦
      { hom := Quiver.Hom.op (X := StereotypeCat.of 𝕜 (Dual 𝕜 (Dual 𝕜 X.unop))) (Y := X.unop)
          ⟨(bidualEquiv 𝕜 X.unop).symm.toContinuousLinearMap⟩
        inv := Quiver.Hom.op (X := X.unop) (Y := StereotypeCat.of 𝕜 (Dual 𝕜 (Dual 𝕜 X.unop)))
          ⟨(bidualEquiv 𝕜 X.unop).toContinuousLinearMap⟩
        hom_inv_id := Quiver.Hom.unop_inj <| by
          dsimp
          ext x
          exact (bidualEquiv 𝕜 X.unop).symm_apply_apply x
        inv_hom_id := Quiver.Hom.unop_inj <| by
          apply StereotypeCat.hom_ext
          intro Φ
          exact (bidualEquiv 𝕜 X.unop).apply_symm_apply Φ })
    (fun {X Y} f ↦ Quiver.Hom.unop_inj <| by
      apply StereotypeCat.hom_ext
      intro Ψ
      exact (bidualEquiv_symm_dualMap_dualMap f.unop.toCLM Ψ).symm)
  counitIso := CategoryTheory.NatIso.ofComponents
    (fun X ↦
      { hom := ⟨(bidualEquiv 𝕜 X).symm.toContinuousLinearMap⟩
        inv := ⟨(bidualEquiv 𝕜 X).toContinuousLinearMap⟩
        hom_inv_id := by
          apply StereotypeCat.hom_ext
          intro Φ
          exact (bidualEquiv 𝕜 X).apply_symm_apply Φ
        inv_hom_id := by
          apply StereotypeCat.hom_ext
          intro x
          exact (bidualEquiv 𝕜 X).symm_apply_apply x })
    (fun {X Y} f ↦ by
      apply StereotypeCat.hom_ext
      intro Φ
      exact bidualEquiv_symm_dualMap_dualMap f.toCLM Φ)
  functor_unitIso_comp X := by
    have key : ∀ f : Dual 𝕜 X.unop,
        Dual.map (bidualEquiv 𝕜 X.unop).symm.toContinuousLinearMap f =
          bidualEquiv 𝕜 (Dual 𝕜 X.unop) f := by
      intro f
      ext Φ
      calc
        Dual.map (bidualEquiv 𝕜 X.unop).symm.toContinuousLinearMap f Φ
          = f ((bidualEquiv 𝕜 X.unop).symm Φ) := by simp
        _ = bidualEquiv 𝕜 X.unop ((bidualEquiv 𝕜 X.unop).symm Φ) f := (bidualEquiv_apply _ f).symm
        _ = Φ f := by rw [(bidualEquiv 𝕜 X.unop).apply_symm_apply]
        _ = bidualEquiv 𝕜 (Dual 𝕜 X.unop) f Φ := (bidualEquiv_apply f Φ).symm
    apply StereotypeCat.hom_ext
    intro f
    change (bidualEquiv 𝕜 (Dual 𝕜 X.unop)).symm
      (Dual.map (bidualEquiv 𝕜 X.unop).symm.toContinuousLinearMap f) = f
    rw [key f]
    exact (bidualEquiv 𝕜 (Dual 𝕜 X.unop)).symm_apply_apply f

end CategoryAndDuality

end Stereotype
