/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Support

/-!
# Local and Finite-Adelic Schwartz--Bruhat Spaces

This module develops the locally convex theory of Schwartz--Bruhat spaces $C_c^\infty(V)$ of
locally constant compactly supported complex-valued functions, endowed with the finest locally
convex vector topology (equivalently, the locally convex inductive limit of finite-dimensional
subspaces). For topological additive groups admitting a countable compact-open subgroup exhaustion
(`HasCountableCompactOpenBasis`), it establishes finite-dimensional Bruhat stages, countable
$\mathbb{C}$-bases, and specializations to local completions $F_v$, finite-place products
$F_{S_f} = \prod_{v \in S_f} F_v$, and the finite adele ring $\mathbb{A}_F^f$ of a number field
$F$.

## Main declarations

* `NumberField.AdelicSchwartz.LocalBruhatSpace`,
  `NumberField.AdelicSchwartz.LocalBruhatSpace.ofIndicator`,
  `NumberField.AdelicSchwartz.LocalBruhatSpace.continuous_linearMap`,
  `NumberField.AdelicSchwartz.LocalBruhatSpace.finalLocallyConvexTopology_eq`:
  the Schwartz--Bruhat space $C_c^\infty(V)$ with its finest locally convex topology, universal
  continuity of linear maps, and finite-dimensional inductive-limit characterization.
* `NumberField.AdelicSchwartz.CompactOpenSubgroup`,
  `NumberField.AdelicSchwartz.CompactOpenPair`,
  `NumberField.AdelicSchwartz.CompactOpenPair.Quotient`,
  `NumberField.AdelicSchwartz.bruhatStage`,
  `NumberField.AdelicSchwartz.bruhatStageEquivFun`,
  `NumberField.AdelicSchwartz.HasCountableCompactOpenBasis`,
  `NumberField.AdelicSchwartz.BruhatBasisIdx`,
  `NumberField.AdelicSchwartz.bruhatBasis`:
  compact-open subgroup pairs, finite-dimensional Bruhat stages with coset-indicator bases,
  countable compact-open exhaustion, and countable $\mathbb{C}$-bases for `LocalBruhatSpace G`.
* `NumberField.AdelicSchwartz.countable_heightOneSpectrum_ringOfIntegers`,
  `NumberField.AdelicSchwartz.FiniteSAdele`, `NumberField.AdelicSchwartz.SAdele`,
  `NumberField.AdelicSchwartz.localIntIndicator`,
  `NumberField.AdelicSchwartz.sIntIndicator`,
  `NumberField.AdelicSchwartz.finiteIntIndicator`:
  number-field specializations, `HasCountableCompactOpenBasis` instances for $F_v$, $F_{S_f}$, and
  $\mathbb{A}_F^f$, and integer-ring indicator functions.
-/

@[expose] public section

open Filter Function Set Topology ValuativeRel
open scoped ComplexOrder NumberField Pointwise

namespace NumberField.AdelicSchwartz

/-! ### 1. The Schwartz--Bruhat Space `LocalBruhatSpace V` -/

section LocalBruhatSpaceDef

/-- The Schwartz--Bruhat space $C_c^\infty(V)$ of locally constant compactly supported
complex-valued functions on a topological space $V$, endowed with the finest locally convex vector
topology. -/
@[ext]
structure LocalBruhatSpace (V : Type*) [TopologicalSpace V] where
  /-- The underlying element of `TauCeti.localSchwartz V`. -/
  toSubmodule : TauCeti.localSchwartz V

variable {V : Type*} [TopologicalSpace V]

/-- Coercion of `LocalBruhatSpace V` to functions `V → ℂ`. -/
instance : FunLike (LocalBruhatSpace V) V ℂ where
  coe f := (f.toSubmodule : V → ℂ)
  coe_injective _ _ h := LocalBruhatSpace.ext (Subtype.ext h)

/-- Defining evaluation formula for `LocalBruhatSpace`. -/
theorem LocalBruhatSpace.coe_def (f : LocalBruhatSpace V) :
    (f : V → ℂ) = (f.toSubmodule : V → ℂ) := rfl

/-- Construct a `LocalBruhatSpace V` element from a function with local constancy and compact
support. -/
def LocalBruhatSpace.mkOf (f : V → ℂ) (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) :
    LocalBruhatSpace V :=
  ⟨⟨f, hlc, hcs⟩⟩

@[simp]
theorem LocalBruhatSpace.mkOf_apply (f : V → ℂ) (hlc : IsLocallyConstant f)
    (hcs : HasCompactSupport f) (x : V) : LocalBruhatSpace.mkOf f hlc hcs x = f x := rfl

@[simp]
theorem LocalBruhatSpace.coe_toSubmodule (f : LocalBruhatSpace V) (x : V) :
    (f.toSubmodule : V → ℂ) x = f x := rfl

/-- Every element of `LocalBruhatSpace V` is locally constant. -/
theorem LocalBruhatSpace.isLocallyConstant (f : LocalBruhatSpace V) :
    IsLocallyConstant (f : V → ℂ) := f.toSubmodule.2.1

/-- Every element of `LocalBruhatSpace V` has compact support. -/
theorem LocalBruhatSpace.hasCompactSupport (f : LocalBruhatSpace V) :
    HasCompactSupport (f : V → ℂ) := f.toSubmodule.2.2

/-- Every element of `LocalBruhatSpace V` is continuous. -/
theorem LocalBruhatSpace.continuous (f : LocalBruhatSpace V) : Continuous (f : V → ℂ) :=
  f.isLocallyConstant.continuous

/-- Extensionality by pointwise evaluation on `LocalBruhatSpace V`. -/
@[ext]
theorem LocalBruhatSpace.ext_apply {f g : LocalBruhatSpace V} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Zero function in `LocalBruhatSpace V`. -/
instance : Zero (LocalBruhatSpace V) := ⟨⟨0⟩⟩

/-- Pointwise addition on `LocalBruhatSpace V`. -/
instance : Add (LocalBruhatSpace V) := ⟨fun f g ↦ ⟨f.toSubmodule + g.toSubmodule⟩⟩

/-- Pointwise negation on `LocalBruhatSpace V`. -/
instance : Neg (LocalBruhatSpace V) := ⟨fun f ↦ ⟨-f.toSubmodule⟩⟩

/-- Pointwise subtraction on `LocalBruhatSpace V`. -/
instance : Sub (LocalBruhatSpace V) := ⟨fun f g ↦ ⟨f.toSubmodule - g.toSubmodule⟩⟩

/-- Natural-number scalar multiplication on `LocalBruhatSpace V`. -/
instance : SMul ℕ (LocalBruhatSpace V) := ⟨fun n f ↦ ⟨n • f.toSubmodule⟩⟩

/-- Integer scalar multiplication on `LocalBruhatSpace V`. -/
instance : SMul ℤ (LocalBruhatSpace V) := ⟨fun n f ↦ ⟨n • f.toSubmodule⟩⟩

/-- Complex scalar multiplication on `LocalBruhatSpace V`. -/
instance : SMul ℂ (LocalBruhatSpace V) := ⟨fun c f ↦ ⟨c • f.toSubmodule⟩⟩

/-- Real scalar multiplication on `LocalBruhatSpace V`. -/
instance : SMul ℝ (LocalBruhatSpace V) := ⟨fun r f ↦ ⟨(r : ℂ) • f.toSubmodule⟩⟩

@[simp] theorem LocalBruhatSpace.zero_apply (x : V) : (0 : LocalBruhatSpace V) x = 0 := rfl

@[simp] theorem LocalBruhatSpace.add_apply (f g : LocalBruhatSpace V) (x : V) :
    (f + g) x = f x + g x := rfl

@[simp] theorem LocalBruhatSpace.neg_apply (f : LocalBruhatSpace V) (x : V) :
    (-f) x = -(f x) := rfl

@[simp] theorem LocalBruhatSpace.sub_apply (f g : LocalBruhatSpace V) (x : V) :
    (f - g) x = f x - g x := rfl

@[simp] theorem LocalBruhatSpace.smul_apply (c : ℂ) (f : LocalBruhatSpace V) (x : V) :
    (c • f) x = c * f x := rfl

@[simp] theorem LocalBruhatSpace.real_smul_apply (r : ℝ) (f : LocalBruhatSpace V) (x : V) :
    (r • f) x = (r : ℂ) * f x := rfl

/-- Additive commutative group structure on `LocalBruhatSpace V`. -/
instance : AddCommGroup (LocalBruhatSpace V) :=
  Function.Injective.addCommGroup LocalBruhatSpace.toSubmodule
    (fun _ _ h ↦ LocalBruhatSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex module structure on `LocalBruhatSpace V`. -/
instance : Module ℂ (LocalBruhatSpace V) :=
  Function.Injective.module ℂ
    { toFun := LocalBruhatSpace.toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ LocalBruhatSpace.ext h) (fun _ _ ↦ rfl)

/-- Real module structure on `LocalBruhatSpace V` via `ℝ ↪ ℂ`. -/
instance : Module ℝ (LocalBruhatSpace V) where
  one_smul _ := by ext _; simp
  mul_smul _ _ _ := by ext _; simp [mul_assoc]
  smul_zero _ := by ext _; simp
  smul_add _ _ _ := by ext _; simp
  add_smul _ _ _ := by ext _; simp [add_mul]
  zero_smul _ := by ext _; simp

/-- Scalar tower `IsScalarTower ℝ ℂ (LocalBruhatSpace V)`. -/
instance : IsScalarTower ℝ ℂ (LocalBruhatSpace V) where
  smul_assoc _ _ _ := by ext _; simp [mul_assoc]

@[simp]
theorem LocalBruhatSpace.finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → LocalBruhatSpace V) (x : V) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his, ih]

/-- The indicator function of a compact open subset `U ⊆ V` in `LocalBruhatSpace V`. -/
noncomputable def LocalBruhatSpace.ofIndicator [T2Space V] {U : Set V}
    (hKc : IsCompact U) (hKo : IsOpen U) : LocalBruhatSpace V :=
  ⟨⟨U.indicator (fun _ ↦ (1 : ℂ)),
    TauCeti.localSchwartz_indicator_isCompact_isOpen hKc hKo (1 : ℂ)⟩⟩

/-- Definitional formula for `LocalBruhatSpace.ofIndicator`. -/
theorem LocalBruhatSpace.ofIndicator_def [T2Space V] {U : Set V}
    (hKc : IsCompact U) (hKo : IsOpen U) :
    (LocalBruhatSpace.ofIndicator hKc hKo : V → ℂ) = U.indicator (fun _ ↦ (1 : ℂ)) := rfl

@[simp]
theorem LocalBruhatSpace.ofIndicator_apply [T2Space V] {U : Set V}
    (hKc : IsCompact U) (hKo : IsOpen U) (x : V) :
    LocalBruhatSpace.ofIndicator hKc hKo x = U.indicator (fun _ ↦ (1 : ℂ)) x := rfl

/-- Pointwise evaluation at `x : V` as a `ℂ`-linear map `LocalBruhatSpace V →ₗ[ℂ] ℂ`. -/
def LocalBruhatSpace.evalLinearMap (x : V) : LocalBruhatSpace V →ₗ[ℂ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem LocalBruhatSpace.evalLinearMap_apply (x : V) (f : LocalBruhatSpace V) :
    LocalBruhatSpace.evalLinearMap x f = f x := rfl

/-- The canonical finest locally convex topology on `LocalBruhatSpace V`. -/
@[instance_reducible]
noncomputable instance LocalBruhatSpace.instTopologicalSpace :
    TopologicalSpace (LocalBruhatSpace V) :=
  TauCeti.finestLocallyConvexTopology (LocalBruhatSpace V)

/-- Definitional formula for the finest locally convex topology on `LocalBruhatSpace V`. -/
theorem LocalBruhatSpace.topologicalSpace_def :
    (inferInstance : TopologicalSpace (LocalBruhatSpace V)) =
      TauCeti.finestLocallyConvexTopology (LocalBruhatSpace V) := rfl

/-- Additive topological group structure on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (LocalBruhatSpace V) :=
  inferInstanceAs <| @IsTopologicalAddGroup (LocalBruhatSpace V)
    (TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] LocalBruhatSpace V)) _

/-- Continuous real scalar multiplication on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instContinuousSMulReal :
    ContinuousSMul ℝ (LocalBruhatSpace V) :=
  inferInstanceAs <| @ContinuousSMul ℝ (LocalBruhatSpace V) _ _
    (TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] LocalBruhatSpace V))

/-- Real locally convex space structure on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instLocallyConvexSpaceReal :
    LocallyConvexSpace ℝ (LocalBruhatSpace V) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ (LocalBruhatSpace V) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] LocalBruhatSpace V))

/-- Continuous complex scalar multiplication for the finest locally convex topology on any complex
vector space. -/
theorem continuousSMul_complex_of_finest {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] :
    @ContinuousSMul ℂ E _ _ (TauCeti.finestLocallyConvexTopology E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  have : IsTopologicalAddGroup E :=
    inferInstanceAs <| @IsTopologicalAddGroup E
      (TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] E)) _
  have : ContinuousSMul ℝ E :=
    inferInstanceAs <| @ContinuousSMul ℝ E _ _
      (TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] E))
  have : LocallyConvexSpace ℝ E :=
    inferInstanceAs <| @LocallyConvexSpace ℝ E _ _ _ _
      (TauCeti.finalLocallyConvexTopology (Empty.elim : Empty → ℝ →ₗ[ℝ] E))
  have hreal : ∀ (r : ℝ) (x : E), r • x = (r : ℂ) • x := fun r x ↦ by
    have h1 : (r : ℂ) = r • (1 : ℂ) := by simp
    rw [h1, smul_assoc, one_smul]
  have hmulI : Continuous (fun x : E ↦ Complex.I • x) :=
    TauCeti.FinestLocallyConvexTopology.continuous
      { toFun := fun x ↦ Complex.I • x
        map_add' := fun x y ↦ smul_add Complex.I x y
        map_smul' := fun r x ↦ by
          change Complex.I • (r • x) = r • (Complex.I • x)
          rw [hreal, hreal, smul_smul, smul_smul, mul_comm] }
  refine ⟨?_⟩
  have hdecomp : (fun p : ℂ × E ↦ p.1 • p.2) =
      fun p : ℂ × E ↦ p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
    funext ⟨c, x⟩
    calc c • x = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • x := by rw [Complex.re_add_im]
      _ = (c.re : ℂ) • x + ((c.im : ℂ) * Complex.I) • x := add_smul _ _ _
      _ = c.re • x + c.im • (Complex.I • x) := by
          rw [mul_smul, ← hreal, ← hreal]
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

/-- Continuous complex scalar multiplication on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instContinuousSMulComplex :
    ContinuousSMul ℂ (LocalBruhatSpace V) :=
  continuousSMul_complex_of_finest

/-- Complex locally convex space structure on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instLocallyConvexSpaceComplex :
    LocallyConvexSpace ℂ (LocalBruhatSpace V) := LocallyConvexSpace.of_real

/-- Complex polynormable space structure on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instPolynormableSpaceComplex :
    PolynormableSpace ℂ (LocalBruhatSpace V) := LocallyConvexSpace.toPolynormableSpace

/-- Canonical additive uniform structure on `LocalBruhatSpace V`. -/
@[instance_reducible]
noncomputable instance LocalBruhatSpace.instUniformSpace : UniformSpace (LocalBruhatSpace V) :=
  IsTopologicalAddGroup.rightUniformSpace (LocalBruhatSpace V)

/-- Uniform additive group structure on `LocalBruhatSpace V`. -/
noncomputable instance LocalBruhatSpace.instIsUniformAddGroup :
    IsUniformAddGroup (LocalBruhatSpace V) := isUniformAddGroup_of_addCommGroup

/-- `LocalBruhatSpace V` is Hausdorff, since pointwise evaluations separate points. -/
noncomputable instance LocalBruhatSpace.instT2Space : T2Space (LocalBruhatSpace V) := by
  let ev : LocalBruhatSpace V →ₗ[ℝ] (V → ℂ) :=
    { toFun := fun f x ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact T2Space.of_injective_continuous (f := ev)
    (fun _ _ h ↦ LocalBruhatSpace.ext_apply (congrFun h))
    (TauCeti.FinestLocallyConvexTopology.continuous ev)

/-- Every `ℝ`-linear map from `LocalBruhatSpace V` into a locally convex space is continuous. -/
theorem LocalBruhatSpace.continuous_linearMap_real {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (T : LocalBruhatSpace V →ₗ[ℝ] G) : Continuous T :=
  TauCeti.FinestLocallyConvexTopology.continuous T

/-- Every `ℂ`-linear map from `LocalBruhatSpace V` into a locally convex space is continuous. -/
theorem LocalBruhatSpace.continuous_linearMap {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (T : LocalBruhatSpace V →ₗ[ℂ] G) :
    Continuous T :=
  TauCeti.FinestLocallyConvexTopology.continuous (T.restrictScalars ℝ)

/-- Upgrade any `ℂ`-linear map out of `LocalBruhatSpace V` into a locally convex space to a
continuous linear map. -/
noncomputable def LocalBruhatSpace.toContinuousLinearMap {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (T : LocalBruhatSpace V →ₗ[ℂ] G) :
    LocalBruhatSpace V →L[ℂ] G :=
  ⟨T, LocalBruhatSpace.continuous_linearMap T⟩

@[simp]
theorem LocalBruhatSpace.toContinuousLinearMap_apply {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (T : LocalBruhatSpace V →ₗ[ℂ] G)
    (f : LocalBruhatSpace V) : LocalBruhatSpace.toContinuousLinearMap T f = T f := rfl

/-- **Subspace inductive-limit characterization:** for any family of subspaces
`W : ℕ → Submodule ℂ (LocalBruhatSpace V)` endowed with the subspace topology, the final locally
convex topology induced by `(W n).subtype` coincides with the canonical topology of
`LocalBruhatSpace V`. -/
theorem LocalBruhatSpace.finalLocallyConvexTopology_eq
    (W : ℕ → Submodule ℂ (LocalBruhatSpace V)) :
    TauCeti.finalLocallyConvexTopology (fun n ↦ (W n).subtype.restrictScalars ℝ) =
      (inferInstance : TopologicalSpace (LocalBruhatSpace V)) := by
  refine le_antisymm
    ((TauCeti.FinalLocallyConvexTopology.le_iff _ _).mpr fun _ ↦ continuous_subtype_val) ?_
  rw [LocalBruhatSpace.topologicalSpace_def, TauCeti.finestLocallyConvexTopology_def]
  exact TauCeti.FinalLocallyConvexTopology.le_of_sum_factor
    (Empty.elim : Empty → ℝ →ₗ[ℝ] LocalBruhatSpace V)
    (fun n ↦ (W n).subtype.restrictScalars ℝ) (fun e ↦ e.elim)

end LocalBruhatSpaceDef

/-! ### 2. Compact Open Subgroups, Bruhat Stages, and Countable Exhaustions -/

section CompactOpenSubgroups

/-- A compact open additive subgroup of a topological additive group $G$. -/
@[ext]
structure CompactOpenSubgroup (G : Type*) [AddCommGroup G] [TopologicalSpace G] where
  /-- The underlying additive subgroup. -/
  toAddSubgroup : AddSubgroup G
  /-- Compactness of the underlying set. -/
  isCompact' : IsCompact (toAddSubgroup : Set G)
  /-- Openness of the underlying set. -/
  isOpen' : IsOpen (toAddSubgroup : Set G)

/-- A pair `(small, big)` of compact open subgroups of $G$ with `small ≤ big`.
In the directed order, `P₁ ≤ P₂` means `P₂.small ≤ P₁.small` and `P₁.big ≤ P₂.big`. -/
@[ext]
structure CompactOpenPair (G : Type*) [AddCommGroup G] [TopologicalSpace G] where
  /-- The smaller invariance subgroup. -/
  small : CompactOpenSubgroup G
  /-- The larger support subgroup. -/
  big : CompactOpenSubgroup G
  /-- Inclusion `small ≤ big`. -/
  le : small.toAddSubgroup ≤ big.toAddSubgroup

section CompactOpenAPI

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Coercion of `CompactOpenSubgroup G` to subsets of `G`. -/
instance : SetLike (CompactOpenSubgroup G) G where
  coe H := (H.toAddSubgroup : Set G)
  coe_injective _ _ h := CompactOpenSubgroup.ext (SetLike.coe_injective h)

@[simp]
theorem CompactOpenSubgroup.mem_toAddSubgroup {H : CompactOpenSubgroup G} {x : G} :
    x ∈ H.toAddSubgroup ↔ x ∈ H := Iff.rfl

/-- Every `CompactOpenSubgroup G` is compact as a subset of `G`. -/
theorem CompactOpenSubgroup.isCompact (H : CompactOpenSubgroup G) : IsCompact (H : Set G) :=
  H.isCompact'

/-- Every `CompactOpenSubgroup G` is open as a subset of `G`. -/
theorem CompactOpenSubgroup.isOpen (H : CompactOpenSubgroup G) : IsOpen (H : Set G) := H.isOpen'

/-- Every `CompactOpenSubgroup G` of a topological additive group is closed. -/
theorem CompactOpenSubgroup.isClosed [IsTopologicalAddGroup G] (H : CompactOpenSubgroup G) :
    IsClosed (H : Set G) := AddSubgroup.isClosed_of_isOpen H.toAddSubgroup H.isOpen'

/-- Inclusion partial order on `CompactOpenSubgroup G`. -/
instance : PartialOrder (CompactOpenSubgroup G) where
  le H₁ H₂ := H₁.toAddSubgroup ≤ H₂.toAddSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁₂ h₂₁ := CompactOpenSubgroup.ext (le_antisymm h₁₂ h₂₁)

@[simp]
theorem CompactOpenSubgroup.le_iff {H₁ H₂ : CompactOpenSubgroup G} :
    H₁ ≤ H₂ ↔ H₁.toAddSubgroup ≤ H₂.toAddSubgroup := Iff.rfl

/-- Refinement partial order on `CompactOpenPair G`: smaller `small` and larger `big`. -/
instance : PartialOrder (CompactOpenPair G) where
  le P₁ P₂ := P₂.small ≤ P₁.small ∧ P₁.big ≤ P₂.big
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    CompactOpenPair.ext (le_antisymm h₂₁.1 h₁₂.1) (le_antisymm h₁₂.2 h₂₁.2)

@[simp]
theorem CompactOpenPair.le_iff {P₁ P₂ : CompactOpenPair G} :
    P₁ ≤ P₂ ↔ P₂.small ≤ P₁.small ∧ P₁.big ≤ P₂.big := Iff.rfl

/-- The finite quotient `P.big / P.small` attached to a compact open pair `P`. -/
abbrev CompactOpenPair.Quotient (P : CompactOpenPair G) : Type _ :=
  P.big.toAddSubgroup ⧸ P.small.toAddSubgroup.addSubgroupOf P.big.toAddSubgroup

/-- The quotient `P.Quotient = P.big / P.small` of a compact open pair is finite. -/
theorem CompactOpenPair.finite_quotient [IsTopologicalAddGroup G] (P : CompactOpenPair G) :
    Finite P.Quotient := by
  have : CompactSpace P.big.toAddSubgroup := isCompact_iff_compactSpace.mp P.big.isCompact
  have hopen_sub : IsOpen ((P.small.toAddSubgroup.addSubgroupOf P.big.toAddSubgroup :
      AddSubgroup P.big.toAddSubgroup) : Set P.big.toAddSubgroup) :=
    P.small.isOpen.preimage continuous_subtype_val
  let q : P.big.toAddSubgroup → P.Quotient := QuotientAddGroup.mk
  have hdisc : DiscreteTopology P.Quotient := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' ((P.small.toAddSubgroup.addSubgroupOf P.big.toAddSubgroup :
        AddSubgroup P.big.toAddSubgroup) : Set P.big.toAddSubgroup) = {(0 : P.Quotient)} := by
      ext y; simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, AddSubgroup.zero_mem _, rfl⟩⟩
    rw [← himg]; exact QuotientAddGroup.isOpenMap_coe _ hopen_sub
  have : CompactSpace P.Quotient := Quotient.compactSpace
  exact finite_of_compact_of_discrete

/-- Finiteness instance for `P.Quotient` on a topological additive group. -/
instance CompactOpenPair.instFiniteQuotient [IsTopologicalAddGroup G] (P : CompactOpenPair G) :
    Finite P.Quotient := P.finite_quotient

/-- The coset `a + P.small` in `G` attached to a class `q : P.Quotient`. -/
def CompactOpenPair.cosetSet (P : CompactOpenPair G) (q : P.Quotient) : Set G :=
  {x : G | ∃ hx : x ∈ P.big, (QuotientAddGroup.mk ⟨x, hx⟩ : P.Quotient) = q}

/-- Definitional formula for `CompactOpenPair.cosetSet`. -/
theorem CompactOpenPair.cosetSet_def (P : CompactOpenPair G) (q : P.Quotient) :
    P.cosetSet q = {x : G | ∃ hx : x ∈ P.big, (QuotientAddGroup.mk ⟨x, hx⟩ : P.Quotient) = q} :=
  rfl

@[simp]
theorem CompactOpenPair.mem_cosetSet_iff (P : CompactOpenPair G) (q : P.Quotient) {x : G} :
    x ∈ P.cosetSet q ↔ ∃ hx : x ∈ P.big, (QuotientAddGroup.mk ⟨x, hx⟩ : P.Quotient) = q :=
  Iff.rfl

/-- Realization of `P.cosetSet [a]` as the left translate `(a : G) +ᵥ (P.small : Set G)`. -/
theorem CompactOpenPair.cosetSet_eq_vadd (P : CompactOpenPair G) (a : P.big.toAddSubgroup) :
    P.cosetSet (QuotientAddGroup.mk a) = (a : G) +ᵥ (P.small : Set G) := by
  ext x; simp only [mem_cosetSet_iff, mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
  constructor
  · rintro ⟨hx, hq⟩
    have hmem : -a + ⟨x, hx⟩ ∈ P.small.toAddSubgroup.addSubgroupOf P.big.toAddSubgroup :=
      QuotientAddGroup.eq.mp hq.symm
    exact ⟨-(a : G) + x, hmem, by abel⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨P.big.toAddSubgroup.add_mem a.2 (P.le hu), QuotientAddGroup.eq.mpr ?_⟩
    change -((a : G) + u) + (a : G) ∈ P.small.toAddSubgroup
    rw [show -((a : G) + u) + (a : G) = -u by abel]
    exact P.small.toAddSubgroup.neg_mem hu

/-- Every coset `P.cosetSet q` is compact. -/
theorem CompactOpenPair.isCompact_cosetSet [IsTopologicalAddGroup G]
    (P : CompactOpenPair G) (q : P.Quotient) : IsCompact (P.cosetSet q) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [P.cosetSet_eq_vadd a]; exact P.small.isCompact.image (continuous_const_add (a : G))

/-- Every coset `P.cosetSet q` is open. -/
theorem CompactOpenPair.isOpen_cosetSet [IsTopologicalAddGroup G]
    (P : CompactOpenPair G) (q : P.Quotient) : IsOpen (P.cosetSet q) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [P.cosetSet_eq_vadd a]; exact (Homeomorph.addLeft (a : G)).isOpenMap _ P.small.isOpen

/-- The indicator function of the coset `P.cosetSet q` in `LocalBruhatSpace G`. -/
noncomputable def CompactOpenPair.cosetIndicator [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (q : P.Quotient) : LocalBruhatSpace G :=
  LocalBruhatSpace.ofIndicator (P.isCompact_cosetSet q) (P.isOpen_cosetSet q)

/-- Definitional formula for `CompactOpenPair.cosetIndicator`. -/
theorem CompactOpenPair.cosetIndicator_def [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (q : P.Quotient) :
    P.cosetIndicator q =
      LocalBruhatSpace.ofIndicator (P.isCompact_cosetSet q) (P.isOpen_cosetSet q) := rfl

@[simp]
theorem CompactOpenPair.cosetIndicator_apply [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (q : P.Quotient) (x : G) :
    P.cosetIndicator q x = (P.cosetSet q).indicator (fun _ ↦ (1 : ℂ)) x := rfl

variable (G) in
/-- The finite-dimensional Bruhat stage `bruhatStage G P ⊆ LocalBruhatSpace G` of functions
supported in `P.big` and invariant under translation by `P.small`. -/
def bruhatStage (P : CompactOpenPair G) :
    Submodule ℂ (LocalBruhatSpace G) where
  carrier := {f : LocalBruhatSpace G |
    (∀ x : G, x ∉ P.big → f x = 0) ∧ (∀ (x u : G), u ∈ P.small → f (x + u) = f x)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦
    ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx], fun x u hu ↦ by simp [hf.2 x u hu, hg.2 x u hu]⟩
  smul_mem' := fun _ _ hf ↦
    ⟨fun x hx ↦ by simp [hf.1 x hx], fun x u hu ↦ by simp [hf.2 x u hu]⟩

/-- Definitional carrier formula for `bruhatStage G P`. -/
theorem bruhatStage_def (P : CompactOpenPair G) :
    (bruhatStage G P : Set (LocalBruhatSpace G)) =
      {f : LocalBruhatSpace G |
        (∀ x : G, x ∉ P.big → f x = 0) ∧ (∀ (x u : G), u ∈ P.small → f (x + u) = f x)} := rfl

@[simp]
theorem mem_bruhatStage_iff {P : CompactOpenPair G}
    {f : LocalBruhatSpace G} :
    f ∈ bruhatStage G P ↔
      (∀ x : G, x ∉ P.big → f x = 0) ∧ (∀ (x u : G), u ∈ P.small → f (x + u) = f x) := Iff.rfl

/-- `bruhatStage G` is monotone with respect to the partial order on `CompactOpenPair G`. -/
theorem bruhatStage_mono : Monotone (bruhatStage G) :=
  fun _ _ hP _ hf ↦ ⟨fun x hx ↦ hf.1 x fun hx1 ↦ hx (hP.2 hx1), fun x u hu ↦ hf.2 x u (hP.1 hu)⟩

/-- Each coset indicator `P.cosetIndicator q` belongs to `bruhatStage G P`. -/
theorem CompactOpenPair.cosetIndicator_mem_bruhatStage [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (q : P.Quotient) : P.cosetIndicator q ∈ bruhatStage G P := by
  rw [mem_bruhatStage_iff]
  refine ⟨fun x hx ↦ by
      rw [cosetIndicator_apply]
      exact Set.indicator_of_notMem (s := P.cosetSet q) (fun hmem ↦ hx hmem.1) _,
    fun x u hu ↦ ?_⟩
  simp only [cosetIndicator_apply]
  have hmem : x + u ∈ P.cosetSet q ↔ x ∈ P.cosetSet q := by
    simp only [mem_cosetSet_iff]; constructor
    · rintro ⟨hxu, hq⟩
      have hx : x ∈ P.big := by simpa using P.big.toAddSubgroup.sub_mem hxu (P.le hu)
      refine ⟨hx, (QuotientAddGroup.eq.mpr ?_).trans hq⟩
      change -x + (x + u) ∈ P.small.toAddSubgroup; simpa [neg_add_cancel_left] using hu
    · rintro ⟨hx, hq⟩
      refine ⟨P.big.toAddSubgroup.add_mem hx (P.le hu), (QuotientAddGroup.eq.mpr ?_).trans hq⟩
      change -(x + u) + x ∈ P.small.toAddSubgroup
      rw [show -(x + u) + x = -u by abel]; exact P.small.toAddSubgroup.neg_mem hu
  by_cases hx : x ∈ P.cosetSet q
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

/-- Any function in `bruhatStage G P` is constant on `P.small`-cosets inside `P.big`. -/
theorem bruhatStage_apply_eq_of_mk_eq {P : CompactOpenPair G}
    {f : LocalBruhatSpace G} (hf : f ∈ bruhatStage G P) {a b : P.big.toAddSubgroup}
    (hab : (QuotientAddGroup.mk a : P.Quotient) = QuotientAddGroup.mk b) : f a = f b := by
  have hdiff : -(a : G) + (b : G) ∈ P.small := by
    have h : -a + b ∈ P.small.toAddSubgroup.addSubgroupOf P.big.toAddSubgroup :=
      QuotientAddGroup.eq.mp hab
    exact h
  rw [← show (a : G) + (-(a : G) + (b : G)) = (b : G) by abel, hf.2 (a : G) _ hdiff]

/-- Canonical linear equivalence `bruhatStage G P ≃ₗ[ℂ] (P.Quotient → ℂ)`. -/
noncomputable def bruhatStageEquivFun [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) : bruhatStage G P ≃ₗ[ℂ] (P.Quotient → ℂ) := by
  classical
  have : Finite P.Quotient := P.finite_quotient
  have : Fintype P.Quotient := Fintype.ofFinite P.Quotient
  let toFun : bruhatStage G P →ₗ[ℂ] (P.Quotient → ℂ) :=
    { toFun := fun f q ↦ Quotient.liftOn' q (fun a : P.big.toAddSubgroup ↦ f.1 a)
        (fun _ _ hab ↦ bruhatStage_apply_eq_of_mk_eq f.2
          (QuotientAddGroup.eq.mpr (QuotientAddGroup.leftRel_apply.mp hab)))
      map_add' := fun _ _ ↦ funext fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl
      map_smul' := fun _ _ ↦ funext fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl }
  let invFun : (P.Quotient → ℂ) →ₗ[ℂ] bruhatStage G P :=
    { toFun := fun v ↦ ⟨∑ q : P.Quotient, v q • P.cosetIndicator q,
        Submodule.sum_mem _ fun q _ ↦
          Submodule.smul_mem _ _ (P.cosetIndicator_mem_bruhatStage q)⟩
      map_add' := fun _ _ ↦ by ext x; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; simp [Finset.smul_sum, mul_smul] }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext; intro v; funext q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    change (∑ r : P.Quotient, v r • P.cosetIndicator r) (a : G) = v (QuotientAddGroup.mk a)
    rw [LocalBruhatSpace.finset_sum_apply, Finset.sum_eq_single (QuotientAddGroup.mk a)]
    · simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
      rw [Set.indicator_of_mem (s := P.cosetSet (QuotientAddGroup.mk a)) ⟨a.2, rfl⟩, mul_one]
    · intro r _ hr
      simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
      rw [Set.indicator_of_notMem (s := P.cosetSet r) (fun hmem ↦ hr hmem.2.symm), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply LinearMap.ext; intro f; apply Subtype.ext; ext x
    change (∑ r : P.Quotient, toFun f r • P.cosetIndicator r) x = f.1 x
    rw [LocalBruhatSpace.finset_sum_apply]
    by_cases hx : x ∈ P.big
    · rw [Finset.sum_eq_single (QuotientAddGroup.mk ⟨x, hx⟩)]
      · simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
        rw [Set.indicator_of_mem (s := P.cosetSet (QuotientAddGroup.mk ⟨x, hx⟩)) ⟨hx, rfl⟩,
          mul_one]; rfl
      · intro r _ hr
        simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
        rw [Set.indicator_of_notMem (s := P.cosetSet r) (fun hmem ↦ hr hmem.2.symm), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [f.2.1 x hx]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [LocalBruhatSpace.smul_apply, CompactOpenPair.cosetIndicator_apply]
      rw [Set.indicator_of_notMem (s := P.cosetSet r) (fun hmem ↦ hx hmem.1), mul_zero]

@[simp]
theorem bruhatStageEquivFun_apply_mk [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (f : bruhatStage G P) (a : P.big.toAddSubgroup) :
    bruhatStageEquivFun P f (QuotientAddGroup.mk a) = f.1 a := rfl

@[simp]
theorem bruhatStageEquivFun_symm_apply [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (v : P.Quotient → ℂ) (x : G) [Decidable (x ∈ P.big)] :
    ((bruhatStageEquivFun P).symm v).1 x =
      if hx : x ∈ P.big then v (QuotientAddGroup.mk ⟨x, hx⟩) else 0 := by
  by_cases hx : x ∈ P.big
  · simp only [hx, ↓reduceDIte]
    have h := bruhatStageEquivFun_apply_mk P ((bruhatStageEquivFun P).symm v) ⟨x, hx⟩
    rw [LinearEquiv.apply_symm_apply] at h; exact h.symm
  · simp only [hx, ↓reduceDIte]; exact ((bruhatStageEquivFun P).symm v).2.1 x hx

/-- Every Bruhat stage `bruhatStage G P` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalBruhatStage [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) : FiniteDimensional ℂ (bruhatStage G P) := by
  have : Finite P.Quotient := P.finite_quotient
  exact (bruhatStageEquivFun P).symm.finiteDimensional

/-- Explicit coset-indicator `ℂ`-basis of `bruhatStage G P`. -/
noncomputable def bruhatStageBasis [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) : Module.Basis P.Quotient ℂ (bruhatStage G P) :=
  (Pi.basisFun ℂ P.Quotient).map (bruhatStageEquivFun P).symm

@[simp]
theorem bruhatStageBasis_apply [IsTopologicalAddGroup G] [T2Space G]
    (P : CompactOpenPair G) (q : P.Quotient) :
    (bruhatStageBasis P q : LocalBruhatSpace G) = P.cosetIndicator q := by
  classical
  ext x
  have hmap : (bruhatStageBasis P q : bruhatStage G P) =
      (bruhatStageEquivFun P).symm (Pi.single q (1 : ℂ)) := by
    simp [bruhatStageBasis]
  rw [hmap, bruhatStageEquivFun_symm_apply, CompactOpenPair.cosetIndicator_apply]
  by_cases hx : x ∈ P.big
  · simp only [hx, ↓reduceDIte]
    by_cases hq : (QuotientAddGroup.mk ⟨x, hx⟩ : P.Quotient) = q
    · rw [hq, Pi.single_eq_same, Set.indicator_of_mem (s := P.cosetSet q) ⟨hx, hq⟩]
    · rw [Pi.single_eq_of_ne hq,
        Set.indicator_of_notMem (s := P.cosetSet q) (fun hmem ↦ hq hmem.2)]
  · simp only [hx, ↓reduceDIte]
    rw [Set.indicator_of_notMem (s := P.cosetSet q) (fun hmem ↦ hx hmem.1)]

end CompactOpenAPI

/-- A topological additive group $G$ admits a **countable compact-open exhaustion** if there is a
monotone sequence `seq : ℕ → CompactOpenPair G` whose upper subgroups exhaust all compact subsets
of $G$ and whose lower subgroups form a neighborhood basis at $0$. -/
class HasCountableCompactOpenBasis (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop where
  /-- Existence of a monotone exhausting sequence of compact open pairs. -/
  exists_seq : ∃ seq : ℕ → CompactOpenPair G,
    Monotone seq ∧
    (∀ K : Set G, IsCompact K → ∃ n : ℕ, K ⊆ (seq n).big) ∧
    (∀ U : Set G, U ∈ 𝓝 (0 : G) → ∃ n : ℕ, ((seq n).small : Set G) ⊆ U)

section CountableBasisAPI

variable (G : Type*) [AddCommGroup G] [TopologicalSpace G] [HasCountableCompactOpenBasis G]

/-- A chosen monotone exhausting sequence of compact open pairs on $G$. -/
noncomputable def compactOpenSeq : ℕ → CompactOpenPair G :=
  Classical.choose (HasCountableCompactOpenBasis.exists_seq (G := G))

/-- Monotonicity of `compactOpenSeq G`. -/
theorem compactOpenSeq_mono : Monotone (compactOpenSeq G) :=
  (Classical.choose_spec (HasCountableCompactOpenBasis.exists_seq (G := G))).1

/-- Every compact subset of `G` is contained in `(compactOpenSeq G n).big` for some `n`. -/
theorem exists_subset_compactOpenSeq_big {K : Set G} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ ((compactOpenSeq G n).big : Set G) :=
  (Classical.choose_spec (HasCountableCompactOpenBasis.exists_seq (G := G))).2.1 K hK

/-- Every neighborhood of `0` in `G` contains `(compactOpenSeq G n).small` for some `n`. -/
theorem exists_compactOpenSeq_small_subset {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ n : ℕ, ((compactOpenSeq G n).small : Set G) ⊆ U :=
  (Classical.choose_spec (HasCountableCompactOpenBasis.exists_seq (G := G))).2.2 U hU

variable {G}

/-- Every compact open pair `P` is dominated by `compactOpenSeq G n` for some `n`. -/
theorem exists_le_compactOpenSeq (P : CompactOpenPair G) :
    ∃ n : ℕ, P ≤ compactOpenSeq G n := by
  obtain ⟨n₁, hn₁⟩ := exists_subset_compactOpenSeq_big G P.big.isCompact
  obtain ⟨n₂, hn₂⟩ := exists_compactOpenSeq_small_subset G
    (P.small.isOpen.mem_nhds P.small.toAddSubgroup.zero_mem)
  exact ⟨max n₁ n₂, (compactOpenSeq_mono G (le_max_right n₁ n₂)).1.trans hn₂,
    hn₁.trans (compactOpenSeq_mono G (le_max_left n₁ n₂)).2⟩

/-- Every Schwartz--Bruhat function on a group with a countable compact-open basis lies in
`bruhatStage G (compactOpenSeq G n)` for some `n`. -/
theorem exists_mem_bruhatStage_compactOpenSeq [IsTopologicalAddGroup G]
    (f : LocalBruhatSpace G) :
    ∃ n : ℕ, f ∈ bruhatStage G (compactOpenSeq G n) := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_compactOpenSeq_big G f.hasCompactSupport
  have hloc : ∀ x ∈ ((compactOpenSeq G n₀).big : Set G),
      ∃ m : ℕ, ∀ y ∈ x +ᵥ ((compactOpenSeq G m).small : Set G), f y = f x := fun x _ ↦ by
    have hfib : f ⁻¹' {f x} ∈ 𝓝 x :=
      (f.isLocallyConstant.isOpen_fiber (f x)).mem_nhds (Set.mem_singleton (f x))
    have hpre : (x + ·) ⁻¹' (f ⁻¹' {f x}) ∈ 𝓝 (0 : G) :=
      (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hfib)
    obtain ⟨m, hm⟩ := exists_compactOpenSeq_small_subset G hpre
    exact ⟨m, by rintro _ ⟨u, hu, rfl⟩; exact hm hu⟩
  choose m hm using hloc
  have hcov : ((compactOpenSeq G n₀).big : Set G) ⊆
      ⋃ x : (compactOpenSeq G n₀).big.toAddSubgroup,
        ((x : G) +ᵥ ((compactOpenSeq G (m x x.2)).small : Set G)) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, 0, (compactOpenSeq G _).small.toAddSubgroup.zero_mem, by simp⟩
  have hopen_cov : ∀ x : (compactOpenSeq G n₀).big.toAddSubgroup,
      IsOpen ((x : G) +ᵥ ((compactOpenSeq G (m x x.2)).small : Set G)) := fun x ↦
    (Homeomorph.addLeft (x : G)).isOpenMap _ (compactOpenSeq G _).small.isOpen
  obtain ⟨t, ht⟩ := (compactOpenSeq G n₀).big.isCompact.elim_finite_subcover _ hopen_cov hcov
  let N : ℕ := max n₀ (t.sup fun x ↦ m x x.2)
  have hbig : ((compactOpenSeq G n₀).big : Set G) ⊆ ((compactOpenSeq G N).big : Set G) :=
    (compactOpenSeq_mono G (le_max_left _ _)).2
  have hsmall_le : ∀ x ∈ t, (compactOpenSeq G N).small ≤ (compactOpenSeq G (m x x.2)).small :=
    fun x hx ↦ (compactOpenSeq_mono G ((Finset.le_sup hx).trans (le_max_right _ _))).1
  have hsmall_n₀ : (compactOpenSeq G N).small ≤ (compactOpenSeq G n₀).small :=
    (compactOpenSeq_mono G (le_max_left _ _)).1
  refine ⟨N, fun x hx ↦ by_contra fun hfx ↦ hx (hbig (hn₀ (subset_tsupport _ hfx))),
    fun x u hu ↦ ?_⟩
  by_cases hx0 : x ∈ (compactOpenSeq G n₀).big
  · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx0)
    rcases hxy with ⟨w, hw, rfl⟩
    have hwu : w + u ∈ (compactOpenSeq G (m y y.2)).small :=
      (compactOpenSeq G (m y y.2)).small.toAddSubgroup.add_mem hw (hsmall_le y hyt hu)
    have h1 : f ((y : G) + (w + u)) = f y := hm y y.2 _ ⟨w + u, hwu, rfl⟩
    have h2 : f ((y : G) + w) = f y := hm y y.2 _ ⟨w, hw, rfl⟩
    simpa [add_assoc] using h1.trans h2.symm
  · have hxu0 : x + u ∉ (compactOpenSeq G n₀).big := fun hxu ↦ hx0 <| by
      simpa using (compactOpenSeq G n₀).big.toAddSubgroup.sub_mem hxu
        ((compactOpenSeq G n₀).le (hsmall_n₀ hu))
    have h1 : f (x + u) = 0 := by_contra fun h ↦ hxu0 (hn₀ (subset_tsupport _ h))
    have h2 : f x = 0 := by_contra fun h ↦ hx0 (hn₀ (subset_tsupport _ h))
    rw [h1, h2]

/-- The Bruhat stages along `compactOpenSeq G` exhaust `LocalBruhatSpace G`. -/
theorem iSup_bruhatStage_compactOpenSeq [IsTopologicalAddGroup G] :
    ⨆ n : ℕ, bruhatStage G (compactOpenSeq G n) = ⊤ :=
  eq_top_iff.mpr fun f _ ↦
    let ⟨n, hn⟩ := exists_mem_bruhatStage_compactOpenSeq f
    Submodule.mem_iSup_of_mem n hn

/-- The topology of `LocalBruhatSpace G` is the locally convex inductive limit of the
finite-dimensional Bruhat stages `bruhatStage G (compactOpenSeq G n)`. -/
theorem LocalBruhatSpace.finalLocallyConvexTopology_bruhatStage :
    TauCeti.finalLocallyConvexTopology
      (fun n : ℕ ↦ (bruhatStage G (compactOpenSeq G n)).subtype.restrictScalars ℝ) =
      (inferInstance : TopologicalSpace (LocalBruhatSpace G)) :=
  LocalBruhatSpace.finalLocallyConvexTopology_eq (fun n ↦ bruhatStage G (compactOpenSeq G n))

/-- `LocalBruhatSpace G` admits a countable `ℂ`-spanning set of coset indicators. -/
theorem exists_countable_spanning_localBruhatSpace [IsTopologicalAddGroup G] [T2Space G] :
    ∃ s : Set (LocalBruhatSpace G), s.Countable ∧ Submodule.span ℂ s = ⊤ := by
  let s : Set (LocalBruhatSpace G) := ⋃ n : ℕ, Set.range (compactOpenSeq G n).cosetIndicator
  refine ⟨s, Set.countable_iUnion fun _ ↦ Set.countable_range _, eq_top_iff.mpr fun f _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_bruhatStage_compactOpenSeq f
  have hmem : (⟨f, hn⟩ : bruhatStage G (compactOpenSeq G n)) ∈
      Submodule.span ℂ (Set.range (bruhatStageBasis (compactOpenSeq G n))) := by
    rw [(bruhatStageBasis (compactOpenSeq G n)).span_eq]; trivial
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
    (bruhatStage G (compactOpenSeq G n)).subtype hmem)
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact mem_iUnion.mpr ⟨n, q, by simp [bruhatStageBasis_apply]⟩

variable (G) in
/-- The countable subset of `LocalBruhatSpace G` forming a `ℂ`-basis. -/
noncomputable def bruhatBasisSet [IsTopologicalAddGroup G] [T2Space G] :
    Set (LocalBruhatSpace G) :=
  Classical.choose
    (exists_linearIndependent ℂ
      (Classical.choose (exists_countable_spanning_localBruhatSpace (G := G))))

variable (G) in
/-- The countable index type of a `ℂ`-basis of `LocalBruhatSpace G`. -/
noncomputable abbrev BruhatBasisIdx [IsTopologicalAddGroup G] [T2Space G] := bruhatBasisSet G

/-- Countability of `BruhatBasisIdx G`. -/
instance instCountableBruhatBasisIdx [IsTopologicalAddGroup G] [T2Space G] :
    Countable (BruhatBasisIdx G) := by
  let s := Classical.choose (exists_countable_spanning_localBruhatSpace (G := G))
  exact Set.countable_coe_iff.mpr
    ((Classical.choose_spec (exists_countable_spanning_localBruhatSpace (G := G))).1.mono
      (Classical.choose_spec (exists_linearIndependent ℂ s)).1)

variable (G) in
/-- A countable `ℂ`-basis of `LocalBruhatSpace G` for any Hausdorff topological additive group
with a countable compact-open exhaustion. -/
noncomputable def bruhatBasis [IsTopologicalAddGroup G] [T2Space G] :
    Module.Basis (BruhatBasisIdx G) ℂ (LocalBruhatSpace G) :=
  Module.Basis.mk
    (Classical.choose_spec
      (exists_linearIndependent ℂ
        (Classical.choose (exists_countable_spanning_localBruhatSpace (G := G))))).2.2
    (by
      let s := Classical.choose (exists_countable_spanning_localBruhatSpace (G := G))
      have hspan : Submodule.span ℂ
          (Set.range (Subtype.val : bruhatBasisSet G → LocalBruhatSpace G)) = ⊤ := by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        exact (Classical.choose_spec (exists_linearIndependent ℂ s)).2.1.trans
          (Classical.choose_spec (exists_countable_spanning_localBruhatSpace (G := G))).2
      exact hspan.ge)

end CountableBasisAPI

end CompactOpenSubgroups

/-! ### 3. Number-Field Specializations: $F_v$, $F_{S_f}$, and $\mathbb{A}_F^f$ -/

section NumberFieldSpecializations

variable (F : Type*) [Field F] [NumberField F]

local instance instFiniteQuotientRingOfIntegers
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- Every valuation ball in a nonarchimedean local field is open. -/
theorem isOpen_valuationBall_localField {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℤ) :
    IsOpen (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

/-- Every valuation ball in a nonarchimedean local field is compact. -/
theorem isCompact_valuationBall_localField {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℤ) :
    IsCompact (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- Every nonarchimedean adic completion of a number field has a compact integer ring. -/
theorem isCompact_adicCompletionIntegers (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  have hEq : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      TauCeti.valuationBall (v.adicCompletion F) 0 := by
    rw [TauCeti.valuationBall_zero,
      IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers]; rfl
  rw [hEq]
  exact isCompact_valuationBall_localField 0

/-- The set of finite places `HeightOneSpectrum (𝓞 F)` of a number field $F$ is countable. -/
theorem countable_heightOneSpectrum_ringOfIntegers :
    Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := by
  have : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)
  have hunion : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) =
      ⋃ a : {x : 𝓞 F // x ≠ 0},
        {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ Ideal.span {a.1}} := by
    ext v; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact ⟨⟨a, ha_ne⟩, Ideal.dvd_span_singleton.mpr ha_mem⟩
  rw [← Set.countable_univ_iff, hunion]
  refine Set.countable_iUnion fun a ↦ (Ideal.finite_factors ?_).countable
  rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact a.2

/-- The finite product $F_{S_f} = \prod_{v \in S_f} F_v$ of completions at a finite set $S$ of
finite places of a number field $F$. -/
abbrev FiniteSAdele (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) : Type _ :=
  ∀ v : S, v.1.adicCompletion F

/-- The $S$-adele product $\mathbb{A}_{F, S} = F_\infty \times \prod_{v \in S_f} F_v$ of a number
field $F$ at a finite set $S$ of finite places. -/
abbrev SAdele (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) : Type _ :=
  NumberField.InfiniteAdeleRing F × FiniteSAdele F S

/-- `TauCeti.valuationBallAddSubgroup K` is antitone in the valuation exponent. -/
theorem valuationBallAddSubgroup_antitone {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Antitone (TauCeti.valuationBallAddSubgroup K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

/-- Every neighborhood of `0` in a nonarchimedean local field contains a valuation ball. -/
theorem exists_valuationBall_subset_nhds_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, TauCeti.valuationBall K n ⊆ U := by
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  have hpre : e ⁻¹' U ∈ 𝓝 (0 : Fin 1 → K) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU)
  obtain ⟨n, hn⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hpre
  exact ⟨n, fun x hx ↦ hn (TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx)⟩

/-- Every compact subset of a nonarchimedean local field is contained in a valuation ball. -/
theorem exists_subset_valuationBall_of_isCompact {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {C : Set K} (hC : IsCompact C) :
    ∃ n : ℕ, C ⊆ TauCeti.valuationBall K (-(n : ℤ)) := by
  have hcov : C ⊆ ⋃ n : ℕ, TauCeti.valuationBall K (-(n : ℤ)) := fun x _ ↦ by
    obtain ⟨k, hk⟩ := TauCeti.exists_mem_localLatticeBox (d := 1) (fun _ : Fin 1 ↦ x)
    exact mem_iUnion.mpr ⟨(-k).toNat, valuationBallAddSubgroup_antitone
      (by omega : -((-k).toNat : ℤ) ≤ k) (TauCeti.mem_localLatticeBox_iff.mp hk 0)⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun n : ℕ ↦ TauCeti.valuationBall K (-(n : ℤ)))
    (fun n ↦ isOpen_valuationBall_localField (-(n : ℤ))) hcov
  refine ⟨t.sup id, fun x hx ↦ ?_⟩
  obtain ⟨n, hnt, hxn⟩ := mem_iUnion₂.mp (ht hx)
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  exact valuationBallAddSubgroup_antitone (by omega) hxn

private lemma mem_valuationBall_adicCompletion_iff
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℤ) (x : v.adicCompletion F) :
    x ∈ TauCeti.valuationBall (v.adicCompletion F) n ↔ Valued.v x ≤ WithZero.exp (-n) := by
  rw [TauCeti.mem_valuationBall_iff_inv_normalizedValuationWithZero_le,
    IsDedekindDomain.HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, inv_inv]

/-- Any nonarchimedean local completion `v.adicCompletion F` admits a countable compact-open
exhaustion given by the fractional valuation balls $\varpi_v^{\pm n} \mathcal{O}_v$. -/
instance instHasCountableCompactOpenBasisAdicCompletion
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    HasCountableCompactOpenBasis (v.adicCompletion F) := by
  let seq : ℕ → CompactOpenPair (v.adicCompletion F) := fun n ↦
    ⟨⟨TauCeti.valuationBallAddSubgroup (v.adicCompletion F) (n : ℤ),
      isCompact_valuationBall_localField (n : ℤ), isOpen_valuationBall_localField (n : ℤ)⟩,
     ⟨TauCeti.valuationBallAddSubgroup (v.adicCompletion F) (-(n : ℤ)),
      isCompact_valuationBall_localField (-(n : ℤ)), isOpen_valuationBall_localField (-(n : ℤ))⟩,
     valuationBallAddSubgroup_antitone (by omega)⟩
  refine ⟨⟨seq, fun _ _ hmn ↦ ⟨valuationBallAddSubgroup_antitone (by omega),
      valuationBallAddSubgroup_antitone (by omega)⟩,
    fun _ hK ↦ exists_subset_valuationBall_of_isCompact hK, fun _ hU ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := exists_valuationBall_subset_nhds_zero hU
  exact ⟨k.toNat, fun _ hx ↦
    hk (valuationBallAddSubgroup_antitone (by omega : k ≤ (k.toNat : ℤ)) hx)⟩

/-- Any finite product `FiniteSAdele F S` of nonarchimedean completions admits a countable
compact-open exhaustion. -/
instance instHasCountableCompactOpenBasisFiniteSAdele
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    HasCountableCompactOpenBasis (FiniteSAdele F S) := by
  let seq : ℕ → CompactOpenPair (FiniteSAdele F S) := fun n ↦
    ⟨⟨AddSubgroup.pi univ (fun v : S ↦
        TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (n : ℤ)),
      isCompact_univ_pi fun _ ↦ isCompact_valuationBall_localField (n : ℤ),
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_valuationBall_localField (n : ℤ)⟩,
     ⟨AddSubgroup.pi univ (fun v : S ↦
        TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (-(n : ℤ))),
      isCompact_univ_pi fun _ ↦ isCompact_valuationBall_localField (-(n : ℤ)),
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_valuationBall_localField (-(n : ℤ))⟩,
     fun _ hx v _ ↦ valuationBallAddSubgroup_antitone (by omega) (hx v trivial)⟩
  refine ⟨⟨seq, fun _ _ hmn ↦
      ⟨fun _ hx v _ ↦ valuationBallAddSubgroup_antitone (by omega) (hx v trivial),
       fun _ hx v _ ↦ valuationBallAddSubgroup_antitone (by omega) (hx v trivial)⟩,
    fun K hK ↦ ?_, fun U hU ↦ ?_⟩⟩
  · choose n hn using fun v : S ↦
      exists_subset_valuationBall_of_isCompact (hK.image (continuous_apply v))
    let N := Finset.univ.sup n
    refine ⟨N, fun x hx v _ ↦ valuationBallAddSubgroup_antitone ?_ (hn v ⟨x, hx, rfl⟩)⟩
    have hle : n v ≤ N := Finset.le_sup (f := n) (Finset.mem_univ v); omega
  · rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨_, t, ht, hsub⟩ := hU
    choose k hk using fun v : S ↦ exists_valuationBall_subset_nhds_zero (ht v)
    let N := Finset.univ.sup fun v : S ↦ (k v).toNat
    refine ⟨N, fun x hx ↦ hsub fun v _ ↦ hk v ?_⟩
    have h1 : (k v).toNat ≤ N := Finset.le_sup (f := fun w : S ↦ (k w).toNat) (Finset.mem_univ v)
    exact valuationBallAddSubgroup_antitone (by omega : k v ≤ (N : ℤ)) (hx v trivial)

/-- The compact open box subgroup of the finite adele ring at places `S` with valuation
depth `k`. -/
def finiteAdeleBoxAddSubgroup
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (k : ℤ) :
    AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) where
  carrier := {a | (∀ v ∈ S, a v ∈ TauCeti.valuationBall (v.adicCompletion F) k) ∧
    (∀ v ∉ S, a v ∈ v.adicCompletionIntegers F)}
  zero_mem' := ⟨fun _ _ ↦ TauCeti.zero_mem_valuationBall k, fun _ _ ↦ zero_mem _⟩
  add_mem' := fun ha hb ↦
    ⟨fun v hv ↦ TauCeti.add_mem_valuationBall (ha.1 v hv) (hb.1 v hv),
     fun v hv ↦ add_mem (ha.2 v hv) (hb.2 v hv)⟩
  neg_mem' := fun ha ↦
    ⟨fun v hv ↦ TauCeti.neg_mem_valuationBall (ha.1 v hv), fun v hv ↦ neg_mem (ha.2 v hv)⟩

/-- `finiteAdeleBoxAddSubgroup F S k` is open in the finite adele ring. -/
theorem isOpen_finiteAdeleBoxAddSubgroup
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (k : ℤ) :
    IsOpen (finiteAdeleBoxAddSubgroup F S k : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) := by
  have heq : (finiteAdeleBoxAddSubgroup F S k : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) =
      (IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set _) : Set _) ∩
      ⋂ v ∈ S, (fun a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F ↦ a v) ⁻¹'
        TauCeti.valuationBall (v.adicCompletion F) k := by
    ext a
    simp only [SetLike.mem_coe, mem_inter_iff, IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles,
      mem_iInter, mem_preimage, and_comm]
    rfl
  rw [heq]
  exact (IsDedekindDomain.FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 F) F _).inter
    (isOpen_biInter_finset fun v _ ↦
      (isOpen_valuationBall_localField k).preimage (RestrictedProduct.continuous_eval v))

/-- `finiteAdeleBoxAddSubgroup F S k` is compact in the finite adele ring. -/
theorem isCompact_finiteAdeleBoxAddSubgroup
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (k : ℤ) :
    IsCompact
      (finiteAdeleBoxAddSubgroup F S k : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) := by
  classical
  let sInt := IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set _)
  let emb : sInt → ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.adicCompletion F :=
    fun a ↦ ⇑(a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
  have hemb : Topology.IsEmbedding emb :=
    IsDedekindDomain.FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles S.finite_toSet
  let boxPi : Set (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.adicCompletion F) :=
    Set.pi univ fun v ↦
      if v ∈ S then TauCeti.valuationBall (v.adicCompletion F) k
      else (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  have hcomp_pi : IsCompact boxPi := isCompact_univ_pi fun v ↦ by
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]; exact isCompact_valuationBall_localField k
    · simp only [hv, ↓reduceIte]; exact isCompact_adicCompletionIntegers F v
  let subBox : Set sInt := {a : sInt | (a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ∈
    finiteAdeleBoxAddSubgroup F S k}
  have himg_emb : emb '' subBox = boxPi := by
    ext x; constructor
    · rintro ⟨a, ha, rfl⟩ v _
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]; exact ha.1 v hv
      · simp only [hv, ↓reduceIte]; exact ha.2 v hv
    · intro hx
      have hx_notS : ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F := fun v hvS ↦ by
        have h := hx v trivial; simp only [hvS, ↓reduceIte] at h; exact h
      have hx_inS : ∀ v ∈ S, x v ∈ TauCeti.valuationBall (v.adicCompletion F) k := fun v hvS ↦ by
        have h := hx v trivial; simp only [hvS, ↓reduceIte] at h; exact h
      have hcof : ∀ᶠ v in Filter.cofinite, x v ∈ v.adicCompletionIntegers F := by
        rw [Filter.eventually_cofinite]
        exact S.finite_toSet.subset fun v hv ↦ by_contra fun hvS ↦ hv (hx_notS v hvS)
      let a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F := ⟨x, hcof⟩
      have ha_sInt : a ∈ sInt :=
        IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v hvS ↦ hx_notS v hvS
      exact ⟨⟨a, ha_sInt⟩, ⟨hx_inS, hx_notS⟩, rfl⟩
  have himg_val : ((↑) : sInt → IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) '' subBox =
      (finiteAdeleBoxAddSubgroup F S k : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) := by
    ext a; simp only [mem_image, SetLike.mem_coe, Subtype.exists, subBox, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hb, hba⟩ ↦ hba ▸ hb,
      fun ha ↦ ⟨a, IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mpr ha.2, ha, rfl⟩⟩
  rw [← himg_val]
  exact (hemb.isCompact_iff.mpr (himg_emb.symm ▸ hcomp_pi)).image continuous_subtype_val

/-- The finite adele ring `IsDedekindDomain.FiniteAdeleRing (𝓞 F) F` of a number field $F$ admits
a countable compact-open exhaustion. -/
instance instHasCountableCompactOpenBasisFiniteAdeleRing :
    HasCountableCompactOpenBasis (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) := by
  classical
  have : Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    countable_heightOneSpectrum_ringOfIntegers F
  obtain ⟨enc, henc⟩ := exists_injective_nat (IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  let S : ℕ → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    fun n ↦ ((Set.finite_lt_nat n).preimage henc.injOn).toFinset
  have hS_mem : ∀ n v, v ∈ S n ↔ enc v < n := fun n v ↦ by simp [S]
  have hS_mono : Monotone S := fun m n hmn v hv ↦
    (hS_mem n v).mpr (((hS_mem m v).mp hv).trans_le hmn)
  let seq : ℕ → CompactOpenPair (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) := fun n ↦
    ⟨⟨finiteAdeleBoxAddSubgroup F (S n) (n : ℤ),
      isCompact_finiteAdeleBoxAddSubgroup F (S n) (n : ℤ),
      isOpen_finiteAdeleBoxAddSubgroup F (S n) (n : ℤ)⟩,
     ⟨finiteAdeleBoxAddSubgroup F (S n) (-(n : ℤ)),
      isCompact_finiteAdeleBoxAddSubgroup F (S n) (-(n : ℤ)),
      isOpen_finiteAdeleBoxAddSubgroup F (S n) (-(n : ℤ))⟩,
     fun _ ha ↦ ⟨fun v hv ↦ valuationBallAddSubgroup_antitone (by omega) (ha.1 v hv), ha.2⟩⟩
  have h0_iff : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F),
      x ∈ TauCeti.valuationBall (v.adicCompletion F) 0 ↔ x ∈ v.adicCompletionIntegers F :=
    fun v x ↦ by
      rw [TauCeti.valuationBall_zero,
        IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers]; rfl
  have hseq_mono : Monotone seq := fun m n hmn ↦
    ⟨fun a ha ↦ ⟨fun v hv ↦ valuationBallAddSubgroup_antitone (by omega) (ha.1 v (hS_mono hmn hv)),
      fun v hv ↦ if hvn : v ∈ S n then
        (h0_iff v _).mp (valuationBallAddSubgroup_antitone (by omega) (ha.1 v hvn))
      else ha.2 v hvn⟩,
     fun a ha ↦ ⟨fun v hv ↦ if hvm : v ∈ S m then
        valuationBallAddSubgroup_antitone (by omega) (ha.1 v hvm)
      else valuationBallAddSubgroup_antitone (by omega) ((h0_iff v _).mpr (ha.2 v hvm)),
      fun v hv ↦ ha.2 v fun hvm ↦ hv (hS_mono hmn hvm)⟩⟩
  refine ⟨⟨seq, hseq_mono, fun K hK ↦ ?_, fun U hU ↦ ?_⟩⟩
  · have hcov : K ⊆ ⋃ n : ℕ, ((seq n).big : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) := by
      intro a _
      obtain ⟨T, hT'⟩ := IsDedekindDomain.FiniteAdeleRing.exists_finset_mem_sIntegralAdeles a
      have hT : ∀ v ∉ T, a v ∈ v.adicCompletionIntegers F :=
        IsDedekindDomain.FiniteAdeleRing.mem_sIntegralAdeles.mp hT'
      let n₁ : ℕ := T.sup (fun v ↦ enc v + 1)
      have hT_sub : T ⊆ S n₁ := fun v hv ↦ (hS_mem n₁ v).mpr
        (Nat.lt_of_succ_le (Finset.le_sup (f := fun w ↦ enc w + 1) hv))
      choose k hk using fun v : T ↦
        exists_subset_valuationBall_of_isCompact (isCompact_singleton (x := a v.1))
      let N : ℕ := max n₁ (Finset.univ.sup fun v : T ↦ k v)
      refine mem_iUnion.mpr ⟨N, ⟨fun v _ ↦ ?_,
        fun v hv ↦ hT v fun hvT ↦ hv (hS_mono (le_max_left _ _) (hT_sub hvT))⟩⟩
      by_cases hvT : v ∈ T
      · have hle : k ⟨v, hvT⟩ ≤ N :=
          (Finset.le_sup (f := fun w : T ↦ k w) (Finset.mem_univ ⟨v, hvT⟩)).trans (le_max_right _ _)
        exact valuationBallAddSubgroup_antitone (by omega) (hk ⟨v, hvT⟩ rfl)
      · exact valuationBallAddSubgroup_antitone (by omega) ((h0_iff v _).mpr (hT v hvT))
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun n ↦ ((seq n).big : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
      (fun n ↦ (seq n).big.isOpen) hcov
    refine ⟨t.sup id, fun a ha ↦ ?_⟩
    obtain ⟨n, hnt, han⟩ := mem_iUnion₂.mp (ht ha)
    exact (hseq_mono (Finset.le_sup (f := id) hnt)).2 han
  · obtain ⟨I, m, hIm⟩ :=
      IsDedekindDomain.FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hU
    let N : ℕ := max (I.sup fun v ↦ enc v + 1) (I.sup m)
    refine ⟨N, fun a ha ↦ hIm a ?_ fun v hv ↦ ?_⟩
    · rw [IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles]
      intro v
      exact if hv : v ∈ S N then
        (h0_iff v _).mp (valuationBallAddSubgroup_antitone (by omega) (ha.1 v hv))
      else ha.2 v hv
    · have hvSN : v ∈ S N := (hS_mem N v).mpr
        (Nat.lt_of_succ_le ((Finset.le_sup (f := fun w ↦ enc w + 1) hv).trans (le_max_left _ _)))
      have hmv : m v ≤ N := (Finset.le_sup (f := m) hv).trans (le_max_right _ _)
      exact (mem_valuationBall_adicCompletion_iff F v (m v : ℤ) (a v)).mp
        (valuationBallAddSubgroup_antitone (by omega) (ha.1 v hvSN))

/-- The indicator function $\mathbf{1}_{\mathcal{O}_v} \in \mathcal{S}(F_v)$ of the ring of
integers at a finite place $v$. -/
noncomputable def localIntIndicator (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    LocalBruhatSpace (v.adicCompletion F) :=
  LocalBruhatSpace.ofIndicator (isCompact_adicCompletionIntegers F v)
    (Valued.isOpen_valuationSubring (v.adicCompletion F))

/-- Definitional formula for `localIntIndicator F v`. -/
theorem localIntIndicator_def (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    localIntIndicator F v =
      LocalBruhatSpace.ofIndicator (isCompact_adicCompletionIntegers F v)
        (Valued.isOpen_valuationSubring (v.adicCompletion F)) := rfl

@[simp]
theorem localIntIndicator_apply (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) :
    localIntIndicator F v x =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) x := rfl

/-- `localIntIndicator F v` evaluates to `1` at `0`. -/
theorem localIntIndicator_apply_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    localIntIndicator F v 0 = 1 :=
  Set.indicator_of_mem (zero_mem (v.adicCompletionIntegers F)) (fun _ ↦ (1 : ℂ))

/-- The indicator function $\mathbf{1}_{\prod_{v \in S} \mathcal{O}_v} \in \mathcal{S}(F_S)$. -/
noncomputable def sIntIndicator (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    LocalBruhatSpace (FiniteSAdele F S) :=
  LocalBruhatSpace.ofIndicator
    (isCompact_univ_pi fun v : S ↦ isCompact_adicCompletionIntegers F v.1)
    (isOpen_set_pi finite_univ fun v _ ↦ Valued.isOpen_valuationSubring (v.1.adicCompletion F))

/-- Definitional formula for `sIntIndicator F S`. -/
theorem sIntIndicator_def (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    sIntIndicator F S =
      LocalBruhatSpace.ofIndicator
        (isCompact_univ_pi fun v : S ↦ isCompact_adicCompletionIntegers F v.1)
        (isOpen_set_pi finite_univ fun v _ ↦
          Valued.isOpen_valuationSubring (v.1.adicCompletion F)) := rfl

@[simp]
theorem sIntIndicator_apply (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (x : FiniteSAdele F S) :
    sIntIndicator F S x =
      (Set.pi univ fun v : S ↦
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))).indicator
        (fun _ ↦ (1 : ℂ)) x := rfl

/-- `sIntIndicator F S` evaluates to `1` at `0`. -/
theorem sIntIndicator_apply_zero (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    sIntIndicator F S 0 = 1 :=
  Set.indicator_of_mem (show (0 : FiniteSAdele F S) ∈ Set.pi univ fun v : S ↦
    (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) from
      fun v _ ↦ zero_mem (v.1.adicCompletionIntegers F)) (fun _ ↦ (1 : ℂ))

/-- The indicator function $\mathbf{1}_{\widehat{\mathcal{O}}_F} \in \mathcal{S}(\mathbb{A}_F^f)$
of the integral finite adeles. -/
noncomputable def finiteIntIndicator :
    LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :=
  LocalBruhatSpace.ofIndicator IsDedekindDomain.FiniteAdeleRing.isCompact_integralAdeles
    (IsDedekindDomain.FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F)

/-- Definitional formula for `finiteIntIndicator F`. -/
theorem finiteIntIndicator_def :
    finiteIntIndicator F =
      LocalBruhatSpace.ofIndicator IsDedekindDomain.FiniteAdeleRing.isCompact_integralAdeles
        (IsDedekindDomain.FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F) := rfl

@[simp]
theorem finiteIntIndicator_apply (x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :
    finiteIntIndicator F x =
      (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 F) F :
        Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)).indicator (fun _ ↦ (1 : ℂ)) x := rfl

/-- `finiteIntIndicator F` evaluates to `1` at `0`. -/
theorem finiteIntIndicator_apply_zero : finiteIntIndicator F 0 = 1 :=
  Set.indicator_of_mem (zero_mem (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 F) F))
    (fun _ ↦ (1 : ℂ))

end NumberFieldSpecializations

end NumberField.AdelicSchwartz
