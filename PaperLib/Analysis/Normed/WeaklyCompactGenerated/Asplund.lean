module

public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Asplund Normed Spaces over `ℝ` and `ℂ`

This module develops the theory of Asplund normed spaces over `[RCLike 𝕜]` (`ℝ` or `ℂ`), bridging
the real variational-analytic predicate `VariationalAnalysis.IsAsplundSpace` with general real and
complex functional analysis, reflexivity, and operator adjoints:

1. **Scalar-polymorphic Asplund spaces (`PaperLib.NormedSpace.IsAsplundSpace`)**: a normed space
   `X` over `𝕜` is Asplund when every separable `𝕜`-submodule `Y : Submodule 𝕜 X` has separable
   continuous dual `StrongDual 𝕜 Y`. Basic permanence holds across submodules, continuous linear
   equivalences, finite-dimensional spaces, and spaces with separable strong dual.
2. **Scalar restriction and extension (`PaperLib.NormedSpace.isAsplundSpace_rclike_iff_real`)**:
   over any `[RCLike 𝕜]`, `PaperLib.NormedSpace.IsAsplundSpace 𝕜 X` is equivalent to the real
   Asplund property `VariationalAnalysis.IsAsplundSpace X` via `StrongDual.extendRCLikeL` and
   Hahn–Banach restriction from `Submodule.span 𝕜 Y`.
3. **Reflexive spaces are Asplund**
   (`PaperLib.NormedSpace.isAsplundSpace_of_surjective_inclusionInDoubleDual`): every normed space
   over `𝕜` whose canonical bidual map `NormedSpace.inclusionInDoubleDual 𝕜 X` is surjective is an
   Asplund space.
4. **Separable-range adjoints**
   (`PaperLib.ContinuousLinearMap.separableSpace_range_precomp_of_isAsplundSpace`): if
   `T : X →L[𝕜] Y` maps into an Asplund space `Y` and has separable range (or separable range
   closure), then its Banach transpose `ContinuousLinearMap.precomp 𝕜 T` also has separable range
   (and separable range closure).
5. **Non-vacuity and sharpness witnesses**: transfinite `ℓ²(ω₁, ℝ)` is a non-separable Asplund
   Banach space (`PaperLib.NormedSpace.not_separableSpace_and_isAsplundSpace_lp_two_omega_one`),
   whereas separable `ℓ¹(ℕ, ℝ)` is not Asplund (`PaperLib.NormedSpace.not_isAsplundSpace_l1`).

## Main declarations

- `PaperLib.NormedSpace.IsAsplundSpace`, `PaperLib.NormedSpace.isAsplundSpace_iff`,
  `PaperLib.NormedSpace.isAsplundSpace_submodule`,
  `PaperLib.ContinuousLinearEquiv.isAsplundSpace_iff`,
  `PaperLib.NormedSpace.isAsplundSpace_of_finiteDimensional`.
- `PaperLib.NormedSpace.separableSpace_strongDual_rclike_iff`,
  `PaperLib.NormedSpace.separableSpace_of_separableSpace_strongDual_rclike`.
- `PaperLib.NormedSpace.isAsplundSpace_real_iff`,
  `PaperLib.NormedSpace.isAsplundSpace_rclike_iff_real`.
- `PaperLib.NormedSpace.isAsplundSpace_of_separableSpace_strongDual`,
  `PaperLib.NormedSpace.isAsplundSpace_of_surjective_inclusionInDoubleDual`,
  `PaperLib.NormedSpace.isAsplundSpace_lp`.
- `PaperLib.ContinuousLinearMap.separableSpace_range_precomp_of_isAsplundSpace`,
  `PaperLib.ContinuousLinearMap.separableSpace_topologicalClosure_precomp_of_isAsplundSpace`.
- `PaperLib.NormedSpace.isAsplundSpace_lp_two_Iio_omega_one`,
  `PaperLib.NormedSpace.not_separableSpace_and_isAsplundSpace_lp_two_omega_one`,
  `PaperLib.NormedSpace.not_isAsplundSpace_l1`.
-/

public section

open Function Set Topology
open scoped ENNReal Cardinal Ordinal

namespace PaperLib

/-! ### Private Separability Helpers -/

section PrivateHelpers

private lemma separableSpace_topologicalClosure_iff {R E : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] [ContinuousConstSMul R E] (S : Submodule R E) :
    TopologicalSpace.SeparableSpace S.topologicalClosure ↔ TopologicalSpace.SeparableSpace S := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hs : TopologicalSpace.IsSeparable (S.topologicalClosure : Set E) :=
      TopologicalSpace.IsSeparable.of_subtype _
    have huniv : (Subtype.val : S → E) ⁻¹' (S.topologicalClosure : Set E) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ S.le_topologicalClosure x.2
    exact TopologicalSpace.isSeparable_univ_iff.mp
      (huniv ▸ Topology.IsInducing.subtypeVal.isSeparable_preimage hs)
  · exact (S.topologicalClosure_coe.symm ▸
      (TopologicalSpace.IsSeparable.of_subtype (S : Set E)).closure).separableSpace

private lemma not_separableSpace_lp_of_not_countable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (hι : ¬ Countable ι) :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ι ↦ 𝕜) p) := by
  intro hsep
  classical
  let e : ι → lp (fun _ : ι ↦ 𝕜) p := fun i ↦ lp.single p i (1 : 𝕜)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (lp (fun _ : ι ↦ 𝕜) p)
  choose idx hidx using fun i : ι ↦ hd.exists_mem_open Metric.isOpen_ball
    ⟨e i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
  have hinj : Injective idx := fun i j hij ↦ by
    by_contra hne
    have hsep_ij : (1 : ℝ) ≤ dist (e i) (e j) := by
      rw [dist_eq_norm]
      have hcoord : ‖(e i - e j) i‖ = 1 := by simp [e, lp.single_apply, hne]
      exact hcoord ▸ lp.norm_apply_le_norm hp (e i - e j) i
    have h1 : dist (e i) (d (idx i)) < 1 / 2 := by rw [dist_comm]; exact hidx i
    have h2 : dist (d (idx i)) (e j) < 1 / 2 := by rw [hij]; exact hidx j
    linarith [dist_triangle (e i) (d (idx i)) (e j)]
  exact hι hinj.countable

end PrivateHelpers

/-! ### Asplund Normed Spaces over `ℝ` and `ℂ` -/

namespace NormedSpace

/-- For a seminormed space `E` over `[RCLike 𝕜]`, the `𝕜`-strong dual `StrongDual 𝕜 E` is separable
if and only if the underlying real strong dual `StrongDual ℝ E` is separable. -/
theorem separableSpace_strongDual_rclike_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E] [_root_.NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) ↔
      TopologicalSpace.SeparableSpace (StrongDual ℝ E) := by
  let e := StrongDual.extendRCLikeL (𝕜 := 𝕜) (F := E)
  exact ⟨fun _ ↦ e.symm.surjective.denseRange.separableSpace e.symm.continuous,
    fun _ ↦ e.surjective.denseRange.separableSpace e.continuous⟩

/-- Every normed space `Y` over `[RCLike 𝕜]` whose strong dual `StrongDual 𝕜 Y` is separable is
itself separable. -/
theorem separableSpace_of_separableSpace_strongDual_rclike {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y)] :
    TopologicalSpace.SeparableSpace Y := by
  let : _root_.NormedSpace ℝ Y := _root_.NormedSpace.restrictScalars ℝ 𝕜 Y
  have : IsScalarTower ℝ 𝕜 Y := IsScalarTower.restrictScalars ℝ 𝕜 Y
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) :=
    (separableSpace_strongDual_rclike_iff (𝕜 := 𝕜) (E := Y)).mp inferInstance
  exact VariationalAnalysis.separableSpace_of_separableSpace_strongDual

/-- A normed space `X` over `[RCLike 𝕜]` is an Asplund space if every separable `𝕜`-linear subspace
`Y : Submodule 𝕜 X` has a separable continuous dual `StrongDual 𝕜 Y`. -/
def IsAsplundSpace (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [_root_.NormedSpace 𝕜 X] :
    Prop :=
  ∀ Y : Submodule 𝕜 X, TopologicalSpace.SeparableSpace Y →
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y)

section Basic

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [_root_.NormedSpace 𝕜 X]

/-- Logical characterization of `PaperLib.NormedSpace.IsAsplundSpace`. -/
@[grind =]
theorem isAsplundSpace_iff :
    IsAsplundSpace 𝕜 X ↔
      ∀ Y : Submodule 𝕜 X, TopologicalSpace.SeparableSpace Y →
        TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y) := Iff.rfl

/-- Every `𝕜`-linear subspace of an Asplund space is an Asplund space. -/
theorem isAsplundSpace_submodule (hX : IsAsplundSpace 𝕜 X) (Z : Submodule 𝕜 X) :
    IsAsplundSpace 𝕜 Z := by
  intro Y _
  let Y' : Submodule 𝕜 X := Y.map Z.subtype
  let e : Y ≃ₗᵢ[𝕜] Y' :=
    { toLinearEquiv := Y.equivMapOfInjective Z.subtype Subtype.val_injective
      norm_map' := fun _ ↦ rfl }
  have hY'_sep : TopologicalSpace.SeparableSpace Y' :=
    e.surjective.denseRange.separableSpace e.continuous
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y') := hX Y' hY'_sep
  have hsurj : Surjective
      (_root_.ContinuousLinearMap.precomp 𝕜 e.toContinuousLinearEquiv.toContinuousLinearMap :
        StrongDual 𝕜 Y' →L[𝕜] StrongDual 𝕜 Y) :=
    fun g ↦ ⟨g.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap, by ext y; simp⟩
  exact hsurj.denseRange.separableSpace
    (_root_.ContinuousLinearMap.precomp 𝕜
      e.toContinuousLinearEquiv.toContinuousLinearMap).continuous

/-- Every finite-dimensional normed space over `[RCLike 𝕜]` is an Asplund space. -/
theorem isAsplundSpace_of_finiteDimensional [FiniteDimensional 𝕜 X] : IsAsplundSpace 𝕜 X :=
  fun Y _ ↦ have := FiniteDimensional.proper 𝕜 (StrongDual 𝕜 Y); inferInstance

/-- Every normed space over `[RCLike 𝕜]` with separable strong dual is an Asplund space. -/
theorem isAsplundSpace_of_separableSpace_strongDual
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)] : IsAsplundSpace 𝕜 X :=
  fun Y _ ↦ Y.surjective_precomp_subtypeL.denseRange.separableSpace
    (_root_.ContinuousLinearMap.precomp 𝕜 Y.subtypeL :
      StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y).continuous

/-- Every reflexive normed space over `[RCLike 𝕜]` (characterized by surjectivity of the canonical
bidual map `NormedSpace.inclusionInDoubleDual 𝕜 X`) is an Asplund space. -/
theorem isAsplundSpace_of_surjective_inclusionInDoubleDual
    (hX : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 X)) : IsAsplundSpace 𝕜 X := by
  intro Y _
  let Z : Submodule 𝕜 X := Y.topologicalClosure
  have hZ_sep : TopologicalSpace.SeparableSpace Z :=
    (separableSpace_topologicalClosure_iff Y).mpr inferInstance
  have hZ_refl : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 Z) :=
    Z.surjective_inclusionInDoubleDual Y.isClosed_topologicalClosure hX
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 Z)) :=
    hZ_refl.denseRange.separableSpace (_root_.NormedSpace.inclusionInDoubleDual 𝕜 Z).continuous
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 Z) :=
    separableSpace_of_separableSpace_strongDual_rclike (𝕜 := 𝕜) (Y := StrongDual 𝕜 Z)
  let emb : Y →L[𝕜] Z := Y.subtypeL.codRestrict Z fun y ↦ Y.le_topologicalClosure y.2
  have hsurj : Surjective (_root_.ContinuousLinearMap.precomp 𝕜 emb :
      StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 Y) := fun g ↦ by
    obtain ⟨G, rfl⟩ := Y.surjective_precomp_subtypeL g
    exact ⟨G.comp Z.subtypeL, by ext y; rfl⟩
  exact hsurj.denseRange.separableSpace
    (_root_.ContinuousLinearMap.precomp 𝕜 emb : StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 Y).continuous

end Basic

section RealEquivalence

/-- Over `ℝ`, `PaperLib.NormedSpace.IsAsplundSpace ℝ X` coincides with
`VariationalAnalysis.IsAsplundSpace X`. -/
theorem isAsplundSpace_real_iff {X : Type*} [NormedAddCommGroup X] [_root_.NormedSpace ℝ X] :
    IsAsplundSpace ℝ X ↔ VariationalAnalysis.IsAsplundSpace X := by
  rw [isAsplundSpace_iff, VariationalAnalysis.isAsplundSpace_iff]

/-- Over any `[RCLike 𝕜]`, a normed space `X` is a `𝕜`-Asplund space if and only if its underlying
real normed space is an Asplund space (`VariationalAnalysis.IsAsplundSpace X`). -/
theorem isAsplundSpace_rclike_iff_real {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [_root_.NormedSpace 𝕜 X] [_root_.NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    IsAsplundSpace 𝕜 X ↔ VariationalAnalysis.IsAsplundSpace X := by
  rw [isAsplundSpace_iff, VariationalAnalysis.isAsplundSpace_iff]
  refine ⟨fun hK Y _ ↦ ?_, fun hR Y _ ↦ ?_⟩
  · have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    let Z : Submodule 𝕜 X := Submodule.span 𝕜 (Y : Set X)
    have hZ_sep : TopologicalSpace.SeparableSpace Z :=
      ((TopologicalSpace.IsSeparable.of_subtype (Y : Set X)).span (R := 𝕜)).separableSpace
    have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 Z) := hK Z hZ_sep
    have : TopologicalSpace.SeparableSpace (StrongDual ℝ Z) :=
      (separableSpace_strongDual_rclike_iff (𝕜 := 𝕜) (E := Z)).mp inferInstance
    let emb : Y →L[ℝ] Z := Y.subtypeL.codRestrict (Z.restrictScalars ℝ)
      fun y ↦ Submodule.subset_span y.2
    have hsurj : Surjective (_root_.ContinuousLinearMap.precomp ℝ emb :
        StrongDual ℝ Z →L[ℝ] StrongDual ℝ Y) := fun g ↦ by
      obtain ⟨G, rfl⟩ := Y.surjective_precomp_subtypeL g
      exact ⟨G.comp (Z.restrictScalars ℝ).subtypeL, by ext y; rfl⟩
    exact hsurj.denseRange.separableSpace
      (_root_.ContinuousLinearMap.precomp ℝ emb : StrongDual ℝ Z →L[ℝ] StrongDual ℝ Y).continuous
  · let YR : Submodule ℝ X := Y.restrictScalars ℝ
    let eY : Y ≃ₗᵢ[ℝ] YR :=
      { toFun := fun y ↦ ⟨y.1, y.2⟩
        invFun := fun y ↦ ⟨y.1, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
    have hYR_sep : TopologicalSpace.SeparableSpace YR :=
      eY.surjective.denseRange.separableSpace eY.continuous
    have : TopologicalSpace.SeparableSpace (StrongDual ℝ YR) := hR YR hYR_sep
    have hsurj : Surjective
        (_root_.ContinuousLinearMap.precomp ℝ eY.toContinuousLinearEquiv.toContinuousLinearMap :
          StrongDual ℝ YR →L[ℝ] StrongDual ℝ Y) :=
      fun g ↦ ⟨g.comp eY.symm.toContinuousLinearEquiv.toContinuousLinearMap, by ext y; rfl⟩
    have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) :=
      hsurj.denseRange.separableSpace
        (_root_.ContinuousLinearMap.precomp ℝ
          eY.toContinuousLinearEquiv.toContinuousLinearMap).continuous
    exact (separableSpace_strongDual_rclike_iff (𝕜 := 𝕜) (E := Y)).mpr inferInstance

end RealEquivalence

end NormedSpace

namespace ContinuousLinearEquiv

section Asplund

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [_root_.NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]

private lemma isAsplundSpace_of_equiv (e : X ≃L[𝕜] Y) (hX : NormedSpace.IsAsplundSpace 𝕜 X) :
    NormedSpace.IsAsplundSpace 𝕜 Y := by
  intro S _
  let S' : Submodule 𝕜 X := S.comap e.toLinearMap
  let eS : S' ≃L[𝕜] S :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ⟨e x.1, x.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, by simp [S']⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp
          left_inv := fun x ↦ by ext; simp
          right_inv := fun y ↦ by ext; simp }
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ x.2
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by simp [S'] }
  have hS'_sep : TopologicalSpace.SeparableSpace S' :=
    eS.symm.surjective.denseRange.separableSpace eS.symm.continuous
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 S') := hX S' hS'_sep
  have hsurj : Surjective (_root_.ContinuousLinearMap.precomp 𝕜 eS.symm.toContinuousLinearMap :
      StrongDual 𝕜 S' →L[𝕜] StrongDual 𝕜 S) :=
    fun g ↦ ⟨g.comp eS.toContinuousLinearMap, by ext y; simp [eS]⟩
  exact hsurj.denseRange.separableSpace
    (_root_.ContinuousLinearMap.precomp 𝕜 eS.symm.toContinuousLinearMap).continuous

/-- Being an Asplund space is invariant under continuous linear equivalences. -/
theorem isAsplundSpace_iff (e : X ≃L[𝕜] Y) :
    NormedSpace.IsAsplundSpace 𝕜 X ↔ NormedSpace.IsAsplundSpace 𝕜 Y :=
  ⟨isAsplundSpace_of_equiv e, isAsplundSpace_of_equiv e.symm⟩

end Asplund

end ContinuousLinearEquiv

/-! ### Separable-Range Adjoints into Asplund Spaces -/

namespace ContinuousLinearMap

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [_root_.NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]

/-- If `Y` is an Asplund space and a bounded operator `T : X →L[𝕜] Y` has separable range, then its
adjoint `ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X` also has separable
range. -/
theorem separableSpace_range_precomp_of_isAsplundSpace
    (hY : NormedSpace.IsAsplundSpace 𝕜 Y) (T : X →L[𝕜] Y)
    (hT : TopologicalSpace.SeparableSpace T.range) :
    TopologicalSpace.SeparableSpace
      (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 T.range) := hY T.range hT
  let A : StrongDual 𝕜 T.range →L[𝕜] StrongDual 𝕜 X :=
    _root_.ContinuousLinearMap.precomp 𝕜 T.rangeRestrict
  have hmem : ∀ ψ : StrongDual 𝕜 T.range,
      A ψ ∈ (_root_.ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range :=
    fun ψ ↦ by
      obtain ⟨g, rfl⟩ := T.range.surjective_precomp_subtypeL ψ
      exact ⟨g, by ext x; rfl⟩
  let S : StrongDual 𝕜 T.range →
      (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range :=
    fun ψ ↦ ⟨A ψ, hmem ψ⟩
  have hsurj : Surjective S := by
    rintro ⟨_, g, rfl⟩
    exact ⟨g.comp T.range.subtypeL, by ext x; rfl⟩
  exact hsurj.denseRange.separableSpace (A.continuous.subtype_mk hmem)

/-- Closure variant of
`PaperLib.ContinuousLinearMap.separableSpace_range_precomp_of_isAsplundSpace`: if `Y` is an Asplund
space and `T.range.topologicalClosure` is separable, then both the range of the adjoint
`ContinuousLinearMap.precomp 𝕜 T` and its topological closure are separable. -/
theorem separableSpace_topologicalClosure_precomp_of_isAsplundSpace
    (hY : NormedSpace.IsAsplundSpace 𝕜 Y) (T : X →L[𝕜] Y)
    (hT : TopologicalSpace.SeparableSpace T.range.topologicalClosure) :
    TopologicalSpace.SeparableSpace
        (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range ∧
      TopologicalSpace.SeparableSpace
        (_root_.ContinuousLinearMap.precomp 𝕜 T :
          StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range.topologicalClosure := by
  have hTrange : TopologicalSpace.SeparableSpace T.range :=
    (separableSpace_topologicalClosure_iff T.range).mp hT
  have hadj : TopologicalSpace.SeparableSpace
      (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range :=
    separableSpace_range_precomp_of_isAsplundSpace hY T hTrange
  exact ⟨hadj, (separableSpace_topologicalClosure_iff _).mpr hadj⟩

end ContinuousLinearMap

/-! ### Reflexive `ℓᵖ` Permanence and Non-Vacuity / Sharpness Witnesses -/

namespace NormedSpace

/-- For `1 < p < ∞`, the Banach sequence space `ℓ^p(ι, 𝕜)` over `[RCLike 𝕜]` is an Asplund space
for every index type `ι` (including uncountable index sets). -/
theorem isAsplundSpace_lp {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    IsAsplundSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  isAsplundSpace_of_surjective_inclusionInDoubleDual (lp.surjective_inclusionInDoubleDual hp₁ hp)

/-- Positive witness: the transfinite Hilbert sequence space `ℓ²(ω₁, ℝ)` indexed by
`Set.Iio (Ordinal.omega 1 : Ordinal.{0})` is an Asplund space. -/
theorem isAsplundSpace_lp_two_Iio_omega_one :
    IsAsplundSpace ℝ (lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2) :=
  isAsplundSpace_lp (by norm_num) (by norm_num)

/-- Non-separable positive witness: `ℓ²(ω₁, ℝ)` is simultaneously non-separable and an Asplund
space. -/
theorem not_separableSpace_and_isAsplundSpace_lp_two_omega_one :
    ¬ TopologicalSpace.SeparableSpace
        (lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2) ∧
      IsAsplundSpace ℝ (lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2) := by
  refine ⟨not_separableSpace_lp_of_not_countable (p := 2) (by norm_num) ?_,
    isAsplundSpace_lp_two_Iio_omega_one⟩
  rw [← Cardinal.mk_le_aleph0_iff, not_le]
  simp

/-- Negative witness: the separable Banach sequence space `ℓ¹(ℕ, ℝ)` is not an Asplund space. -/
theorem not_isAsplundSpace_l1 : ¬ IsAsplundSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  rw [isAsplundSpace_real_iff]
  exact VariationalAnalysis.not_isAsplundSpace_l1

end NormedSpace

end PaperLib
