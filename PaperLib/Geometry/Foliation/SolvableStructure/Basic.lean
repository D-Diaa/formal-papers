/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Distribution

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Symmetries of Distributions and Solvable Structures

Foundational theory of symmetries of tangent distributions and solvable structures on smooth real
manifolds, formalized under standard Lean axioms on top of
`TauCeti.Geometry.Manifold.Distribution`.

A vector field `Y` on an open set `U ⊆ M` is a *symmetry* of a distribution `D` on `U` if `Y` is
`C¹` on `U`, `Y x ∉ D x` for all `x ∈ U`, and `[Y, V] x ∈ D x` for every differentiable local
section `V` of `D`. When `D` admits a `C¹` local frame on `U` and is involutive, augmenting `D` by
`ℝ · Y` yields an involutive distribution with the augmented `C¹` local frame. Iterating this
produces a *solvable structure* `{A₁, ..., A_r, Y₁, ..., Y_m}` on `U` and an increasing flag of
involutive distributions `augmentedDistribution A Y k` (`0 ≤ k ≤ m`), which forms a `C¹` local frame
of `TM` when `r + m = dim M`.

## Main declarations

* `SolvableStructure.IsDistributionSymmetryOn`, `SolvableStructure.isDistributionSymmetryOn_iff`,
  `SolvableStructure.IsDistributionSymmetryOn.mono`,
  `SolvableStructure.IsDistributionSymmetryOn.linearIndependent_snoc`: basic API for
  distribution symmetries.
* `SolvableStructure.isDistributionSymmetryOn_iff_frame`: frame characterization of distribution
  symmetries.
* `SolvableStructure.IsDistributionSymmetryOn.isDistributionFrameOn_snoc`,
  `SolvableStructure.IsDistributionSymmetryOn.isInvolutiveDistributionOn_sup`: augmenting an
  involutive distribution with a `C¹` local frame by a symmetry produces an involutive
  distribution with a `C¹` local frame.
* `SolvableStructure.augmentedFrame`, `SolvableStructure.augmentedDistribution`,
  `SolvableStructure.augmentedDistribution_zero`, `SolvableStructure.augmentedDistribution_succ`:
  the augmented frame and distribution flag.
* `SolvableStructure.IsSolvableStructureOn`, `SolvableStructure.isSolvableStructureOn_iff`,
  `SolvableStructure.IsSolvableStructureOn.mono`: solvable structures on an open set `U`.
* `SolvableStructure.IsSolvableStructureOn.isDistributionFrameOn_augmented`,
  `SolvableStructure.IsSolvableStructureOn.isInvolutiveDistributionOn_augmented`,
  `SolvableStructure.IsSolvableStructureOn.linearIndependent`,
  `SolvableStructure.IsSolvableStructureOn.span_eq_top`,
  `SolvableStructure.IsSolvableStructureOn.isLocalFrameOn_top`: involutivity of intermediate
  distributions and parallelization of `TM` in the full-rank case.
* `SolvableStructure.isSolvableStructureOn_of_brackets`: Lie-bracket criterion for solvable
  structures.
* `SolvableStructure.solvableStructure_affinePlane_witness`: non-abelian, non-constant full
  solvable structure witness on `ℝ²`.
* `SolvableStructure.not_isSolvableStructureOn_contact`,
  `SolvableStructure.not_isSolvableStructureOn_dependent`: negative counterexamples showing
  failure of involutivity or linear independence.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace SolvableStructure

section TupleHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem snoc_apply {r : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Π x : M, TangentSpace I x) (x : M) :
    (Fin.snoc (α := fun _ ↦ Π y : M, TangentSpace I y) A Y · x) = Fin.snoc (A · x) (Y x) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp

private theorem append_apply {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (x : M) :
    (Fin.append A Y · x) = Fin.append (A · x) (Y · x) := by
  ext i
  cases i using Fin.addCases with
  | left a => simp
  | right b => simp

end TupleHelpers

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- A vector field `Y` is a symmetry of a tangent distribution `D` on `U` if `Y` is `C¹` on `U`,
`Y x ∉ D x` for every `x ∈ U`, and for every open subset `V' ⊆ U` and differentiable vector field
`V` on `V'` tangent to `D`, the Lie bracket `[Y, V]` is tangent to `D` on `V'`. -/
def IsDistributionSymmetryOn (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (Y : Π x : M, TangentSpace I x) (U : Set M) : Prop :=
  CMDiff[U] 1 (T% Y) ∧ (∀ x ∈ U, Y x ∉ D x) ∧
    ∀ ⦃V' : Set M⦄, IsOpen V' → V' ⊆ U → ∀ ⦃V : Π y : M, TangentSpace I y⦄,
      MDiff[V'] (T% V) → (∀ y ∈ V', V y ∈ D y) → ∀ x ∈ V', mlieBracket I Y V x ∈ D x

/-- Characterization of a symmetry of a tangent distribution on a set. -/
@[simp]
theorem isDistributionSymmetryOn_iff {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {Y : Π x : M, TangentSpace I x} {U : Set M} :
    IsDistributionSymmetryOn I D Y U ↔
      CMDiff[U] 1 (T% Y) ∧ (∀ x ∈ U, Y x ∉ D x) ∧
        ∀ ⦃V' : Set M⦄, IsOpen V' → V' ⊆ U → ∀ ⦃V : Π y : M, TangentSpace I y⦄,
          MDiff[V'] (T% V) → (∀ y ∈ V', V y ∈ D y) → ∀ x ∈ V', mlieBracket I Y V x ∈ D x :=
  Iff.rfl

/-- A symmetry of `D` on `U` restricts to a symmetry of `D` on every subset of `U`. -/
theorem IsDistributionSymmetryOn.mono {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {Y : Π x : M, TangentSpace I x} {U U' : Set M}
    (hY : IsDistributionSymmetryOn I D Y U) (hU : U' ⊆ U) :
    IsDistributionSymmetryOn I D Y U' :=
  ⟨hY.1.mono hU, fun x hx ↦ hY.2.1 x (hU hx),
    fun _ hV' hV'U _ hV hVD ↦ hY.2.2 hV' (hV'U.trans hU) hV hVD⟩

/-- If `Y` is a symmetry of `D` on `U` and `A` takes linearly independent values in `D x` at
`x ∈ U`, then appending `Y x` preserves linear independence. -/
theorem IsDistributionSymmetryOn.linearIndependent_snoc
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {Y : Π x : M, TangentSpace I x}
    {U : Set M} (hY : IsDistributionSymmetryOn I D Y U) {r : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {x : M} (hx : x ∈ U)
    (hA_mem : ∀ i, A i x ∈ D x) (hA_li : LinearIndependent ℝ (A · x)) :
    LinearIndependent ℝ (Fin.snoc (A · x) (Y x)) := by
  refine hA_li.finSnoc fun hmem ↦ hY.2.1 x hx ?_
  refine (Submodule.span_le.mpr fun v hv ↦ ?_) hmem
  obtain ⟨i, rfl⟩ := hv
  exact hA_mem i

/-- Augmenting a `C¹` local frame `A` of `D` on `U` by a symmetry `Y` yields a `C¹` local frame
`Fin.snoc A Y` of `fun x ↦ D x ⊔ Submodule.span ℝ {Y x}` on `U`. -/
theorem IsDistributionSymmetryOn.isDistributionFrameOn_snoc
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {Y : Π x : M, TangentSpace I x}
    {U : Set M} (hY : IsDistributionSymmetryOn I D Y U) {r : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} (hA : IsDistributionFrameOn I 1 D A U) :
    IsDistributionFrameOn I 1 (fun x ↦ D x ⊔ Submodule.span ℝ {Y x}) (Fin.snoc A Y) U where
  contMDiffOn i := by
    cases i using Fin.lastCases with
    | last => simpa using hY.1
    | cast j => simpa using hA.contMDiffOn j
  linearIndependent {x} hx := by
    rw [snoc_apply]
    exact hY.linearIndependent_snoc hx (fun i ↦ hA.isSubbundleFrameOn.apply_mem i hx)
      (hA.linearIndependent hx)
  span_eq {x} hx := by
    rw [snoc_apply, Fin.range_snoc, Set.insert_eq, Submodule.span_union, sup_comm,
      hA.span_eq hx]

end Symmetry

section SymmetryAnalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem mlieBracket_right_sum_smul_mem {ι : Type*}
    {Y : Π x : M, TangentSpace I x} {X : ι → Π x : M, TangentSpace I x}
    {x : M} {D : Submodule ℝ (TangentSpace I x)} {s : Finset ι}
    (hX : ∀ i ∈ s, MDiffAt (T% (X i)) x) (hXD : ∀ i ∈ s, X i x ∈ D)
    (hYX : ∀ i ∈ s, mlieBracket I Y (X i) x ∈ D) {c : ι → M → ℝ}
    (hc : ∀ i ∈ s, MDiffAt (c i) x) :
    mlieBracket I Y (∑ i ∈ s, c i • X i) x ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mlieBracket_zero_right]
  | insert a t hat ih =>
    have ha : a ∈ insert a t := Finset.mem_insert_self a t
    have ht : t ⊆ insert a t := Finset.subset_insert a t
    have hsum : MDiffAt (T% (∑ i ∈ t, c i • X i)) x := by
      rw [Finset.sum_fn]
      exact MDifferentiableAt.sum_section fun i hi ↦
        (hc i (ht hi)).smul_section (hX i (ht hi))
    rw [Finset.sum_insert hat, mlieBracket_add_right ((hc a ha).smul_section (hX a ha)) hsum,
      mlieBracket_smul_right (hc a ha) (hX a ha)]
    exact D.add_mem (D.add_mem (D.smul_mem _ (hXD a ha)) (D.smul_mem _ (hYX a ha)))
      (ih (fun i hi ↦ hX i (ht hi)) (fun i hi ↦ hXD i (ht hi))
        (fun i hi ↦ hYX i (ht hi)) (fun i hi ↦ hc i (ht hi)))

private theorem isInvolutiveDistributionOn_of_frame
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {U : Set M} (hU : IsOpen U)
    {r : ℕ} {X : Fin r → Π x : M, TangentSpace I x}
    (hX : IsDistributionFrameOn I 1 D X U)
    (hXX : ∀ i j, ∀ x ∈ U, mlieBracket I (X i) (X j) x ∈ D x) :
    IsInvolutiveDistributionOn I D U := by
  rw [isInvolutiveDistributionOn_iff]
  intro V' hV' hV'U V W hV hW hVD hWD x hx
  have hxU : x ∈ U := hV'U hx
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hxU
  have hV'_nhds : V' ∈ 𝓝 x := hV'.mem_nhds hx
  obtain ⟨f, hf, hVf⟩ := hX.exists_mdifferentiableAt_coeff le_rfl hU_nhds
    (hV.mdifferentiableAt hV'_nhds) (eventually_of_mem hV'_nhds hVD)
  obtain ⟨g, hg, hWg⟩ := hX.exists_mdifferentiableAt_coeff le_rfl hU_nhds
    (hW.mdifferentiableAt hV'_nhds) (eventually_of_mem hV'_nhds hWD)
  have hVf' : V =ᶠ[𝓝 x] ∑ i, f i • X i := hVf.mono fun y hy ↦
    hy.trans (Finset.sum_apply y Finset.univ fun i ↦ f i • X i).symm
  have hWg' : W =ᶠ[𝓝 x] ∑ j, g j • X j := hWg.mono fun y hy ↦
    hy.trans (Finset.sum_apply y Finset.univ fun j ↦ g j • X j).symm
  rw [hVf'.mlieBracket_vectorField_eq hWg']
  exact mlieBracket_sum_smul_mem
    (fun i _ ↦ ((hX.contMDiffOn i).contMDiffAt hU_nhds).mdifferentiableAt one_ne_zero)
    (fun i _ ↦ hX.isSubbundleFrameOn.apply_mem i hxU)
    (fun i _ j _ ↦ hXX i j x hxU)
    (fun i _ ↦ hf i) (fun j _ ↦ hg j)

/-- A `C¹` vector field `Y` on an open set `U` is a symmetry of a distribution `D` admitting a
`C¹` local frame `A` on `U` if and only if appending `Y x` to `A · x` is pointwise linearly
independent on `U` and `[Y, A i] x ∈ D x` for all `i` and `x ∈ U`. -/
theorem isDistributionSymmetryOn_iff_frame
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {Y : Π x : M, TangentSpace I x}
    {U : Set M} (hU : IsOpen U) {r : ℕ} {A : Fin r → Π x : M, TangentSpace I x}
    (hA : IsDistributionFrameOn I 1 D A U) :
    IsDistributionSymmetryOn I D Y U ↔
      CMDiff[U] 1 (T% Y) ∧
        (∀ x ∈ U, LinearIndependent ℝ (Fin.snoc (A · x) (Y x))) ∧
        ∀ i, ∀ x ∈ U, mlieBracket I Y (A i) x ∈ D x := by
  constructor
  · intro hY
    refine ⟨hY.1, fun x hx ↦ hY.linearIndependent_snoc hx
      (fun i ↦ hA.isSubbundleFrameOn.apply_mem i hx) (hA.linearIndependent hx),
      fun i x hx ↦ hY.2.2 hU Subset.rfl ((hA.contMDiffOn i).mdifferentiableOn one_ne_zero)
        (fun y hy ↦ hA.isSubbundleFrameOn.apply_mem i hy) x hx⟩
  · rintro ⟨hYc, hli, hbr⟩
    refine ⟨hYc, fun x hx hxD ↦ ?_, fun V' hV' hV'U V hVm hVD x hx ↦ ?_⟩
    · have hnot : Y x ∉ Submodule.span ℝ (Set.range (A · x)) :=
        (linearIndependent_finSnoc.mp (hli x hx)).2
      exact hnot (hA.span_eq hx ▸ hxD)
    · have hxU : x ∈ U := hV'U hx
      have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hxU
      have hV'_nhds : V' ∈ 𝓝 x := hV'.mem_nhds hx
      obtain ⟨c, hc, hVc⟩ := hA.exists_mdifferentiableAt_coeff le_rfl hU_nhds
        (hVm.mdifferentiableAt hV'_nhds) (eventually_of_mem hV'_nhds hVD)
      have hVc' : V =ᶠ[𝓝 x] ∑ i, c i • A i := hVc.mono fun y hy ↦
        hy.trans (Finset.sum_apply y Finset.univ fun i ↦ c i • A i).symm
      rw [(EventuallyEq.refl _ Y).mlieBracket_vectorField_eq hVc']
      exact mlieBracket_right_sum_smul_mem
        (fun i _ ↦ ((hA.contMDiffOn i).contMDiffAt hU_nhds).mdifferentiableAt one_ne_zero)
        (fun i _ ↦ hA.isSubbundleFrameOn.apply_mem i hxU)
        (fun i _ ↦ hbr i x hxU)
        (fun i _ ↦ hc i)

/-- Augmenting an involutive distribution `D` with a `C¹` local frame `A` on an open set `U` by a
symmetry `Y` yields an involutive distribution `fun x ↦ D x ⊔ Submodule.span ℝ {Y x}` on `U`. -/
theorem IsDistributionSymmetryOn.isInvolutiveDistributionOn_sup
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {Y : Π x : M, TangentSpace I x}
    {U : Set M} (hY : IsDistributionSymmetryOn I D Y U) (hU : IsOpen U) {r : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} (hA : IsDistributionFrameOn I 1 D A U)
    (hD : IsInvolutiveDistributionOn I D U) :
    IsInvolutiveDistributionOn I (fun x ↦ D x ⊔ Submodule.span ℝ {Y x}) U := by
  refine isInvolutiveDistributionOn_of_frame hU (hY.isDistributionFrameOn_snoc hA)
    fun i j x hx ↦ ?_
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp
    | cast b =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact Submodule.mem_sup_left (hY.2.2 hU Subset.rfl
        ((hA.contMDiffOn b).mdifferentiableOn one_ne_zero)
        (fun y hy ↦ hA.isSubbundleFrameOn.apply_mem b hy) x hx)
  | cast a =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [mlieBracket_swap_apply]
      exact Submodule.mem_sup_left ((D x).neg_mem (hY.2.2 hU Subset.rfl
        ((hA.contMDiffOn a).mdifferentiableOn one_ne_zero)
        (fun y hy ↦ hA.isSubbundleFrameOn.apply_mem a hy) x hx))
    | cast b =>
      simp only [Fin.snoc_castSucc]
      exact Submodule.mem_sup_left (hD.mlieBracket_mem hU Subset.rfl
        ((hA.contMDiffOn a).mdifferentiableOn one_ne_zero)
        ((hA.contMDiffOn b).mdifferentiableOn one_ne_zero)
        (fun y hy ↦ hA.isSubbundleFrameOn.apply_mem a hy)
        (fun y hy ↦ hA.isSubbundleFrameOn.apply_mem b hy) hx)

end SymmetryAnalytic

section AugmentedFlag

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `k`-th augmented frame `(A₁, ..., A_r, Y₁, ..., Y_k)` associated with a tuple of base
fields `A` and symmetry fields `Y`. -/
def augmentedFrame {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (k : Fin (m + 1)) :
    Fin (r + k.val) → Π x : M, TangentSpace I x :=
  Fin.append A (Y ∘ Fin.castLE (Nat.le_of_lt_succ k.isLt))

/-- The `k`-th augmented distribution `span {A₁(x), ..., A_r(x), Y₁(x), ..., Y_k(x)}`. -/
def augmentedDistribution {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (k : Fin (m + 1)) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ (Set.range (augmentedFrame A Y k · x))

/-- At `k = 0`, the augmented frame is `A`. -/
@[simp]
theorem augmentedFrame_zero {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) :
    augmentedFrame A Y 0 = A := by
  ext i x
  have hir : i.val < r := by simpa using i.isLt
  simp only [augmentedFrame, Fin.append, Fin.addCases, hir, ↓reduceDIte]
  congr 1

/-- At `k.succ`, the augmented frame appends `Y k` to the `k.castSucc`-th augmented frame. -/
@[simp]
theorem augmentedFrame_succ {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (k : Fin m) :
    augmentedFrame A Y k.succ = Fin.snoc (augmentedFrame A Y k.castSucc) (Y k) := by
  have hY : Y ∘ Fin.castLE (Nat.le_of_lt_succ k.succ.isLt) =
      Fin.snoc (α := fun _ ↦ Π y : M, TangentSpace I y)
        (Y ∘ Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt)) (Y k) := by
    ext i x
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc, Fin.val_last, Fin.val_castSucc, lt_self_iff_false, ↓reduceDIte,
        cast_eq, comp_apply]
      congr 1
    | cast j => simp
  rw [augmentedFrame, hY, Fin.append_snoc, ← augmentedFrame]

private theorem augmentedFrame_succ_apply {r m : ℕ}
    (A : Fin r → Π x : M, TangentSpace I x) (Y : Fin m → Π x : M, TangentSpace I x)
    (k : Fin m) (x : M) :
    (augmentedFrame A Y k.succ · x) =
      Fin.snoc (augmentedFrame A Y k.castSucc · x) (Y k x) := by
  ext i
  rw [augmentedFrame_succ]
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp

/-- At `Fin.last m`, the augmented frame is `Fin.append A Y`. -/
theorem augmentedFrame_last {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) :
    augmentedFrame A Y (Fin.last m) = Fin.append A Y := by
  ext i x
  cases i using Fin.addCases with
  | left a => simp [augmentedFrame]
  | right b => simp [augmentedFrame]

/-- At `k = 0`, the augmented distribution is the span of `A`. -/
@[simp]
theorem augmentedDistribution_zero {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (x : M) :
    augmentedDistribution A Y 0 x = Submodule.span ℝ (Set.range (A · x)) := by
  simp [augmentedDistribution]

/-- At `k.succ`, the augmented distribution is the supremum of the previous augmented distribution
and the line spanned by `Y k x`. -/
@[simp]
theorem augmentedDistribution_succ {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (k : Fin m) (x : M) :
    augmentedDistribution A Y k.succ x =
      augmentedDistribution A Y k.castSucc x ⊔ Submodule.span ℝ {Y k x} := by
  rw [augmentedDistribution, augmentedDistribution, augmentedFrame_succ_apply,
    Fin.range_snoc, Set.insert_eq, Submodule.span_union, sup_comm]

/-- At `Fin.last m`, the augmented distribution is the span of `Fin.append A Y`. -/
theorem augmentedDistribution_last {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (x : M) :
    augmentedDistribution A Y (Fin.last m) x =
      Submodule.span ℝ (Set.range (Fin.append (A · x) (Y · x))) := by
  simp [augmentedDistribution, augmentedFrame_last, append_apply]

end AugmentedFlag

section SolvableStructureManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- A tuple `(A, Y)` of `C¹` vector fields on `U` is a *solvable structure* on `U` if `A` is
pointwise linearly independent on `U` and spans an involutive distribution
`augmentedDistribution A Y 0`, and each `Y k` (`k : Fin m`) is a symmetry of
`augmentedDistribution A Y k.castSucc` on `U`. -/
def IsSolvableStructureOn {r m : ℕ} (A : Fin r → Π x : M, TangentSpace I x)
    (Y : Fin m → Π x : M, TangentSpace I x) (U : Set M) : Prop :=
  (∀ i, CMDiff[U] 1 (T% (A i))) ∧ (∀ x ∈ U, LinearIndependent ℝ (A · x)) ∧
    IsInvolutiveDistributionOn I (augmentedDistribution A Y 0) U ∧
    ∀ k : Fin m, IsDistributionSymmetryOn I (augmentedDistribution A Y k.castSucc) (Y k) U

/-- Characterization of a solvable structure on a set. -/
@[simp]
theorem isSolvableStructureOn_iff {r m : ℕ} {A : Fin r → Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M} :
    IsSolvableStructureOn I A Y U ↔
      (∀ i, CMDiff[U] 1 (T% (A i))) ∧ (∀ x ∈ U, LinearIndependent ℝ (A · x)) ∧
        IsInvolutiveDistributionOn I (augmentedDistribution A Y 0) U ∧
        ∀ k : Fin m, IsDistributionSymmetryOn I (augmentedDistribution A Y k.castSucc) (Y k) U :=
  Iff.rfl

/-- A solvable structure on `U` restricts to a solvable structure on every subset of `U`. -/
theorem IsSolvableStructureOn.mono {r m : ℕ} {A : Fin r → Π x : M, TangentSpace I x}
    {Y : Fin m → Π x : M, TangentSpace I x} {U U' : Set M}
    (h : IsSolvableStructureOn I A Y U) (hU : U' ⊆ U) :
    IsSolvableStructureOn I A Y U' :=
  ⟨fun i ↦ (h.1 i).mono hU, fun x hx ↦ h.2.1 x (hU hx), h.2.2.1.mono hU,
    fun k ↦ (h.2.2.2 k).mono hU⟩

/-- For every `k : Fin (m + 1)`, the `k`-th augmented frame of a solvable structure on `U` is a
`C¹` local frame of the `k`-th augmented distribution on `U`. -/
theorem IsSolvableStructureOn.isDistributionFrameOn_augmented {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (h : IsSolvableStructureOn I A Y U) (k : Fin (m + 1)) :
    IsDistributionFrameOn I 1 (augmentedDistribution A Y k) (augmentedFrame A Y k) U := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨fun i ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [augmentedFrame_zero]
      exact h.1 i
    · simp [h.2.1 _ hx]
    · simp
  | succ j ih =>
    have hsnoc := (h.2.2.2 j).isDistributionFrameOn_snoc ih
    have heq : (fun x ↦ augmentedDistribution A Y j.castSucc x ⊔ Submodule.span ℝ {Y j x}) =
        augmentedDistribution A Y j.succ := by
      funext x
      exact (augmentedDistribution_succ A Y j x).symm
    rwa [heq, ← augmentedFrame_succ] at hsnoc

/-- The full tuple `Fin.append A Y` of a solvable structure on `U` is pointwise linearly
independent on `U`. -/
theorem IsSolvableStructureOn.linearIndependent {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (h : IsSolvableStructureOn I A Y U) {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ (Fin.append (A · x) (Y · x)) := by
  have hli := (h.isDistributionFrameOn_augmented (Fin.last m)).linearIndependent hx
  rwa [augmentedFrame_last, append_apply] at hli

/-- When `r + m = Module.finrank ℝ E` on a finite-dimensional manifold, a solvable structure spans
the entire tangent space at every point of `U`. -/
theorem IsSolvableStructureOn.span_eq_top [FiniteDimensional ℝ E] {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (h : IsSolvableStructureOn I A Y U) (hdim : r + m = Module.finrank ℝ E)
    {x : M} (hx : x ∈ U) :
    Submodule.span ℝ (Set.range (Fin.append (A · x) (Y · x))) = ⊤ := by
  let e := (tangentSpaceCastModel I x).toLinearEquiv
  have : FiniteDimensional ℝ (TangentSpace I x) := e.symm.finiteDimensional
  refine (h.linearIndependent hx).span_eq_top_of_card_eq_finrank' ?_
  rw [Fintype.card_fin, hdim, e.finrank_eq]

/-- When `r + m = Module.finrank ℝ E` on a finite-dimensional manifold, a solvable structure forms
a `C¹` local frame of the tangent bundle on `U`. -/
theorem IsSolvableStructureOn.isLocalFrameOn_top [FiniteDimensional ℝ E] {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (h : IsSolvableStructureOn I A Y U) (hdim : r + m = Module.finrank ℝ E) :
    IsLocalFrameOn I E 1 (Fin.append A Y) U := by
  rw [← isDistributionFrameOn_top_iff]
  have hframe := h.isDistributionFrameOn_augmented (Fin.last m)
  refine ⟨fun i ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa [augmentedFrame_last] using hframe.contMDiffOn i
  · rw [append_apply]
    exact h.linearIndependent hx
  · rw [append_apply]
    exact h.span_eq_top hdim hx

private theorem isDistributionFrameOn_augmented_of_linearIndependent {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (hA : ∀ i, CMDiff[U] 1 (T% (A i))) (hY : ∀ k, CMDiff[U] 1 (T% (Y k)))
    (hli : ∀ x ∈ U, LinearIndependent ℝ (Fin.append (A · x) (Y · x))) (l : Fin (m + 1)) :
    IsDistributionFrameOn I 1 (augmentedDistribution A Y l) (augmentedFrame A Y l) U := by
  refine ⟨fun i ↦ ?_, fun {x} hx ↦ ?_, fun {x} _ ↦ rfl⟩
  · cases i using Fin.addCases with
    | left a => simpa [augmentedFrame] using hA a
    | right b => simpa [augmentedFrame] using hY (Fin.castLE (Nat.le_of_lt_succ l.isLt) b)
  · let f : Fin (r + l.val) → Fin (r + m) :=
      Fin.addCases (Fin.castAdd m) (Fin.natAdd r ∘ Fin.castLE (Nat.le_of_lt_succ l.isLt))
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h12
      cases i₁ using Fin.addCases with
      | left a₁ =>
        cases i₂ using Fin.addCases with
        | left a₂ =>
          simp only [f, Fin.addCases_left, Fin.castAdd_inj] at h12
          simp [h12]
        | right b₂ =>
          exfalso
          have hval := congrArg Fin.val h12
          simp [f] at hval
          omega
      | right b₁ =>
        cases i₂ using Fin.addCases with
        | left a₂ =>
          exfalso
          have hval := congrArg Fin.val h12
          simp [f] at hval
          omega
        | right b₂ =>
          simp only [f, Fin.addCases_right, comp_apply, Fin.natAdd_inj, Fin.castLE_inj] at h12
          simp [h12]
    have hcomp : (augmentedFrame A Y l · x) = Fin.append (A · x) (Y · x) ∘ f := by
      ext i
      cases i using Fin.addCases <;> simp [augmentedFrame, f]
    rw [hcomp]
    exact (hli x hx).comp f hf_inj

end SolvableStructureManifold

section SolvableStructureAnalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- For every `k : Fin (m + 1)`, the `k`-th augmented distribution of a solvable structure on an
open set `U` is involutive on `U`. -/
theorem IsSolvableStructureOn.isInvolutiveDistributionOn_augmented {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (h : IsSolvableStructureOn I A Y U) (hU : IsOpen U) (k : Fin (m + 1)) :
    IsInvolutiveDistributionOn I (augmentedDistribution A Y k) U := by
  induction k using Fin.induction with
  | zero => exact h.2.2.1
  | succ j ih =>
    have hsup := (h.2.2.2 j).isInvolutiveDistributionOn_sup hU
      (h.isDistributionFrameOn_augmented j.castSucc) ih
    have heq : (fun x ↦ augmentedDistribution A Y j.castSucc x ⊔ Submodule.span ℝ {Y j x}) =
        augmentedDistribution A Y j.succ := by
      funext x
      exact (augmentedDistribution_succ A Y j x).symm
    rwa [heq] at hsup

/-- **Lie-Bracket Criterion for Solvable Structures.** Let `A₁, ..., A_r` and `Y₁, ..., Y_m` be
`C¹` vector fields on an open set `U` whose values are pointwise linearly independent on `U`. If
`[A_i, A_j] x ∈ augmentedDistribution A Y 0 x` for all `i, j`, and `[Y_k, A_i] x` and
`[Y_k, Y_j] x` (`j < k`) lie in `augmentedDistribution A Y k.castSucc x` for all `x ∈ U`, then
`(A, Y)` is a solvable structure on `U`. -/
theorem isSolvableStructureOn_of_brackets {r m : ℕ}
    {A : Fin r → Π x : M, TangentSpace I x} {Y : Fin m → Π x : M, TangentSpace I x}
    {U : Set M} (hU : IsOpen U) (hA : ∀ i, CMDiff[U] 1 (T% (A i)))
    (hY : ∀ k, CMDiff[U] 1 (T% (Y k)))
    (hli : ∀ x ∈ U, LinearIndependent ℝ (Fin.append (A · x) (Y · x)))
    (hAA : ∀ i j, ∀ x ∈ U, mlieBracket I (A i) (A j) x ∈ augmentedDistribution A Y 0 x)
    (hYA : ∀ k i, ∀ x ∈ U,
      mlieBracket I (Y k) (A i) x ∈ augmentedDistribution A Y k.castSucc x)
    (hYY : ∀ k j : Fin m, j < k → ∀ x ∈ U,
      mlieBracket I (Y k) (Y j) x ∈ augmentedDistribution A Y k.castSucc x) :
    IsSolvableStructureOn I A Y U := by
  have hFrame := isDistributionFrameOn_augmented_of_linearIndependent hA hY hli
  refine ⟨hA, fun x hx ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hcomp : (A · x) = Fin.append (A · x) (Y · x) ∘ Fin.castAdd m := by
      ext i
      simp
    rw [hcomp]
    exact (hli x hx).comp _ (Fin.castAdd_injective r m)
  · refine isInvolutiveDistributionOn_of_frame hU (hFrame 0) fun i j x hx ↦ ?_
    simpa [augmentedFrame_zero] using hAA i j x hx
  · rw [isDistributionSymmetryOn_iff_frame hU (hFrame k.castSucc)]
    refine ⟨hY k, fun x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · have hli_succ := (hFrame k.succ).linearIndependent hx
      rwa [augmentedFrame_succ_apply] at hli_succ
    · cases i using Fin.addCases with
      | left a => simpa [augmentedFrame] using hYA k a x hx
      | right b =>
        simpa [augmentedFrame] using hYY k (Fin.castLE (Nat.le_of_lt_succ k.castSucc.isLt) b)
          b.isLt x hx

end SolvableStructureAnalytic

section Examples

/-- Benchmark base vector field `A₀(x, y) = (0, e^x)` on `ℝ²`. -/
def affinePlaneA : Fin 1 → Π p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  ![fun p ↦ ((0, Real.exp p.1) : ℝ × ℝ)]

/-- Benchmark symmetry vector field `Y₀(x, y) = (1, 0)` on `ℝ²`. -/
def affinePlaneY : Fin 1 → Π p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  ![fun _ ↦ ((1, 0) : ℝ × ℝ)]

/-- Positive benchmark witness: on `ℝ²`, the non-constant vector field `A₀(x, y) = (0, e^x)` and
constant symmetry `Y₀(x, y) = (1, 0)` satisfy `[Y₀, A₀] = A₀` and form a full solvable structure
on `ℝ²`. -/
theorem solvableStructure_affinePlane_witness :
    IsSolvableStructureOn 𝓘(ℝ, ℝ × ℝ) affinePlaneA affinePlaneY univ ∧
      (∀ p : ℝ × ℝ, mlieBracket 𝓘(ℝ, ℝ × ℝ) (affinePlaneY 0) (affinePlaneA 0) p =
        affinePlaneA 0 p ∧ affinePlaneA 0 p ≠ 0) ∧
      IsLocalFrameOn 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 (Fin.append affinePlaneA affinePlaneY) univ := by
  have hA : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (T% (affinePlaneA i)) univ := fun i ↦ by
    fin_cases i
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact (contDiff_const.prodMk (Real.contDiff_exp.comp contDiff_fst)).contDiffOn
  have hY : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (T% (affinePlaneY k)) univ := fun k ↦ by
    fin_cases k
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact contDiffOn_const
  have hli : ∀ p ∈ (univ : Set (ℝ × ℝ)),
      LinearIndependent ℝ (Fin.append (affinePlaneA · p) (affinePlaneY · p)) := fun p _ ↦ by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc1 : c 0 • ((0, Real.exp p.1) : ℝ × ℝ) + c 1 • ((1, 0) : ℝ × ℝ) = ((0, 0) : ℝ × ℝ) := by
      have h0_eq : Fin.append (affinePlaneA · p) (affinePlaneY · p) 0 =
          ((0, Real.exp p.1) : ℝ × ℝ) := rfl
      have h1_eq : Fin.append (affinePlaneA · p) (affinePlaneY · p) 1 =
          ((1, 0) : ℝ × ℝ) := rfl
      rw [Fin.sum_univ_two, h0_eq, h1_eq] at hc
      exact hc
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
      Prod.mk.injEq, mul_eq_zero, Real.exp_ne_zero, or_false] at hc1
    fin_cases i <;> simp [hc1.1, hc1.2]
  have hbr : ∀ p : ℝ × ℝ,
      mlieBracket 𝓘(ℝ, ℝ × ℝ) (affinePlaneY 0) (affinePlaneA 0) p = affinePlaneA 0 p := by
    intro p
    have hY0 : affinePlaneY 0 = fun _ : ℝ × ℝ ↦ ((1, 0) : ℝ × ℝ) := rfl
    rw [hY0, mlieBracket_const_left_model_space]
    have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ ((0, Real.exp q.1) : ℝ × ℝ))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
          (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hasFDerivAt_const _ _).prodMk ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    have hA0 : (affinePlaneA 0 : ℝ × ℝ → ℝ × ℝ) =
        fun q : ℝ × ℝ ↦ ((0, Real.exp q.1) : ℝ × ℝ) := rfl
    rw [hA0, hd.fderiv]
    simp
    rfl
  have hsolv : IsSolvableStructureOn 𝓘(ℝ, ℝ × ℝ) affinePlaneA affinePlaneY univ := by
    refine isSolvableStructureOn_of_brackets (I := 𝓘(ℝ, ℝ × ℝ)) isOpen_univ hA hY hli ?_ ?_ ?_
    · intro i j p _
      fin_cases i; fin_cases j
      simp
    · intro k i p _
      fin_cases k; fin_cases i
      change mlieBracket 𝓘(ℝ, ℝ × ℝ) (affinePlaneY 0) (affinePlaneA 0) p ∈
        augmentedDistribution affinePlaneA affinePlaneY (Fin.castSucc 0) p
      rw [hbr p, Fin.castSucc_zero, augmentedDistribution_zero]
      exact Submodule.subset_span ⟨0, rfl⟩
    · intro k j hjk
      exfalso
      have hval : j.val < k.val := hjk
      omega
  refine ⟨hsolv, fun p ↦ ⟨hbr p, fun h0 ↦ ?_⟩, hsolv.isLocalFrameOn_top (by simp)⟩
  change ((0, Real.exp p.1) : ℝ × ℝ) = ((0, 0) : ℝ × ℝ) at h0
  exact Real.exp_ne_zero p.1 (congrArg Prod.snd h0)

/-- Standard contact frame `(1, 0, 0)` and `(0, 1, x)` on `ℝ³` used as a non-involutive
counterexample. -/
def contactTestFrame : Fin 2 → Π p : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p
  | 0 => fun _ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)
  | 1 => fun p ↦ ((0, 1, p.1) : ℝ × ℝ × ℝ)

/-- Negative counterexample: the linearly independent contact frame `(1, 0, 0)` and `(0, 1, x)` on
`ℝ³` fails `IsSolvableStructureOn` because its base distribution is not involutive. -/
theorem not_isSolvableStructureOn_contact :
    ¬IsSolvableStructureOn 𝓘(ℝ, ℝ × ℝ × ℝ) contactTestFrame
      (Fin.elim0 : Fin 0 → Π p : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) univ := by
  intro h
  have h0 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent 1
      (T% (contactTestFrame 0)) univ := h.1 0
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent 1
      (T% (contactTestFrame 1)) univ := h.1 1
  have hmem := h.2.2.1.mlieBracket_mem isOpen_univ Subset.rfl
    (h0.mdifferentiableOn one_ne_zero) (h1.mdifferentiableOn one_ne_zero)
    (fun p _ ↦ by rw [augmentedDistribution_zero]; exact Submodule.subset_span ⟨0, rfl⟩)
    (fun p _ ↦ by rw [augmentedDistribution_zero]; exact Submodule.subset_span ⟨1, rfl⟩)
    (mem_univ (0 : ℝ × ℝ × ℝ))
  rw [augmentedDistribution_zero] at hmem
  have hW : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ))
      ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) 0 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst)
  have hbr : mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (contactTestFrame 0) (contactTestFrame 1) 0 =
      ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    have hc0 : contactTestFrame 0 = fun _ : ℝ × ℝ × ℝ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ) := rfl
    rw [hc0, mlieBracket_const_left_model_space]
    have hc1 : (contactTestFrame 1 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =
        fun q : ℝ × ℝ × ℝ ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ) := rfl
    rw [hc1, hW.fderiv]
    simp
    rfl
  rw [hbr] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
  have hc1 : c 0 • ((1, 0, 0) : ℝ × ℝ × ℝ) + c 1 • ((0, 1, 0) : ℝ × ℝ × ℝ) =
      ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    have h0_eq : contactTestFrame 0 0 = ((1, 0, 0) : ℝ × ℝ × ℝ) := rfl
    have h1_eq : contactTestFrame 1 0 = ((0, 1, 0) : ℝ × ℝ × ℝ) := rfl
    rw [Fin.sum_univ_two, h0_eq, h1_eq] at hc
    exact hc
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
    Prod.mk.injEq] at hc1
  exact zero_ne_one hc1.2.2

/-- Constant base field `(1, 0)` on `ℝ²` for the dependent counterexample. -/
def dependentTestA : Fin 1 → Π p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  ![fun _ ↦ ((1, 0) : ℝ × ℝ)]

/-- Constant field `(2, 0)` on `ℝ²` linearly dependent on `dependentTestA`. -/
def dependentTestY : Fin 1 → Π p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  ![fun _ ↦ ((2, 0) : ℝ × ℝ)]

/-- Negative counterexample: linearly dependent vector fields `(1, 0)` and `(2, 0)` on `ℝ²` satisfy
all Lie-bracket closure conditions yet fail `IsSolvableStructureOn`. -/
theorem not_isSolvableStructureOn_dependent :
    ¬IsSolvableStructureOn 𝓘(ℝ, ℝ × ℝ) dependentTestA dependentTestY univ := by
  intro h
  have hnot := (h.2.2.2 0).2.1 (0 : ℝ × ℝ) (mem_univ 0)
  rw [Fin.castSucc_zero, augmentedDistribution_zero] at hnot
  apply hnot
  refine Submodule.mem_span_range_iff_exists_fun ℝ |>.mpr ⟨fun _ ↦ 2, ?_⟩
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_one]
  change (2 : ℝ) • ((1, 0) : ℝ × ℝ) = ((2, 0) : ℝ × ℝ)
  ext <;> norm_num

end Examples

end SolvableStructure
