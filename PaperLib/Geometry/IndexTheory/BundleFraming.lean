/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BallAtlas
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Coordinates

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bundle Framings, Local Sections, and Smooth Gram Matrices

Constructs trivialization framings (`TauCeti.BundleFraming`) subordinate to a `BallAtlas`,
maps smooth real and complexified sections to compactly supported Schwartz functions on
`CoordinateSpace n`, defines global `L²` inner products via the partition of unity `A.theta`, and
constructs smooth strictly positive-definite local Gram matrices `M_{V,j}` satisfying the local
change-of-variables identity.

## Main declarations

- `TauCeti.BundleFraming`, `TauCeti.exists_bundleFraming_pair`
- `TauCeti.BundleFraming.localFun`, `TauCeti.BundleFraming.weightedLocal`
- `TauCeti.BundleFraming.localComplex`, `TauCeti.BundleFraming.weightedComplex`,
  `TauCeti.BundleFraming.weightedComplexSchwartz`
- `TauCeti.BundleFraming.sectionOfLocal`, `TauCeti.BundleFraming.complexSectionOfLocal`
- `TauCeti.BundleFraming.transMat`, `TauCeti.BundleFraming.transMatC`
- `TauCeti.BundleFraming.realInner`, `TauCeti.BundleFraming.complexInner`
- `TauCeti.BundleFraming.gramMatrix`, `TauCeti.BundleFraming.gramMatrixInv`,
  `TauCeti.BundleFraming.gramMatrixC`, `TauCeti.BundleFraming.gramMatrixInvC`
- `TauCeti.BundleFraming.realInner_sectionOfLocal`,
  `TauCeti.BundleFraming.complexInner_complexSectionOfLocal`
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace SchwartzMap

namespace TauCeti

open PaperLib

section BundleFramingSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ}

/-- A trivialization framing of a smooth vector bundle `V` subordinate to a `BallAtlas` `A`,
identifying the model fiber `F` with `EuclideanSpace ℝ (Fin r)`. -/
structure BundleFraming (A : BallAtlas I M n)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] (r : ℕ) where
  /-- Local trivialization over each chart domain. -/
  triv : Fin A.card → Trivialization F (TotalSpace.proj : TotalSpace F V → M)
  /-- Each trivialization belongs to the vector bundle atlas. -/
  mem_atlas : ∀ i, MemTrivializationAtlas (triv i)
  /-- Each trivialization is fiberwise `ℝ`-linear. -/
  isLinear : ∀ i, (triv i).IsLinear ℝ
  /-- Each chart domain lies inside the corresponding trivialization base set. -/
  source_subset_baseSet : ∀ i, (A.chart i).source ⊆ (triv i).baseSet
  /-- Identification of the model fiber `F` with `ℝʳ`. -/
  fiberEquiv : F ≃L[ℝ] EuclideanSpace ℝ (Fin r)

/-- Given two smooth finite-rank vector bundles `V` and `W` over a compact boundaryless smooth
manifold `M`, construct a single `BallAtlas` carrying framings for both bundles simultaneously. -/
theorem exists_bundleFraming_pair [FiniteDimensional ℝ E] [CompactSpace M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] :
    ∃ (A : BallAtlas I M (Module.finrank ℝ E)),
      Nonempty (BundleFraming A F V (Module.finrank ℝ F)) ∧
      Nonempty (BundleFraming A G W (Module.finrank ℝ G)) := by
  let U : M → Set M := fun x ↦
    (trivializationAt F V x).baseSet ∩ (trivializationAt G W x).baseSet
  have hU_open : ∀ x, IsOpen (U x) := fun x ↦
    (trivializationAt F V x).open_baseSet.inter (trivializationAt G W x).open_baseSet
  have hU_mem : ∀ x, x ∈ U x := fun x ↦
    ⟨mem_baseSet_trivializationAt F V x, mem_baseSet_trivializationAt G W x⟩
  obtain ⟨A, center, hsub⟩ := exists_ballAtlas_subset (I := I) U hU_open hU_mem
  let eF : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    (Module.finBasisOfFinrankEq ℝ F rfl).equivFunL.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ F)) ℝ).symm.toContinuousLinearEquiv
  let eG : G ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ G)) :=
    (Module.finBasisOfFinrankEq ℝ G rfl).equivFunL.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ G)) ℝ).symm.toContinuousLinearEquiv
  refine ⟨A, ⟨{
    triv := fun i ↦ trivializationAt F V (center i)
    mem_atlas := fun _ ↦ inferInstance
    isLinear := fun _ ↦ inferInstance
    source_subset_baseSet := fun i ↦ (hsub i).trans inter_subset_left
    fiberEquiv := eF }⟩, ⟨{
    triv := fun i ↦ trivializationAt G W (center i)
    mem_atlas := fun _ ↦ inferInstance
    isLinear := fun _ ↦ inferInstance
    source_subset_baseSet := fun i ↦ (hsub i).trans inter_subset_right
    fiberEquiv := eG }⟩⟩

namespace BundleFraming

variable {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {r : ℕ}
  (Frm : BundleFraming A F V r)

/-- Local trivialization coordinate of a smooth section `s` in chart `i`, extended by `0` outside
`Metric.ball 0 5`. -/
def localFun (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) (y : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin r) :=
  Set.indicator (Metric.ball 0 5)
    (fun z ↦ Frm.fiberEquiv ((Frm.triv i ⟨(A.chart i).symm z, s ((A.chart i).symm z)⟩).2)) y

/-- Evaluation of `Frm.localFun s i` inside `Metric.ball 0 5`. -/
theorem localFun_apply_of_mem (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) {y : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 5) :
    Frm.localFun s i y =
      Frm.fiberEquiv ((Frm.triv i ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩).2) :=
  Set.indicator_of_mem hy _

/-- `Frm.localFun s i` vanishes outside `Metric.ball 0 5`. -/
theorem localFun_apply_of_notMem (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card)
    {y : CoordinateSpace n} (hy : y ∉ Metric.ball 0 5) :
    Frm.localFun s i y = 0 :=
  Set.indicator_of_notMem hy _

/-- Pulling `Frm.localFun s i` back along `A.chart i` recovers the trivialized fiber value
of `s`. -/
theorem localFun_comp_chart (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) {x : M}
    (hx : x ∈ (A.chart i).source) :
    Frm.localFun s i (A.chart i x) = Frm.fiberEquiv ((Frm.triv i ⟨x, s x⟩).2) := by
  have hy : A.chart i x ∈ Metric.ball 0 5 := by
    rw [← A.target_eq]; exact (A.chart i).map_source hx
  rw [Frm.localFun_apply_of_mem s i hy, (A.chart i).left_inv hx]

/-- The local coordinate representation of the zero section vanishes identically. -/
theorem localFun_zero (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.localFun 0 i y = 0 := by
  let _ := Frm.isLinear i
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hx : (A.chart i).symm y ∈ (Frm.triv i).baseSet :=
      Frm.source_subset_baseSet i ((A.chart i).map_target (by rw [A.target_eq]; exact hy))
    rw [Frm.localFun_apply_of_mem _ i hy]
    change Frm.fiberEquiv ((Frm.triv i).linearEquivAt ℝ _ hx 0) = 0
    rw [map_zero, map_zero]
  · exact Frm.localFun_apply_of_notMem 0 i hy

/-- Additivity of the local coordinate representation `Frm.localFun`. -/
theorem localFun_add (s t : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.localFun (s + t) i y = Frm.localFun s i y + Frm.localFun t i y := by
  let _ := Frm.isLinear i
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hx : (A.chart i).symm y ∈ (Frm.triv i).baseSet :=
      Frm.source_subset_baseSet i ((A.chart i).map_target (by rw [A.target_eq]; exact hy))
    rw [Frm.localFun_apply_of_mem _ i hy, Frm.localFun_apply_of_mem _ i hy,
      Frm.localFun_apply_of_mem _ i hy]
    change Frm.fiberEquiv ((Frm.triv i).linearEquivAt ℝ _ hx (s _ + t _)) = _
    rw [map_add, map_add]
    rfl
  · simp [Frm.localFun_apply_of_notMem _ i hy]

/-- `ℝ`-homogeneity of the local coordinate representation `Frm.localFun`. -/
theorem localFun_smul_real (c : ℝ) (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card)
    (y : CoordinateSpace n) :
    Frm.localFun (c • s) i y = c • Frm.localFun s i y := by
  let _ := Frm.isLinear i
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hx : (A.chart i).symm y ∈ (Frm.triv i).baseSet :=
      Frm.source_subset_baseSet i ((A.chart i).map_target (by rw [A.target_eq]; exact hy))
    rw [Frm.localFun_apply_of_mem _ i hy, Frm.localFun_apply_of_mem _ i hy]
    change Frm.fiberEquiv ((Frm.triv i).linearEquivAt ℝ _ hx (c • s _)) = _
    rw [map_smul, map_smul]
    rfl
  · simp [Frm.localFun_apply_of_notMem _ i hy]

/-- `C^∞(M, ℝ)`-linearity of `Frm.localFun` on `Metric.ball 0 5`. -/
theorem localFun_smul_fun (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card)
    {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 5) :
    Frm.localFun (f • s) i y = f ((A.chart i).symm y) • Frm.localFun s i y := by
  let _ := Frm.isLinear i
  have hx : (A.chart i).symm y ∈ (Frm.triv i).baseSet :=
    Frm.source_subset_baseSet i ((A.chart i).map_target (by rw [A.target_eq]; exact hy))
  rw [Frm.localFun_apply_of_mem _ i hy, Frm.localFun_apply_of_mem _ i hy,
    ContMDiffSection.smul_apply]
  change Frm.fiberEquiv ((Frm.triv i).linearEquivAt ℝ _ hx (f _ • s _)) = _
  rw [map_smul, map_smul]
  rfl

/-- `Frm.localFun s i` is smooth on `Metric.ball 0 5`. -/
theorem contDiffOn_localFun [ContMDiffVectorBundle ∞ F V I]
    (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.localFun s i) (Metric.ball 0 5) := by
  let _ := Frm.mem_atlas i
  have hsec :
      ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ (Frm.triv i ⟨x, s x⟩).2) (Frm.triv i).baseSet :=
    fun x hx ↦ ((Frm.triv i).contMDiffAt_section_iff hx).1 (s.contMDiff x) |>.contMDiffWithinAt
  have hcomp : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun y ↦ Frm.fiberEquiv ((Frm.triv i ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩).2))
      (Metric.ball 0 5) :=
    Frm.fiberEquiv.contDiff.contMDiff.comp_contMDiffOn
      (hsec.comp (A.contMDiffOn_symm i) fun y hy ↦
        Frm.source_subset_baseSet i ((A.chart i).map_target (by rw [A.target_eq]; exact hy)))
  exact (contMDiffOn_iff_contDiffOn.1 hcomp).congr fun y hy ↦ Frm.localFun_apply_of_mem s i hy

/-- Weighted local expression `θ_i • s_i` on `CoordinateSpace n`. -/
def weightedLocal [T2Space M] (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) (y : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin r) :=
  A.thetaLoc i y • Frm.localFun s i y

/-- Pointwise defining formula for `Frm.weightedLocal`. -/
theorem weightedLocal_eq [T2Space M] (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.weightedLocal s i y = A.thetaLoc i y • Frm.localFun s i y := by
  rfl

/-- `Frm.weightedLocal` sends the zero section to `0`. -/
theorem weightedLocal_zero [T2Space M] (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.weightedLocal 0 i y = 0 := by
  simp [weightedLocal, Frm.localFun_zero]

/-- Additivity of `Frm.weightedLocal`. -/
theorem weightedLocal_add [T2Space M] (s t : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card)
    (y : CoordinateSpace n) :
    Frm.weightedLocal (s + t) i y = Frm.weightedLocal s i y + Frm.weightedLocal t i y := by
  simp [weightedLocal, Frm.localFun_add, smul_add]

/-- `ℝ`-homogeneity of `Frm.weightedLocal`. -/
theorem weightedLocal_smul_real [T2Space M] (c : ℝ) (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card)
    (y : CoordinateSpace n) :
    Frm.weightedLocal (c • s) i y = c • Frm.weightedLocal s i y := by
  rw [weightedLocal, weightedLocal, Frm.localFun_smul_real, smul_comm]

/-- The topological support of `Frm.weightedLocal s i` lies inside `Metric.closedBall 0 2`. -/
theorem tsupport_weightedLocal_subset [T2Space M] (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) :
    tsupport (Frm.weightedLocal s i) ⊆ Metric.closedBall 0 2 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  rw [Function.mem_support, weightedLocal] at hy
  exact A.tsupport_thetaLoc_subset i (subset_tsupport _ (left_ne_zero_of_smul hy))

/-- `Frm.weightedLocal s i` has compact support on `CoordinateSpace n`. -/
theorem hasCompactSupport_weightedLocal [T2Space M] (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) :
    HasCompactSupport (Frm.weightedLocal s i) :=
  (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure
    (Frm.tsupport_weightedLocal_subset s i)

/-- `Frm.weightedLocal s i` is smooth everywhere on `CoordinateSpace n`. -/
theorem contDiff_weightedLocal [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) :
    ContDiff ℝ ∞ (Frm.weightedLocal s i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · exact ((A.contDiff_thetaLoc i).contDiffAt).smul
      ((Frm.contDiffOn_localFun s i).contDiffAt (Metric.isOpen_ball.mem_nhds hy))
  · have hy2 : y ∉ Metric.closedBall (0 : CoordinateSpace n) 2 := fun h ↦
      hy (Metric.closedBall_subset_ball (by norm_num) h)
    refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin r)))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy2] with z hz
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (Frm.tsupport_weightedLocal_subset s i h)

/-- Local coordinate expression of a complexified section `s : ComplexSection I F V`. -/
def localComplex (s : ComplexSection I F V) (i : Fin A.card) (y : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin r) :=
  mkComplexEucl r (Frm.localFun s.re i y) (Frm.localFun s.im i y)

/-- Pointwise defining formula for `Frm.localComplex`. -/
theorem localComplex_eq (s : ComplexSection I F V) (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.localComplex s i y =
      mkComplexEucl r (Frm.localFun s.re i y) (Frm.localFun s.im i y) := by
  rfl

/-- Weighted local expression `θ_i • s_i` of a complexified section. -/
def weightedComplex [T2Space M] (s : ComplexSection I F V) (i : Fin A.card)
    (y : CoordinateSpace n) : EuclideanSpace ℂ (Fin r) :=
  mkComplexEucl r (Frm.weightedLocal s.re i y) (Frm.weightedLocal s.im i y)

/-- Weighted complex local expression factored as `A.thetaLoc i y • Frm.localComplex s i y`. -/
theorem weightedComplex_eq_smul [T2Space M] (s : ComplexSection I F V) (i : Fin A.card)
    (y : CoordinateSpace n) :
    Frm.weightedComplex s i y = A.thetaLoc i y • Frm.localComplex s i y := by
  ext a
  apply Complex.ext <;> simp [weightedComplex, weightedLocal, localComplex, Complex.real_smul]

/-- Additivity of `Frm.weightedComplex`. -/
theorem weightedComplex_add [T2Space M] (s t : ComplexSection I F V) (i : Fin A.card)
    (y : CoordinateSpace n) :
    Frm.weightedComplex (s + t) i y =
      Frm.weightedComplex s i y + Frm.weightedComplex t i y := by
  simp [weightedComplex, Frm.weightedLocal_add, mkComplexEucl_add]

/-- `ℂ`-homogeneity of `Frm.weightedComplex`. -/
theorem weightedComplex_smul [T2Space M] (z : ℂ) (s : ComplexSection I F V) (i : Fin A.card)
    (y : CoordinateSpace n) :
    Frm.weightedComplex (z • s) i y = z • Frm.weightedComplex s i y := by
  have hsub : ∀ u v : Cₛ^∞⟮I; F, V⟯,
      Frm.localFun (u - v) i y = Frm.localFun u i y - Frm.localFun v i y := fun u v ↦ by
    rw [sub_eq_add_neg, Frm.localFun_add, ← neg_one_smul ℝ v, Frm.localFun_smul_real,
      neg_one_smul, sub_eq_add_neg]
  ext a
  apply Complex.ext
  · simp [weightedComplex, weightedLocal, hsub, Frm.localFun_add, Frm.localFun_smul_real,
      Complex.mul_re]
    ring
  · simp [weightedComplex, weightedLocal, hsub, Frm.localFun_add, Frm.localFun_smul_real,
      Complex.mul_im]
    ring

/-- The topological support of `Frm.weightedComplex s i` lies inside `Metric.closedBall 0 2`. -/
theorem tsupport_weightedComplex_subset [T2Space M] (s : ComplexSection I F V) (i : Fin A.card) :
    tsupport (Frm.weightedComplex s i) ⊆ Metric.closedBall 0 2 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  rw [Function.mem_support, Frm.weightedComplex_eq_smul] at hy
  exact A.tsupport_thetaLoc_subset i (subset_tsupport _ (left_ne_zero_of_smul hy))

/-- `Frm.weightedComplex s i` has compact support on `CoordinateSpace n`. -/
theorem hasCompactSupport_weightedComplex [T2Space M] (s : ComplexSection I F V)
    (i : Fin A.card) :
    HasCompactSupport (Frm.weightedComplex s i) :=
  (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure
    (Frm.tsupport_weightedComplex_subset s i)

/-- `Frm.weightedComplex s i` is smooth everywhere on `CoordinateSpace n`. -/
theorem contDiff_weightedComplex [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s : ComplexSection I F V) (i : Fin A.card) :
    ContDiff ℝ ∞ (Frm.weightedComplex s i) := by
  have hEq : Frm.weightedComplex s i =
      fun y ↦ ofRealEucl r (Frm.weightedLocal s.re i y) +
        Complex.I • ofRealEucl r (Frm.weightedLocal s.im i y) :=
    funext fun y ↦ mkComplexEucl_eq_add_smul _ _
  rw [hEq]
  exact ((ofRealEucl r).contDiff.comp (Frm.contDiff_weightedLocal s.re i)).add
    (((ofRealEucl r).contDiff.comp (Frm.contDiff_weightedLocal s.im i)).const_smul Complex.I)

/-- Weighted local expression of a complexified section as a Schwartz function. -/
def weightedComplexSchwartz [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s : ComplexSection I F V) (i : Fin A.card) :
    𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  (Frm.hasCompactSupport_weightedComplex s i).toSchwartzMap (Frm.contDiff_weightedComplex s i)

@[simp] theorem weightedComplexSchwartz_apply [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s : ComplexSection I F V) (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.weightedComplexSchwartz s i y = Frm.weightedComplex s i y :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- Reconstruct a global smooth section of `V` from a smooth compactly supported coordinate
function `u` supported in `Metric.ball 0 5` of chart `i`. -/
def sectionOfLocal [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5) :
    Cₛ^∞⟮I; F, V⟯ :=
  let _ := Frm.isLinear i
  ⟨fun x ↦ (Frm.triv i).symmL ℝ x
      (Frm.fiberEquiv.symm (Set.indicator (A.chart i).source (fun y ↦ u (A.chart i y)) x)), by
    let _ := Frm.mem_atlas i
    intro x
    by_cases hx : x ∈ (A.chart i).source
    · have hbase : x ∈ (Frm.triv i).baseSet := Frm.source_subset_baseSet i hx
      rw [(Frm.triv i).contMDiffAt_section_iff hbase]
      have hcoord :
          ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y ↦ Frm.fiberEquiv.symm (u (A.chart i y))) x :=
        ((Frm.fiberEquiv.symm.contDiff.comp hu).contMDiff.comp_contMDiffOn
          (A.contMDiffOn_chart i)).contMDiffAt ((A.chart i).open_source.mem_nhds hx)
      refine hcoord.congr_of_eventuallyEq ?_
      filter_upwards [(A.chart i).open_source.mem_nhds hx] with y hy
      rw [Set.indicator_of_mem hy, (Frm.triv i).symmL_apply (Frm.source_subset_baseSet i hy)]
      exact ((Frm.triv i).linearEquivAt ℝ y (Frm.source_subset_baseSet i hy)).apply_symm_apply _
    · set K : Set M := (A.chart i).symm '' tsupport u
      have hK_compact : IsCompact K :=
        hcs.image_of_continuousOn ((A.chart i).continuousOn_invFun.mono
          (by rw [A.target_eq]; exact hsupp))
      have hK_sub : K ⊆ (A.chart i).source := by
        rintro _ ⟨y, hy, rfl⟩
        exact (A.chart i).map_target (by rw [A.target_eq]; exact hsupp hy)
      have hxK : x ∉ K := fun h ↦ hx (hK_sub h)
      refine (0 : Cₛ^∞⟮I; F, V⟯).contMDiff x |>.congr_of_eventuallyEq ?_
      filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      have hind : Set.indicator (A.chart i).source (fun z ↦ u (A.chart i z)) y = 0 := by
        by_cases hys : y ∈ (A.chart i).source
        · have hyts : A.chart i y ∉ tsupport u := fun h ↦
            hy ⟨A.chart i y, h, (A.chart i).left_inv hys⟩
          rw [Set.indicator_of_mem hys, image_eq_zero_of_notMem_tsupport hyts]
        · exact Set.indicator_of_notMem hys _
      simp [hind]⟩

/-- Evaluation of `Frm.sectionOfLocal` inside `(A.chart i).source`. -/
theorem sectionOfLocal_apply_of_mem [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    {x : M} (hx : x ∈ (A.chart i).source) :
    Frm.sectionOfLocal i u hu hcs hsupp x =
      (Frm.triv i).symm x (Frm.fiberEquiv.symm (u (A.chart i x))) := by
  let _ := Frm.isLinear i
  change (Frm.triv i).symmL ℝ x
    (Frm.fiberEquiv.symm (Set.indicator (A.chart i).source (fun y ↦ u (A.chart i y)) x)) = _
  rw [Set.indicator_of_mem hx, (Frm.triv i).symmL_apply (Frm.source_subset_baseSet i hx)]

/-- `Frm.sectionOfLocal` vanishes outside `(A.chart i).source`. -/
theorem sectionOfLocal_apply_of_notMem [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    {x : M} (hx : x ∉ (A.chart i).source) :
    Frm.sectionOfLocal i u hu hcs hsupp x = 0 := by
  let _ := Frm.isLinear i
  change (Frm.triv i).symmL ℝ x
    (Frm.fiberEquiv.symm (Set.indicator (A.chart i).source (fun y ↦ u (A.chart i y)) x)) = 0
  rw [Set.indicator_of_notMem hx, map_zero, map_zero]

/-- In its own chart `i`, the local coordinate expression of `Frm.sectionOfLocal i u` is `u`. -/
theorem localFun_sectionOfLocal_self [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    (y : CoordinateSpace n) :
    Frm.localFun (Frm.sectionOfLocal i u hu hcs hsupp) i y = u y := by
  let _ := Frm.isLinear i
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hx : (A.chart i).symm y ∈ (A.chart i).source :=
      (A.chart i).map_target (by rw [A.target_eq]; exact hy)
    have hbase : (A.chart i).symm y ∈ (Frm.triv i).baseSet := Frm.source_subset_baseSet i hx
    rw [Frm.localFun_apply_of_mem _ i hy, Frm.sectionOfLocal_apply_of_mem i u hu hcs hsupp hx,
      (A.chart i).right_inv (by rw [A.target_eq]; exact hy)]
    have htr := ((Frm.triv i).linearEquivAt ℝ _ hbase).apply_symm_apply (Frm.fiberEquiv.symm (u y))
    simp only [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_symm_apply] at htr
    rw [htr, Frm.fiberEquiv.apply_symm_apply]
  · rw [Frm.localFun_apply_of_notMem _ i hy]
    exact (image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp h)).symm

/-- Reconstruct a global complexified smooth section of `V` from a smooth compactly supported
`ℂʳ`-valued coordinate function supported in `Metric.ball 0 5`. -/
def complexSectionOfLocal [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5) :
    ComplexSection I F V where
  re := Frm.sectionOfLocal i (fun y ↦ reEucl r (u y)) ((reEucl r).contDiff.comp hu)
    (hcs.comp_left (map_zero (reEucl r)))
    ((tsupport_comp_subset (map_zero (reEucl r)) u).trans hsupp)
  im := Frm.sectionOfLocal i (fun y ↦ imEucl r (u y)) ((imEucl r).contDiff.comp hu)
    (hcs.comp_left (map_zero (imEucl r)))
    ((tsupport_comp_subset (map_zero (imEucl r)) u).trans hsupp)

/-- In its own chart `i`, the complex local expression of `Frm.complexSectionOfLocal i u` is `u`. -/
theorem localComplex_complexSectionOfLocal_self [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    (y : CoordinateSpace n) :
    Frm.localComplex (Frm.complexSectionOfLocal i u hu hcs hsupp) i y = u y := by
  simp only [localComplex, complexSectionOfLocal, Frm.localFun_sectionOfLocal_self,
    mkComplexEucl_re_im]

/-- In chart `i`, `Frm.complexSectionOfLocal j u` vanishes at points outside
`(A.chart j).source`. -/
theorem localComplex_complexSectionOfLocal_eq_zero_of_notMem [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] (i j : Fin A.card)
    (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 5)
    (hnotj : (A.chart i).symm y ∉ (A.chart j).source) :
    Frm.localComplex (Frm.complexSectionOfLocal j u hu hcs hsupp) i y = 0 := by
  let _ := Frm.isLinear i
  have hb : (A.chart i).symm y ∈ (Frm.triv i).baseSet := Frm.source_subset_baseSet i
    ((A.chart i).map_target (by rw [A.target_eq]; exact hy))
  have hzero : ∀ (v : CoordinateSpace n → EuclideanSpace ℝ (Fin r)) (hv : ContDiff ℝ ∞ v)
      (hvcs : HasCompactSupport v) (hvsupp : tsupport v ⊆ Metric.ball 0 5),
      Frm.localFun (Frm.sectionOfLocal j v hv hvcs hvsupp) i y = 0 := fun v hv hvcs hvsupp ↦ by
    rw [Frm.localFun_apply_of_mem _ i hy, Frm.sectionOfLocal_apply_of_notMem j v hv hvcs hvsupp
      hnotj, ((Frm.triv i).linear ℝ hb).map_zero, map_zero]
  simp only [localComplex, complexSectionOfLocal, hzero, mkComplexEucl_zero]

/-- Real fiber transition matrix from chart `j` to chart `i`, evaluated at
`z ∈ (A.transition i j).source`. -/
def transMat (i j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  let _ := Frm.isLinear i
  let _ := Frm.isLinear j
  Frm.fiberEquiv.toContinuousLinearMap.comp
    (((Frm.triv j).coordChangeL ℝ (Frm.triv i) ((A.chart j).symm z) : F →L[ℝ] F).comp
      Frm.fiberEquiv.symm.toContinuousLinearMap)

/-- Complexified fiber transition matrix from chart `j` to chart `i`. -/
def transMatC (i j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  complexifyCLM (Frm.transMat i j z)

/-- Defining formula for `Frm.transMatC` as `complexifyCLM (Frm.transMat i j z)`. -/
theorem transMatC_eq (i j : Fin A.card) (z : CoordinateSpace n) :
    Frm.transMatC i j z = complexifyCLM (Frm.transMat i j z) := by rfl

/-- Cocycle identity for real fiber transition matrices on triple chart overlaps. -/
theorem transMat_comp (i j l : Fin A.card) {z_j z_l : CoordinateSpace n}
    (hz_j : z_j ∈ (A.transition i j).source) (hz_l : z_l ∈ (A.transition j l).source)
    (hpt : (A.chart j).symm z_j = (A.chart l).symm z_l) :
    (Frm.transMat i j z_j).comp (Frm.transMat j l z_l) = Frm.transMat i l z_l := by
  let _ := Frm.isLinear i
  let _ := Frm.isLinear j
  let _ := Frm.isLinear l
  rw [A.transition_source_eq] at hz_j hz_l
  have hx_j : (A.chart l).symm z_l ∈ (A.chart j).source := hz_l.2
  have hx_i : (A.chart l).symm z_l ∈ (A.chart i).source := hpt ▸ hz_j.2
  have hx_l : (A.chart l).symm z_l ∈ (A.chart l).source :=
    (A.chart l).map_target (by rw [A.target_eq]; exact hz_l.1)
  have hbi : (A.chart l).symm z_l ∈ (Frm.triv i).baseSet := Frm.source_subset_baseSet i hx_i
  have hbj : (A.chart l).symm z_l ∈ (Frm.triv j).baseSet := Frm.source_subset_baseSet j hx_j
  have hbl : (A.chart l).symm z_l ∈ (Frm.triv l).baseSet := Frm.source_subset_baseSet l hx_l
  ext1 v
  simp only [transMat, hpt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Frm.fiberEquiv.symm_apply_apply]
  congr 1
  rw [(Frm.triv l).coordChangeL_apply (Frm.triv j) ⟨hbl, hbj⟩,
    (Frm.triv j).coordChangeL_apply (Frm.triv i) ⟨hbj, hbi⟩,
    (Frm.triv l).coordChangeL_apply (Frm.triv i) ⟨hbl, hbi⟩,
    (Frm.triv j).symm_apply_apply_mk hbj]

/-- Cocycle identity for complexified fiber transition matrices on triple chart overlaps. -/
theorem transMatC_comp (i j l : Fin A.card) {z_j z_l : CoordinateSpace n}
    (hz_j : z_j ∈ (A.transition i j).source) (hz_l : z_l ∈ (A.transition j l).source)
    (hpt : (A.chart j).symm z_j = (A.chart l).symm z_l) :
    (Frm.transMatC i j z_j).comp (Frm.transMatC j l z_l) = Frm.transMatC i l z_l := by
  rw [transMatC_eq, transMatC_eq, transMatC_eq, ← complexifyCLM_comp,
    Frm.transMat_comp i j l hz_j hz_l hpt]

/-- Every fiber transition matrix `Frm.transMat i j z` is invertible. -/
theorem transMat_isInvertible (i j : Fin A.card) (z : CoordinateSpace n) :
    (Frm.transMat i j z).IsInvertible := by
  let _ := Frm.isLinear i
  let _ := Frm.isLinear j
  refine ⟨Frm.fiberEquiv.symm.trans
      (((Frm.triv j).coordChangeL ℝ (Frm.triv i) ((A.chart j).symm z)).trans
        Frm.fiberEquiv), ?_⟩
  ext v; rfl

/-- Change-of-chart transformation law for the local coordinate expression `Frm.localFun`. -/
theorem localFun_transition (s : Cₛ^∞⟮I; F, V⟯) (i j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ (A.transition i j).source) :
    Frm.localFun s i (A.transition i j z) = Frm.transMat i j z (Frm.localFun s j z) := by
  let _ := Frm.isLinear i
  let _ := Frm.isLinear j
  rw [A.transition_source_eq] at hz
  have hx_j : (A.chart j).symm z ∈ (A.chart j).source :=
    (A.chart j).map_target (by rw [A.target_eq]; exact hz.1)
  have hx_i : (A.chart j).symm z ∈ (A.chart i).source := hz.2
  have hbase_j : (A.chart j).symm z ∈ (Frm.triv j).baseSet := Frm.source_subset_baseSet j hx_j
  have hbase_i : (A.chart j).symm z ∈ (Frm.triv i).baseSet := Frm.source_subset_baseSet i hx_i
  rw [A.transition_apply, Frm.localFun_comp_chart s i hx_i, Frm.localFun_apply_of_mem s j hz.1]
  simp only [transMat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Frm.fiberEquiv.symm_apply_apply]
  congr 1
  rw [(Frm.triv j).coordChangeL_apply (Frm.triv i) ⟨hbase_j, hbase_i⟩,
    (Frm.triv j).symm_apply_apply_mk hbase_j]

/-- Change-of-chart formula for `Frm.sectionOfLocal j u` viewed in chart `i`. -/
theorem localFun_sectionOfLocal_transition [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i j : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    {z : CoordinateSpace n} (hz : z ∈ (A.transition i j).source) :
    Frm.localFun (Frm.sectionOfLocal j u hu hcs hsupp) i (A.transition i j z) =
      Frm.transMat i j z (u z) := by
  rw [Frm.localFun_transition _ i j hz, Frm.localFun_sectionOfLocal_self]

/-- The fiber transition matrix `Frm.transMat i j` is smooth on `(A.transition i j).source`. -/
theorem contDiffOn_transMat [ContMDiffVectorBundle ∞ F V I] (i j : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.transMat i j) (A.transition i j).source := by
  let _ := Frm.mem_atlas i
  let _ := Frm.mem_atlas j
  let _ := Frm.isLinear i
  let _ := Frm.isLinear j
  have hcc : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun x ↦ ((Frm.triv j).coordChangeL ℝ (Frm.triv i) x : F →L[ℝ] F))
      ((Frm.triv j).baseSet ∩ (Frm.triv i).baseSet) :=
    contMDiffOn_coordChangeL (Frm.triv j) (Frm.triv i)
  have hcomp : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun z ↦ ((Frm.triv j).coordChangeL ℝ (Frm.triv i) ((A.chart j).symm z) : F →L[ℝ] F))
      (A.transition i j).source := by
    refine hcc.comp ((A.contMDiffOn_symm j).mono ?_) ?_
    · rw [A.transition_source_eq]; exact inter_subset_left
    · intro z hz
      rw [A.transition_source_eq] at hz
      exact ⟨Frm.source_subset_baseSet j
          ((A.chart j).map_target (by rw [A.target_eq]; exact hz.1)),
        Frm.source_subset_baseSet i hz.2⟩
  have hpost : ContDiff ℝ ∞
      (fun L : F →L[ℝ] F ↦ Frm.fiberEquiv.toContinuousLinearMap.comp
        (L.comp Frm.fiberEquiv.symm.toContinuousLinearMap)) := by
    have hL : ContDiff ℝ ∞
        (fun L : F →L[ℝ] F ↦ L.comp Frm.fiberEquiv.symm.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin r)) F F).flip
        Frm.fiberEquiv.symm.toContinuousLinearMap).contDiff
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin r)) F
      (EuclideanSpace ℝ (Fin r))) Frm.fiberEquiv.toContinuousLinearMap).contDiff.comp hL
  exact hpost.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hcomp)

/-! ### Global `L²` inner product and smooth local Gram matrices -/

/-- Global real `L²` inner product on `Cₛ^∞⟮I; F, V⟯` via the partition `A.theta`. -/
def realInner [T2Space M] (s t : Cₛ^∞⟮I; F, V⟯) : ℝ :=
  ∑ i : Fin A.card,
    ∫ y : CoordinateSpace n, inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y)

/-- Defining chart-sum formula for `Frm.realInner`. -/
theorem realInner_eq [T2Space M] (s t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner s t = ∑ i : Fin A.card,
      ∫ y : CoordinateSpace n, inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y) := by
  rfl

/-- `Frm.realInner 0 t = 0`. -/
theorem realInner_zero_left [T2Space M] (t : Cₛ^∞⟮I; F, V⟯) : Frm.realInner 0 t = 0 := by
  simp [realInner, Frm.weightedLocal_zero]

/-- `Frm.realInner s 0 = 0`. -/
theorem realInner_zero_right [T2Space M] (s : Cₛ^∞⟮I; F, V⟯) : Frm.realInner s 0 = 0 := by
  simp [realInner, Frm.weightedLocal_zero]

/-- Global complex `L²` inner product on `ComplexSection I F V` (conjugate-linear in the first
argument, linear in the second). -/
def complexInner [T2Space M] (s t : ComplexSection I F V) : ℂ :=
  ∑ i : Fin A.card,
    ∫ y : CoordinateSpace n, inner ℂ (Frm.weightedComplex s i y) (Frm.weightedComplex t i y)

/-- Defining chart-sum formula for `Frm.complexInner`. -/
theorem complexInner_eq [T2Space M] (s t : ComplexSection I F V) :
    Frm.complexInner s t = ∑ i : Fin A.card,
      ∫ y : CoordinateSpace n, inner ℂ (Frm.weightedComplex s i y) (Frm.weightedComplex t i y) := by
  rfl

/-- Each chart integrand in `Frm.realInner` is integrable on `CoordinateSpace n`. -/
theorem integrable_realInner_term [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s t : Cₛ^∞⟮I; F, V⟯) (i : Fin A.card) :
    Integrable (fun y : CoordinateSpace n ↦
      inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y)) := by
  have hcont :
      Continuous (fun y ↦ inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y)) :=
    (Frm.contDiff_weightedLocal s i).continuous.inner (Frm.contDiff_weightedLocal t i).continuous
  have hcs : HasCompactSupport
      (fun y ↦ inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y)) := by
    refine (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    rw [Function.mem_support] at hy
    refine Frm.tsupport_weightedLocal_subset s i (subset_tsupport _ fun h0 ↦ hy ?_)
    simp [h0]
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Each chart integrand in `Frm.complexInner` is integrable on `CoordinateSpace n`. -/
theorem integrable_complexInner_term [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s t : ComplexSection I F V) (i : Fin A.card) :
    Integrable (fun y : CoordinateSpace n ↦
      inner ℂ (Frm.weightedComplex s i y) (Frm.weightedComplex t i y)) := by
  have hcont :
      Continuous (fun y ↦ inner ℂ (Frm.weightedComplex s i y) (Frm.weightedComplex t i y)) :=
    (Frm.contDiff_weightedComplex s i).continuous.inner
      (Frm.contDiff_weightedComplex t i).continuous
  have hcs : HasCompactSupport
      (fun y ↦ inner ℂ (Frm.weightedComplex s i y) (Frm.weightedComplex t i y)) := by
    refine (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    rw [Function.mem_support] at hy
    refine Frm.tsupport_weightedComplex_subset s i (subset_tsupport _ fun h0 ↦ hy ?_)
    simp [h0]
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Symmetry of the global real `L²` inner product `Frm.realInner`. -/
theorem realInner_comm [T2Space M] (s t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner s t = Frm.realInner t s := by
  simp only [realInner, real_inner_comm]

/-- Left additivity of `Frm.realInner`. -/
theorem realInner_add_left [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s₁ s₂ t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner (s₁ + s₂) t = Frm.realInner s₁ t + Frm.realInner s₂ t := by
  simp only [realInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Frm.weightedLocal_add, inner_add_left]
  exact integral_add (Frm.integrable_realInner_term s₁ t i)
    (Frm.integrable_realInner_term s₂ t i)

/-- Right additivity of `Frm.realInner`. -/
theorem realInner_add_right [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s t₁ t₂ : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner s (t₁ + t₂) = Frm.realInner s t₁ + Frm.realInner s t₂ := by
  rw [Frm.realInner_comm s, Frm.realInner_add_left, Frm.realInner_comm t₁, Frm.realInner_comm t₂]

/-- Left `ℝ`-homogeneity of `Frm.realInner`. -/
theorem realInner_smul_left [T2Space M] (c : ℝ) (s t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner (c • s) t = c * Frm.realInner s t := by
  simp only [realInner, Frm.weightedLocal_smul_real, real_inner_smul_left, integral_const_mul,
    Finset.mul_sum]

/-- Right `ℝ`-homogeneity of `Frm.realInner`. -/
theorem realInner_smul_right [T2Space M] (c : ℝ) (s t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner s (c • t) = c * Frm.realInner s t := by
  rw [Frm.realInner_comm, Frm.realInner_smul_left, Frm.realInner_comm]

/-- Nonnegativity of `Frm.realInner s s`. -/
theorem realInner_self_nonneg [T2Space M] (s : Cₛ^∞⟮I; F, V⟯) : 0 ≤ Frm.realInner s s :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- Positive-definiteness of `Frm.realInner`: `Frm.realInner s s = 0` iff `s = 0`. -/
theorem realInner_self_eq_zero_iff [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s : Cₛ^∞⟮I; F, V⟯) : Frm.realInner s s = 0 ↔ s = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hs ↦ by
    subst hs
    simp [realInner, Frm.weightedLocal_zero]⟩
  have hterm : ∀ i : Fin A.card,
      ∫ y : CoordinateSpace n,
        inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal s i y) = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ real_inner_self_nonneg).1 h0 i (Finset.mem_univ i)
  have hzero : ∀ i y, Frm.weightedLocal s i y = 0 := fun i ↦ by
    have hcont :
        Continuous (fun y ↦ inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal s i y)) :=
      (Frm.contDiff_weightedLocal s i).continuous.inner
        (Frm.contDiff_weightedLocal s i).continuous
    have hEq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ real_inner_self_nonneg)
      (Frm.integrable_realInner_term s s i)).1 (hterm i)
    intro y
    have hy0 : inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal s i y) = 0 :=
      congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hEq) y
    exact inner_self_eq_zero.1 hy0
  ext x
  have hsum := A.sum_theta_sq x
  have hex : ∃ i : Fin A.card, A.theta i x ≠ 0 := by
    by_contra! hall
    simp [hall] at hsum
  obtain ⟨i, hi⟩ := hex
  have hx : x ∈ (A.chart i).source := A.tsupport_theta_subset_source i (subset_tsupport _ hi)
  have hwi := hzero i (A.chart i x)
  rw [weightedLocal, A.thetaLoc_comp_chart i hx, Frm.localFun_comp_chart s i hx,
    smul_eq_zero] at hwi
  have hf0 : (Frm.triv i ⟨x, s x⟩).2 = 0 := Frm.fiberEquiv.injective (by simpa [hi] using hwi)
  let _ := Frm.isLinear i
  have hbase : x ∈ (Frm.triv i).baseSet := Frm.source_subset_baseSet i hx
  exact ((Frm.triv i).linearEquivAt ℝ x hbase).injective
    (by simp only [ContMDiffSection.coe_zero, Pi.zero_apply, map_zero]; exact hf0)

/-- Expression of `Frm.complexInner` in terms of `Frm.realInner` on real and imaginary parts. -/
theorem complexInner_eq_mk_realInner [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s t : ComplexSection I F V) :
    Frm.complexInner s t =
      ⟨Frm.realInner s.re t.re + Frm.realInner s.im t.im,
        Frm.realInner s.re t.im - Frm.realInner s.im t.re⟩ := by
  apply Complex.ext
  · simp only [complexInner, Complex.re_sum, realInner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (Frm.integrable_complexInner_term s t i)]
    simp only [Complex.reCLM_apply, weightedComplex, inner_mkComplexEucl]
    exact integral_add (Frm.integrable_realInner_term s.re t.re i)
      (Frm.integrable_realInner_term s.im t.im i)
  · simp only [complexInner, Complex.im_sum, realInner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (Frm.integrable_complexInner_term s t i)]
    simp only [Complex.imCLM_apply, weightedComplex, inner_mkComplexEucl]
    exact integral_sub (Frm.integrable_realInner_term s.re t.im i)
      (Frm.integrable_realInner_term s.im t.re i)

/-- Positive-definiteness of `Frm.complexInner`: `Frm.complexInner s s = 0` iff `s = 0`. -/
theorem complexInner_self_eq_zero_iff [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (s : ComplexSection I F V) : Frm.complexInner s s = 0 ↔ s = 0 := by
  rw [Frm.complexInner_eq_mk_realInner]
  refine ⟨fun h ↦ ?_, fun hs ↦ by
    subst hs; apply Complex.ext <;> simp [realInner, Frm.weightedLocal_zero]⟩
  have hre : Frm.realInner s.re s.re + Frm.realInner s.im s.im = 0 := congrArg Complex.re h
  have h1 : Frm.realInner s.re s.re = 0 :=
    le_antisymm (by linarith [Frm.realInner_self_nonneg s.im]) (Frm.realInner_self_nonneg s.re)
  have h2 : Frm.realInner s.im s.im = 0 := by linarith
  exact Complexification.ext ((Frm.realInner_self_eq_zero_iff s.re).1 h1)
    ((Frm.realInner_self_eq_zero_iff s.im).1 h2)

/-- Individual chart contribution to the local Gram matrix `M_{V,j}` on chart `j`. -/
def gramTerm [T2Space M] (i j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  Set.indicator (A.transition i j).source
    (fun w ↦ (|(fderiv ℝ (A.transition i j) w).det| * (A.theta i ((A.chart j).symm w)) ^ 2) •
      ((ContinuousLinearMap.adjoint (Frm.transMat i j w)).comp (Frm.transMat i j w))) z

/-- Local smooth real symmetric positive-definite Gram matrix `M_{V,j}(z)` on `Metric.ball 0 5`
representing `Frm.realInner` in chart `j`. -/
def gramMatrix [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ∑ i : Fin A.card, Frm.gramTerm i j z

/-- Pointwise inverse of the local Gram matrix `M_{V,j}(z)`. -/
def gramMatrixInv [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Frm.gramMatrix j z).inverse

/-- Complexified local Gram matrix `M_{V,j,ℂ}(z)` on `Metric.ball 0 5`. -/
def gramMatrixC [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  complexifyCLM (Frm.gramMatrix j z)

/-- Inverse of the complexified local Gram matrix. -/
def gramMatrixInvC [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  complexifyCLM (Frm.gramMatrixInv j z)

/-- Defining formula for `Frm.gramMatrixC` as `complexifyCLM (Frm.gramMatrix j z)`. -/
theorem gramMatrixC_eq [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    Frm.gramMatrixC j z = complexifyCLM (Frm.gramMatrix j z) := by rfl

/-- Defining formula for `Frm.gramMatrixInvC` as `complexifyCLM (Frm.gramMatrixInv j z)`. -/
theorem gramMatrixInvC_eq [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    Frm.gramMatrixInvC j z = complexifyCLM (Frm.gramMatrixInv j z) := by rfl

/-- Each chart contribution `Frm.gramTerm i j` is smooth on `Metric.ball 0 5`. -/
theorem contDiffOn_gramTerm [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (i j : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.gramTerm i j) (Metric.ball 0 5) := by
  intro z hz
  by_cases hzs : z ∈ (A.transition i j).source
  · have hopen := (A.transition i j).open_source.mem_nhds hzs
    have hdet : ContDiffAt ℝ ∞ (fun w ↦ |(fderiv ℝ (A.transition i j) w).det|) z :=
      (A.contDiffOn_abs_det_fderiv_transition i j).contDiffAt hopen
    have hth : ContDiffAt ℝ ∞ (fun w ↦ (A.theta i ((A.chart j).symm w)) ^ 2) z := by
      have hsm : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℝ) ∞
          (fun w ↦ (A.theta i ((A.chart j).symm w)) ^ 2) (Metric.ball 0 5) :=
        ((A.theta i).contMDiff.pow 2).comp_contMDiffOn (A.contMDiffOn_symm j)
      exact (contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have htr : ContDiffAt ℝ ∞ (Frm.transMat i j) z :=
      (Frm.contDiffOn_transMat i j).contDiffAt hopen
    have hadj : ContDiffAt ℝ ∞ (fun w ↦ ContinuousLinearMap.adjoint (Frm.transMat i j w)) z :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r))
        (F := EuclideanSpace ℝ (Fin r))).toContinuousLinearEquiv.contDiff.contDiffAt.comp z htr
    have hprod : ContDiffAt ℝ ∞
        (fun w ↦ (ContinuousLinearMap.adjoint (Frm.transMat i j w)).comp
          (Frm.transMat i j w)) z :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin r))
        (EuclideanSpace ℝ (Fin r))).contDiff.contDiffAt.comp z hadj).clm_apply htr
    refine ((hdet.mul hth).smul hprod).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [hopen] with w hw
    exact Set.indicator_of_mem hw _
  · have hnot : (A.chart j).symm z ∉ tsupport (A.theta i) := fun h ↦ by
      have hsrc := A.tsupport_theta_subset_source i h
      exact hzs (by rw [A.transition_source_eq]; exact ⟨hz, hsrc⟩)
    have hopen : IsOpen (Metric.ball 0 5 ∩ (A.chart j).symm ⁻¹' (tsupport (A.theta i))ᶜ) :=
      ((A.chart j).continuousOn_invFun.mono (by rw [A.target_eq])).isOpen_inter_preimage
        Metric.isOpen_ball isClosed_closure.isOpen_compl
    refine ((contDiffAt_const
      (c := (0 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)))).congr_of_eventuallyEq
        ?_).contDiffWithinAt
    filter_upwards [hopen.mem_nhds ⟨hz, hnot⟩] with w hw
    have hw0 : A.theta i ((A.chart j).symm w) = 0 := image_eq_zero_of_notMem_tsupport hw.2
    by_cases hws : w ∈ (A.transition i j).source
    · rw [gramTerm, Set.indicator_of_mem hws, hw0]
      simp
    · rw [gramTerm, Set.indicator_of_notMem hws]

/-- The local real Gram matrix `Frm.gramMatrix j` is smooth on `Metric.ball 0 5`. -/
theorem contDiffOn_gramMatrix [T2Space M] [ContMDiffVectorBundle ∞ F V I] (j : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.gramMatrix j) (Metric.ball 0 5) :=
  ContDiffOn.sum fun i _ ↦ Frm.contDiffOn_gramTerm i j

/-- The local real Gram matrix `Frm.gramMatrix j z` is self-adjoint. -/
theorem gramMatrix_adjoint [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    ContinuousLinearMap.adjoint (Frm.gramMatrix j z) = Frm.gramMatrix j z := by
  simp only [gramMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hz : z ∈ (A.transition i j).source
  · rw [gramTerm, Set.indicator_of_mem hz, map_smul,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · rw [gramTerm, Set.indicator_of_notMem hz, map_zero]

/-- The complexified local Gram matrix `Frm.gramMatrixC j z` is self-adjoint. -/
theorem gramMatrixC_adjoint [T2Space M] (j : Fin A.card) (z : CoordinateSpace n) :
    ContinuousLinearMap.adjoint (Frm.gramMatrixC j z) = Frm.gramMatrixC j z := by
  rw [gramMatrixC, ← complexifyCLM_adjoint, Frm.gramMatrix_adjoint]

/-- Strict positive-definiteness of the local real Gram matrix `Frm.gramMatrix j z` on
`Metric.ball 0 5`. -/
theorem inner_gramMatrix_pos [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) {v : EuclideanSpace ℝ (Fin r)} (hv : v ≠ 0) :
    0 < inner ℝ v (Frm.gramMatrix j z v) := by
  have hterm_nonneg : ∀ i : Fin A.card, 0 ≤ inner ℝ v (Frm.gramTerm i j z v) := fun i ↦ by
    by_cases hzs : z ∈ (A.transition i j).source
    · rw [gramTerm, Set.indicator_of_mem hzs]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) real_inner_self_nonneg
    · rw [gramTerm, Set.indicator_of_notMem hzs]
      simp
  have hsum := A.sum_theta_sq ((A.chart j).symm z)
  have hex : ∃ i : Fin A.card, A.theta i ((A.chart j).symm z) ≠ 0 := by
    by_contra! hall
    simp [hall] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  have hzs : z ∈ (A.transition i₀ j).source := by
    rw [A.transition_source_eq]
    exact ⟨hz, A.tsupport_theta_subset_source i₀ (subset_tsupport _ hi₀)⟩
  have hpos : 0 < inner ℝ v (Frm.gramTerm i₀ j z v) := by
    rw [gramTerm, Set.indicator_of_mem hzs]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have hdet : 0 < |(fderiv ℝ (A.transition i₀ j) z).det| :=
      abs_pos.2 (A.det_fderiv_transition_ne_zero i₀ j hzs)
    have hth : 0 < (A.theta i₀ ((A.chart j).symm z)) ^ 2 := sq_pos_of_ne_zero hi₀
    obtain ⟨e, he⟩ := Frm.transMat_isInvertible i₀ j z
    have htv : Frm.transMat i₀ j z v ≠ 0 := fun h0 ↦
      hv (e.injective (by
        rw [map_zero]
        exact (congrArg (fun L : _ →L[ℝ] _ ↦ L v) he).trans h0))
    have hnorm : 0 < inner ℝ (Frm.transMat i₀ j z v) (Frm.transMat i₀ j z v) :=
      real_inner_self_nonneg.lt_of_ne' fun h ↦ htv (inner_self_eq_zero.1 h)
    exact mul_pos (mul_pos hdet hth) hnorm
  calc 0 < inner ℝ v (Frm.gramTerm i₀ j z v) := hpos
    _ ≤ ∑ i : Fin A.card, inner ℝ v (Frm.gramTerm i j z v) :=
        Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
    _ = inner ℝ v (Frm.gramMatrix j z v) := by
        simp [gramMatrix, inner_sum]

/-- Strict positivity of `Re ⟪w, Frm.gramMatrixC j z w⟫` on `Metric.ball 0 5`. -/
theorem re_inner_gramMatrixC_pos [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) {w : EuclideanSpace ℂ (Fin r)} (hw : w ≠ 0) :
    0 < (inner ℂ w (Frm.gramMatrixC j z w)).re := by
  rw [gramMatrixC, re_inner_complexifyCLM_self]
  have hnn : ∀ u : EuclideanSpace ℝ (Fin r),
      0 ≤ inner ℝ u (Frm.gramMatrix j z u) := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · exact (Frm.inner_gramMatrix_pos j hz hu).le
  by_cases hre : reEucl r w = 0
  · have him : imEucl r w ≠ 0 := fun h0 ↦ hw (by
      rw [← mkComplexEucl_re_im w, hre, h0, mkComplexEucl_zero])
    linarith [hnn (reEucl r w), Frm.inner_gramMatrix_pos j hz him]
  · linarith [Frm.inner_gramMatrix_pos j hz hre, hnn (imEucl r w)]

/-- Invertibility of the local real Gram matrix `Frm.gramMatrix j z` on `Metric.ball 0 5`. -/
theorem gramMatrix_isInvertible [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) : (Frm.gramMatrix j z).IsInvertible := by
  have hinj : Function.Injective (Frm.gramMatrix j z) :=
    (LinearMap.ker_eq_bot (f := (Frm.gramMatrix j z).toLinearMap)).1 <|
      (Submodule.eq_bot_iff _).2 fun v hv ↦ by
        by_contra hne
        have hpos := Frm.inner_gramMatrix_pos j hz hne
        rw [LinearMap.mem_ker] at hv
        change Frm.gramMatrix j z v = 0 at hv
        rw [hv, inner_zero_right] at hpos
        exact lt_irrefl 0 hpos
  let e := LinearEquiv.ofBijective (Frm.gramMatrix j z).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  exact ⟨{ e with
    continuous_toFun := (Frm.gramMatrix j z).continuous
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }, rfl⟩

/-- Invertibility of the complexified local Gram matrix `Frm.gramMatrixC j z` on
`Metric.ball 0 5`. -/
theorem gramMatrixC_isInvertible [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) : (Frm.gramMatrixC j z).IsInvertible :=
  complexifyCLM_isInvertible (Frm.gramMatrix_isInvertible j hz)

/-- Left inverse identity `Frm.gramMatrixInv j z ∘ Frm.gramMatrix j z = id` on `Metric.ball 0 5`. -/
theorem gramMatrixInv_comp_self [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) :
    (Frm.gramMatrixInv j z).comp (Frm.gramMatrix j z) = ContinuousLinearMap.id ℝ _ :=
  (Frm.gramMatrix_isInvertible j hz).inverse_comp_self

/-- Right inverse identity `Frm.gramMatrix j z ∘ Frm.gramMatrixInv j z = id` on
`Metric.ball 0 5`. -/
theorem gramMatrix_comp_inv [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) :
    (Frm.gramMatrix j z).comp (Frm.gramMatrixInv j z) = ContinuousLinearMap.id ℝ _ :=
  (Frm.gramMatrix_isInvertible j hz).self_comp_inverse

/-- Left inverse identity `Frm.gramMatrixInvC j z ∘ Frm.gramMatrixC j z = id` on
`Metric.ball 0 5`. -/
theorem gramMatrixInvC_comp_self [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) :
    (Frm.gramMatrixInvC j z).comp (Frm.gramMatrixC j z) = ContinuousLinearMap.id ℂ _ := by
  rw [gramMatrixInvC, gramMatrixC, ← complexifyCLM_comp, Frm.gramMatrixInv_comp_self j hz,
    complexifyCLM_id]

/-- Right inverse identity `Frm.gramMatrixC j z ∘ Frm.gramMatrixInvC j z = id` on
`Metric.ball 0 5`. -/
theorem gramMatrixC_comp_inv [T2Space M] (j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ Metric.ball 0 5) :
    (Frm.gramMatrixC j z).comp (Frm.gramMatrixInvC j z) = ContinuousLinearMap.id ℂ _ := by
  rw [gramMatrixInvC, gramMatrixC, ← complexifyCLM_comp, Frm.gramMatrix_comp_inv j hz,
    complexifyCLM_id]

/-- Smoothness of the inverse real Gram matrix `Frm.gramMatrixInv j` on `Metric.ball 0 5`. -/
theorem contDiffOn_gramMatrixInv [T2Space M] [ContMDiffVectorBundle ∞ F V I] (j : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.gramMatrixInv j) (Metric.ball 0 5) := fun z hz ↦
  ((contDiffAt_id.clm_inverse (Frm.gramMatrix_isInvertible j hz)).comp z
    ((Frm.contDiffOn_gramMatrix j).contDiffAt (Metric.isOpen_ball.mem_nhds hz))).contDiffWithinAt

/-- Smoothness of the complexified Gram matrix `Frm.gramMatrixC j` on `Metric.ball 0 5`. -/
theorem contDiffOn_gramMatrixC [T2Space M] [ContMDiffVectorBundle ∞ F V I] (j : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.gramMatrixC j) (Metric.ball 0 5) :=
  complexifyCLM.contDiff.comp_contDiffOn (Frm.contDiffOn_gramMatrix j)

/-- Smoothness of the inverse complexified Gram matrix `Frm.gramMatrixInvC j` on
`Metric.ball 0 5`. -/
theorem contDiffOn_gramMatrixInvC [T2Space M] [ContMDiffVectorBundle ∞ F V I] (j : Fin A.card) :
    ContDiffOn ℝ ∞ (Frm.gramMatrixInvC j) (Metric.ball 0 5) :=
  complexifyCLM.contDiff.comp_contDiffOn (Frm.contDiffOn_gramMatrixInv j)

/-- Exact local change-of-variables formula for `Frm.realInner` when the first section is supported
in chart `j`. -/
theorem realInner_sectionOfLocal [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (j : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    (t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner (Frm.sectionOfLocal j u hu hcs hsupp) t =
      ∫ z : CoordinateSpace n, inner ℝ (u z) (Frm.gramMatrix j z (Frm.localFun t j z)) := by
  set s := Frm.sectionOfLocal j u hu hcs hsupp
  have hterm : ∀ i : Fin A.card,
      ∫ y : CoordinateSpace n, inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y) =
        ∫ z : CoordinateSpace n, inner ℝ (u z) (Frm.gramTerm i j z (Frm.localFun t j z)) := by
    intro i
    have hzero_out : ∀ y ∉ (A.transition i j).target,
        inner ℝ (Frm.weightedLocal s i y) (Frm.weightedLocal t i y) = 0 := by
      intro y hy
      rw [A.transition_target_eq] at hy
      by_cases hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5
      · have hnot : (A.chart i).symm y ∉ (A.chart j).source := fun h ↦ hy ⟨hy5, h⟩
        have hs0 : s ((A.chart i).symm y) = 0 :=
          Frm.sectionOfLocal_apply_of_notMem j u hu hcs hsupp hnot
        let _ := Frm.isLinear i
        have hbase : (A.chart i).symm y ∈ (Frm.triv i).baseSet :=
          Frm.source_subset_baseSet i ((A.chart i).map_target (by rw [A.target_eq]; exact hy5))
        have hloc0 : Frm.localFun s i y = 0 := by
          rw [Frm.localFun_apply_of_mem s i hy5, hs0]
          change Frm.fiberEquiv ((Frm.triv i).linearEquivAt ℝ _ hbase 0) = 0
          rw [map_zero, map_zero]
        simp [weightedLocal, hloc0]
      · have hth0 : A.thetaLoc i y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hy5 (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i h))
        simp [weightedLocal, hth0]
    have hzero_src : ∀ z ∉ (A.transition i j).source,
        inner ℝ (u z) (Frm.gramTerm i j z (Frm.localFun t j z)) = 0 := fun z hz ↦ by
      rw [gramTerm, Set.indicator_of_notMem hz]; simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_src]
    rw [MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul (μ := volume)
      (f := A.transition i j)
      (fun z hz ↦ ((A.contDiffOn_transition i j).contDiffAt
        ((A.transition i j).open_source.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt)]
    refine setIntegral_congr_fun (A.transition i j).open_source.measurableSet fun z hz ↦ ?_
    have hxi : (A.chart j).symm z ∈ (A.chart i).source := by
      rw [A.transition_source_eq] at hz; exact hz.2
    have hth : A.thetaLoc i (A.transition i j z) = A.theta i ((A.chart j).symm z) := by
      rw [A.transition_apply, A.thetaLoc_comp_chart i hxi]
    rw [weightedLocal, weightedLocal, hth,
      Frm.localFun_sectionOfLocal_transition i j u hu hcs hsupp hz,
      Frm.localFun_transition t i j hz, gramTerm, Set.indicator_of_mem hz]
    simp only [smul_eq_mul, real_inner_smul_left, real_inner_smul_right,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hint_term : ∀ i : Fin A.card,
      Integrable (fun z : CoordinateSpace n ↦
        inner ℝ (u z) (Frm.gramTerm i j z (Frm.localFun t j z))) := fun i ↦ by
    have hcont :
        Continuous (fun z ↦ inner ℝ (u z) (Frm.gramTerm i j z (Frm.localFun t j z))) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
      · have hopen := Metric.isOpen_ball.mem_nhds hz
        exact hu.continuous.continuousAt.inner
          (((Frm.contDiffOn_gramTerm i j).contDiffAt hopen).continuousAt.clm_apply
            ((Frm.contDiffOn_localFun t j).contDiffAt hopen).continuousAt)
      · have hnot : z ∉ tsupport u := fun h ↦ hz (hsupp h)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    have hcs_term : HasCompactSupport
        (fun z ↦ inner ℝ (u z) (Frm.gramTerm i j z (Frm.localFun t j z))) :=
      hcs.of_isClosed_subset isClosed_closure <| closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact subset_tsupport u fun h0 ↦ hz (by simp [h0])) isClosed_closure
    exact hcont.integrable_of_hasCompactSupport hcs_term
  simp only [realInner, hterm, gramMatrix, FunLike.coe_sum, Finset.sum_apply,
    inner_sum]
  exact (integral_finsetSum _ fun i _ ↦ hint_term i).symm

/-- Exact local change-of-variables formula for `Frm.complexInner` when the first section is
supported in chart `j`. -/
theorem complexInner_complexSectionOfLocal [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (j : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    (t : ComplexSection I F V) :
    Frm.complexInner (Frm.complexSectionOfLocal j u hu hcs hsupp) t =
      ∫ z : CoordinateSpace n,
        inner ℂ (u z) (Frm.gramMatrixC j z (Frm.localComplex t j z)) := by
  have hint_part : ∀ (v₁ : CoordinateSpace n → EuclideanSpace ℝ (Fin r))
      (hv₁ : ContDiff ℝ ∞ v₁) (hcs₁ : HasCompactSupport v₁)
      (hs₁ : tsupport v₁ ⊆ Metric.ball 0 5) (s₂ : Cₛ^∞⟮I; F, V⟯),
      Integrable (fun z : CoordinateSpace n ↦
        inner ℝ (v₁ z) (Frm.gramMatrix j z (Frm.localFun s₂ j z))) := by
    intro v₁ hv₁ hcs₁ hs₁ s₂
    have hcont :
        Continuous (fun z ↦ inner ℝ (v₁ z) (Frm.gramMatrix j z (Frm.localFun s₂ j z))) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
      · have hopen := Metric.isOpen_ball.mem_nhds hz
        exact hv₁.continuous.continuousAt.inner
          (((Frm.contDiffOn_gramMatrix j).contDiffAt hopen).continuousAt.clm_apply
            ((Frm.contDiffOn_localFun s₂ j).contDiffAt hopen).continuousAt)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hz (hs₁ h))] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    exact hcont.integrable_of_hasCompactSupport <|
      hcs₁.of_isClosed_subset isClosed_closure <| closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact subset_tsupport v₁ fun h0 ↦ hz (by simp [h0])) isClosed_closure
  have hintC : Integrable (fun z : CoordinateSpace n ↦
      inner ℂ (u z) (Frm.gramMatrixC j z (Frm.localComplex t j z))) := by
    have hcont :
        Continuous (fun z ↦ inner ℂ (u z) (Frm.gramMatrixC j z (Frm.localComplex t j z))) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
      · have hopen := Metric.isOpen_ball.mem_nhds hz
        have htC : ContinuousAt (Frm.localComplex t j) z := by
          have hEq : Frm.localComplex t j =
              fun w ↦ ofRealEucl r (Frm.localFun t.re j w) +
                Complex.I • ofRealEucl r (Frm.localFun t.im j w) :=
            funext fun w ↦ mkComplexEucl_eq_add_smul _ _
          rw [hEq]
          exact ((ofRealEucl r).continuous.continuousAt.comp
            ((Frm.contDiffOn_localFun t.re j).contDiffAt hopen).continuousAt).add
            (((ofRealEucl r).continuous.continuousAt.comp
              ((Frm.contDiffOn_localFun t.im j).contDiffAt hopen).continuousAt).const_smul
                Complex.I)
        exact hu.continuous.continuousAt.inner
          (((Frm.contDiffOn_gramMatrixC j).contDiffAt hopen).continuousAt.clm_apply htC)
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hz (hsupp h))] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    exact hcont.integrable_of_hasCompactSupport <|
      hcs.of_isClosed_subset isClosed_closure <| closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact subset_tsupport u fun h0 ↦ hz (by simp [h0])) isClosed_closure
  have hre_u : ContDiff ℝ ∞ (fun z ↦ reEucl r (u z)) := (reEucl r).contDiff.comp hu
  have him_u : ContDiff ℝ ∞ (fun z ↦ imEucl r (u z)) := (imEucl r).contDiff.comp hu
  have hcs_re : HasCompactSupport (fun z ↦ reEucl r (u z)) :=
    hcs.comp_left (map_zero (reEucl r))
  have hcs_im : HasCompactSupport (fun z ↦ imEucl r (u z)) :=
    hcs.comp_left (map_zero (imEucl r))
  have hs_re : tsupport (fun z ↦ reEucl r (u z)) ⊆ Metric.ball 0 5 :=
    (tsupport_comp_subset (map_zero (reEucl r)) u).trans hsupp
  have hs_im : tsupport (fun z ↦ imEucl r (u z)) ⊆ Metric.ball 0 5 :=
    (tsupport_comp_subset (map_zero (imEucl r)) u).trans hsupp
  rw [Frm.complexInner_eq_mk_realInner]
  apply Complex.ext
  · simp only [complexSectionOfLocal, Frm.realInner_sectionOfLocal]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintC,
      ← integral_add (hint_part _ hre_u hcs_re hs_re t.re) (hint_part _ him_u hcs_im hs_im t.im)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, gramMatrixC, localComplex, complexifyCLM_mkComplexEucl]
    conv_rhs => rw [← mkComplexEucl_re_im (u z)]
    rw [inner_mkComplexEucl]
  · simp only [complexSectionOfLocal, Frm.realInner_sectionOfLocal]
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintC,
      ← integral_sub (hint_part _ hre_u hcs_re hs_re t.im) (hint_part _ him_u hcs_im hs_im t.re)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Complex.imCLM_apply, gramMatrixC, localComplex, complexifyCLM_mkComplexEucl]
    conv_rhs => rw [← mkComplexEucl_re_im (u z)]
    rw [inner_mkComplexEucl]

end BundleFraming

end BundleFramingSection

end TauCeti
