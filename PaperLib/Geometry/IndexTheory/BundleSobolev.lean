/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SobolevGluing
public import PaperLib.Geometry.IndexTheory.FormalAdjoint
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Global Sobolev spaces and differential operators on vector bundles

This file constructs the global Hilbert–Sobolev spaces `H^k(M; V)` of a smooth real vector bundle
`V → M` over a closed smooth manifold as the glued closed subspace
`BundleSobolev Frm k := ContinuousLinearMap.ker (1 - gluingProj Frm k)` inside the finite
`ℓ²`-direct sum `ChartSobolev A r k` of chart Bessel-potential spaces `H^k(ℝⁿ; ℂʳ)`.

## Main declarations

* `TauCeti.ChartSobolev`, `TauCeti.gluingProj`, `TauCeti.BundleSobolev`, `TauCeti.BundleL2`:
  global bundle Sobolev Hilbert spaces, with completeness (`completeSpace_bundleSobolev`).
* `TauCeti.toBundleSobolev`, `TauCeti.toBundleL2`, `TauCeti.inner_toBundleL2_eq_complexInner`,
  `TauCeti.denseRange_toBundleSobolev`: isometric embedding of smooth complexified sections into
  `BundleL2` and density in every `BundleSobolev Frm k`.
* `TauCeti.bundleInclusion`, `TauCeti.isCompactOperator_bundleInclusion`,
  `TauCeti.exists_toBundleL2_eq_of_forall_lift`: Rellich compactness and `C^∞` Sobolev embedding.
* `TauCeti.reconstructLocal`, `TauCeti.localDiffSymbolObj`, `TauCeti.bumpTwoLocalDiffSymbolObj`,
  `TauCeti.diffOpSobolev`: Sobolev-bounded differential operators `H^{k+d}(M; V) → H^k(M; W)` and
  the local weak-solution distributional identity
  (`quantizeSobolev_bumpTwoLocalDiffSymbolObj_of_weakEq`).
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Topology Real
open PaperLib.Analysis.Calculus PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace SchwartzMap BesselPotentialSpace

namespace TauCeti

open PaperLib
open PaperLib.Geometry.IndexTheory

private theorem tsupport_bumpTwo_subset (n : ℕ) :
    tsupport (bumpTwo n : CoordinateSpace n → ℝ) ⊆ Metric.closedBall 0 (24 / 10) := by
  rw [(bumpTwo n).tsupport_eq, bumpTwo_rOut]

/-- `bumpTwo n` promoted to a complex Schwartz function. -/
def bumpTwoSchwartz (n : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  bumpSchwartz (bumpTwo n)

/-- Pointwise evaluation of `bumpTwoSchwartz`. -/
@[simp] theorem bumpTwoSchwartz_apply (n : ℕ) (y : CoordinateSpace n) :
    bumpTwoSchwartz n y = (bumpTwo n y : ℂ) :=
  bumpSchwartz_apply (bumpTwo n) y

private theorem toLp_toBesselPotentialSpaceCLM_natZero {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (u : 𝓢(CoordinateSpace n, W)) :
    (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℕ) : ℝ) 2 u).toLp = u.toLp 2 volume := by
  have h : ∀ {s : ℝ}, s = 0 →
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 u).toLp = u.toLp 2 volume := by
    rintro _ rfl
    exact SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero u
  exact h Nat.cast_zero

private theorem toDistr_eq_toLp_natZero {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (u : H^{((0 : ℕ) : ℝ)}(CoordinateSpace n, W)) :
    u.toDistr = (u.toLp : 𝓢'(CoordinateSpace n, W)) := by
  have h : ∀ {s : ℝ}, s = 0 →
      ∀ v : H^{s}(CoordinateSpace n, W), v.toDistr = (v.toLp : 𝓢'(CoordinateSpace n, W)) := by
    rintro _ rfl v
    simp
  exact h Nat.cast_zero u

section BundleSobolevSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n r : ℕ} {A : BallAtlas I M n}

/-- Finite `ℓ²`-direct sum of chart spaces `H^k(ℝⁿ; ℂʳ)` indexed by a ball atlas. -/
abbrev ChartSobolev (A : BallAtlas I M n) (r k : ℕ) : Type _ :=
  PiLp 2 fun _ : Fin A.card ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))

/-- Continuous linear projection from `ChartSobolev A r k` to the `i`-th chart component. -/
def chartProj (A : BallAtlas I M n) (r k : ℕ) (i : Fin A.card) :
    ChartSobolev A r k →L[ℂ] H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp
    (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin A.card ↦
        H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))).toContinuousLinearMap

omit [T2Space M] in
@[simp] theorem chartProj_apply (A : BallAtlas I M n) (r k : ℕ) (i : Fin A.card)
    (u : ChartSobolev A r k) :
    chartProj A r k i u = u.ofLp i := by
  rfl

/-- Continuous linear inclusion of the `i`-th chart component into `ChartSobolev A r k`. -/
def chartSingle (A : BallAtlas I M n) (r k : ℕ) (i : Fin A.card) :
    H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ] ChartSobolev A r k :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin A.card ↦
      H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ
      (fun _ : Fin A.card ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) i)

omit [T2Space M] in
@[simp] theorem chartSingle_apply_ofLp (A : BallAtlas I M n) (r k : ℕ) (i j : Fin A.card)
    (v : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    (chartSingle A r k i v).ofLp j =
      Pi.single (M := fun _ : Fin A.card ↦
        H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) i v j := by
  rfl

/-- Continuous linear equivalence between functions on `Fin A.card` and `ChartSobolev A r k`. -/
def chartOfFun (A : BallAtlas I M n) (r k : ℕ) :
    (∀ _ : Fin A.card, H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) ≃L[ℂ]
      ChartSobolev A r k :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin A.card ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))).symm

omit [T2Space M] in
@[simp] theorem chartOfFun_apply_ofLp (A : BallAtlas I M n) (r k : ℕ)
    (f : ∀ _ : Fin A.card, H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))
    (i : Fin A.card) :
    (chartOfFun A r k f).ofLp i = f i := by
  rfl

omit [T2Space M] in
/-- Coordinate evaluation of `(chartOfFun A r k).toContinuousLinearMap`. -/
theorem chartOfFun_toCLM_apply_ofLp (A : BallAtlas I M n) (r k : ℕ)
    (f : ∀ _ : Fin A.card, H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))
    (i : Fin A.card) :
    ((chartOfFun A r k).toContinuousLinearMap f).ofLp i = f i := by
  rfl

/-- Gluing idempotent `P_k : ChartSobolev A r k →L[ℂ] ChartSobolev A r k` whose `i`-th component is
`∑ j, glueMatrix Frm k i j (u j)`. -/
def gluingProj [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) (k : ℕ) :
    ChartSobolev A r k →L[ℂ] ChartSobolev A r k :=
  (chartOfFun A r k).toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin A.card, (glueMatrix Frm k i j).comp (chartProj A r k j)

@[simp] theorem gluingProj_apply_ofLp [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (u : ChartSobolev A r k) (i : Fin A.card) :
    (gluingProj Frm k u).ofLp i = ∑ j : Fin A.card, glueMatrix Frm k i j (u.ofLp j) := by
  simp [gluingProj]

/-- The gluing operator `gluingProj Frm k` is idempotent. -/
theorem gluingProj_comp_self [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (u : ChartSobolev A r k) :
    gluingProj Frm k (gluingProj Frm k u) = gluingProj Frm k u := by
  apply PiLp.ext
  intro i
  simp only [gluingProj_apply_ofLp, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact sum_glueMatrix_glueMatrix Frm k i l (u.ofLp l)

/-- Multiplication by `bumpTwoSchwartz` fixes every chart component in the image of `gluingProj`. -/
theorem smulLeftCLM_bumpTwo_gluingProj [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (u : ChartSobolev A r k) (i : Fin A.card) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n) ((gluingProj Frm k u).ofLp i) =
      (gluingProj Frm k u).ofLp i := by
  rw [gluingProj_apply_ofLp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact smulLeftCLM_bump_glueMatrix Frm k i j (bumpTwo n)
    (by rw [bumpTwo_rIn]; norm_num) (u.ofLp j)

/-- Closed `ℂ`-submodule of `ChartSobolev A r k` consisting of glued tuples (`gluingProj u = u`). -/
def bundleSobolevSubmodule [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) (k : ℕ) :
    Submodule ℂ (ChartSobolev A r k) :=
  LinearMap.ker (ContinuousLinearMap.id ℂ (ChartSobolev A r k) - gluingProj Frm k).toLinearMap

/-- Membership in `bundleSobolevSubmodule` is equivalent to being fixed by `gluingProj`. -/
theorem mem_bundleSobolevSubmodule_iff [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) {u : ChartSobolev A r k} :
    u ∈ bundleSobolevSubmodule Frm k ↔ gluingProj Frm k u = u := by
  simp only [bundleSobolevSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  exact eq_comm

/-- `bundleSobolevSubmodule Frm k` is a closed subspace of `ChartSobolev A r k`. -/
theorem isClosed_bundleSobolevSubmodule [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) :
    IsClosed (bundleSobolevSubmodule Frm k : Set (ChartSobolev A r k)) :=
  (ContinuousLinearMap.id ℂ (ChartSobolev A r k) - gluingProj Frm k).isClosed_ker

/-- Global bundle Sobolev space `H^k(M; V)`. -/
abbrev BundleSobolev [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) (k : ℕ) :
    Type _ :=
  bundleSobolevSubmodule Frm k

/-- Global bundle `L²` Hilbert space `L²(M; V) = H⁰(M; V)`. -/
abbrev BundleL2 [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) : Type _ :=
  BundleSobolev Frm 0

/-- Completeness of the global bundle Sobolev space `BundleSobolev Frm k` as a closed subspace of
`ChartSobolev A r k`. -/
instance completeSpace_bundleSobolev [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) : CompleteSpace (BundleSobolev Frm k) :=
  (isClosed_bundleSobolevSubmodule Frm k).completeSpace_coe

/-- Every element of `BundleSobolev Frm k` is fixed by `gluingProj Frm k`. -/
theorem gluingProj_eq_self_of_mem [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (u : BundleSobolev Frm k) :
    gluingProj Frm k u.1 = u.1 :=
  (mem_bundleSobolevSubmodule_iff Frm k).1 u.2

/-- Multiplication by `bumpTwoSchwartz` fixes every chart component of an element of
`BundleSobolev Frm k`. -/
theorem smulLeftCLM_bumpTwo_of_mem [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (u : BundleSobolev Frm k) (i : Fin A.card) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n) (u.1.ofLp i) = u.1.ofLp i := by
  rw [← gluingProj_eq_self_of_mem Frm k u]
  exact smulLeftCLM_bumpTwo_gluingProj Frm k u.1 i

/-- Continuous linear projection from `ChartSobolev A r k` onto `BundleSobolev Frm k`. -/
def gluingProjToBundle [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) (k : ℕ) :
    ChartSobolev A r k →L[ℂ] BundleSobolev Frm k :=
  (gluingProj Frm k).codRestrict (bundleSobolevSubmodule Frm k) fun u ↦ by
    rw [mem_bundleSobolevSubmodule_iff]
    exact gluingProj_comp_self Frm k u

@[simp] theorem gluingProjToBundle_coe [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (u : ChartSobolev A r k) :
    (gluingProjToBundle Frm k u).1 = gluingProj Frm k u := by
  rfl

@[simp] theorem gluingProjToBundle_of_mem [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (u : BundleSobolev Frm k) :
    gluingProjToBundle Frm k u.1 = u :=
  Subtype.ext (gluingProj_eq_self_of_mem Frm k u)

/-! ### Smooth section embedding, inner product, and density -/

/-- Canonical embedding of smooth complexified sections into `BundleSobolev Frm k`. -/
def toBundleSobolev [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) (k : ℕ) :
    ComplexSection I F V →ₗ[ℂ] BundleSobolev Frm k where
  toFun s :=
    ⟨WithLp.toLp 2 fun i ↦
        SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s i),
      by
        rw [mem_bundleSobolevSubmodule_iff]
        apply PiLp.ext
        intro i
        simpa [gluingProj_apply_ofLp] using sum_glueMatrix_weightedComplex Frm k i s⟩
  map_add' s t := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz (s + t) i) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s i) +
        SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz t i)
    rw [← map_add]
    congr 1
    ext1 y
    simp [Frm.weightedComplex_add]
  map_smul' c s := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz (c • s) i) =
      c • SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s i)
    rw [← map_smul]
    congr 1
    ext1 y
    simp [Frm.weightedComplex_smul]

/-- Canonical embedding of smooth complexified sections into `BundleL2 Frm`. -/
abbrev toBundleL2 [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) :
    ComplexSection I F V →ₗ[ℂ] BundleL2 Frm :=
  toBundleSobolev Frm 0

@[simp] theorem toBundleSobolev_coe_ofLp [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (s : ComplexSection I F V) (i : Fin A.card) :
    (toBundleSobolev Frm k s).1.ofLp i =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s i) := by
  rfl

/-- On smooth sections, the `BundleL2` Hilbert inner product equals `Frm.complexInner`. -/
theorem inner_toBundleL2_eq_complexInner [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (s t : ComplexSection I F V) :
    inner ℂ (toBundleL2 Frm s) (toBundleL2 Frm t) = Frm.complexInner s t := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Frm.complexInner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [toBundleSobolev_coe_ofLp, ← BesselPotentialSpace.inner_toLp_toLp, L2.inner_def,
    toLp_toBesselPotentialSpaceCLM_natZero]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (Frm.weightedComplexSchwartz s i) 2 volume,
    SchwartzMap.coeFn_toLp (Frm.weightedComplexSchwartz t i) 2 volume] with y hs ht
  rw [hs, ht, Frm.weightedComplexSchwartz_apply, Frm.weightedComplexSchwartz_apply]

/-- The embedding of smooth complexified sections into `BundleL2 Frm` is injective. -/
theorem toBundleL2_injective [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) :
    Function.Injective (toBundleL2 Frm) := by
  intro s t hst
  have hsub : toBundleL2 Frm (s - t) = 0 := by rw [map_sub, hst, sub_self]
  have h0 : Frm.complexInner (s - t) (s - t) = 0 := by
    rw [← inner_toBundleL2_eq_complexInner, hsub, inner_zero_left]
  exact sub_eq_zero.1 ((Frm.complexInner_self_eq_zero_iff (s - t)).1 h0)

/-- Smooth complexified sections are dense in `BundleSobolev Frm k` for every `k : ℕ`. -/
theorem denseRange_toBundleSobolev [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) : DenseRange (toBundleSobolev Frm k) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont : Continuous (gluingProjToBundle Frm k) := (gluingProjToBundle Frm k).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hε
  have hcard : 0 < ((A.card + 1 : ℕ) : ℝ) := by positivity
  set η : ℝ := δ / Real.sqrt ((A.card + 1 : ℕ) : ℝ)
  have hη : 0 < η := div_pos hδ (Real.sqrt_pos.2 hcard)
  have happrox : ∀ j : Fin A.card, ∃ ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)),
      dist (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 ψ) (u.1.ofLp j) < η := fun j ↦ by
    have hd := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n)
      (F := EuclideanSpace ℂ (Fin r)) (k : ℝ) (p := 2) ENNReal.ofNat_ne_top (u.1.ofLp j)
    obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.1 hd η hη
    exact ⟨ψ, by rwa [dist_comm]⟩
  choose ψ hψ using happrox
  set v : ChartSobolev A r k :=
    WithLp.toLp 2 fun j ↦ SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (ψ j)
  have hv_dist : dist v u.1 < δ := by
    rw [dist_eq_norm]
    have hsq : ‖v - u.1‖ ^ 2 < δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ j : Fin A.card, ‖(v - u.1).ofLp j‖ ^ 2 ≤ η ^ 2 := fun j ↦ by
        have hlt : ‖(v - u.1).ofLp j‖ < η := by
          simpa [v, dist_eq_norm] using hψ j
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      calc ∑ j : Fin A.card, ‖(v - u.1).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin A.card, η ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (A.card : ℝ) * η ^ 2 := by simp
        _ < ((A.card + 1 : ℕ) : ℝ) * η ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hη)
            push_cast
            linarith
        _ = δ ^ 2 := by
            dsimp only [η]
            rw [div_pow, Real.sq_sqrt hcard.le]
            field_simp
    have hlt_sq : ‖v - u.1‖ < δ := by
      nlinarith [norm_nonneg (v - u.1), hδ]
    exact hlt_sq
  obtain ⟨s, hs⟩ := weightedComplex_sum_complexSectionOfLocal Frm
    (fun j ↦ (ψ j : CoordinateSpace n → EuclideanSpace ℂ (Fin r)))
    (fun j ↦ (ψ j).smooth ⊤)
  have hs_eq : toBundleSobolev Frm k s = gluingProjToBundle Frm k v := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp only [toBundleSobolev_coe_ofLp, gluingProjToBundle_coe, gluingProj_apply_ofLp, v,
      glueMatrix_toBesselPotentialSpaceCLM, ← map_sum]
    congr 1
    ext1 y
    rw [Frm.weightedComplexSchwartz_apply, hs i y, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transSchwartz_apply]
  refine ⟨toBundleSobolev Frm k s, ⟨s, rfl⟩, ?_⟩
  rw [dist_comm, hs_eq, ← gluingProjToBundle_of_mem Frm k u]
  exact hball hv_dist

/-- Continuous linear maps from `BundleSobolev Frm k` agree if they agree on smooth sections. -/
theorem bundleSobolev_clm_ext [ContMDiffVectorBundle ∞ F V I] {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (Frm : BundleFraming A F V r) (k : ℕ)
    {T₁ T₂ : BundleSobolev Frm k →L[ℂ] G'}
    (h : ∀ s : ComplexSection I F V, T₁ (toBundleSobolev Frm k s) = T₂ (toBundleSobolev Frm k s)) :
    T₁ = T₂ := by
  ext u
  have hdense := denseRange_toBundleSobolev Frm k
  exact congrFun (T₁.continuous.ext_on hdense T₂.continuous fun _ ⟨s, hs⟩ ↦ hs ▸ h s) u

/-! ### Sobolev inclusions, Rellich compactness, and `C^∞` Sobolev embedding -/

/-- Continuous inclusion `BundleSobolev Frm k₂ →L[ℂ] BundleSobolev Frm k₁` for `k₁ ≤ k₂`. -/
def bundleInclusion [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    BundleSobolev Frm k₂ →L[ℂ] BundleSobolev Frm k₁ :=
  (((chartOfFun A r k₁).toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        (BesselPotentialSpace.inclusion (Nat.cast_le.2 hk)).comp (chartProj A r k₂ i))).comp
    (bundleSobolevSubmodule Frm k₂).subtypeL).codRestrict (bundleSobolevSubmodule Frm k₁) fun u ↦ by
    rw [mem_bundleSobolevSubmodule_iff]
    apply PiLp.ext
    intro i
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      chartOfFun_toCLM_apply_ofLp, ContinuousLinearMap.pi_apply, chartProj_apply,
      gluingProj_apply_ofLp]
    have hmem := gluingProj_eq_self_of_mem Frm k₂ u
    have hi : (gluingProj Frm k₂ u.1).ofLp i = u.1.ofLp i := congrArg (fun v ↦ v.ofLp i) hmem
    rw [← hi, gluingProj_apply_ofLp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (inclusion_glueMatrix Frm hk i j (u.1.ofLp j)).symm

@[simp] theorem bundleInclusion_coe_ofLp [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (u : BundleSobolev Frm k₂) (i : Fin A.card) :
    (bundleInclusion Frm hk u).1.ofLp i =
      BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) (u.1.ofLp i) := by
  rfl

@[simp] theorem bundleInclusion_toBundleSobolev [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (s : ComplexSection I F V) :
    bundleInclusion Frm hk (toBundleSobolev Frm k₂ s) = toBundleSobolev Frm k₁ s := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]

/-- Functoriality of Sobolev inclusions `bundleInclusion Frm h₁₂ ∘ bundleInclusion Frm h₂₃`. -/
theorem bundleInclusion_comp [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    {k₁ k₂ k₃ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃) (u : BundleSobolev Frm k₃) :
    bundleInclusion Frm h₁₂ (bundleInclusion Frm h₂₃ u) =
      bundleInclusion Frm (h₁₂.trans h₂₃) u := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp [BesselPotentialSpace.inclusion_inclusion]

/-- Every Sobolev inclusion `bundleInclusion Frm hk` is injective. -/
theorem bundleInclusion_injective [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : Function.Injective (bundleInclusion Frm hk) := by
  intro u v huv
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply BesselPotentialSpace.ext
  have hi : (bundleInclusion Frm hk u).1.ofLp i = (bundleInclusion Frm hk v).1.ofLp i :=
    congrArg (fun w ↦ w.1.ofLp i) huv
  have h1 := congrArg BesselPotentialSpace.toDistr hi
  simpa only [bundleInclusion_coe_ofLp, BesselPotentialSpace.toDistr_inclusion] using h1

/-- The embedding of smooth complexified sections into `BundleSobolev Frm k` is injective. -/
theorem toBundleSobolev_injective [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) : Function.Injective (toBundleSobolev Frm k) := by
  intro s t hst
  apply toBundleL2_injective Frm
  have h0 := congrArg (bundleInclusion Frm (Nat.zero_le k)) hst
  simpa only [bundleInclusion_toBundleSobolev] using h0

/-- The Sobolev inclusion `bundleInclusion Frm hk` is norm-nonincreasing. -/
theorem norm_bundleInclusion_apply_le [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : BundleSobolev Frm k₂) :
    ‖bundleInclusion Frm hk u‖ ≤ ‖u‖ := by
  have hsq : ‖bundleInclusion Frm hk u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    change ‖(bundleInclusion Frm hk u).1‖ ^ 2 ≤ ‖u.1‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (BesselPotentialSpace.norm_inclusion_apply_le _ _) 2
  nlinarith [norm_nonneg (bundleInclusion Frm hk u), norm_nonneg u]

/-- **Rellich compactness theorem on vector bundles.** For `k₁ < k₂`, the Sobolev embedding
`BundleSobolev Frm k₂ →L[ℂ] BundleSobolev Frm k₁` is a compact operator. -/
theorem isCompactOperator_bundleInclusion [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    IsCompactOperator (bundleInclusion Frm hk.le) := by
  set T : ChartSobolev A r k₂ →L[ℂ] ChartSobolev A r k₁ :=
    ∑ i : Fin A.card,
      (chartSingle A r k₁ i).comp
        (((BesselPotentialSpace.inclusion (Nat.cast_le.2 hk.le)).comp
          (BesselPotentialSpace.smulLeftCLM (k₂ : ℝ) (bumpTwoSchwartz n))).comp
          (chartProj A r k₂ i))
  have hT_comp : IsCompactOperator T := by
    refine Finset.sum_induction _
      (fun L : ChartSobolev A r k₂ →L[ℂ] ChartSobolev A r k₁ ↦ IsCompactOperator L)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) isCompactOperator_zero fun i _ ↦ ?_
    have hcomp_i : IsCompactOperator
        ((BesselPotentialSpace.inclusion (Nat.cast_le.2 hk.le)).comp
          (BesselPotentialSpace.smulLeftCLM (k₂ : ℝ) (bumpTwoSchwartz n)) :
            H^{(k₂ : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ]
              H^{(k₁ : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :=
      BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM (bumpTwoSchwartz n)
        (Nat.cast_lt.2 hk)
    exact (hcomp_i.comp_clm (chartProj A r k₂ i)).clm_comp (chartSingle A r k₁ i)
  have hfac : bundleInclusion Frm hk.le =
      (gluingProjToBundle Frm k₁).comp (T.comp (bundleSobolevSubmodule Frm k₂).subtypeL) := by
    ext u : 1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← gluingProjToBundle_of_mem Frm k₁ (bundleInclusion Frm hk.le u)]
    congr 1
    apply PiLp.ext
    intro j
    have hsum : (T u.1).ofLp j =
        ∑ i : Fin A.card, Pi.single (M := fun _ : Fin A.card ↦
            H^{(k₁ : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) i
          (BesselPotentialSpace.inclusion (Nat.cast_le.2 hk.le)
            (BesselPotentialSpace.smulLeftCLM (k₂ : ℝ) (bumpTwoSchwartz n) (u.1.ofLp i))) j := by
      simp [T]
    rw [Submodule.coe_subtypeL, Submodule.coe_subtype, hsum,
      Finset.sum_pi_single j _ Finset.univ,
      ite_eq_left_iff.2 (fun h ↦ absurd (Finset.mem_univ j) h),
      smulLeftCLM_bumpTwo_of_mem Frm k₂ u j, bundleInclusion_coe_ofLp]
  rw [hfac]
  exact (hT_comp.comp_clm (bundleSobolevSubmodule Frm k₂).subtypeL).clm_comp
    (gluingProjToBundle Frm k₁)

/-- **Global `C^∞` Sobolev embedding on vector bundles.** An element of `BundleL2 Frm` that lifts to
`BundleSobolev Frm k` for every `k : ℕ` lies in the image of smooth complexified sections. -/
theorem exists_toBundleL2_eq_of_forall_lift [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (u : BundleL2 Frm)
    (hreg : ∀ k : ℕ, ∃ v : BundleSobolev Frm k, bundleInclusion Frm (Nat.zero_le k) v = u) :
    ∃ s : ComplexSection I F V, toBundleL2 Frm s = u := by
  have hex_chart : ∀ (j : Fin A.card) (m : ℕ),
      ∃ g : CoordinateSpace n → EuclideanSpace ℂ (Fin r),
        ContDiff ℝ m g ∧ (u.1.ofLp j).toLp =ᵐ[volume] g := fun j m ↦ by
    set k : ℕ := n + m + 1
    obtain ⟨v, hv⟩ := hreg k
    have hmem : ((u.1.ofLp j).toLp : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin r))).MemSobolev
        (k : ℝ) 2 := by
      have h0 : ((u.1.ofLp j).toLp : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) =
          (u.1.ofLp j).toDistr := (toDistr_eq_toLp_natZero (u.1.ofLp j)).symm
      have hvj : (v.1.ofLp j).toDistr = (u.1.ofLp j).toDistr := by
        have h1 := congrArg (fun w ↦ (w.1.ofLp j).toDistr) hv
        simpa [bundleInclusion_coe_ofLp, BesselPotentialSpace.toDistr_inclusion] using h1
      rw [h0, ← hvj]
      exact (v.1.ofLp j).memSobolev_toDistr
    have hdim : (Module.finrank ℝ (CoordinateSpace n) : ℝ) + 2 * (m : ℝ) < 2 * (k : ℝ) := by
      simp only [finrank_euclideanSpace_fin, k]
      push_cast
      linarith
    exact hmem.exists_contDiff_ae_eq hdim
  choose g0 hg0_cd hg0_ae using fun j ↦ hex_chart j 0
  have hg0_smooth : ∀ j : Fin A.card, ContDiff ℝ ∞ (g0 j) := fun j ↦ by
    rw [contDiff_infty]
    intro m
    obtain ⟨gm, hgm_cd, hgm_ae⟩ := hex_chart j m
    have heq_ae : g0 j =ᵐ[volume] gm := (hg0_ae j).symm.trans hgm_ae
    have heq : g0 j = gm :=
      ((hg0_cd j).continuous.ae_eq_iff_eq volume hgm_cd.continuous).1 heq_ae
    rwa [heq]
  obtain ⟨s, hs⟩ := weightedComplex_sum_complexSectionOfLocal Frm g0 hg0_smooth
  refine ⟨s, ?_⟩
  have hcut_eq : ∀ j : Fin A.card, ∃ ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)),
      (∀ y, ψ y = (bumpTwo n y : ℂ) • g0 j y) ∧
      SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℕ) : ℝ) 2 ψ = u.1.ofLp j := fun j ↦ by
    have hcd : ContDiff ℝ ∞ (fun y ↦ (bumpTwo n y : ℂ) • g0 j y) :=
      (Complex.ofRealCLM.contDiff.comp (bumpTwo n).contDiff).smul (hg0_smooth j)
    have hcs : HasCompactSupport (fun y ↦ (bumpTwo n y : ℂ) • g0 j y) :=
      (bumpTwo n).hasCompactSupport.of_isClosed_subset isClosed_closure
        (closure_minimal (fun y hy ↦ by
          rw [Function.mem_support] at hy
          exact subset_tsupport _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul hy)))
          isClosed_closure)
    set ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) := hcs.toSchwartzMap hcd
    have hψ_ap : ∀ y, ψ y = (bumpTwo n y : ℂ) • g0 j y := fun y ↦
      HasCompactSupport.toSchwartzMap_toFun _ _ y
    refine ⟨ψ, hψ_ap, ?_⟩
    apply BesselPotentialSpace.ext
    rw [← smulLeftCLM_bumpTwo_of_mem Frm 0 u j, BesselPotentialSpace.toDistr_smulLeftCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, toDistr_eq_toLp_natZero (u.1.ofLp j)]
    ext1 φ
    simp only [SchwartzMap.toTemperedDistributionCLM_apply_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.smulLeftCLM_apply_apply (bumpTwoSchwartz n).hasTemperateGrowth]
    refine integral_congr_ae ?_
    filter_upwards [hg0_ae j] with y hy
    rw [hψ_ap y, hy, bumpTwoSchwartz_apply, smul_eq_mul, smul_smul, mul_comm]
  choose ψ hψ_ap hψ_eq using hcut_eq
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hu_i := congrArg (fun w ↦ w.ofLp i) (gluingProj_eq_self_of_mem Frm 0 u)
  rw [← hu_i, gluingProj_apply_ofLp, toBundleSobolev_coe_ofLp]
  simp_rw [← hψ_eq, glueMatrix_toBesselPotentialSpaceCLM, ← map_sum]
  congr 1
  ext1 y
  rw [Frm.weightedComplexSchwartz_apply, hs i y, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transSchwartz_apply, show (ψ j : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) =
    fun z ↦ (bumpTwo n z : ℂ) • g0 j z from funext (hψ_ap j),
    transSchwartzFun_bump_smul Frm i j _ (bumpTwo n) (by rw [bumpTwo_rIn]; norm_num)]

/-! ### Local chart reconstruction and differential symbols -/

omit [T2Space M] in
private theorem tsupport_bumpThree_subset_target (A : BallAtlas I M n) (i : Fin A.card) :
    tsupport (bumpThree n : CoordinateSpace n → ℝ) ⊆ (A.chart i).target := by
  rw [(bumpThree n).tsupport_eq, bumpThree_rOut, A.target_eq i]
  exact Metric.closedBall_subset_ball (by norm_num)

/-- Unweighted gluing matrix operator `U_{ij}` on `H^k` with spatial weight `bumpThree n`. -/
def unweightedGlueMatrix [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (i j : Fin A.card) :
    H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  transitionMatrix Frm k i j (bumpThree n) (bumpThree n).contDiff
    (bumpThree n).hasCompactSupport (tsupport_bumpThree_subset_target A i)

omit [T2Space M] in
/-- Smooth `bumpThree n • localComplex s i` packaged as a Schwartz function. -/
def bumpThreeLocalComplexSchwartz [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (s : ComplexSection I F V) (i : Fin A.card) :
    𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  weightLocalComplexSchwartz Frm i (bumpThree n) (bumpThree n).contDiff
    (bumpThree n).hasCompactSupport (tsupport_bumpThree_subset_target A i) s

omit [T2Space M] in
/-- Pointwise evaluation of `bumpThreeLocalComplexSchwartz`. -/
@[simp] theorem bumpThreeLocalComplexSchwartz_apply [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (s : ComplexSection I F V) (i : Fin A.card)
    (y : CoordinateSpace n) :
    bumpThreeLocalComplexSchwartz Frm s i y =
      (bumpThree n y : ℂ) • Frm.localComplex s i y :=
  weightLocalComplexSchwartz_apply Frm i (bumpThree n) (bumpThree n).contDiff
    (bumpThree n).hasCompactSupport (tsupport_bumpThree_subset_target A i) s y

/-- Unweighted local chart reconstruction `u ↦ ∑ j, U_{ij} u_j` supported inside `ball 0 4`. -/
def reconstructLocal [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (i : Fin A.card) :
    BundleSobolev Frm k →L[ℂ] H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  (∑ j : Fin A.card, (unweightedGlueMatrix Frm k i j).comp (chartProj A r k j)).comp
    (bundleSobolevSubmodule Frm k).subtypeL

@[simp] theorem reconstructLocal_apply [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i : Fin A.card) (u : BundleSobolev Frm k) :
    reconstructLocal Frm k i u = ∑ j : Fin A.card, unweightedGlueMatrix Frm k i j (u.1.ofLp j) := by
  simp [reconstructLocal]

/-- Multiplying the reconstructed local chart representative by `thetaLocSchwartz A i` recovers the
`i`-th chart component of `u`. -/
theorem smulLeftCLM_thetaLoc_reconstructLocal [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i : Fin A.card) (u : BundleSobolev Frm k) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (thetaLocSchwartz A i) (reconstructLocal Frm k i u) =
      u.1.ofLp i := by
  rw [reconstructLocal_apply, map_sum]
  have hsum : ∑ j : Fin A.card,
      BesselPotentialSpace.smulLeftCLM (k : ℝ) (thetaLocSchwartz A i)
        (unweightedGlueMatrix Frm k i j (u.1.ofLp j)) =
      ∑ j : Fin A.card, glueMatrix Frm k i j (u.1.ofLp j) :=
    Finset.sum_congr rfl fun j _ ↦
      smulLeftCLM_thetaLoc_transitionMatrix Frm k i j (bumpThree n) (bumpThree n).contDiff
        (bumpThree n).hasCompactSupport (tsupport_bumpThree_subset_target A i)
        (fun y ↦ mul_eq_of_tsupport_subset_bump (bumpThree n) (g := A.thetaLoc i)
          ((A.tsupport_thetaLoc_subset i).trans <|
            Metric.closedBall_subset_closedBall (by rw [bumpThree_rIn]; norm_num)) y)
        (u.1.ofLp j)
  rw [hsum, ← gluingProj_apply_ofLp, gluingProj_eq_self_of_mem Frm k u]

/-- On a smooth section `s`, `reconstructLocal` equals the `bumpThree`-cut-off local Schwartz
representation in chart `i`. -/
theorem reconstructLocal_toBundleSobolev [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i : Fin A.card) (s : ComplexSection I F V) :
    reconstructLocal Frm k i (toBundleSobolev Frm k s) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (bumpThreeLocalComplexSchwartz Frm s i) := by
  rw [reconstructLocal_apply]
  exact sum_transitionMatrix_weightedComplex Frm k i (bumpThree n) (bumpThree n).contDiff
    (bumpThree n).hasCompactSupport (tsupport_bumpThree_subset_target A i) s

/-- Local reconstruction commutes with Sobolev inclusions. -/
theorem inclusion_reconstructLocal [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin A.card) (u : BundleSobolev Frm k₂) :
    BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) (reconstructLocal Frm k₂ i u) =
      reconstructLocal Frm k₁ i (bundleInclusion Frm hk u) := by
  rw [reconstructLocal_apply, reconstructLocal_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact inclusion_transitionMatrix Frm hk i j (bumpThree n) (bumpThree n).contDiff
    (bumpThree n).hasCompactSupport (tsupport_bumpThree_subset_target A i) (u.1.ofLp j)

/-- Frequency monomial symbol `∏_{j} ξ_{w_j}` of order `w.length` on `ℝⁿ`. -/
def wordFreqSymbol (n r : ℕ) : (w : List (Fin n)) →
    Symbol n (EuclideanSpace ℂ (Fin r)) (EuclideanSpace ℂ (Fin r)) (w.length : ℝ)
  | [] =>
    Symbol.inclusion (by simp) (Symbol.const (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin r))))
  | a :: w =>
    Symbol.inclusion (by simp; ring_nf; exact le_rfl)
      (Symbol.comp (Symbol.ofInner (V := EuclideanSpace ℂ (Fin r)) (EuclideanSpace.single a 1))
        (wordFreqSymbol n r w))

@[simp] theorem coefficient_wordFreqSymbol (n r : ℕ) (w : List (Fin n))
    (y ξ : CoordinateSpace n) :
    (wordFreqSymbol n r w).coefficient (y, ξ) =
      ((w.map fun a ↦ (ξ a : ℂ)).prod) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin r)) := by
  induction w with
  | nil => simp [wordFreqSymbol]
  | cons a w ih =>
    simp only [wordFreqSymbol, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      Symbol.coefficient_ofInner, ih, List.map_cons, List.prod_cons,
      EuclideanSpace.inner_single_right, one_mul, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, smul_smul, starRingEnd_apply, star_trivial, mul_comm]

/-- Monomial symbol `(i ξ)^α • c(y)` of order `d` for `|α| = k ≤ d`. -/
def monomialDiffSymbol {n rV rW d k : ℕ} (hk : k ≤ d) (α : Fin n → ℕ)
    (hα : ∑ a, α a = k)
    (c : CoordinateSpace n → EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ContDiff ℝ ∞ c) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  (Complex.I ^ k) •
    Symbol.inclusion (by rw [zero_add, length_multiIndexWord, hα]; exact Nat.cast_le.2 hk)
      (Symbol.comp (Symbol.ofSpatial c hc) (wordFreqSymbol n rV (multiIndexWord α)))

@[simp] theorem coefficient_monomialDiffSymbol {n rV rW d k : ℕ} (hk : k ≤ d) (α : Fin n → ℕ)
    (hα : ∑ a, α a = k)
    (c : CoordinateSpace n → EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW))
    (hc : ContDiff ℝ ∞ c) (y ξ : CoordinateSpace n) :
    (monomialDiffSymbol hk α hα c hc).coefficient (y, ξ) =
      (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • c y := by
  simp only [monomialDiffSymbol, Symbol.coefficient_smul, Pi.smul_apply,
    Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_ofSpatial,
    coefficient_wordFreqSymbol, list_prod_map_multiIndexWord, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, smul_smul]

end BundleSobolevSpace

section DiffOpSobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {n rV rW : ℕ} {A : BallAtlas I M n}

/-- Local differential operator symbol of `D` in chart `i` packaged as a `Symbol` of order `d`. -/
def localDiffSymbolObj [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  ∑ k ∈ (Finset.range (d + 1)).attach,
    ∑ α ∈ (Finset.piAntidiag Finset.univ k.1).attach,
      monomialDiffSymbol (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2)) α.1
        ((Finset.mem_piAntidiag.1 α.2).1)
        (localMatC FrmV FrmW D i α.1) (contDiff_localMatC FrmV FrmW D i α.1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem coefficient_localDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (p : CoordinateSpace n × CoordinateSpace n) :
    (localDiffSymbolObj FrmV FrmW D i).coefficient p = localDiffSymbol FrmV FrmW D i p := by
  rcases p with ⟨y, ξ⟩
  rw [localDiffSymbol_apply, localDiffSymbolObj]
  simp only [Symbol.coefficient_sum, Finset.sum_apply, coefficient_monomialDiffSymbol]
  rw [Finset.sum_attach (Finset.range (d + 1)) (fun k ↦
    ∑ α ∈ (Finset.piAntidiag Finset.univ k).attach,
      (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α.1 a)) • localMatC FrmV FrmW D i α.1 y)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_attach (Finset.piAntidiag Finset.univ k) (fun α ↦
    (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • localMatC FrmV FrmW D i α y)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The local differential symbol `localDiffSymbolObj FrmV FrmW D i` has compact spatial support. -/
theorem hasCompactSpatialSupport_localDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    (localDiffSymbolObj FrmV FrmW D i).HasCompactSpatialSupport := by
  rw [Symbol.hasCompactSpatialSupport_iff]
  refine ⟨Metric.closedBall (0 : CoordinateSpace n) (48 / 10), isCompact_closedBall _ _,
    fun y hy ξ ↦ ?_⟩
  rw [coefficient_localDiffSymbolObj, localDiffSymbol_apply]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  have h0 : localMatC FrmV FrmW D i α y = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦
      hy (Metric.closedBall_subset_closedBall (by norm_num)
        (tsupport_localMatC_subset FrmV FrmW D i α ht))
  rw [h0, smul_zero]

/-- Spatial cutoff of `localDiffSymbolObj` by a smooth real function `w`. -/
def weightedLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (w : CoordinateSpace n → ℝ) (hw : ContDiff ℝ ∞ w) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  Symbol.inclusion (by rw [zero_add]) <|
    Symbol.comp
      (Symbol.ofSpatial
        (fun y ↦ (w y : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rW)))
        ((Complex.ofRealCLM.contDiff.comp hw).smul contDiff_const))
      (localDiffSymbolObj FrmV FrmW D i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem coefficient_weightedLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (w : CoordinateSpace n → ℝ) (hw : ContDiff ℝ ∞ w)
    (y ξ : CoordinateSpace n) :
    (weightedLocalDiffSymbolObj FrmV FrmW D i w hw).coefficient (y, ξ) =
      (w y : ℂ) • localDiffSymbol FrmV FrmW D i (y, ξ) := by
  simp [weightedLocalDiffSymbolObj]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Compactness of spatial support for `weightedLocalDiffSymbolObj` when `w` has compact support. -/
theorem hasCompactSpatialSupport_weightedLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) {w : CoordinateSpace n → ℝ} (hw : ContDiff ℝ ∞ w) (hcs : HasCompactSupport w) :
    (weightedLocalDiffSymbolObj FrmV FrmW D i w hw).HasCompactSpatialSupport := by
  rw [Symbol.hasCompactSpatialSupport_iff]
  refine ⟨tsupport w, hcs, fun y hy ξ ↦ ?_⟩
  rw [coefficient_weightedLocalDiffSymbolObj, image_eq_zero_of_notMem_tsupport hy,
    Complex.ofReal_zero, zero_smul]

/-- `bumpTwo`-localized differential symbol `bumpTwo(y) • localDiffSymbol D i (y, ξ)`. -/
def bumpTwoLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  weightedLocalDiffSymbolObj FrmV FrmW D i (bumpTwo n) (bumpTwo n).contDiff

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem coefficient_bumpTwoLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) :
    (bumpTwoLocalDiffSymbolObj FrmV FrmW D i).coefficient (y, ξ) =
      (bumpTwo n y : ℂ) • localDiffSymbol FrmV FrmW D i (y, ξ) :=
  coefficient_weightedLocalDiffSymbolObj FrmV FrmW D i (bumpTwo n) (bumpTwo n).contDiff y ξ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The `bumpTwo`-localized differential symbol has compact spatial support. -/
theorem hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    (bumpTwoLocalDiffSymbolObj FrmV FrmW D i).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_weightedLocalDiffSymbolObj FrmV FrmW D i (bumpTwo n).contDiff
    (bumpTwo n).hasCompactSupport

/-- `thetaLoc`-localized differential symbol `θ_i(y) • localDiffSymbol D i (y, ξ)`. -/
def thetaLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    Symbol n (EuclideanSpace ℂ (Fin rV)) (EuclideanSpace ℂ (Fin rW)) (d : ℝ) :=
  weightedLocalDiffSymbolObj FrmV FrmW D i (A.thetaLoc i) (A.contDiff_thetaLoc i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The `thetaLoc`-localized differential symbol has compact spatial support. -/
theorem hasCompactSpatialSupport_thetaLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    (thetaLocalDiffSymbolObj FrmV FrmW D i).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_weightedLocalDiffSymbolObj FrmV FrmW D i (A.contDiff_thetaLoc i)
    (A.hasCompactSupport_thetaLoc i)

private theorem quantizeSchwartzValue_weightedLocalDiffSymbolObj [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) {w : CoordinateSpace n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw_supp : tsupport w ⊆ Metric.ball (0 : CoordinateSpace n) (31 / 10))
    (s : ComplexSection I F V) (y : CoordinateSpace n) :
    quantizeSchwartzValue (weightedLocalDiffSymbolObj FrmV FrmW D i w hw).coefficient
        (bumpThreeLocalComplexSchwartz FrmV s i) y =
      (w y : ℂ) • FrmW.localComplex (complexifyLinearMap D.1 s) i y := by
  have hfac : quantizeSchwartzValue (weightedLocalDiffSymbolObj FrmV FrmW D i w hw).coefficient
      (bumpThreeLocalComplexSchwartz FrmV s i) y =
      (w y : ℂ) • quantizeSchwartzValue (localDiffSymbol FrmV FrmW D i)
        (bumpThreeLocalComplexSchwartz FrmV s i) y := by
    rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [coefficient_weightedLocalDiffSymbolObj, smul_apply, smul_comm]
  rw [hfac, quantizeSchwartzValue_localDiffSymbol]
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) (31 / 10)
  · have heq : (bumpThreeLocalComplexSchwartz FrmV s i :
        CoordinateSpace n → EuclideanSpace ℂ (Fin rV)) =ᶠ[𝓝 y] FrmV.localComplex s i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      have hbz : bumpThree n z = 1 :=
        (bumpThree n).one_of_mem_closedBall
          (by rw [bumpThree_rIn]; exact Metric.ball_subset_closedBall hz)
      rw [bumpThreeLocalComplexSchwartz_apply, hbz, Complex.ofReal_one, one_smul]
    rw [← localComplex_diffOp_apply_eq FrmV FrmW D i s
      ((bumpThreeLocalComplexSchwartz FrmV s i).smooth ⊤)
      (Metric.ball_subset_ball (by norm_num) hy) heq]
  · have hw0 : w y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hw_supp ht)
    rw [hw0, Complex.ofReal_zero, zero_smul, zero_smul]

private theorem quantizeSobolev_weighted_toBundleSobolev [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) {w : CoordinateSpace n → ℝ} (hw : ContDiff ℝ ∞ w) (hcs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ Metric.ball (0 : CoordinateSpace n) (31 / 10))
    (k : ℕ) (s : ComplexSection I F V)
    (ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin rW)))
    (hψ : ∀ y, ψ y = (w y : ℂ) • FrmW.localComplex (complexifyLinearMap D.1 s) i y) :
    BesselPotentialSpace.inclusion (by push_cast; linarith : (k : ℝ) ≤ ((k + d : ℕ) : ℝ) - (d : ℝ))
        ((weightedLocalDiffSymbolObj FrmV FrmW D i w hw).quantizeSobolev
          (hasCompactSpatialSupport_weightedLocalDiffSymbolObj FrmV FrmW D i hw hcs)
          ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i (toBundleSobolev FrmV (k + d) s))) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 ψ := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_inclusion, reconstructLocal_toBundleSobolev,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  ext1 φ
  simp only [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [quantizeSchwartzValue_weightedLocalDiffSymbolObj FrmV FrmW D i hw hw_supp s y, hψ y]

/-- Global Sobolev-bounded differential operator `H^{k+d}(M; V) →L[ℂ] H^k(M; W)`. -/
def diffOpSobolev [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) (k : ℕ) :
    BundleSobolev FrmV (k + d) →L[ℂ] BundleSobolev FrmW k :=
  (gluingProjToBundle FrmW k).comp <|
    (chartOfFun A rW k).toContinuousLinearMap.comp <|
      ContinuousLinearMap.pi fun i ↦
        (BesselPotentialSpace.inclusion
            (by push_cast; linarith : (k : ℝ) ≤ ((k + d : ℕ) : ℝ) - (d : ℝ))).comp <|
          ((thetaLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
              (hasCompactSpatialSupport_thetaLocalDiffSymbolObj FrmV FrmW D i)
              ((k + d : ℕ) : ℝ)).comp
            (reconstructLocal FrmV (k + d) i)

/-- On smooth sections, `diffOpSobolev` agrees with the complexified differential operator `D_ℂ`. -/
@[simp] theorem diffOpSobolev_toBundleSobolev [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (k : ℕ) (s : ComplexSection I F V) :
    diffOpSobolev FrmV FrmW D k (toBundleSobolev FrmV (k + d) s) =
      toBundleSobolev FrmW k (complexifyLinearMap D.1 s) := by
  have hcoord : ∀ i : Fin A.card,
      BesselPotentialSpace.inclusion
          (by push_cast; linarith : (k : ℝ) ≤ ((k + d : ℕ) : ℝ) - (d : ℝ))
          ((thetaLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
            (hasCompactSpatialSupport_thetaLocalDiffSymbolObj FrmV FrmW D i)
            ((k + d : ℕ) : ℝ)
            (reconstructLocal FrmV (k + d) i (toBundleSobolev FrmV (k + d) s))) =
        (toBundleSobolev FrmW k (complexifyLinearMap D.1 s)).1.ofLp i := fun i ↦ by
    refine quantizeSobolev_weighted_toBundleSobolev FrmV FrmW D i (A.contDiff_thetaLoc i)
      (A.hasCompactSupport_thetaLoc i)
      ((A.tsupport_thetaLoc_subset i).trans (Metric.closedBall_subset_ball (by norm_num)))
      k s (FrmW.weightedComplexSchwartz (complexifyLinearMap D.1 s) i) fun y ↦ ?_
    rw [FrmW.weightedComplexSchwartz_apply, FrmW.weightedComplex_eq_smul,
      ← algebraMap_smul ℂ (A.thetaLoc i y), Complex.coe_algebraMap]
  rw [← gluingProjToBundle_of_mem FrmW k (toBundleSobolev FrmW k (complexifyLinearMap D.1 s))]
  simp only [diffOpSobolev, ContinuousLinearMap.comp_apply]
  congr 1
  apply PiLp.ext
  intro i
  simpa only [chartOfFun_toCLM_apply_ofLp, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply] using hcoord i

/-- `diffOpSobolev` commutes with Sobolev inclusions. -/
theorem bundleInclusion_diffOpSobolev [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : BundleSobolev FrmV (k₂ + d)) :
    bundleInclusion FrmW hk (diffOpSobolev FrmV FrmW D k₂ u) =
      diffOpSobolev FrmV FrmW D k₁ (bundleInclusion FrmV (Nat.add_le_add_right hk d) u) := by
  have heq :
      (bundleInclusion FrmW hk).comp (diffOpSobolev FrmV FrmW D k₂) =
        (diffOpSobolev FrmV FrmW D k₁).comp (bundleInclusion FrmV (Nat.add_le_add_right hk d)) :=
    bundleSobolev_clm_ext FrmV (k₂ + d) fun s ↦ by
      simp only [ContinuousLinearMap.comp_apply, diffOpSobolev_toBundleSobolev,
        bundleInclusion_toBundleSobolev]
  exact DFunLike.congr_fun heq u

/-- Weak formal-adjoint identity pairing `diffOpSobolev FrmV FrmW D 0 u` against a smooth test
section `t`. -/
theorem inner_diffOpSobolev_eq_formalAdjoint [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t : ComplexSection I G W) (u : BundleSobolev FrmV (0 + d)) :
    inner ℂ (toBundleL2 FrmW t) (diffOpSobolev FrmV FrmW D 0 u) =
      inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
        (bundleInclusion FrmV (Nat.zero_le (0 + d)) u) := by
  set L₁ : BundleSobolev FrmV (0 + d) →L[ℂ] ℂ :=
    (innerSL ℂ (toBundleL2 FrmW t)).comp (diffOpSobolev FrmV FrmW D 0)
  set L₂ : BundleSobolev FrmV (0 + d) →L[ℂ] ℂ :=
    (innerSL ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))).comp
      (bundleInclusion FrmV (Nat.zero_le (0 + d)))
  have heq : L₁ = L₂ := bundleSobolev_clm_ext FrmV (0 + d) fun s ↦ by
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      diffOpSobolev_toBundleSobolev, bundleInclusion_toBundleSobolev]
    change inner ℂ (toBundleL2 FrmW t) (toBundleL2 FrmW (complexifyLinearMap D.1 s)) =
      inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
        (toBundleL2 FrmV s)
    rw [← inner_conj_symm (toBundleL2 FrmW t),
      ← inner_conj_symm (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)),
      inner_toBundleL2_eq_complexInner, inner_toBundleL2_eq_complexInner,
      complexInner_apply_eq_formalAdjoint FrmV FrmW D s t]
  have hu := DFunLike.congr_fun heq u
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hu

/-- Local quantization identity for `bumpTwoLocalDiffSymbolObj` on `BundleSobolev FrmV (k + d)`. -/
theorem quantizeSobolev_bumpTwoLocalDiffSymbolObj_eq [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (k : ℕ) (i : Fin A.card) (u : BundleSobolev FrmV (k + d)) :
    BesselPotentialSpace.inclusion (by push_cast; linarith : (k : ℝ) ≤ ((k + d : ℕ) : ℝ) - (d : ℝ))
        ((bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
          (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i)
          ((k + d : ℕ) : ℝ) (reconstructLocal FrmV (k + d) i u)) =
      BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n)
        (reconstructLocal FrmW k i (diffOpSobolev FrmV FrmW D k u)) := by
  have heq :
      (BesselPotentialSpace.inclusion
          (by push_cast; linarith : (k : ℝ) ≤ ((k + d : ℕ) : ℝ) - (d : ℝ))).comp
        (((bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
            (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i)
            ((k + d : ℕ) : ℝ)).comp (reconstructLocal FrmV (k + d) i)) =
      (BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n)).comp
        ((reconstructLocal FrmW k i).comp (diffOpSobolev FrmV FrmW D k)) :=
    bundleSobolev_clm_ext FrmV (k + d) fun s ↦ by
      simp only [ContinuousLinearMap.comp_apply, diffOpSobolev_toBundleSobolev]
      rw [reconstructLocal_toBundleSobolev FrmW k i (complexifyLinearMap D.1 s)]
      set ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin rW)) :=
        SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin rW))
          (bumpTwoSchwartz n : CoordinateSpace n → ℂ)
          (bumpThreeLocalComplexSchwartz FrmW (complexifyLinearMap D.1 s) i)
      have hsm : BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n)
          (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (bumpThreeLocalComplexSchwartz FrmW (complexifyLinearMap D.1 s) i)) =
          SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 ψ := by
        apply BesselPotentialSpace.ext
        simp [ψ, TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      rw [hsm]
      exact quantizeSobolev_weighted_toBundleSobolev FrmV FrmW D i (bumpTwo n).contDiff
        (bumpTwo n).hasCompactSupport
        ((tsupport_bumpTwo_subset n).trans (Metric.closedBall_subset_ball (by norm_num)))
        k s ψ fun y ↦ by
          rw [SchwartzMap.smulLeftCLM_apply_apply (bumpTwoSchwartz n).hasTemperateGrowth,
            bumpTwoSchwartz_apply, bumpThreeLocalComplexSchwartz_apply, smul_smul,
            ← Complex.ofReal_mul]
          by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) (31 / 10)
          · rw [(bumpThree n).one_of_mem_closedBall (by rwa [bumpThree_rIn]), mul_one]
          · have h0 : bumpTwo n y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
              hy (Metric.closedBall_subset_closedBall (by norm_num) (tsupport_bumpTwo_subset n ht))
            rw [h0, zero_mul, Complex.ofReal_zero]
  exact DFunLike.congr_fun heq u

/-! ### Weak-solution distributional identity via local test sections -/

/-- Continuous evaluation map `u ↦ (u.toDistr φ) a` on `H^s(ℝⁿ; ℂʳ)`. -/
private def distrEvalCoordCLM {n r : ℕ} (s : ℝ)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin r) :
    H^{s}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ] ℂ :=
  (EuclideanSpace.proj a).comp <|
    (((ContinuousLinearMap.lsmul ℂ ℂ (E := EuclideanSpace ℂ (Fin r))).flip.besselPotentialPairing
        s 2 2).flip (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ))

private theorem distrEvalCoordCLM_apply {n r : ℕ} (s : ℝ)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin r)
    (u : H^{s}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    distrEvalCoordCLM s φ a u = (u.toDistr φ) a := by
  simp only [distrEvalCoordCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ← BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2]
  rfl

private def localTestFun (FrmW : BundleFraming A G W rW) (i : Fin A.card)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin rW) :
    CoordinateSpace n → EuclideanSpace ℂ (Fin rW) :=
  fun y ↦ (star (φ y) * (bumpTwo n y : ℂ)) •
    (FrmW.gramMatrixInvC i y (EuclideanSpace.single a (1 : ℂ)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contDiff_localTestFun [ContMDiffVectorBundle ∞ G W I]
    (FrmW : BundleFraming A G W rW) (i : Fin A.card)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin rW) :
    ContDiff ℝ ∞ (localTestFun FrmW i φ a) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hφ : ContDiffAt ℝ ∞ (fun z ↦ star (φ z)) y :=
      (Complex.conjCLE.contDiff.comp (φ.smooth ⊤)).contDiffAt
    have hb : ContDiffAt ℝ ∞ (fun z ↦ (bumpTwo n z : ℂ)) y :=
      (Complex.ofRealCLM.contDiff.comp (bumpTwo n).contDiff).contDiffAt
    have hG : ContDiffAt ℝ ∞ (fun z ↦ (FrmW.gramMatrixInvC i z).restrictScalars ℝ) y :=
      ((ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ (Fin rW))
        (EuclideanSpace ℂ (Fin rW)) ℝ ℝ).contDiff.contDiffAt.comp y
        ((FrmW.contDiffOn_gramMatrixInvC i).contDiffAt (Metric.isOpen_ball.mem_nhds hy)))
    exact (hφ.mul hb).smul
      (hG.clm_apply (contDiffAt_const (c := EuclideanSpace.single a (1 : ℂ))))
  · have hnot : y ∉ tsupport (bumpTwo n : CoordinateSpace n → ℝ) := fun ht ↦
      hy ((Metric.closedBall_subset_ball (by norm_num)) (tsupport_bumpTwo_subset n ht))
    have hEq : localTestFun FrmW i φ a =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
      simp [localTestFun, image_eq_zero_of_notMem_tsupport hz]
    exact (contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin rW)))).congr_of_eventuallyEq hEq

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem hasCompactSupport_localTestFun
    (FrmW : BundleFraming A G W rW) (i : Fin A.card)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin rW) :
    HasCompactSupport (localTestFun FrmW i φ a) :=
  (bumpTwo n).hasCompactSupport.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy ↦ by
      rw [Function.mem_support] at hy
      exact subset_tsupport _ (Complex.ofReal_ne_zero.1
        (right_ne_zero_of_mul (left_ne_zero_of_smul hy)))) isClosed_closure)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tsupport_localTestFun_subset
    (FrmW : BundleFraming A G W rW) (i : Fin A.card)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin rW) :
    tsupport (localTestFun FrmW i φ a) ⊆ Metric.ball (0 : CoordinateSpace n) 5 :=
  (closure_minimal (fun y hy ↦ by
    rw [Function.mem_support] at hy
    exact tsupport_bumpTwo_subset n (subset_tsupport _ (Complex.ofReal_ne_zero.1
      (right_ne_zero_of_mul (left_ne_zero_of_smul hy))))) Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by norm_num))

/-- Smooth test section `t_{φ, a}` supported in chart `i` dual to `(φ, a)`. -/
private def localTestSection [ContMDiffVectorBundle ∞ G W I]
    (FrmW : BundleFraming A G W rW) (i : Fin A.card)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin rW) : ComplexSection I G W :=
  FrmW.complexSectionOfLocal i (localTestFun FrmW i φ a)
    (contDiff_localTestFun FrmW i φ a)
    (hasCompactSupport_localTestFun FrmW i φ a)
    (tsupport_localTestFun_subset FrmW i φ a)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem inner_localTestSection_eq [ContMDiffVectorBundle ∞ G W I]
    (FrmW : BundleFraming A G W rW) (i : Fin A.card)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (a : Fin rW) (h : BundleL2 FrmW) :
    inner ℂ (toBundleL2 FrmW (localTestSection FrmW i φ a)) h =
      ((BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (bumpTwoSchwartz n)
        (reconstructLocal FrmW 0 i h)).toDistr φ) a := by
  set L₁ : BundleL2 FrmW →L[ℂ] ℂ :=
    innerSL ℂ (toBundleL2 FrmW (localTestSection FrmW i φ a))
  set L₂ : BundleL2 FrmW →L[ℂ] ℂ :=
    (distrEvalCoordCLM ((0 : ℕ) : ℝ) φ a).comp
      ((BesselPotentialSpace.smulLeftCLM ((0 : ℕ) : ℝ) (bumpTwoSchwartz n)).comp
        (reconstructLocal FrmW 0 i))
  have heq : L₁ = L₂ := bundleSobolev_clm_ext FrmW 0 fun g ↦ by
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      distrEvalCoordCLM_apply, inner_toBundleL2_eq_complexInner, reconstructLocal_toBundleSobolev,
      BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
      SchwartzMap.toTemperedDistributionCLM_apply_apply]
    rw [localTestSection, FrmW.complexInner_complexSectionOfLocal]
    have hint_rhs : Integrable (fun y ↦ φ y •
        (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin rW))
          (bumpTwoSchwartz n : CoordinateSpace n → ℂ)
          (bumpThreeLocalComplexSchwartz FrmW g i) y)) volume :=
      (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin rW)) (φ : CoordinateSpace n → ℂ)
        (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin rW))
          (bumpTwoSchwartz n : CoordinateSpace n → ℂ)
          (bumpThreeLocalComplexSchwartz FrmW g i))).integrable.congr
        (Eventually.of_forall fun y ↦
          SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth _ y)
    have hproj : ∀ v : EuclideanSpace ℂ (Fin rW), EuclideanSpace.proj a v = v a := fun _ ↦ rfl
    rw [← hproj, ← ContinuousLinearMap.integral_comp_comm _ hint_rhs]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hproj, localTestFun,
      SchwartzMap.smulLeftCLM_apply_apply (bumpTwoSchwartz n).hasTemperateGrowth,
      bumpTwoSchwartz_apply, bumpThreeLocalComplexSchwartz_apply]
    by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) (31 / 10)
    · have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 :=
        Metric.closedBall_subset_ball (by norm_num) hy
      have hb3 : bumpThree n y = 1 :=
        (bumpThree n).one_of_mem_closedBall (by rwa [bumpThree_rIn])
      rw [hb3, Complex.ofReal_one, one_smul, inner_smul_left, starRingEnd_apply, star_mul,
        star_star, Complex.star_def, Complex.conj_ofReal, mul_comm,
        ← ContinuousLinearMap.adjoint_inner_left, FrmW.gramMatrixC_adjoint i y,
        ← ContinuousLinearMap.comp_apply, FrmW.gramMatrixC_comp_inv i hy5,
        ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, map_one, one_mul]
      ring
    · have hb2 : bumpTwo n y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
        hy (Metric.closedBall_subset_closedBall (by norm_num) (tsupport_bumpTwo_subset n ht))
      simp [hb2]
  have hh := DFunLike.congr_fun heq h
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    distrEvalCoordCLM_apply] using hh

/-- **Local distributional identity for weak solutions.** If `u ∈ L²(M; V)` and `f ∈ H^k(M; W)`
satisfy `⟨D^* t, u⟩ = ⟨t, f⟩` for every smooth section `t`, then in every chart `i`,
`Op_0(bumpTwo • localDiffSymbol D i)(reconstructLocal 0 i u) = I(bumpTwo • reconstructLocal k i f)`.
-/
theorem quantizeSobolev_bumpTwoLocalDiffSymbolObj_of_weakEq [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {k : ℕ} (u : BundleL2 FrmV) (f : BundleSobolev FrmW k)
    (hweak : ∀ t : ComplexSection I G W,
      inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)) u =
        inner ℂ (toBundleL2 FrmW t) (bundleInclusion FrmW (Nat.zero_le k) f))
    (i : Fin A.card) :
    (bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
        (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i) ((0 : ℕ) : ℝ)
        (reconstructLocal FrmV 0 i u) =
      BesselPotentialSpace.inclusion
        (by push_cast; linarith : ((0 : ℕ) : ℝ) - (d : ℝ) ≤ (k : ℝ))
        (BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpTwoSchwartz n)
          (reconstructLocal FrmW k i f)) := by
  apply BesselPotentialSpace.ext
  ext1 φ
  apply PiLp.ext
  intro a
  set t := localTestSection FrmW i φ a
  have hL :
      (((bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
          (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i) ((0 : ℕ) : ℝ)
          (reconstructLocal FrmV 0 i u)).toDistr φ) a =
        inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)) u := by
    set L₁ : BundleL2 FrmV →L[ℂ] ℂ :=
      (distrEvalCoordCLM (((0 : ℕ) : ℝ) - (d : ℝ)) φ a).comp
        (((bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
            (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i) ((0 : ℕ) : ℝ)).comp
          (reconstructLocal FrmV 0 i))
    set L₂ : BundleL2 FrmV →L[ℂ] ℂ :=
      innerSL ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
    have heq : L₁ = L₂ := bundleSobolev_clm_ext FrmV 0 fun s ↦ by
      have hadj : inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
          (toBundleL2 FrmV s) =
          inner ℂ (toBundleL2 FrmW t) (toBundleL2 FrmW (complexifyLinearMap D.1 s)) := by
        rw [← inner_conj_symm
            (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)),
          ← inner_conj_symm (toBundleL2 FrmW t),
          inner_toBundleL2_eq_complexInner, inner_toBundleL2_eq_complexInner,
          complexInner_apply_eq_formalAdjoint FrmV FrmW D s t]
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, distrEvalCoordCLM_apply,
        innerSL_apply_apply]
      change (((bumpTwoLocalDiffSymbolObj FrmV FrmW D i).quantizeSobolev
          (hasCompactSpatialSupport_bumpTwoLocalDiffSymbolObj FrmV FrmW D i) ((0 : ℕ) : ℝ)
          (reconstructLocal FrmV 0 i (toBundleL2 FrmV s))).toDistr φ) a =
        inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t))
          (toBundleL2 FrmV s)
      rw [hadj, inner_localTestSection_eq FrmW i φ a (toBundleL2 FrmW (complexifyLinearMap D.1 s))]
      simp only [reconstructLocal_toBundleSobolev,
        Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
        BesselPotentialSpace.toDistr_smulLeftCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
        SchwartzMap.toTemperedDistributionCLM_apply_apply]
      refine congrArg (fun v : EuclideanSpace ℂ (Fin rW) ↦ v.ofLp a)
        (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
      dsimp only
      rw [bumpTwoLocalDiffSymbolObj,
        quantizeSchwartzValue_weightedLocalDiffSymbolObj FrmV FrmW D i (bumpTwo n).contDiff
          ((tsupport_bumpTwo_subset n).trans (Metric.closedBall_subset_ball (by norm_num))) s y,
        SchwartzMap.smulLeftCLM_apply_apply (bumpTwoSchwartz n).hasTemperateGrowth,
        bumpTwoSchwartz_apply, bumpThreeLocalComplexSchwartz_apply]
      by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) (31 / 10)
      · rw [(bumpThree n).one_of_mem_closedBall (by rwa [bumpThree_rIn]),
          Complex.ofReal_one, one_smul]
      · have h0 : bumpTwo n y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
          hy (Metric.closedBall_subset_closedBall (by norm_num) (tsupport_bumpTwo_subset n ht))
        simp [h0]
    have hu := DFunLike.congr_fun heq u
    simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, distrEvalCoordCLM_apply,
      innerSL_apply_apply] using hu
  rw [hL, hweak t, inner_localTestSection_eq FrmW i φ a (bundleInclusion FrmW (Nat.zero_le k) f),
    BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_smulLeftCLM,
    BesselPotentialSpace.toDistr_smulLeftCLM, ← inclusion_reconstructLocal FrmW (Nat.zero_le k) i f,
    BesselPotentialSpace.toDistr_inclusion]

end DiffOpSobolev

end TauCeti
