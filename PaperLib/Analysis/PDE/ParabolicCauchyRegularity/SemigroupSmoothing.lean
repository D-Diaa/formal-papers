module

public import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.Parabolic.Holder.CauchyPotential

import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.PDE.HeatKernel.BoundedContinuous
import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Instantaneous Parabolic Hölder Smoothing of the Heat Semigroup

On a finite-dimensional real inner product space `E` equipped with Lebesgue measure and a real
Banach space `F`, convolution with the Euclidean heat kernel regularizes rough initial data on any
positive closed time slab `E × [a, b]` (`0 < a < b`) into the global order-two parabolic Hölder
space `ParabolicC2HolderSpace α E F hab` (`C_b^{2+α, 1+α/2}(E × [a, b]; F)`) for every `α ≤ 1`.

## Main declarations

* `PDE.heatCauchyPotentialBCFC2HolderL`: positive-time spatial smoothing operator
  `(E →ᵇ F) →L[ℝ] CkHolderSpace 2 α E F`.
* `PDE.heatCauchyPotentialBCFL`: positive-slab parabolic smoothing operator
  `(E →ᵇ F) →L[ℝ] ParabolicC2HolderSpace α E F hab`, together with
  `PDE.timeDerivL_heatCauchyPotentialBCFL_eq_laplacian` and
  `PDE.euclideanParabolicOperatorL_heatCauchyPotentialBCFL`.
* `PDE.heatKernelConvolutionLpBCFL`: positive-time ultracontractive heat convolution operator
  `Lp F p volume →L[ℝ] (E →ᵇ F)` for `1 ≤ p < ∞`.
* `PDE.heatSemigroupParabolicHolderL`: positive-slab `Lᵖ` parabolic smoothing operator
  `Lp F p volume →L[ℝ] ParabolicC2HolderSpace α E F hab`, together with
  `PDE.timeDerivL_heatSemigroupParabolicHolderL_eq_laplacian`,
  `PDE.euclideanParabolicOperatorL_heatSemigroupParabolicHolderL`, and
  `PDE.heatSemigroup_ae_eq_heatSemigroupParabolicHolderL`.
* `PDE.exists_heatCauchyPotentialBCFL_and_heatSemigroupParabolicHolderL_ne_zero`: non-vacuity
  witness on nontrivial spaces `E` and `F`.
-/

public section
noncomputable section

namespace PDE

open InnerProductSpace Laplacian MeasureTheory Metric Real Set
open TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped BoundedContinuousFunction Convolution ENNReal NNReal

section SpatialSmoothingBCF

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def heatKernelIteratedFDerivL1NNNorm (t : ℝ) (m : ℕ) : ℝ≥0 :=
  ⟨∫ z : E, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖, integral_nonneg fun _ ↦ norm_nonneg _⟩

private theorem contDiff_three_heatCauchyPotentialBCF {t : ℝ} (ht : 0 < t) (g : E →ᵇ F) :
    ContDiff ℝ (3 : ℕ) (heatCauchyPotentialBCF t g : E → F) := by
  rw [coe_heatCauchyPotentialBCF_of_pos ht]
  exact (contDiff_heatKernel_convolution ht
    (ae_of_all _ g.norm_coe_le_norm)).of_le (by simp)

private theorem holderWith_iteratedFDeriv_two_heatCauchyPotentialBCF {t : ℝ} (ht : 0 < t)
    (hα : α ≤ 1) (g : E →ᵇ F) :
    HolderWith ((heatKernelIteratedFDerivL1NNNorm (E := E) t 3 +
        2 * heatKernelIteratedFDerivL1NNNorm (E := E) t 2) * ‖g‖₊)
      α (iteratedFDeriv ℝ 2 (heatCauchyPotentialBCF t g : E → F)) := by
  have hcd : ContDiffOn ℝ (3 : ℕ) (heatCauchyPotentialBCF t g : E → F) univ :=
    (contDiff_three_heatCauchyPotentialBCF ht g).contDiffOn
  have h := hcd.holderOnWith_iteratedFDeriv_of_lt isOpen_univ convex_univ
    (M := heatKernelIteratedFDerivL1NNNorm (E := E) t 2 * ‖g‖₊)
    (L := heatKernelIteratedFDerivL1NNNorm (E := E) t 3 * ‖g‖₊) (by omega : 2 < 3) hα
    (fun x _ ↦ norm_iteratedFDeriv_heatCauchyPotentialBCF_le ht g 2 x)
    (fun x _ ↦ norm_iteratedFDeriv_heatCauchyPotentialBCF_le ht g 3 x)
  rw [holderOnWith_univ] at h; convert h using 1; ring

private def heatCauchyPotentialBCFC2Holder {t : ℝ} (ht : 0 < t) (hα : α ≤ 1) (g : E →ᵇ F) :
    CkHolderSpace 2 α E F :=
  CkHolderSpace.ofContDiff (heatCauchyPotentialBCF t g)
    ((contDiff_three_heatCauchyPotentialBCF ht g).of_le (by norm_num))
    (fun i _ ↦ ⟨_, norm_iteratedFDeriv_heatCauchyPotentialBCF_le ht g i⟩)
    (holderWith_iteratedFDeriv_two_heatCauchyPotentialBCF ht hα g).memHolder

private theorem coe_heatCauchyPotentialBCFC2Holder {t : ℝ} (ht : 0 < t) (hα : α ≤ 1)
    (g : E →ᵇ F) :
    ⇑(heatCauchyPotentialBCFC2Holder ht hα g) = ⇑(heatCauchyPotentialBCF t g) :=
  CkHolderSpace.coe_ofContDiff _ _ _ _

private theorem norm_heatCauchyPotentialBCFC2Holder_le {t : ℝ} (ht : 0 < t) (hα : α ≤ 1)
    (g : E →ᵇ F) :
    ‖heatCauchyPotentialBCFC2Holder ht hα g‖ ≤
      ((∑ i : Fin 3, (heatKernelIteratedFDerivL1NNNorm (E := E) t i : ℝ)) +
        ((heatKernelIteratedFDerivL1NNNorm (E := E) t 3 : ℝ) +
          2 * (heatKernelIteratedFDerivL1NNNorm (E := E) t 2 : ℝ))) * ‖g‖ := by
  rw [CkHolderSpace.norm_eq, coe_heatCauchyPotentialBCFC2Holder, add_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg g))).2 fun x ↦ ?_
    rw [← CkHolderSpace.iteratedFDeriv_eq, coe_heatCauchyPotentialBCFC2Holder]
    exact norm_iteratedFDeriv_heatCauchyPotentialBCF_le ht g i x
  · exact_mod_cast (holderWith_iteratedFDeriv_two_heatCauchyPotentialBCF ht hα g).nnholderNorm_le

/-- At any positive time `t > 0`, the Cauchy heat potential regularizes bounded continuous initial
data `g : E →ᵇ F` into the bounded spatial space `CkHolderSpace 2 α E F` for every `α ≤ 1`, as a
continuous linear operator. -/
def heatCauchyPotentialBCFC2HolderL {t : ℝ} (ht : 0 < t) (hα : α ≤ 1) :
    (E →ᵇ F) →L[ℝ] CkHolderSpace 2 α E F :=
  LinearMap.mkContinuous
    { toFun := heatCauchyPotentialBCFC2Holder ht hα
      map_add' := fun g₁ g₂ ↦ by
        ext x; simp [CkHolderSpace.coe_add, coe_heatCauchyPotentialBCFC2Holder]
      map_smul' := fun c g ↦ by
        ext x; simp [CkHolderSpace.coe_smul, coe_heatCauchyPotentialBCFC2Holder] }
    _ (norm_heatCauchyPotentialBCFC2Holder_le ht hα)

/-- Pointwise evaluation of `heatCauchyPotentialBCFC2HolderL ht hα g` at `x : E` equals
`heatCauchyPotential g t x`. -/
@[simp, grind =]
theorem heatCauchyPotentialBCFC2HolderL_apply {t : ℝ} (ht : 0 < t) (hα : α ≤ 1)
    (g : E →ᵇ F) (x : E) :
    heatCauchyPotentialBCFC2HolderL ht hα g x = heatCauchyPotential g t x :=
  (congrFun (coe_heatCauchyPotentialBCFC2Holder ht hα g) x).trans
    (heatCauchyPotentialBCF_apply t g x)

/-- At positive time `t > 0`, `heatCauchyPotentialBCFC2HolderL` evaluates pointwise to convolution
with `heatKernel t`. -/
theorem coe_heatCauchyPotentialBCFC2HolderL {t : ℝ} (ht : 0 < t) (hα : α ≤ 1) (g : E →ᵇ F) :
    ⇑(heatCauchyPotentialBCFC2HolderL ht hα g) = heatKernel t ⋆ (g : E → F) := by
  ext x; rw [heatCauchyPotentialBCFC2HolderL_apply, heatCauchyPotential_eq_convolution g ht]

end SpatialSmoothingBCF

section MidpointShift

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

private def midpointTimeShiftCLM (hab : a < b) :
    ParabolicC2HolderSpace α E F (sub_lt_sub_right hab (a / 2)) →L[ℝ]
      ParabolicC2HolderSpace α E F hab :=
  (timeShiftLIE (α := α) (E := E) (F := F) (hab := hab)
    (a / 2) rfl rfl (sub_lt_sub_right hab (a / 2))).symm.toLinearIsometry.toContinuousLinearMap

private theorem midpointTimeShiftCLM_apply (hab : a < b)
    (u : ParabolicC2HolderSpace α E F (sub_lt_sub_right hab (a / 2))) (p : slab (E := E) a b) :
    midpointTimeShiftCLM hab u p = u ((slabTimeShift (a / 2) rfl rfl).symm p) := by
  simp only [midpointTimeShiftCLM, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, timeShiftLIE_symm_apply, slabTimeShift_symm]

private theorem timeDerivL_midpointTimeShiftCLM (hab : a < b)
    (u : ParabolicC2HolderSpace α E F (sub_lt_sub_right hab (a / 2))) (p : slab (E := E) a b) :
    timeDerivL (midpointTimeShiftCLM hab u) p =
      timeDerivL u ((slabTimeShift (a / 2) rfl rfl).symm p) := by
  simp only [midpointTimeShiftCLM, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, timeShiftLIE_symm, timeDerivL_timeShiftLIE,
    HolderSpace.slabTimeShiftLIE_apply, slabTimeShift_symm]

private theorem midpointTimeShiftCLM_slice_eq (hab : a < b)
    (u : ParabolicC2HolderSpace α E F (sub_lt_sub_right hab (a / 2))) (p : slab (E := E) a b) :
    (fun y ↦ u (slabMk y (slabTime ((slabTimeShift (a / 2) rfl rfl).symm p)))) =
      fun y ↦ midpointTimeShiftCLM hab u (slabMk y (slabTime p)) := by
  ext y; rw [midpointTimeShiftCLM_apply]; congr 1; apply Subtype.ext; ext <;> simp

end MidpointShift

section MidpointSlabCoords

variable {E : Type*} [PseudoEMetricSpace E] {a b : ℝ}

private theorem space_midpointSlabTimeShift_symm (p : slab (E := E) a b) :
    (((slabTimeShift (a / 2) rfl rfl).symm p : slab (E := E) (a - a / 2) (b - a / 2)) :
      ParabolicSpaceTime E).space = (p : ParabolicSpaceTime E).space := by simp

private theorem time_midpointSlabTimeShift_symm (p : slab (E := E) a b) :
    (((slabTimeShift (a / 2) rfl rfl).symm p : slab (E := E) (a - a / 2) (b - a / 2)) :
      ParabolicSpaceTime E).time = (p : ParabolicSpaceTime E).time - a / 2 := by
  simp [sub_eq_add_neg]

end MidpointSlabCoords

private theorem timeDerivL_eq_laplacian_of_eq_midpointTimeShiftCLM {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
    {v : ParabolicC2HolderSpace α E F hab}
    {u : ParabolicC2HolderSpace α E F (sub_lt_sub_right hab (a / 2))}
    (hu : ∀ q, timeDerivL u q =
      Δ (fun y ↦ u (slabMk y (slabTime q))) (q : ParabolicSpaceTime E).space)
    (hv : v = midpointTimeShiftCLM hab u)
    (p : slab (E := E) a b) :
    timeDerivL v p =
      Δ (fun y ↦ v (slabMk y (slabTime p))) (p : ParabolicSpaceTime E).space := by
  subst hv
  rw [timeDerivL_midpointTimeShiftCLM, hu, midpointTimeShiftCLM_slice_eq,
    space_midpointSlabTimeShift_symm]

private theorem euclideanParabolicOperatorL_eq_zero_of_timeDerivL_eq_laplacian {α : ℝ≥0}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℝ} {hab : a < b} {hα : α ≤ 1}
    {u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hab}
    (hu : ∀ p, timeDerivL u p =
      Δ (fun y ↦ u (slabMk y (slabTime p))) (p : ParabolicSpaceTime _).space) :
    euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0
      u = 0 := by
  ext p
  rw [euclideanParabolicOperatorL_one_apply, hu, sub_self, HolderSpace.zero_apply]

section SlabSmoothingBCF

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ}

/-- For `0 < a < b` and `α ≤ 1`, the Cauchy heat potential maps bounded continuous initial data
`g : E →ᵇ F` continuously and linearly into `ParabolicC2HolderSpace α E F hab` on the closed slab
`E × [a, b]`, factoring through `heatCauchyPotentialBCFC2HolderL` at `a / 2 > 0`,
`heatCauchyPotentialL` on `[a - a / 2, b - a / 2]`, and `ParabolicC2HolderSpace.timeShiftLIE`. -/
def heatCauchyPotentialBCFL (hab : a < b) (ha : 0 < a) (hα : α ≤ 1) :
    (E →ᵇ F) →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  (midpointTimeShiftCLM hab).comp
    ((heatCauchyPotentialL (sub_lt_sub_right hab (a / 2)) (by linarith : 0 ≤ a - a / 2)).comp
      (heatCauchyPotentialBCFC2HolderL (half_pos ha) hα))

omit [CompleteSpace F] in
/-- Definitional unfolding of `heatCauchyPotentialBCFL` at a slab point `p : slab a b` as
`heatCauchyPotentialL` applied to the half-time smoothed datum at the shifted point
`(slabTimeShift (a / 2) rfl rfl).symm p`. -/
theorem heatCauchyPotentialBCFL_def (hab : a < b) (ha : 0 < a) (hα : α ≤ 1) (g : E →ᵇ F)
    (p : slab (E := E) a b) :
    heatCauchyPotentialBCFL hab ha hα g p =
      heatCauchyPotentialL (sub_lt_sub_right hab (a / 2)) (by linarith : 0 ≤ a - a / 2)
        (heatCauchyPotentialBCFC2HolderL (half_pos ha) hα g)
        ((slabTimeShift (a / 2) rfl rfl).symm p) := by
  rw [heatCauchyPotentialBCFL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    midpointTimeShiftCLM_apply]

/-- Pointwise evaluation of `heatCauchyPotentialBCFL hab ha hα g` at `p : slab a b` equals
`heatCauchyPotential g p.time p.space`. -/
@[simp, grind =]
theorem heatCauchyPotentialBCFL_apply {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (g : E →ᵇ F) (p : slab (E := E) a b) :
    heatCauchyPotentialBCFL hab ha hα g p =
      heatCauchyPotential g (p : ParabolicSpaceTime E).time
        (p : ParabolicSpaceTime E).space := by
  rw [heatCauchyPotentialBCFL_def, heatCauchyPotentialL_apply,
    time_midpointSlabTimeShift_symm, space_midpointSlabTimeShift_symm]
  have hfun : ⇑(heatCauchyPotentialBCFC2HolderL (half_pos ha) hα g) =
      ⇑(heatCauchyPotentialBCF (a / 2) g) := by ext y; simp
  have hp_time : a ≤ (p : ParabolicSpaceTime E).time := coe_slabTime p ▸ (slabTime p).2.1
  have hsemi := DFunLike.congr_fun (DFunLike.congr_fun (heatCauchyPotentialBCF_add (E := E) (F := F)
    (by linarith : 0 ≤ (p : ParabolicSpaceTime E).time - a / 2) (half_pos ha).le) g)
    (p : ParabolicSpaceTime E).space
  simp only [ContinuousLinearMap.comp_apply, heatCauchyPotentialBCF_apply, sub_add_cancel] at hsemi
  rw [hfun, ← hsemi]

/-- On a positive slab `E × [a, b]` (`0 < a < b`), `heatCauchyPotentialBCFL` evaluates pointwise to
the spatial convolution `(heatKernel p.time ⋆ g) p.space`. -/
theorem heatCauchyPotentialBCFL_eq_convolution {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (g : E →ᵇ F) (p : slab (E := E) a b) :
    heatCauchyPotentialBCFL hab ha hα g p =
      (heatKernel (p : ParabolicSpaceTime E).time ⋆ (g : E → F))
        (p : ParabolicSpaceTime E).space :=
  (heatCauchyPotentialBCFL_apply g p).trans
    (heatCauchyPotential_eq_convolution g (ha.trans_le (coe_slabTime p ▸ (slabTime p).2.1)) _)

/-- Every spatial trace of `heatCauchyPotentialBCFL` on `[a, b]` agrees with
`heatCauchyPotentialBCFC2HolderL` at that positive time. -/
@[simp, grind =]
theorem spatialTrace_heatCauchyPotentialBCFL {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (g : E →ᵇ F) (t : Icc a b) :
    (heatCauchyPotentialBCFL hab ha hα g).spatialTrace t =
      heatCauchyPotentialBCFC2HolderL (ha.trans_le t.2.1) hα g := by ext x; simp

omit [CompleteSpace F] in
/-- The positive-slab heat operator `heatCauchyPotentialBCFL` solves the classical heat equation
`∂_t u = Δ_x u` at every point of the closed slab `E × [a, b]`, including both endpoints. -/
theorem timeDerivL_heatCauchyPotentialBCFL_eq_laplacian {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (g : E →ᵇ F) (p : slab (E := E) a b) :
    timeDerivL (heatCauchyPotentialBCFL hab ha hα g) p =
      Δ (fun y ↦ heatCauchyPotentialBCFL hab ha hα g (slabMk y (slabTime p)))
        (p : ParabolicSpaceTime E).space :=
  timeDerivL_eq_laplacian_of_eq_midpointTimeShiftCLM
    (timeDerivL_heatCauchyPotentialL_eq_laplacian
      (hab := sub_lt_sub_right hab (a / 2)) (ha := by linarith)
      (heatCauchyPotentialBCFC2HolderL (half_pos ha) hα g))
    (by simp only [heatCauchyPotentialBCFL, ContinuousLinearMap.comp_apply]) p

/-- On scalar Euclidean space `EuclideanSpace ℝ ι`, `heatCauchyPotentialBCFL` is annihilated by the
heat operator `∂_t - Δ` across the closed slab `EuclideanSpace ℝ ι × [a, b]`. -/
theorem euclideanParabolicOperatorL_heatCauchyPotentialBCFL
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hab : a < b) (ha : 0 < a) (hα : α ≤ 1)
    (g : EuclideanSpace ℝ ι →ᵇ ℝ) :
    euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0
      (heatCauchyPotentialBCFL hab ha hα g) = 0 :=
  euclideanParabolicOperatorL_eq_zero_of_timeDerivL_eq_laplacian
    (timeDerivL_heatCauchyPotentialBCFL_eq_laplacian g)

end SlabSmoothingBCF

section LpSmoothing

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}

private theorem norm_heatKernel_convolution_Lp_le {t : ℝ} (ht : 0 < t)
    (f : Lp F p (volume : Measure E)) (x : E) :
    ‖(heatKernel t ⋆ (f : E → F)) x‖ ≤
      (if p = ∞ then (1 : ℝ)
        else (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal))) * ‖f‖ := by
  have he := enorm_heatKernel_convolution_le ht (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f) x
  have hfin : ENNReal.ofReal ((4 * π * t) ^
      (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal))) * eLpNorm f p volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
  have hle := (ENNReal.toReal_le_toReal eNorm_ne_top hfin).2 he
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← Lp.norm_def] at hle
  split_ifs with hp
  · simpa [hp] using hle
  · exact hle

/-- Pointwise Chapman–Kolmogorov associativity of heat kernel convolution on `Lᵖ(E; F)`: for
`s, r > 0` and `1 ≤ p ≤ ∞`, `K_{s + r} ⋆ f = K_s ⋆ (K_r ⋆ f)` everywhere on `E`. -/
theorem heatKernel_convolution_Lp_assoc [CompleteSpace F] {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (f : Lp F p (volume : Measure E)) :
    heatKernel (s + r) ⋆ (f : E → F) = heatKernel s ⋆ (heatKernel r ⋆ (f : E → F)) := by
  rw [← heatKernel_convolution_heatKernel hs hr]; ext x
  let q := ENNReal.conjExponent p
  have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hK : MemLp (fun y : E ↦ ‖heatKernel r y‖) q volume :=
    (memLp_heatKernel hr).norm
  have hf : MemLp (fun y : E ↦ ‖(f : E → F) y‖) p volume := (Lp.memLp f).norm
  have hbdd : ∀ y : E, ‖((fun z : E ↦ ‖heatKernel r z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      (fun z : E ↦ ‖(f : E → F) z‖)) y‖ ≤
      (eLpNorm (fun z : E ↦ ‖heatKernel r z‖) q volume *
        eLpNorm (fun z : E ↦ ‖(f : E → F) z‖) p volume).toReal := fun y ↦ by
    have he := eNorm_convolution_le (p := q) (q := p) (ContinuousLinearMap.mul ℝ ℝ)
      hK.aestronglyMeasurable hf.aestronglyMeasurable y
    have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
    have he' : ‖((fun z : E ↦ ‖heatKernel r z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun z : E ↦ ‖(f : E → F) z‖)) y‖ₑ ≤
        eLpNorm (fun z : E ↦ ‖heatKernel r z‖) q volume *
          eLpNorm (fun z : E ↦ ‖(f : E → F) z‖) p volume :=
      calc _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
              eLpNorm (fun z : E ↦ ‖heatKernel r z‖) q volume *
              eLpNorm (fun z : E ↦ ‖(f : E → F) z‖) p volume := he
        _ ≤ 1 * eLpNorm (fun z : E ↦ ‖heatKernel r z‖) q volume *
              eLpNorm (fun z : E ↦ ‖(f : E → F) z‖) p volume := by gcongr
        _ = _ := by rw [one_mul]
    simpa only [toReal_eNorm] using
      (ENNReal.toReal_le_toReal eNorm_ne_top (ENNReal.mul_ne_top hK.eLpNorm_ne_top
        hf.eLpNorm_ne_top)).2 he'
  exact convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (fun a b c ↦ mul_smul a b c)
    (integrable_heatKernel hs).aestronglyMeasurable (integrable_heatKernel hr).aestronglyMeasurable
    (Lp.aestronglyMeasurable f)
    ((integrable_heatKernel hs).ae_convolution_exists _ (integrable_heatKernel hr))
    (ae_of_all _ (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℝ) hK hf))
    (convolutionExists_of_integrable_of_ae_norm_le _ (integrable_heatKernel hs).norm
      (hK.aestronglyMeasurable.convolution _ hf.aestronglyMeasurable) (ae_of_all _ hbdd) x)

private theorem continuous_heatKernel_convolution_Lp {t : ℝ} (ht : 0 < t)
    (f : Lp F p (volume : Measure E)) : Continuous (heatKernel t ⋆ (f : E → F)) := by
  by_cases hF : CompleteSpace F
  · have h2 : 0 < t / 2 := half_pos ht
    rw [← add_halves t, heatKernel_convolution_Lp_assoc h2 h2 f]
    exact (contDiff_heatKernel_convolution h2
      (ae_of_all _ (norm_heatKernel_convolution_Lp_le h2 f))).continuous
  · rw [convolution_eq_zero_of_not_completeSpace hF]; exact continuous_zero

private theorem convolutionExists_heatKernel_Lp {t : ℝ} (ht : 0 < t)
    (f : Lp F p (volume : Measure E)) :
    ConvolutionExists (heatKernel t) (f : E → F) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  let q := ENNReal.conjExponent p
  have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  exact ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.lsmul ℝ ℝ)
    (memLp_heatKernel (q := q) ht) (Lp.memLp f)

private def heatKernelConvolutionLpBCF {t : ℝ} (ht : 0 < t)
    (f : Lp F p (volume : Measure E)) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (heatKernel t ⋆ (f : E → F))
    (continuous_heatKernel_convolution_Lp ht f)
    ((if p = ∞ then (1 : ℝ)
      else (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal))) * ‖f‖)
    (norm_heatKernel_convolution_Lp_le ht f)

private theorem norm_heatKernelConvolutionLpBCF_le {t : ℝ} (ht : 0 < t) (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ‖heatKernelConvolutionLpBCF ht f‖ ≤
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal)) * ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
  simpa [heatKernelConvolutionLpBCF, hp] using norm_heatKernel_convolution_Lp_le ht f x

/-- Ultracontractive positive-time heat kernel convolution as a continuous linear operator
`Lp F p volume →L[ℝ] (E →ᵇ F)` for `1 ≤ p < ∞` and `t > 0`, sending `f` to `heatKernel t ⋆ f` with
operator norm at most `(4πt)^(-dim E / (2p))`. -/
def heatKernelConvolutionLpBCFL {t : ℝ} (ht : 0 < t) (hp : p ≠ ∞) :
    Lp F p (volume : Measure E) →L[ℝ] (E →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := heatKernelConvolutionLpBCF ht
      map_add' := fun f₁ f₂ ↦ BoundedContinuousFunction.ext fun x ↦ by
        change (heatKernel t ⋆ (↑↑(f₁ + f₂) : E → F)) x =
          (heatKernel t ⋆ (f₁ : E → F)) x + (heatKernel t ⋆ (f₂ : E → F)) x
        rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl
          (Lp.coeFn_add f₁ f₂)]
        exact (convolutionExists_heatKernel_Lp ht f₁ x).distrib_add
          (convolutionExists_heatKernel_Lp ht f₂ x)
      map_smul' := fun c f ↦ BoundedContinuousFunction.ext fun x ↦ by
        change (heatKernel t ⋆ (↑↑(c • f) : E → F)) x = c • (heatKernel t ⋆ (f : E → F)) x
        rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl
          (Lp.coeFn_smul c f), convolution_smul, Pi.smul_apply] }
    ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal)))
    (norm_heatKernelConvolutionLpBCF_le ht hp)

/-- Pointwise evaluation of `heatKernelConvolutionLpBCFL ht hp f` at `x : E` equals
`(heatKernel t ⋆ (f : E → F)) x`. -/
@[simp, grind =]
theorem heatKernelConvolutionLpBCFL_apply {t : ℝ} (ht : 0 < t) (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) (x : E) :
    heatKernelConvolutionLpBCFL ht hp f x = (heatKernel t ⋆ (f : E → F)) x := by rfl

/-- Ultracontractive operator-norm bound for `heatKernelConvolutionLpBCFL`:
`‖heatKernelConvolutionLpBCFL ht hp‖ ≤ (4πt)^(-dim E / (2p))`. -/
theorem norm_heatKernelConvolutionLpBCFL_le {t : ℝ} (ht : 0 < t) (hp : p ≠ ∞) :
    ‖heatKernelConvolutionLpBCFL (E := E) (F := F) ht hp‖ ≤
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / (2 * p.toReal)) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_heatKernelConvolutionLpBCF_le ht hp)

variable [CompleteSpace F]

/-- At positive time `t > 0`, `heatKernelConvolutionLpBCFL ht hp f` is a continuous bounded
representative of the `Lᵖ` heat semigroup slice `heatSemigroup hp ⟨t, ht.le⟩ f`. -/
theorem heatSemigroup_ae_eq_heatKernelConvolutionLpBCFL {t : ℝ} (ht : 0 < t) (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    (heatSemigroup hp ⟨t, ht.le⟩ f : E → F) =ᵐ[volume]
      (heatKernelConvolutionLpBCFL ht hp f : E → F) := by
  have ht0 : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := Subtype.coe_ne_coe.1 ht.ne'
  filter_upwards [heatSemigroup_ae_eq_convolution_coeFn hp ht0 f] with x hx
  rwa [heatKernelConvolutionLpBCFL_apply]

/-- **Instantaneous parabolic Hölder smoothing of the `Lᵖ` heat semigroup.** For `1 ≤ p < ∞`,
`0 < a < b`, and `α ≤ 1`, heat convolution defines a continuous linear smoothing operator
`Lp F p volume →L[ℝ] ParabolicC2HolderSpace α E F hab` on the closed slab `E × [a, b]`, factoring
through `heatKernelConvolutionLpBCFL` at `a / 2 > 0`, `heatCauchyPotentialBCFL` on
`[a - a / 2, b - a / 2]`, and isometric time shift `+(a / 2)`. -/
def heatSemigroupParabolicHolderL (hab : a < b) (ha : 0 < a) (hα : α ≤ 1) (hp : p ≠ ∞) :
    Lp F p (volume : Measure E) →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  (midpointTimeShiftCLM hab).comp
    ((heatCauchyPotentialBCFL (sub_lt_sub_right hab (a / 2))
        (by linarith : 0 < a - a / 2) hα).comp
      (heatKernelConvolutionLpBCFL (half_pos ha) hp))

omit [CompleteSpace F] in
/-- Definitional unfolding of `heatSemigroupParabolicHolderL` at `q : slab a b` as
`heatCauchyPotentialBCFL` applied to `heatKernelConvolutionLpBCFL (half_pos ha) hp f` at the
shifted slab point `(slabTimeShift (a / 2) rfl rfl).symm q`. -/
theorem heatSemigroupParabolicHolderL_def (hab : a < b) (ha : 0 < a) (hα : α ≤ 1) (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) (q : slab (E := E) a b) :
    heatSemigroupParabolicHolderL hab ha hα hp f q =
      heatCauchyPotentialBCFL (sub_lt_sub_right hab (a / 2)) (by linarith : 0 < a - a / 2) hα
        (heatKernelConvolutionLpBCFL (half_pos ha) hp f)
        ((slabTimeShift (a / 2) rfl rfl).symm q) := by
  rw [heatSemigroupParabolicHolderL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    midpointTimeShiftCLM_apply]

/-- Pointwise evaluation of `heatSemigroupParabolicHolderL hab ha hα hp f` at `q : slab a b`
equals `(heatKernel q.time ⋆ (f : E → F)) q.space`. -/
@[simp, grind =]
theorem heatSemigroupParabolicHolderL_apply {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) (q : slab (E := E) a b) :
    heatSemigroupParabolicHolderL hab ha hα hp f q =
      (heatKernel (q : ParabolicSpaceTime E).time ⋆ (f : E → F))
        (q : ParabolicSpaceTime E).space := by
  rw [heatSemigroupParabolicHolderL_def, heatCauchyPotentialBCFL_eq_convolution,
    time_midpointSlabTimeShift_symm, space_midpointSlabTimeShift_symm]
  have hfun : (heatKernelConvolutionLpBCFL (half_pos ha) hp f : E → F) =
      heatKernel (a / 2) ⋆ (f : E → F) :=
    funext (heatKernelConvolutionLpBCFL_apply (half_pos ha) hp f)
  have hq_time : a ≤ (q : ParabolicSpaceTime E).time := coe_slabTime q ▸ (slabTime q).2.1
  have hassoc := congrFun (heatKernel_convolution_Lp_assoc
    (by linarith : 0 < (q : ParabolicSpaceTime E).time - a / 2) (half_pos ha) f)
    (q : ParabolicSpaceTime E).space
  rw [sub_add_cancel] at hassoc
  rw [hfun, ← hassoc]

/-- Pointwise evaluation of the spatial trace of `heatSemigroupParabolicHolderL` on any slice
`t ∈ [a, b]`. -/
theorem spatialTrace_heatSemigroupParabolicHolderL_apply {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) (t : Icc a b) (x : E) :
    (heatSemigroupParabolicHolderL hab ha hα hp f).spatialTrace t x =
      (heatKernel (t : ℝ) ⋆ (f : E → F)) x := by simp

omit [CompleteSpace F] in
/-- The smoothed `Lᵖ` heat evolution `heatSemigroupParabolicHolderL` solves the classical heat
equation `∂_t u = Δ_x u` at every point of the closed slab `E × [a, b]`. -/
theorem timeDerivL_heatSemigroupParabolicHolderL_eq_laplacian {hab : a < b} {ha : 0 < a}
    {hα : α ≤ 1} (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) (q : slab (E := E) a b) :
    timeDerivL (heatSemigroupParabolicHolderL hab ha hα hp f) q =
      Δ (fun y ↦ heatSemigroupParabolicHolderL hab ha hα hp f (slabMk y (slabTime q)))
        (q : ParabolicSpaceTime E).space :=
  timeDerivL_eq_laplacian_of_eq_midpointTimeShiftCLM
    (timeDerivL_heatCauchyPotentialBCFL_eq_laplacian
      (hab := sub_lt_sub_right hab (a / 2)) (ha := by linarith) (hα := hα)
      (heatKernelConvolutionLpBCFL (half_pos ha) hp f))
    (by simp only [heatSemigroupParabolicHolderL, ContinuousLinearMap.comp_apply]) q

/-- On scalar Euclidean space `EuclideanSpace ℝ ι`, `heatSemigroupParabolicHolderL` is annihilated
by the heat operator `∂_t - Δ` across `EuclideanSpace ℝ ι × [a, b]`. -/
theorem euclideanParabolicOperatorL_heatSemigroupParabolicHolderL
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hab : a < b) (ha : 0 < a) (hα : α ≤ 1) (hp : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure (EuclideanSpace ℝ ι))) :
    euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0
      (heatSemigroupParabolicHolderL hab ha hα hp f) = 0 :=
  euclideanParabolicOperatorL_eq_zero_of_timeDerivL_eq_laplacian
    (timeDerivL_heatSemigroupParabolicHolderL_eq_laplacian hp f)

/-- For every `f ∈ Lᵖ(E; F)` (`1 ≤ p < ∞`) and every time `t ∈ [a, b]` (`0 < a < b`), the spatial
slice `x ↦ heatSemigroupParabolicHolderL hab ha hα hp f (slabMk x t)` is an almost-everywhere
representative of the `Lᵖ` contraction semigroup slice
`heatSemigroup hp ⟨t, (ha.trans_le t.2.1).le⟩ f`. -/
theorem heatSemigroup_ae_eq_heatSemigroupParabolicHolderL {hab : a < b} {ha : 0 < a} {hα : α ≤ 1}
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) (t : Icc a b) :
    (heatSemigroup hp ⟨t, (ha.trans_le t.2.1).le⟩ f : E → F) =ᵐ[volume]
      fun x ↦ heatSemigroupParabolicHolderL hab ha hα hp f (slabMk x t) := by
  have ht0 : (⟨(t : ℝ), (ha.trans_le t.2.1).le⟩ : ℝ≥0) ≠ 0 :=
    Subtype.coe_ne_coe.1 (ha.trans_le t.2.1).ne'
  filter_upwards [heatSemigroup_ae_eq_convolution_coeFn hp ht0 f] with x hx
  rwa [heatSemigroupParabolicHolderL_apply, space_slabMk, time_slabMk]

/-- Non-vacuity witness: on any nontrivial finite-dimensional real inner product space `E` and
nontrivial real Banach space `F`, both positive-slab parabolic Hölder smoothing operators
`heatCauchyPotentialBCFL` and `heatSemigroupParabolicHolderL` are nonzero continuous linear
operators for every `0 < a < b`, `α ≤ 1`, and `1 ≤ p < ∞`. -/
theorem exists_heatCauchyPotentialBCFL_and_heatSemigroupParabolicHolderL_ne_zero
    [Nontrivial E] [Nontrivial F] (hab : a < b) (ha : 0 < a) (hα : α ≤ 1) (hp : p ≠ ∞) :
    ∃ (x₀ x₁ : E) (g : E →ᵇ F) (f : Lp F p (volume : Measure E)),
      x₀ ≠ x₁ ∧
      heatCauchyPotentialBCFL hab ha hα g ≠ 0 ∧
      heatSemigroupParabolicHolderL hab ha hα hp f ≠ 0 ∧
      heatCauchyPotentialBCFL (E := E) (F := F) hab ha hα ≠ 0 ∧
      heatSemigroupParabolicHolderL (E := E) (F := F) hab ha hα hp ≠ 0 := by
  obtain ⟨x₀, x₁, hx₀₁⟩ := exists_pair_ne E
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let p₀ : slab (E := E) a b := slabMk 0 ⟨a, left_mem_Icc.2 hab.le⟩
  let g : E →ᵇ F := BoundedContinuousFunction.const E v
  have hg_eval : heatCauchyPotentialBCFL hab ha hα g p₀ = v := by
    rw [heatCauchyPotentialBCFL_apply]
    simp only [g, BoundedContinuousFunction.const_apply, heatCauchyPotential_def,
      integral_smul_const, integral_heatKernel one_pos, one_smul]
  have hg_ne : heatCauchyPotentialBCFL hab ha hα g ≠ 0 := fun h0 ↦
    hv (by rw [← hg_eval, h0, ParabolicC2HolderSpace.zero_apply])
  let s : Set E := ball (0 : E) 1
  have hf_mem : MemLp (s.indicator fun _ ↦ v) p volume :=
    memLp_indicator_const p measurableSet_ball.nullMeasurableSet v
      (Or.inr (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne)
  let f : Lp F p (volume : Measure E) := hf_mem.toLp (s.indicator fun _ ↦ v)
  have hf_eval : heatSemigroupParabolicHolderL hab ha hα hp f p₀ ≠ 0 := by
    rw [heatSemigroupParabolicHolderL_apply]
    simp only [p₀, space_slabMk, time_slabMk]
    rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl
      hf_mem.coeFn_toLp, convolution_def]
    have hint_eq : (fun z : E ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (heatKernel a z)
        (s.indicator (fun _ ↦ v) (0 - z))) = fun z ↦ (s.indicator (heatKernel a) z) • v := by
      ext z; simp only [ContinuousLinearMap.lsmul_apply, zero_sub]
      by_cases hz : z ∈ s
      · have hneg : -z ∈ s := by simpa [s] using hz
        simp [hz, hneg]
      · have hneg : -z ∉ s := by simpa [s] using hz
        simp [hz, hneg]
    rw [hint_eq, integral_smul_const, smul_ne_zero_iff]
    refine ⟨?_, hv⟩
    rw [integral_indicator measurableSet_ball]
    exact ((setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ (heatKernel_pos ha z).le)
      (integrable_heatKernel ha).integrableOn).2 (by
        have hsupp : Function.support (heatKernel a : E → ℝ) = univ :=
          eq_univ_iff_forall.2 fun z ↦ (heatKernel_pos ha z).ne'
        rw [hsupp, univ_inter]
        exact measure_ball_pos volume 0 one_pos)).ne'
  have hf_ne : heatSemigroupParabolicHolderL hab ha hα hp f ≠ 0 := fun h0 ↦
    hf_eval (by rw [h0, ParabolicC2HolderSpace.zero_apply])
  exact ⟨x₀, x₁, g, f, hx₀₁, hg_ne, hf_ne,
    fun hL ↦ hg_ne (by rw [hL, _root_.zero_apply]),
    fun hL ↦ hf_ne (by rw [hL, _root_.zero_apply])⟩

end LpSmoothing

end PDE
