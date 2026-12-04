module

public import PaperLib.Analysis.Fourier.CircleDistribution.SobolevDuality
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Riesz-Duality Characterization, $C^m$ Multipliers, and Gagliardo–Slobodeckij Equivalence

This module establishes the Riesz-duality characterization of negative-order homogeneous Sobolev
distributions $\dot{H}^{-s}(\mathbb{T}_T, \mathbb{K})$, general forward-to-negative duality
transfer for smooth multipliers, integer-order $C^m(\mathbb{T}_T)$ multiplier bounds on
$\dot{H}^m_0$ and $\dot{H}^{-m}_0$, and equivalence of the Gagliardo–Slobodeckij squared seminorm
with the $\dot{H}^\theta(\mathbb{T}_T)$ squared seminorm for $0 < \theta < 1$, under standard Lean
axioms.

## Main declarations

* `AddCircle.homogeneousSobolevNorm_sub_const`,
  `AddCircle.memHomogeneousSobolev_neg_of_meanFree_bound`,
  `AddCircle.homogeneousSobolevNorm_neg_le_of_meanFree_bound`,
  `AddCircle.memHomogeneousSobolev_neg_of_bound`,
  `AddCircle.homogeneousSobolevNorm_neg_le_of_bound`: constant-shift invariance and Riesz-duality
  characterization of $\dot{H}^{-s}(\mathbb{T}_T, \mathbb{K})$.
* `AddCircle.distribMul_memHomogeneousSobolev_neg_of_forward_bound`,
  `AddCircle.homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_of_forward_bound`,
  `AddCircle.SmoothMap.homogeneousSobolevNorm_mul_neg_le_of_forward_bound`: duality transfer from
  positive-order smooth multiplier estimates to negative-order distributional multipliers.
* `AddCircle.circleNatMultiplierConst`,
  `AddCircle.SmoothMap.homogeneousSobolevNorm_mul_le_nat`,
  `AddCircle.distribMul_memHomogeneousSobolev_neg_nat`,
  `AddCircle.homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_nat`,
  `AddCircle.SmoothMap.homogeneousSobolevNorm_mul_neg_le_nat`: integer-order $C^m(\mathbb{T}_T)$
  multiplier bounds on $\dot{H}^m$ and $\dot{H}^{-m}$.
* `AddCircle.gagliardoSqSeminorm`, `AddCircle.gagliardoLowerConst`,
  `AddCircle.gagliardoUpperConst`, `AddCircle.gagliardoLowerConst_le_upper`,
  `AddCircle.SmoothMap.lintegral_gagliardo_bounds`,
  `AddCircle.SmoothMap.gagliardoSqSeminorm_equiv`: Gagliardo–Slobodeckij squared seminorm and
  two-sided equivalence with $\dot{H}^\theta(\mathbb{T}_T)$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace AddCircle

/-! ### Private `RCLike`, integral, and `L²` helpers -/

private theorem rclikeMap_mul_gs {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    RCLike.map 𝕜 ℂ (x * y) = RCLike.map 𝕜 ℂ x * RCLike.map 𝕜 ℂ y := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · simp [RCLike.map_apply, RCLike.im_eq_zero h0]
  · exact (RCLike.complexRingEquiv h1).map_mul x y

private theorem rclikeMap_algebraMap_gs {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    RCLike.map 𝕜 ℂ (algebraMap ℝ 𝕜 r) = (r : ℂ) := by
  simp [RCLike.map_apply, RCLike.algebraMap_eq_ofReal]

private theorem norm_rclikeMap_gs {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖RCLike.map 𝕜 ℂ z‖ = ‖z‖ := by
  rw [RCLike.map_apply]; exact RCLike.norm_to_complex z

private theorem rclikeMap_injective_gs {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (RCLike.map 𝕜 ℂ) := fun _ _ hxy ↦
  RCLike.ext (by simpa [RCLike.map_apply] using congr_arg Complex.re hxy)
    (by simpa [RCLike.map_apply] using congr_arg Complex.im hxy)

private theorem rclikeMap_I_of_im_eq_one_gs {𝕜 : Type*} [RCLike 𝕜]
    (h1 : RCLike.im (RCLike.I : 𝕜) = 1) : RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) = Complex.I := by
  rw [RCLike.map_apply, RCLike.I_re, h1]; simp

private def complexToRCLike_gs (𝕜 : Type*) [RCLike 𝕜] (z : ℂ) : 𝕜 :=
  z.re • (1 : 𝕜) + z.im • (RCLike.I : 𝕜)

private theorem rclikeMap_complexToRCLike_gs {𝕜 : Type*} [RCLike 𝕜]
    (h1 : RCLike.im (RCLike.I : 𝕜) = 1) (z : ℂ) :
    RCLike.map 𝕜 ℂ (complexToRCLike_gs 𝕜 z) = z := by
  rw [complexToRCLike_gs, map_add, (RCLike.map 𝕜 ℂ).map_smul, (RCLike.map 𝕜 ℂ).map_smul,
    rclikeMap_I_of_im_eq_one_gs h1]
  exact Complex.ext (by simp [RCLike.map_apply]) (by simp [RCLike.map_apply])

private theorem integrable_complex_of_continuous {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem smoothMap_finset_sum_apply_gs {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (f : ι → SmoothMap T 𝕜) (x : AddCircle T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum ({ toFun := (· x), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    SmoothMap T 𝕜 →+ 𝕜) f s

private theorem l2_norm_add_le {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (f g : AddCircle T → 𝕜) (hf : MemLp f 2 (haarAddCircle (T := T)))
    (hg : MemLp g 2 (haarAddCircle (T := T))) :
    Real.sqrt (∫ x, ‖f x + g x‖ ^ 2 ∂haarAddCircle) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) +
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂haarAddCircle) := by
  have hmem : MemLp (↑(hf.toLp f + hg.toLp g) : AddCircle T → 𝕜) 2 haarAddCircle := Lp.memLp _
  have hsq : ∫ x, ‖f x + g x‖ ^ 2 ∂haarAddCircle =
      ∫ x, ‖(↑(hf.toLp f + hg.toLp g) : AddCircle T → 𝕜) x‖ ^ 2 ∂haarAddCircle :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
        with x h1 h2 h3; rw [h1, Pi.add_apply, h2, h3])
  have hto : hmem.toLp (↑(hf.toLp f + hg.toLp g)) = hf.toLp f + hg.toLp g := by
    ext1; exact hmem.coeFn_toLp
  calc Real.sqrt (∫ x, ‖f x + g x‖ ^ 2 ∂haarAddCircle) = ‖hf.toLp f + hg.toLp g‖ := by
        rw [hsq, ← hmem.norm_toLp_sq, hto, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := norm_add_le _ _
    _ = _ := by rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)),
        ← Real.sqrt_sq (norm_nonneg (hg.toLp g)), hf.norm_toLp_sq, hg.norm_toLp_sq]

private theorem l2_norm_finset_sum_le {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    {ι : Type*} (s : Finset ι) (f : ι → AddCircle T → 𝕜)
    (hf : ∀ i ∈ s, MemLp (f i) 2 (haarAddCircle (T := T))) :
    Real.sqrt (∫ x, ‖∑ i ∈ s, f i x‖ ^ 2 ∂haarAddCircle) ≤
      ∑ i ∈ s, Real.sqrt (∫ x, ‖f i x‖ ^ 2 ∂haarAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hft : ∀ i ∈ t, MemLp (f i) 2 (haarAddCircle (T := T)) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact (l2_norm_add_le (f a) (fun x ↦ ∑ i ∈ t, f i x)
      (hf a (Finset.mem_insert_self a t)) (memLp_finsetSum t hft)).trans
      (add_le_add le_rfl (ih hft))

private theorem sSup_iteratedDeriv_nonneg {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (f : AddCircle T → 𝕜) :
    0 ≤ sSup (range fun x : ℝ ↦
      ‖_root_.iteratedDeriv k (fun y : ℝ ↦ f (y : AddCircle T)) x‖) :=
  Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; positivity)

private theorem sum_choose_mul_pow (m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k) = (1 + x) ^ m := by
  rw [add_comm 1 x, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]

/-! ### Reusable Hölder-norm and `L²`/Sobolev auxiliary bounds -/

/-- The Hölder seminorm on `ℝ → 𝕜` is always nonnegative. -/
theorem circleHolderSeminorm_nonneg {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) (G : ℝ → 𝕜) :
    0 ≤ circleHolderSeminorm θ G := by
  rw [circleHolderSeminorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; positivity)

/-- The periodic Hölder norm `circleHolderNorm T s f` is always nonnegative. -/
theorem circleHolderNorm_nonneg (T : ℝ) {𝕜 : Type*} [RCLike 𝕜] (s : ℝ) (f : AddCircle T → 𝕜) :
    0 ≤ circleHolderNorm T s f := by
  rw [circleHolderNorm_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ sSup_iteratedDeriv_nonneg k f) ?_
  split_ifs
  · exact le_rfl
  · exact circleHolderSeminorm_nonneg _ _

/-- Every $C^k$ seminorm with `k ≤ ⌊s⌋₊` is bounded above by the $C^s$ Hölder norm. -/
theorem smoothSeminorm_le_circleHolderNorm_of_le {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    {s : ℝ} {k : ℕ} (hk : k ≤ ⌊s⌋₊) (α : SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 k α ≤ circleHolderNorm T s α := by
  rw [smoothSeminorm_apply, circleHolderNorm_def]
  have htail : 0 ≤ if s = (⌊s⌋₊ : ℝ) then (0 : ℝ) else circleHolderSeminorm (s - ⌊s⌋₊)
      (_root_.iteratedDeriv ⌊s⌋₊ fun y : ℝ ↦ α (y : AddCircle T)) := by
    split_ifs
    · exact le_rfl
    · exact circleHolderSeminorm_nonneg _ _
  exact (Finset.single_le_sum (fun j _ ↦ sSup_iteratedDeriv_nonneg j α)
    (Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr hk))).trans (le_add_of_nonneg_right htail)

/-- Triangle inequality for the homogeneous Sobolev seminorm over finite sums of smooth maps. -/
theorem homogeneousSobolevNorm_finset_sum_le {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    {ι : Type*} (r : ℝ) (s : Finset ι) (f : ι → SmoothMap T 𝕜) :
    homogeneousSobolevNorm r (ofSmoothMap (∑ i ∈ s, f i)) ≤
      ∑ i ∈ s, homogeneousSobolevNorm r (ofSmoothMap (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ofSmoothMap_add]
    exact (homogeneousSobolevNorm_add_le ((f a).memHomogeneousSobolev r)
      ((∑ i ∈ t, f i).memHomogeneousSobolev r)).trans (by gcongr)

private theorem integral_iteratedDeriv_eq_zero_of_meanFree {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    [Fact (0 < T)] {k : ℕ} (φ : SmoothMap T 𝕜) (hφ : ∫ x, φ x ∂haarAddCircle = 0) :
    ∫ x, φ.iteratedDeriv k x ∂haarAddCircle = 0 := by
  cases k with
  | zero => simpa using hφ
  | succ k => rw [SmoothMap.iteratedDeriv_succ]; exact integral_deriv_eq_zero _

/-- For a mean-free smooth map `φ`, the $L^2$ norm of its `k`-th derivative is bounded by
`(2π / T)^k` times its $\dot{H}^s$ norm whenever `k ≤ s`. -/
theorem SmoothMap.l2_norm_iteratedDeriv_le_homogeneousSobolev {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    [Fact (0 < T)] {k : ℕ} {s : ℝ} (hks : (k : ℝ) ≤ s) (φ : SmoothMap T 𝕜)
    (hφ : ∫ x, φ x ∂haarAddCircle = 0) :
    Real.sqrt (∫ x, ‖φ.iteratedDeriv k x‖ ^ 2 ∂haarAddCircle) ≤
      (2 * Real.pi / T) ^ k * homogeneousSobolevNorm s (ofSmoothMap φ) := by
  have hTpos : 0 < T := Fact.out
  have h0 := (homogeneousSobolevSqNorm_zero_ofIntegrable ((φ.iteratedDeriv k).memLp 2)).2
  rw [integral_iteratedDeriv_eq_zero_of_meanFree φ hφ, norm_zero, sq, mul_zero, zero_add,
    ← ofSmoothMap_def, ← distribIteratedDeriv_ofSmoothMap] at h0
  rw [← h0, ← homogeneousSobolevNorm_def,
    show (0 : ℝ) = (k : ℝ) - (k : ℝ) from (sub_self _).symm,
    homogeneousSobolevNorm_distribIteratedDeriv]
  exact mul_le_mul_of_nonneg_left
    (homogeneousSobolevNorm_le_of_le hks (φ.memHomogeneousSobolev s)) (by positivity)

/-! ### Section 1: Riesz-duality characterization of $\dot{H}^{-s}(\mathbb{T}_T)$ -/

section RieszDualityChar
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

/-- Constant shifts leave the homogeneous Sobolev seminorm of a smooth test function unchanged. -/
@[simp] theorem homogeneousSobolevNorm_sub_const (r : ℝ) (φ : SmoothMap T 𝕜) (c : 𝕜) :
    homogeneousSobolevNorm r (ofSmoothMap (φ - SmoothMap.const T c)) =
      homogeneousSobolevNorm r (ofSmoothMap φ) := by
  rw [show ofSmoothMap (φ - SmoothMap.const T c) = ofSmoothMap φ + constDistribution T (-c) by
    rw [ofSmoothMap_sub, sub_eq_add_neg, constDistribution_neg,
      constDistribution_eq_ofSmoothMap_const], homogeneousSobolevNorm_add_constDistribution]

private def dualTestCoeff (s : ℝ) (D : Distribution T 𝕜) (ξ : ℤ) : ℂ :=
  ((|(ξ : ℝ)| ^ (-2 * s) : ℝ) : ℂ) * starRingEnd ℂ (distribFourierCoeffRCLike D ξ)

private def dualTestPoly (s : ℝ) (D : Distribution T 𝕜) (F : Finset ℤ) : SmoothMap T 𝕜 :=
  if (RCLike.I : 𝕜) = 0 then
    ∑ ξ ∈ F, ((dualTestCoeff s D ξ).re • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T ξ) +
      (dualTestCoeff s D ξ).im • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T ξ))
  else
    ∑ ξ ∈ F, complexToRCLike_gs 𝕜 (dualTestCoeff s D ξ) •
      (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T ξ) -
        (RCLike.I : 𝕜) • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T ξ))

private theorem rclikeMap_eval_dualTestPoly (s : ℝ) (D : Distribution T 𝕜) (F : Finset ℤ) :
    RCLike.map 𝕜 ℂ (D (dualTestPoly (T := T) s D F)) =
      ∑ ξ ∈ F, ((|(ξ : ℝ)| ^ (-2 * s) * ‖distribFourierCoeffRCLike D ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [dualTestPoly]
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_add, rclikeMap_mul_gs, rclikeMap_mul_gs,
      rclikeMap_algebraMap_gs, rclikeMap_algebraMap_gs,
      (cos_sin_eval_of_distribFourierCoeffRCLike D ξ).1,
      (cos_sin_eval_of_distribFourierCoeffRCLike D ξ).2,
      distribFourierCoeffRCLike_neg_of_I_eq_zero h0 D ξ]
    let d := distribFourierCoeffRCLike D ξ
    have hd_re : (d + starRingEnd ℂ d) / 2 = (d.re : ℂ) := Complex.ext (by simp [d]) (by simp [d])
    have hd_im : (starRingEnd ℂ d - d) / (2 * Complex.I) = -(d.im : ℂ) :=
      (div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mpr
        (Complex.ext (by simp [d]) (by simp [d]; ring))
    change ((dualTestCoeff s D ξ).re : ℂ) * ((d + starRingEnd ℂ d) / 2) +
      ((dualTestCoeff s D ξ).im : ℂ) * ((starRingEnd ℂ d - d) / (2 * Complex.I)) = _
    rw [hd_re, hd_im, Complex.sq_norm, Complex.normSq_apply]
    simp only [dualTestCoeff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero, d]
    push_cast; ring
  · have hne0 : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by
      have := congr_arg RCLike.im h; rw [h1, RCLike.zero_im] at this; exact one_ne_zero this
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [map_smul, smul_eq_mul, rclikeMap_mul_gs, rclikeMap_complexToRCLike_gs h1,
      map_sub, map_smul, smul_eq_mul, map_sub, rclikeMap_mul_gs,
      rclikeMap_I_of_im_eq_one_gs h1, ← distribFourierCoeffRCLike_def, dualTestCoeff, mul_assoc,
      Complex.conj_mul', Complex.ofReal_mul]
    push_cast; rfl

private theorem rclikeMap_dualTestPoly_apply (s : ℝ) (D : Distribution T 𝕜) {F : Finset ℤ}
    (hFsym : ∀ ξ ∈ F, -ξ ∈ F) (x : AddCircle T) :
    RCLike.map 𝕜 ℂ (dualTestPoly (T := T) s D F x) =
      ∑ ξ ∈ F, dualTestCoeff s D ξ * fourier (-ξ) x := by
  have hfneg : ∀ ξ : ℤ, fourier (-ξ) x =
      (SmoothMap.cosChar T ξ x : ℂ) - Complex.I * (SmoothMap.sinChar T ξ x : ℂ) := fun ξ ↦ by
    simpa [SmoothMap.ofReal_apply, SmoothMap.fourierChar_apply, smul_eq_mul] using
      (congr_arg (· x) (SmoothMap.ofReal_cosChar_sub_I_sinChar T ξ)).symm
  rw [dualTestPoly]
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, smoothMap_finset_sum_apply_gs, map_sum]
    have heach : ∀ ξ : ℤ, RCLike.map 𝕜 ℂ (((dualTestCoeff s D ξ).re •
          SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T ξ) +
        (dualTestCoeff s D ξ).im • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T ξ)) x) =
          ((dualTestCoeff s D ξ * fourier (-ξ) x).re : ℂ) := fun ξ ↦ by
      simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply,
        RCLike.real_smul_eq_coe_mul, map_add, rclikeMap_mul_gs, rclikeMap_algebraMap_gs, hfneg]
      exact Complex.ext (by simp) (by simp)
    simp_rw [heach]
    have hconj : ∀ ξ : ℤ, starRingEnd ℂ (dualTestCoeff s D ξ * fourier (-ξ) x) =
        dualTestCoeff s D (-ξ) * fourier (-(-ξ)) x := fun ξ ↦ by
      rw [map_mul, fourier_neg, neg_neg, dualTestCoeff, dualTestCoeff, map_mul,
        Complex.conj_ofReal, Int.cast_neg, abs_neg,
        distribFourierCoeffRCLike_neg_of_I_eq_zero h0 D ξ, Complex.conj_conj,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    have him0 : (∑ ξ ∈ F, dualTestCoeff s D ξ * fourier (-ξ) x).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        rw [map_sum]; simp_rw [hconj]
        exact Finset.sum_bij (fun ξ _ ↦ -ξ) hFsym (fun _ _ _ _ h ↦ neg_inj.mp h)
          (fun ξ hξ ↦ ⟨-ξ, hFsym ξ hξ, neg_neg ξ⟩) (fun _ _ ↦ rfl))
    exact Complex.ext (by simp) (by simpa using him0.symm)
  · have hne0 : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by
      have := congr_arg RCLike.im h; rw [h1, RCLike.zero_im] at this; exact one_ne_zero this
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, smoothMap_finset_sum_apply_gs, map_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [IsSMulApply.smul_apply, IsSubApply.sub_apply, SmoothMap.ofRealRCLike_apply,
      smul_eq_mul, rclikeMap_mul_gs, rclikeMap_complexToRCLike_gs h1, map_sub,
      rclikeMap_I_of_im_eq_one_gs h1, rclikeMap_algebraMap_gs, hfneg]

private theorem integral_dualTestPoly_eq_zero (s : ℝ) (D : Distribution T 𝕜) {F : Finset ℤ}
    (hFsym : ∀ ξ ∈ F, -ξ ∈ F) (hF0 : (0 : ℤ) ∉ F) :
    ∫ x, dualTestPoly (T := T) s D F x ∂haarAddCircle = 0 := by
  apply rclikeMap_injective_gs
  rw [← (RCLike.map 𝕜 ℂ).integral_comp_comm (dualTestPoly (T := T) s D F).integrable, map_zero]
  simp_rw [rclikeMap_dualTestPoly_apply s D hFsym]
  rw [integral_finsetSum F
    (f := fun ξ (x : AddCircle T) ↦ dualTestCoeff s D ξ * fourier (-ξ) x) fun ξ _ ↦
      integrable_complex_of_continuous (continuous_const.mul (fourier (-ξ)).continuous)]
  refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
  have h0 := congr_fun (fourierCoeff_const (T := T) (1 : ℂ)) ξ
  simp only [fourierCoeff, smul_eq_mul, mul_one, Pi.single_apply] at h0
  rw [integral_const_mul, h0.trans (ite_eq_right_iff.mpr fun h ↦ absurd h.symm
    fun h' ↦ hF0 (h' ▸ hξ)), mul_zero]

private theorem homogeneousSobolevSqNorm_dualTestPoly (s : ℝ) (D : Distribution T 𝕜)
    {F : Finset ℤ} (hFsym : ∀ ξ ∈ F, -ξ ∈ F) (hF0 : (0 : ℤ) ∉ F) :
    homogeneousSobolevSqNorm s (ofSmoothMap (dualTestPoly (T := T) s D F)) =
      ∑ ξ ∈ F, |(ξ : ℝ)| ^ (-2 * s) * ‖distribFourierCoeffRCLike D ξ‖ ^ 2 := by
  have hfc : ∀ η : ℤ,
      distribFourierCoeffRCLike (ofSmoothMap (dualTestPoly (T := T) s D F)) η =
        if -η ∈ F then dualTestCoeff s D (-η) else 0 := fun η ↦ by
    rw [distribFourierCoeffRCLike_ofSmoothMap]
    simp_rw [rclikeMap_dualTestPoly_apply s D hFsym, fourierCoeff, smul_eq_mul, Finset.mul_sum,
      show ∀ (x : AddCircle T) (ξ : ℤ),
        fourier (-η) x * (dualTestCoeff s D ξ * fourier (-ξ) x) =
          dualTestCoeff s D ξ * (fourier (-η) x * fourier (-ξ) x) from fun _ _ ↦ by ring]
    rw [integral_finsetSum F
      (f := fun ξ (x : AddCircle T) ↦ dualTestCoeff s D ξ * (fourier (-η) x * fourier (-ξ) x))
      fun ξ _ ↦ integrable_complex_of_continuous
        (continuous_const.mul ((fourier (-η)).continuous.mul (fourier (-ξ)).continuous))]
    have hterm : ∀ ξ ∈ F,
        ∫ x : AddCircle T, dualTestCoeff s D ξ * (fourier (-η) x * fourier (-ξ) x)
          ∂haarAddCircle = if ξ = -η then dualTestCoeff s D (-η) else 0 := fun ξ _ ↦ by
      have hff : (∫ x : AddCircle T, fourier (-η) x * fourier (-ξ) x ∂haarAddCircle) =
          if -ξ = η then 1 else 0 := by
        simpa [fourierCoeff, smul_eq_mul, mul_comm (fourier (-η) _), eq_comm, Pi.single_apply]
          using congr_fun (fourierCoeff_fourier (T := T) (-ξ)) η
      rw [integral_const_mul, hff]
      by_cases hξη : ξ = -η
      · subst hξη; simp
      · simp [hξη, show -ξ ≠ η by omega]
    rw [Finset.sum_congr rfl hterm]; exact Finset.sum_ite_eq' F (-η) _
  rw [homogeneousSobolevSqNorm_def]
  have hterm : ∀ η : ℤ,
      (if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ (2 * s)) *
          ‖distribFourierCoeffRCLike (ofSmoothMap (dualTestPoly (T := T) s D F)) η‖ ^ 2 =
        if η ∈ F then |(η : ℝ)| ^ (-2 * s) * ‖distribFourierCoeffRCLike D (-η)‖ ^ 2 else 0 := by
    intro η; rw [hfc η]
    by_cases hη : η = 0
    · subst hη; simp [hF0]
    · have hpos : (0 : ℝ) < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
      by_cases hmem : η ∈ F
      · simp only [hη, ↓reduceIte, hFsym η hmem, hmem, dualTestCoeff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Int.cast_neg, abs_neg,
          RCLike.norm_conj, mul_pow, ← Real.rpow_natCast (|(η : ℝ)| ^ (-2 * s)) 2,
          ← Real.rpow_mul hpos.le, ← mul_assoc, ← Real.rpow_add hpos]
        congr 2; rw [show 2 * s + -2 * s * ((2 : ℕ) : ℝ) = -2 * s by push_cast; ring]
      · simp [hη, show -η ∉ F from fun h ↦ hmem (by simpa using hFsym (-η) h), hmem]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := F) fun η hη ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hη]
  exact Finset.sum_bij (fun η _ ↦ -η) hFsym (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun ξ hξ ↦ ⟨-ξ, hFsym ξ hξ, neg_neg ξ⟩) (fun η hη ↦ by simp [hη, abs_neg])

private theorem sum_homWeight_neg_le_sq_of_bound {s : ℝ} {D : Distribution T 𝕜} {M : ℝ}
    (hbound : ∀ φ : SmoothMap T 𝕜, ∫ x, φ x ∂haarAddCircle = 0 →
      ‖D φ‖ ≤ M * homogeneousSobolevNorm s (ofSmoothMap φ))
    (F : Finset ℤ) :
    ∑ ξ ∈ F, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * (-s))) *
        ‖distribFourierCoeffRCLike D ξ‖ ^ 2 ≤ M ^ 2 := by
  let F0 := F.erase 0
  let Fsym := F0 ∪ F0.image Neg.neg
  have hFsym : ∀ ξ ∈ Fsym, -ξ ∈ Fsym := fun ξ hξ ↦ by
    rcases Finset.mem_union.mp hξ with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ξ, h1, rfl⟩)
    · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp h2; exact Finset.mem_union_left _ (by simpa)
  have hF0 : (0 : ℤ) ∉ Fsym := fun h0 ↦ by
    rcases Finset.mem_union.mp h0 with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · obtain ⟨η, hη, _⟩ := Finset.mem_image.mp h2; exact (Finset.mem_erase.mp hη).1 (by omega)
  let Φ := dualTestPoly (T := T) s D Fsym
  let S : ℝ := ∑ ξ ∈ Fsym, |(ξ : ℝ)| ^ (-2 * s) * ‖distribFourierCoeffRCLike D ξ‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnormΦ : ‖D Φ‖ = S := by
    have hsumC : (∑ ξ ∈ Fsym,
        ((|(ξ : ℝ)| ^ (-2 * s) * ‖distribFourierCoeffRCLike D ξ‖ ^ 2 : ℝ) : ℂ)) = (S : ℂ) := by
      dsimp only [S]; push_cast; rfl
    rw [← norm_rclikeMap_gs, rclikeMap_eval_dualTestPoly, hsumC, Complex.norm_real,
      Real.norm_of_nonneg hS0]
  have hineq : S ≤ M * Real.sqrt S := by
    have hb := hbound Φ (integral_dualTestPoly_eq_zero s D hFsym hF0)
    rwa [hnormΦ, homogeneousSobolevNorm_def, homogeneousSobolevSqNorm_dualTestPoly s D hFsym hF0]
      at hb
  have hSM : S ≤ M ^ 2 := by
    by_cases hS : S = 0
    · rw [hS]; positivity
    · have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr (lt_of_le_of_ne hS0 (Ne.symm hS))
      exact (Real.sq_sqrt hS0).symm.trans_le
        (pow_le_pow_left₀ hsqrt_pos.le (by nlinarith [Real.mul_self_sqrt hS0]) 2)
  calc ∑ ξ ∈ F, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * (-s))) *
        ‖distribFourierCoeffRCLike D ξ‖ ^ 2
      = ∑ ξ ∈ F0, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * (-s))) *
          ‖distribFourierCoeffRCLike D ξ‖ ^ 2 :=
        (Finset.sum_subset (Finset.erase_subset 0 F) fun ξ hξ1 hξ2 ↦ by
          obtain rfl : ξ = 0 := by by_contra hne; exact hξ2 (Finset.mem_erase.mpr ⟨hne, hξ1⟩)
          simp).symm
    _ ≤ ∑ ξ ∈ Fsym, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * (-s))) *
          ‖distribFourierCoeffRCLike D ξ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ by split_ifs <;> positivity
    _ = S := Finset.sum_congr rfl fun ξ hξ ↦ by
        simp [show ξ ≠ 0 from fun h ↦ hF0 (h ▸ hξ), show 2 * (-s) = -2 * s by ring]
    _ ≤ M ^ 2 := hSM

/-- **Riesz-duality characterization (membership, mean-free test form)**. -/
theorem memHomogeneousSobolev_neg_of_meanFree_bound {s : ℝ} {D : Distribution T 𝕜} {M : ℝ}
    (_hM : 0 ≤ M)
    (hbound : ∀ φ : SmoothMap T 𝕜, ∫ x, φ x ∂haarAddCircle = 0 →
      ‖D φ‖ ≤ M * homogeneousSobolevNorm s (ofSmoothMap φ)) :
    MemHomogeneousSobolev (-s) D :=
  (memHomogeneousSobolev_iff (-s) D).mpr <|
    summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity)
      (sum_homWeight_neg_le_sq_of_bound hbound)

/-- **Riesz-duality characterization (norm bound, mean-free test form)**. -/
theorem homogeneousSobolevNorm_neg_le_of_meanFree_bound {s : ℝ} {D : Distribution T 𝕜} {M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ φ : SmoothMap T 𝕜, ∫ x, φ x ∂haarAddCircle = 0 →
      ‖D φ‖ ≤ M * homogeneousSobolevNorm s (ofSmoothMap φ)) :
    homogeneousSobolevNorm (-s) D ≤ M := by
  rw [homogeneousSobolevNorm_def, homogeneousSobolevSqNorm_def]
  exact (Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ ↦ by split_ifs <;> positivity)
    (sum_homWeight_neg_le_sq_of_bound hbound))).trans_eq (Real.sqrt_sq hM)

/-- **Riesz-duality characterization (membership)**: boundedness against `‖φ‖_{\dot{H}^s}`
implies `MemHomogeneousSobolev (-s) D`. -/
theorem memHomogeneousSobolev_neg_of_bound {s : ℝ} {D : Distribution T 𝕜} {M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ φ : SmoothMap T 𝕜, ‖D φ‖ ≤ M * homogeneousSobolevNorm s (ofSmoothMap φ)) :
    MemHomogeneousSobolev (-s) D :=
  memHomogeneousSobolev_neg_of_meanFree_bound hM fun φ _ ↦ hbound φ

/-- **Riesz-duality characterization (norm bound)**: `‖D φ‖ ≤ M * ‖φ‖_{\dot{H}^s}` implies
`homogeneousSobolevNorm (-s) D ≤ M`. -/
theorem homogeneousSobolevNorm_neg_le_of_bound {s : ℝ} {D : Distribution T 𝕜} {M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ φ : SmoothMap T 𝕜, ‖D φ‖ ≤ M * homogeneousSobolevNorm s (ofSmoothMap φ)) :
    homogeneousSobolevNorm (-s) D ≤ M :=
  homogeneousSobolevNorm_neg_le_of_meanFree_bound hM fun φ _ ↦ hbound φ

end RieszDualityChar

/-! ### Section 2: Duality bridge and integer-order $C^m(\mathbb{T}_T)$ multiplier bounds -/

section NatMultiplier
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

private theorem distribMul_neg_of_forward_bound_aux (α : SmoothMap T 𝕜) {s C : ℝ} (hC : 0 ≤ C)
    (hfwd : ∀ φ : SmoothMap T 𝕜, ∫ x, φ x ∂haarAddCircle = 0 →
      homogeneousSobolevNorm s (ofSmoothMap (α * φ)) ≤
        C * homogeneousSobolevNorm s (ofSmoothMap φ))
    (u : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    MemHomogeneousSobolev (-s) (distribMul α u.toDist) ∧
      homogeneousSobolevNorm (-s) (meanFreeProj T (distribMul α u.toDist)) ≤ C * ‖u‖ := by
  let D := meanFreeProj T (distribMul α u.toDist)
  have hM : 0 ≤ C * ‖u‖ := mul_nonneg hC (norm_nonneg u)
  have hbound : ∀ φ : SmoothMap T 𝕜,
      ‖D φ‖ ≤ (C * ‖u‖) * homogeneousSobolevNorm s (ofSmoothMap φ) := fun φ ↦ by
    let c : 𝕜 := ∫ x, φ x ∂haarAddCircle
    let ψ : SmoothMap T 𝕜 := φ - SmoothMap.const T c
    have hψ0 : ∫ x, ψ x ∂haarAddCircle = 0 := by
      rw [show (fun x ↦ ψ x) = fun x ↦ φ x - SmoothMap.const T c x from rfl,
        integral_sub φ.integrable (SmoothMap.const T c).integrable, SmoothMap.coe_const]
      simp [c]
    have hmulc : α * SmoothMap.const T c = c • α := by ext x; simp [smul_eq_mul, mul_comm c]
    have hDφ : D φ = u.toDist (α * ψ) := by
      rw [show D φ = distribMul α u.toDist φ - distribMul α u.toDist 1 * c from
        meanFreeProj_apply _ φ, distribMul_apply, distribMul_apply, mul_one, mul_sub, hmulc,
        map_sub, map_smul, smul_eq_mul, mul_comm c]
    have hdual := ZeroMeanHomogeneousSobolev.norm_toDist_apply_le u (α * ψ)
    rw [neg_neg] at hdual
    rw [hDφ]
    exact hdual.trans <| (mul_le_mul_of_nonneg_left (hfwd ψ hψ0) (norm_nonneg u)).trans_eq
      (by rw [homogeneousSobolevNorm_sub_const]; ring)
  exact ⟨(memHomogeneousSobolev_meanFreeProj (-s) (distribMul α u.toDist)).mp
      (memHomogeneousSobolev_neg_of_bound hM hbound),
    homogeneousSobolevNorm_neg_le_of_bound hM hbound⟩

/-- Duality transfer (membership): a forward $\dot{H}^s_0$ multiplier bound for `α` implies
distributional multiplication by `α` preserves $\dot{H}^{-s}(\mathbb{T}_T)$. -/
theorem distribMul_memHomogeneousSobolev_neg_of_forward_bound (α : SmoothMap T 𝕜) {s C : ℝ}
    (hC : 0 ≤ C)
    (hfwd : ∀ φ : SmoothMap T 𝕜, ∫ x, φ x ∂haarAddCircle = 0 →
      homogeneousSobolevNorm s (ofSmoothMap (α * φ)) ≤
        C * homogeneousSobolevNorm s (ofSmoothMap φ))
    (u : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    MemHomogeneousSobolev (-s) (distribMul α u.toDist) :=
  (distribMul_neg_of_forward_bound_aux α hC hfwd u).1

/-- Duality transfer (norm bound): a forward $\dot{H}^s_0$ multiplier bound for `α` with constant
`C ≥ 0` transfers to $\dot{H}^{-s}_0(\mathbb{T}_T)$ with the same constant `C`. -/
theorem homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_of_forward_bound (α : SmoothMap T 𝕜)
    {s C : ℝ} (hC : 0 ≤ C)
    (hfwd : ∀ φ : SmoothMap T 𝕜, ∫ x, φ x ∂haarAddCircle = 0 →
      homogeneousSobolevNorm s (ofSmoothMap (α * φ)) ≤
        C * homogeneousSobolevNorm s (ofSmoothMap φ))
    (u : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    homogeneousSobolevNorm (-s) (meanFreeProj T (distribMul α u.toDist)) ≤ C * ‖u‖ :=
  (distribMul_neg_of_forward_bound_aux α hC hfwd u).2

/-- Smooth specialization of a negative-order distributional multiplier bound on mean-free
functions. -/
theorem SmoothMap.homogeneousSobolevNorm_mul_neg_le_of_forward_bound {s C : ℝ} (α : SmoothMap T 𝕜)
    {β : SmoothMap T 𝕜} (hβ : ∫ x, β x ∂haarAddCircle = 0)
    (hbd : ∀ u : ZeroMeanHomogeneousSobolev T 𝕜 (-s),
      homogeneousSobolevNorm (-s) (meanFreeProj T (distribMul α u.toDist)) ≤ C * ‖u‖) :
    homogeneousSobolevNorm (-s) (ofSmoothMap (α * β)) ≤
      C * homogeneousSobolevNorm (-s) (ofSmoothMap β) := by
  let u : ZeroMeanHomogeneousSobolev T 𝕜 (-s) :=
    ⟨ofSmoothMap β, by simp [ofSmoothMap_apply, hβ], β.memHomogeneousSobolev (-s)⟩
  simpa [show meanFreeProj T (distribMul α u.toDist) = meanFreeProj T (ofSmoothMap (α * β)) by
    rw [show u.toDist = ofSmoothMap β from rfl, distribMul_ofSmoothMap],
    homogeneousSobolevNorm_meanFreeProj, ZeroMeanHomogeneousSobolev.norm_eq u] using hbd u

/-- Explicit positive constant $(1 + T / (2\pi))^m$ governing integer-order $C^m(\mathbb{T}_T)$
multipliers on $\dot{H}^m(\mathbb{T}_T)$ and $\dot{H}^{-m}(\mathbb{T}_T)$. -/
def circleNatMultiplierConst (T : ℝ) (m : ℕ) : ℝ := (1 + T / (2 * Real.pi)) ^ m

theorem circleNatMultiplierConst_def (T : ℝ) (m : ℕ) :
    circleNatMultiplierConst T m = (1 + T / (2 * Real.pi)) ^ m := by rfl

theorem circleNatMultiplierConst_pos (m : ℕ) : 0 < circleNatMultiplierConst T m := by
  have hTpos : 0 < T := Fact.out; rw [circleNatMultiplierConst_def]; positivity

private theorem l2_norm_smul_mul_le (c : ℝ) (α ψ : SmoothMap T 𝕜) :
    Real.sqrt (∫ x, ‖(c : 𝕜) • (α x * ψ x)‖ ^ 2 ∂haarAddCircle) ≤
      |c| * smoothSeminorm T 𝕜 0 α * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂haarAddCircle) := by
  have hpt : ∀ x : AddCircle T,
      ‖(c : 𝕜) • (α x * ψ x)‖ ^ 2 ≤ (|c| * smoothSeminorm T 𝕜 0 α) ^ 2 * ‖ψ x‖ ^ 2 := fun x ↦ by
    rw [smul_eq_mul, norm_mul, norm_mul, RCLike.norm_ofReal]
    have h1 : |c| * (‖α x‖ * ‖ψ x‖) ≤ |c| * smoothSeminorm T 𝕜 0 α * ‖ψ x‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (norm_apply_le_smoothSeminorm_zero α x) (norm_nonneg _)) (abs_nonneg c)
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
  have hint1 : Integrable (fun x ↦ ‖(c : 𝕜) • (α x * ψ x)‖ ^ 2) haarAddCircle :=
    ((SmoothMap.const T (c : 𝕜) * (α * ψ)).memLp 2).norm.integrable_sq.congr
      (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  refine (Real.sqrt_le_sqrt <| (integral_mono hint1
    (((ψ.memLp 2).norm.integrable_sq).const_mul _) hpt).trans_eq (integral_const_mul _ _)).trans_eq
    ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (abs_nonneg c) (apply_nonneg _ _))]

/-- **Integer-order $C^m(\mathbb{T}_T)$ multiplier bound on
$\dot{H}^m_0(\mathbb{T}_T, \mathbb{K})$**. -/
theorem SmoothMap.homogeneousSobolevNorm_mul_le_nat (m : ℕ) (α : SmoothMap T 𝕜)
    {φ : SmoothMap T 𝕜} (hφ : ∫ x, φ x ∂haarAddCircle = 0) :
    homogeneousSobolevNorm (m : ℝ) (ofSmoothMap (α * φ)) ≤
      circleNatMultiplierConst T m * circleHolderNorm T (m : ℝ) α *
        homogeneousSobolevNorm (m : ℝ) (ofSmoothMap φ) := by
  have hTpos : 0 < T := Fact.out
  have hscal : homogeneousSobolevNorm (m : ℝ) (ofSmoothMap (α * φ)) =
      (T / (2 * Real.pi)) ^ m *
        homogeneousSobolevNorm 0 (ofSmoothMap ((α * φ).iteratedDeriv m)) := by
    have h1 := homogeneousSobolevNorm_distribIteratedDeriv m (m : ℝ) (ofSmoothMap (α * φ))
    rw [sub_self, distribIteratedDeriv_ofSmoothMap] at h1
    rw [h1, ← mul_assoc, ← mul_pow,
      show T / (2 * Real.pi) * (2 * Real.pi / T) = 1 by field_simp [hTpos.ne', Real.pi_pos.ne'],
      one_pow, one_mul]
  have hL2 : homogeneousSobolevNorm 0 (ofSmoothMap ((α * φ).iteratedDeriv m)) ≤
      Real.sqrt (∫ x, ‖(α * φ).iteratedDeriv m x‖ ^ 2 ∂haarAddCircle) := by
    have h0 := (homogeneousSobolevSqNorm_zero_ofIntegrable
      (((α * φ).iteratedDeriv m).memLp 2)).2
    rw [← ofSmoothMap_def] at h0; rw [homogeneousSobolevNorm_def]
    exact Real.sqrt_le_sqrt
      (by linarith [sq_nonneg ‖∫ x, (α * φ).iteratedDeriv m x ∂haarAddCircle‖])
  have hrew : (fun x : AddCircle T ↦ ‖(α * φ).iteratedDeriv m x‖ ^ 2) =
      fun x : AddCircle T ↦ ‖∑ k ∈ Finset.range (m + 1),
        (m.choose k : 𝕜) • (α.iteratedDeriv (m - k) x * φ.iteratedDeriv k x)‖ ^ 2 := by
    ext x; rw [SmoothMap.iteratedDeriv_mul, smoothMap_finset_sum_apply_gs]; rfl
  have hmink := l2_norm_finset_sum_le (Finset.range (m + 1))
    (fun k x ↦ (m.choose k : 𝕜) • (α.iteratedDeriv (m - k) x * φ.iteratedDeriv k x)) fun k _ ↦ by
      simp only [smul_eq_mul]
      exact (continuous_const.mul ((α.iteratedDeriv (m - k)).continuous.mul
        (φ.iteratedDeriv k).continuous)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hterm : ∀ k ∈ Finset.range (m + 1),
      Real.sqrt (∫ x, ‖(m.choose k : 𝕜) •
        (α.iteratedDeriv (m - k) x * φ.iteratedDeriv k x)‖ ^ 2 ∂haarAddCircle) ≤
      (m.choose k : ℝ) * (2 * Real.pi / T) ^ k * circleHolderNorm T (m : ℝ) α *
        homogeneousSobolevNorm (m : ℝ) (ofSmoothMap φ) := fun k hk ↦ by
    have h1 := l2_norm_smul_mul_le (m.choose k : ℝ) (α.iteratedDeriv (m - k)) (φ.iteratedDeriv k)
    rw [show ((m.choose k : ℝ) : 𝕜) = (m.choose k : 𝕜) by push_cast; rfl,
      abs_of_nonneg (Nat.cast_nonneg _), smoothSeminorm_iteratedDeriv, zero_add] at h1
    have hα_le : smoothSeminorm T 𝕜 (m - k) α ≤ circleHolderNorm T (m : ℝ) α :=
      smoothSeminorm_le_circleHolderNorm_of_le (by rw [Nat.floor_natCast]; omega) α
    have hφ_le := SmoothMap.l2_norm_iteratedDeriv_le_homogeneousSobolev
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) φ hφ
    have h2 : (m.choose k : ℝ) * smoothSeminorm T 𝕜 (m - k) α *
          Real.sqrt (∫ x, ‖φ.iteratedDeriv k x‖ ^ 2 ∂haarAddCircle) ≤
        (m.choose k : ℝ) * circleHolderNorm T (m : ℝ) α *
          ((2 * Real.pi / T) ^ k * homogeneousSobolevNorm (m : ℝ) (ofSmoothMap φ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg _)) hφ_le
        (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (circleHolderNorm_nonneg _ _ _))
    exact (h1.trans h2).trans_eq (by ring)
  have hsum_le : Real.sqrt (∫ x, ‖(α * φ).iteratedDeriv m x‖ ^ 2 ∂haarAddCircle) ≤
      (1 + 2 * Real.pi / T) ^ m * circleHolderNorm T (m : ℝ) α *
        homogeneousSobolevNorm (m : ℝ) (ofSmoothMap φ) := by
    rw [hrew]
    exact (hmink.trans (Finset.sum_le_sum hterm)).trans_eq
      (by simp_rw [← Finset.sum_mul, sum_choose_mul_pow])
  rw [hscal]
  refine (mul_le_mul_of_nonneg_left (hL2.trans hsum_le) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow,
    show T / (2 * Real.pi) * (1 + 2 * Real.pi / T) = 1 + T / (2 * Real.pi) by
      field_simp [hTpos.ne', Real.pi_pos.ne']; ring, ← circleNatMultiplierConst_def]

/-- Distributional multiplication by `α : SmoothMap T 𝕜` preserves $\dot{H}^{-m}(\mathbb{T}_T)$
for `m : ℕ` and `u : ZeroMeanHomogeneousSobolev T 𝕜 (-m)`. -/
theorem distribMul_memHomogeneousSobolev_neg_nat (m : ℕ) (α : SmoothMap T 𝕜)
    (u : ZeroMeanHomogeneousSobolev T 𝕜 (-(m : ℝ))) :
    MemHomogeneousSobolev (-(m : ℝ)) (distribMul α u.toDist) :=
  distribMul_memHomogeneousSobolev_neg_of_forward_bound α
    (mul_nonneg (circleNatMultiplierConst_pos m).le (circleHolderNorm_nonneg _ _ _))
    (fun _ hφ ↦ SmoothMap.homogeneousSobolevNorm_mul_le_nat m α hφ) u

/-- **Integer-order $C^m(\mathbb{T}_T)$ multiplier bound on
$\dot{H}^{-m}_0(\mathbb{T}_T, \mathbb{K})$**. -/
theorem homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_nat (m : ℕ) (α : SmoothMap T 𝕜)
    (u : ZeroMeanHomogeneousSobolev T 𝕜 (-(m : ℝ))) :
    homogeneousSobolevNorm (-(m : ℝ)) (meanFreeProj T (distribMul α u.toDist)) ≤
      circleNatMultiplierConst T m * circleHolderNorm T (m : ℝ) α * ‖u‖ :=
  homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_of_forward_bound α
    (mul_nonneg (circleNatMultiplierConst_pos m).le (circleHolderNorm_nonneg _ _ _))
    (fun _ hφ ↦ SmoothMap.homogeneousSobolevNorm_mul_le_nat m α hφ) u

/-- Smooth negative-order specialization of the integer $C^m(\mathbb{T}_T)$ multiplier bound. -/
theorem SmoothMap.homogeneousSobolevNorm_mul_neg_le_nat (m : ℕ) (α : SmoothMap T 𝕜)
    {β : SmoothMap T 𝕜} (hβ : ∫ x, β x ∂haarAddCircle = 0) :
    homogeneousSobolevNorm (-(m : ℝ)) (ofSmoothMap (α * β)) ≤
      circleNatMultiplierConst T m * circleHolderNorm T (m : ℝ) α *
        homogeneousSobolevNorm (-(m : ℝ)) (ofSmoothMap β) :=
  SmoothMap.homogeneousSobolevNorm_mul_neg_le_of_forward_bound α hβ
    (homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_nat m α)

end NatMultiplier

/-! ### Section 3: Gagliardo–Slobodeckij seminorm and $\dot{H}^\theta$ equivalence -/

section GagliardoEquiv

/-- Squared Gagliardo–Slobodeckij seminorm on `AddCircle T` of fractional order `0 < θ < 1`. -/
def gagliardoSqSeminorm (T : ℝ) [Fact (0 < T)] (θ : ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (φ : AddCircle T → 𝕜) : ℝ :=
  (∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
    ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2)
      ∂haarAddCircle).toReal

theorem gagliardoSqSeminorm_def (T : ℝ) [Fact (0 < T)] (θ : ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (φ : AddCircle T → 𝕜) :
    gagliardoSqSeminorm T θ φ =
      (∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2)
          ∂haarAddCircle).toReal := by rfl

theorem gagliardoSqSeminorm_nonneg (T : ℝ) [Fact (0 < T)] (θ : ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (φ : AddCircle T → 𝕜) :
    0 ≤ gagliardoSqSeminorm T θ φ := ENNReal.toReal_nonneg

/-- Explicit lower equivalence constant $(T / 2)^{-2\theta}$ comparing the Gagliardo–Slobodeckij
squared seminorm against the $\dot{H}^\theta$ squared seminorm. -/
def gagliardoLowerConst (T θ : ℝ) : ℝ := (T / 2) ^ (-2 * θ)

theorem gagliardoLowerConst_def (T θ : ℝ) :
    gagliardoLowerConst T θ = (T / 2) ^ (-2 * θ) := by rfl

theorem gagliardoLowerConst_pos {T : ℝ} [Fact (0 < T)] (θ : ℝ) :
    0 < gagliardoLowerConst T θ := by
  have hTpos : 0 < T := Fact.out; rw [gagliardoLowerConst_def]; positivity

/-- Explicit upper equivalence constant comparing the Gagliardo–Slobodeckij squared seminorm
against the $\dot{H}^\theta$ squared seminorm for $0 < \theta < 1$. -/
def gagliardoUpperConst (T θ : ℝ) : ℝ :=
  8 * (Real.pi ^ 2 / (2 ^ (2 - 2 * θ) * (2 - 2 * θ)) * T ^ (-2 * θ) +
    (T / 2) ^ (-2 * θ) / (2 * θ))

theorem gagliardoUpperConst_def (T θ : ℝ) :
    gagliardoUpperConst T θ =
      8 * (Real.pi ^ 2 / (2 ^ (2 - 2 * θ) * (2 - 2 * θ)) * T ^ (-2 * θ) +
        (T / 2) ^ (-2 * θ) / (2 * θ)) := by rfl

theorem gagliardoUpperConst_pos {T : ℝ} [Fact (0 < T)] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < gagliardoUpperConst T θ := by
  have hTpos : 0 < T := Fact.out
  have h1 : 0 < 2 - 2 * θ := by linarith
  rw [gagliardoUpperConst_def]; positivity

theorem gagliardoLowerConst_le_upper {T : ℝ} [Fact (0 < T)] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    gagliardoLowerConst T θ ≤ gagliardoUpperConst T θ := by
  have hTpos : 0 < T := Fact.out
  have h2θ : 0 < 2 - 2 * θ := by linarith
  have h1 : 0 ≤ Real.pi ^ 2 / (2 ^ (2 - 2 * θ) * (2 - 2 * θ)) * T ^ (-2 * θ) := by positivity
  have hdiv : (T / 2) ^ (-2 * θ) ≤ 4 / θ * (T / 2) ^ (-2 * θ) :=
    le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ hθ0]; linarith)
  rw [gagliardoLowerConst_def, gagliardoUpperConst_def]
  linarith [show 8 * ((T / 2) ^ (-2 * θ) / (2 * θ)) = 4 / θ * (T / 2) ^ (-2 * θ) by
    field_simp [hθ0.ne']; ring, mul_nonneg (by positivity : (0 : ℝ) ≤ 8) h1]

private theorem ennreal_mul_left_mono {c a b : ℝ≥0∞} (h : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h (zero_le (a := c))

private theorem rpow_half_div_abs {T θ a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    (T / (2 * a)) ^ (-2 * θ) = (T / 2) ^ (-2 * θ) * a ^ (2 * θ) := by
  rw [show T / (2 * a) = (T / 2) / a by ring, Real.div_rpow (by positivity) ha.le,
    show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.rpow_neg ha.le, div_inv_eq_mul]

private def sinSqWeightLInt (T θ : ℝ) (ξ : ℤ) : ℝ≥0∞ :=
  ∫⁻ h in Ioc (-T / 2) (T / 2),
    ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2)

private theorem setLIntegral_Ioc_symm_le (r : ℝ) (F : ℝ → ℝ≥0∞)
    (hFeven : ∀ h, F (-h) = F h) :
    ∫⁻ h in Ioc (-r) r, F h ≤ 2 * ∫⁻ h in Ioc 0 r, F h := by
  have hsub : Ioc (-r) r ⊆ Neg.neg ⁻¹' Ico 0 r ∪ Ioc 0 r := fun h ⟨h1, h2⟩ ↦
    if h0 : h ≤ 0 then Or.inl ⟨neg_nonneg.mpr h0, neg_lt.mp h1⟩ else Or.inr ⟨lt_of_not_ge h0, h2⟩
  have hneg_eq : ∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F h = ∫⁻ y in Ioc 0 r, F y := by
    calc ∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F h
        = ∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F (-(-h)) := by simp_rw [neg_neg]
      _ = ∫⁻ y in Ico 0 r, F (-y) :=
          (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y ↦ F (-y)) (Ico 0 r)
      _ = ∫⁻ y in Ico 0 r, F y := by simp_rw [hFeven]
      _ = ∫⁻ y in Ioc 0 r, F y := setLIntegral_congr Ico_ae_eq_Ioc
  calc ∫⁻ h in Ioc (-r) r, F h
      ≤ ∫⁻ h in Neg.neg ⁻¹' Ico 0 r ∪ Ioc 0 r, F h := lintegral_mono_set hsub
    _ ≤ (∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F h) + ∫⁻ h in Ioc 0 r, F h := lintegral_union_le F _ _
    _ = 2 * ∫⁻ h in Ioc 0 r, F h := by rw [hneg_eq, two_mul]

private theorem setLIntegral_Ioc_zero_rpow {p a : ℝ} (hp : -1 < p) (ha : 0 ≤ a) :
    ∫⁻ h in Ioc 0 a, ENNReal.ofReal (h ^ p) = ENNReal.ofReal (a ^ (p + 1) / (p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hp).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le p),
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

private theorem setLIntegral_Ioc_pos_rpow_le {p a b : ℝ} (hp : p < -1) (ha : 0 < a)
    (hab : a ≤ b) :
    ∫⁻ h in Ioc a b, ENNReal.ofReal (h ^ p) ≤ ENNReal.ofReal (a ^ (p + 1) / (-(p + 1))) := by
  have hz : (0 : ℝ) ∉ uIcc a b := Set.notMem_uIcc_of_lt ha (ha.trans_le hab)
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow (Or.inr hz)).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        Real.rpow_nonneg (ha.le.trans hx.1.le) p),
    ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inr ⟨by linarith, hz⟩)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hne : p + 1 ≠ 0 := by linarith
  rw [show (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) = (a ^ (p + 1) - b ^ (p + 1)) / (-(p + 1)) by
    field_simp [hne]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (ha.le.trans hab) _))
    (by linarith)

private theorem fourierCoeff_shift_sub {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (φ : SmoothMap T 𝕜) (h : ℝ) (ξ : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (φ (x + (h : AddCircle T)) - φ x)) ξ =
      ((fourier ξ (h : AddCircle T) : ℂ) - 1) *
        fourierCoeff (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (φ x)) ξ := by
  let ψ : AddCircle T → ℂ := fun x ↦ RCLike.map 𝕜 ℂ (φ x)
  have hψc : Continuous ψ := (RCLike.map 𝕜 ℂ).continuous.comp φ.continuous
  have h1 : Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • ψ (x + (h : AddCircle T)))
      haarAddCircle :=
    (integrable_complex_of_continuous (hψc.comp (continuous_id.add continuous_const))).fourier_smul
      (-ξ)
  have h2 : Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • ψ x) haarAddCircle :=
    (integrable_complex_of_continuous hψc).fourier_smul (-ξ)
  have hshift :
      ∫ x : AddCircle T, fourier (-ξ) x • ψ (x + (h : AddCircle T)) ∂haarAddCircle =
        (fourier ξ (h : AddCircle T) : ℂ) *
          ∫ x : AddCircle T, fourier (-ξ) x • ψ x ∂haarAddCircle := by
    have hpt : (fun x : AddCircle T ↦ fourier (-ξ) x • ψ (x + (h : AddCircle T))) =
        fun x ↦ (fourier ξ (h : AddCircle T) : ℂ) •
          (fourier (-ξ) (x + (h : AddCircle T)) • ψ (x + (h : AddCircle T))) := by
      ext x
      have hadd : fourier (-ξ) (x + (h : AddCircle T)) =
          fourier (-ξ) x * fourier (-ξ) (h : AddCircle T) := by
        simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
      have hunit : (fourier ξ (h : AddCircle T) : ℂ) * fourier (-ξ) (h : AddCircle T) = 1 := by
        rw [fourier_neg, Complex.mul_conj', fourier_apply, Circle.norm_coe, Complex.ofReal_one,
          one_pow]
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hadd]
      linear_combination -(fourier (-ξ) x * ψ (x + (h : AddCircle T))) * hunit
    rw [hpt, integral_smul, smul_eq_mul,
      integral_add_right_eq_self (fun z ↦ fourier (-ξ) z • ψ z) (h : AddCircle T)]
  rw [show (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (φ (x + (h : AddCircle T)) - φ x)) =
      fun x ↦ ψ (x + (h : AddCircle T)) - ψ x from funext fun _ ↦ map_sub _ _ _,
    fourierCoeff, show (fun x : AddCircle T ↦ fourier (-ξ) x • (ψ (x + (h : AddCircle T)) - ψ x)) =
      fun x ↦ fourier (-ξ) x • ψ (x + (h : AddCircle T)) - fourier (-ξ) x • ψ x from
      funext fun _ ↦ smul_sub _ _ _, integral_sub h1 h2, hshift, ← fourierCoeff, sub_mul, one_mul]

private theorem norm_fourier_sub_one_sq {T : ℝ} (ξ : ℤ) (h : ℝ) :
    ‖(fourier ξ (h : AddCircle T) : ℂ) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2 := by
  let α : ℝ := Real.pi * (ξ : ℝ) * h / T
  rw [fourier_coe_apply, show (2 * Real.pi * Complex.I * ξ * h / T : ℂ) =
      ((2 * α : ℝ) : ℂ) * Complex.I by simp only [α]; push_cast; ring,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_two_mul', Real.sin_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]

private theorem lintegral_diff_sq_eq {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (φ : SmoothMap T 𝕜) (h : ℝ) :
    ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2) ∂haarAddCircle =
      ∑' ξ : ℤ, ENNReal.ofReal (4 * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2 *
        ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2) := by
  let g : AddCircle T → ℂ := fun x ↦ RCLike.map 𝕜 ℂ (φ (x + (h : AddCircle T)) - φ x)
  have hg_mem : MemLp g 2 haarAddCircle :=
    ((RCLike.map 𝕜 ℂ).continuous.comp
      ((φ.continuous.comp (continuous_id.add continuous_const)).sub
        φ.continuous)).memLp_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [show ∀ x : AddCircle T, ‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2 = ‖g x‖ ^ 2 from
    fun _ ↦ by rw [← norm_rclikeMap_gs]]
  have hpars := (hasSum_sq_fourierCoeff (hg_mem.toLp g)).tsum_eq
  have hterm : ∀ ξ : ℤ, ‖fourierCoeff (⇑(hg_mem.toLp g)) ξ‖ ^ 2 =
      4 * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2 *
        ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2 := fun ξ ↦ by
    have hfc : fourierCoeff (⇑(hg_mem.toLp g)) ξ = fourierCoeff g ξ :=
      integral_congr_ae (by filter_upwards [hg_mem.coeFn_toLp] with x hx; rw [hx])
    rw [hfc, fourierCoeff_shift_sub φ h ξ, norm_mul, mul_pow, norm_fourier_sub_one_sq ξ h,
      distribFourierCoeffRCLike_ofSmoothMap]
  rw [tsum_congr hterm, integral_congr_ae (by
    filter_upwards [hg_mem.coeFn_toLp] with x hx; rw [hx])] at hpars
  rw [← ofReal_integral_eq_lintegral_ofReal hg_mem.norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _), ← hpars,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((hasSum_sq_fourierCoeff (hg_mem.toLp g)).summable.congr hterm)]

private theorem lintegral_rpow_sin_sq_lower {T : ℝ} [Fact (0 < T)] {θ : ℝ} (_hθ0 : 0 < θ)
    {ξ : ℤ} (hξ : ξ ≠ 0) :
    ENNReal.ofReal ((1 / 4 : ℝ) * gagliardoLowerConst T θ * |(ξ : ℝ)| ^ (2 * θ)) ≤
      sinSqWeightLInt T θ ξ := by
  have hTpos : 0 < T := Fact.out
  have hξabs : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
  have hξpos : (0 : ℝ) < |(ξ : ℝ)| := by linarith
  let a : ℝ := T / (2 * |(ξ : ℝ)|)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ T / 2 := div_le_div_of_nonneg_left hTpos.le (by positivity) (by linarith)
  have hpt : ∀ h ∈ Ioc (a / 2) a, ENNReal.ofReal (a ^ (-1 - 2 * θ) * (1 / 2)) ≤
      ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2) := by
    intro h ⟨h1, h2⟩
    have hh_pos : 0 < h := lt_trans (by positivity) h1
    have hrpow : a ^ (-1 - 2 * θ) ≤ |h| ^ (-1 - 2 * θ) :=
      (abs_of_pos hh_pos).symm ▸ Real.rpow_le_rpow_of_nonpos hh_pos h2 (by linarith)
    have harg1 : Real.pi / 4 ≤ Real.pi * |(ξ : ℝ)| * h / T :=
      (le_div_iff₀ hTpos).mpr <| (show Real.pi / 4 * T = Real.pi * |(ξ : ℝ)| * (a / 2) by
        simp only [a]; field_simp [hξpos.ne']; ring).trans_le (by gcongr)
    have harg2 : Real.pi * |(ξ : ℝ)| * h / T ≤ Real.pi / 2 :=
      (div_le_iff₀ hTpos).mpr <| (by gcongr : Real.pi * |(ξ : ℝ)| * h ≤
        Real.pi * |(ξ : ℝ)| * a).trans_eq (by simp only [a]; field_simp [hξpos.ne'])
    have hsin_ge := (Real.sin_pi_div_four).symm ▸
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) harg2 harg1
    have hsin_sq : 1 / 2 ≤ Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2 := by
      rw [show Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2 =
          Real.sin (Real.pi * |(ξ : ℝ)| * h / T) ^ 2 by
        rcases abs_choice (ξ : ℝ) with hp | hn
        · rw [hp]
        · rw [hn, show Real.pi * -(ξ : ℝ) * h / T = -(Real.pi * (ξ : ℝ) * h / T) by ring,
            Real.sin_neg, neg_sq]]
      linarith [pow_le_pow_left₀ (by positivity) hsin_ge 2,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        show (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 by ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hrpow hsin_sq (by positivity) (by positivity))
  calc ENNReal.ofReal ((1 / 4 : ℝ) * gagliardoLowerConst T θ * |(ξ : ℝ)| ^ (2 * θ))
      = ENNReal.ofReal (a ^ (-1 - 2 * θ) * (1 / 2)) * ENNReal.ofReal (a - a / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show a ^ (-1 - 2 * θ) = a⁻¹ * a ^ (-2 * θ) by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ha_pos]; ring_nf,
          show a = T / (2 * |(ξ : ℝ)|) from rfl, rpow_half_div_abs hTpos hξpos,
          gagliardoLowerConst_def]
        field_simp [ha_pos.ne']; ring
    _ = ∫⁻ _ in Ioc (a / 2) a, ENNReal.ofReal (a ^ (-1 - 2 * θ) * (1 / 2)) := by
        rw [setLIntegral_const, Real.volume_Ioc]
    _ ≤ ∫⁻ h in Ioc (a / 2) a,
          ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ ≤ sinSqWeightLInt T θ ξ :=
        lintegral_mono_set fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, h2.trans ha_le⟩

private theorem lintegral_rpow_sin_sq_upper {T : ℝ} [Fact (0 < T)] {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {ξ : ℤ} (hξ : ξ ≠ 0) :
    sinSqWeightLInt T θ ξ ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * gagliardoUpperConst T θ * |(ξ : ℝ)| ^ (2 * θ)) := by
  have hTpos : 0 < T := Fact.out
  have h2θ : 0 < 2 - 2 * θ := by linarith
  have hξabs : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
  have hξpos : (0 : ℝ) < |(ξ : ℝ)| := by linarith
  let a : ℝ := T / (2 * |(ξ : ℝ)|)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ T / 2 := div_le_div_of_nonneg_left hTpos.le (by positivity) (by linarith)
  let F : ℝ → ℝ≥0∞ := fun h ↦
    ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2)
  have hsym : ∫⁻ h in Ioc (-T / 2) (T / 2), F h ≤ 2 * ∫⁻ h in Ioc 0 (T / 2), F h := by
    rw [show -T / 2 = -(T / 2) by ring]
    exact setLIntegral_Ioc_symm_le (T / 2) F fun h ↦ by simp [F, abs_neg, mul_neg, neg_div]
  have hsplit : Ioc 0 (T / 2) ⊆ Ioc 0 a ∪ Ioc a (T / 2) := fun h ⟨h1, h2⟩ ↦
    if hle : h ≤ a then Or.inl ⟨h1, hle⟩ else Or.inr ⟨lt_of_not_ge hle, h2⟩
  have hI1 : ∫⁻ h in Ioc 0 a, F h ≤
      ENNReal.ofReal ((Real.pi ^ 2 / (2 ^ (2 - 2 * θ) * (2 - 2 * θ)) * T ^ (-2 * θ)) *
        |(ξ : ℝ)| ^ (2 * θ)) := by
    have hpt : ∀ h ∈ Ioc 0 a, F h ≤
        ENNReal.ofReal ((Real.pi * |(ξ : ℝ)| / T) ^ 2) * ENNReal.ofReal (h ^ (1 - 2 * θ)) := by
      intro h ⟨h1, _⟩
      simp only [F]; rw [abs_of_pos h1, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1' : |Real.sin (Real.pi * (ξ : ℝ) * h / T)| ≤ Real.pi * |(ξ : ℝ)| / T * h :=
        Real.abs_sin_le_abs.trans_eq (by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h1, abs_of_pos hTpos]
          ring)
      have hsin : Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2 ≤
          (Real.pi * |(ξ : ℝ)| / T * h) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1' 2
      calc h ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2
          ≤ h ^ (-1 - 2 * θ) * ((Real.pi * |(ξ : ℝ)| / T) ^ 2 * h ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left (hsin.trans_eq (by ring)) (by positivity)
        _ = (Real.pi * |(ξ : ℝ)| / T) ^ 2 * h ^ (1 - 2 * θ) := by
            rw [mul_left_comm, ← Real.rpow_natCast h 2, ← Real.rpow_add h1]
            congr 1; norm_num; ring_nf
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_Ioc_zero_rpow (by linarith : -1 < 1 - 2 * θ) ha_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow : a ^ (1 - 2 * θ + 1) =
        T ^ (2 - 2 * θ) / (2 ^ (2 - 2 * θ) * |(ξ : ℝ)| ^ (2 - 2 * θ)) := by
      rw [show (1 - 2 * θ + 1 : ℝ) = 2 - 2 * θ by ring,
        Real.div_rpow hTpos.le (by positivity), Real.mul_rpow (by norm_num) hξpos.le]
    have hTexp : T ^ (2 - 2 * θ) = T ^ (2 : ℕ) * T ^ (-2 * θ) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hTpos]; congr 1; push_cast; ring
    have hξexp : |(ξ : ℝ)| ^ (2 : ℕ) = |(ξ : ℝ)| ^ (2 * θ) * |(ξ : ℝ)| ^ (2 - 2 * θ) := by
      rw [← Real.rpow_natCast |(ξ : ℝ)| 2, ← Real.rpow_add hξpos]; congr 1; push_cast; ring
    rw [hpow, show (1 - 2 * θ + 1 : ℝ) = 2 - 2 * θ by ring, hTexp, div_pow, mul_pow, hξexp]
    have hneξ : |(ξ : ℝ)| ^ (2 - 2 * θ) ≠ 0 := (Real.rpow_pos_of_pos hξpos _).ne'
    have hne2 : (2 : ℝ) ^ (2 - 2 * θ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hTpos.ne', hneξ, hne2, h2θ.ne']
  have hI2 : ∫⁻ h in Ioc a (T / 2), F h ≤
      ENNReal.ofReal ((T / 2) ^ (-2 * θ) / (2 * θ) * |(ξ : ℝ)| ^ (2 * θ)) := by
    have hpt : ∀ h ∈ Ioc a (T / 2), F h ≤ ENNReal.ofReal (h ^ (-1 - 2 * θ)) := by
      intro h ⟨h1, _⟩; simp only [F]; rw [abs_of_pos (ha_pos.trans h1)]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
        (Real.rpow_nonneg (ha_pos.trans h1).le _) (Real.sin_sq_le_one _))
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    refine (setLIntegral_Ioc_pos_rpow_le (by linarith : -1 - 2 * θ < -1) ha_pos ha_le).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show (-1 - 2 * θ + 1 : ℝ) = -2 * θ by ring, show -(-2 * θ : ℝ) = 2 * θ by ring,
      show a = T / (2 * |(ξ : ℝ)|) from rfl, rpow_half_div_abs hTpos hξpos]; ring
  calc sinSqWeightLInt T θ ξ
      ≤ 2 * ∫⁻ h in Ioc 0 (T / 2), F h := hsym
    _ ≤ 2 * ((∫⁻ h in Ioc 0 a, F h) + ∫⁻ h in Ioc a (T / 2), F h) :=
        ennreal_mul_left_mono ((lintegral_mono_set hsplit).trans
          (lintegral_union_le F (Ioc 0 a) (Ioc a (T / 2))))
    _ ≤ 2 * (ENNReal.ofReal ((Real.pi ^ 2 / (2 ^ (2 - 2 * θ) * (2 - 2 * θ)) * T ^ (-2 * θ)) *
            |(ξ : ℝ)| ^ (2 * θ)) +
          ENNReal.ofReal ((T / 2) ^ (-2 * θ) / (2 * θ) * |(ξ : ℝ)| ^ (2 * θ))) :=
        ennreal_mul_left_mono (add_le_add hI1 hI2)
    _ = ENNReal.ofReal ((1 / 4 : ℝ) * gagliardoUpperConst T θ * |(ξ : ℝ)| ^ (2 * θ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), gagliardoUpperConst_def]
        congr 1; ring

/-- **ENNReal Gagliardo–Slobodeckij two-sided bounds**: for `0 < θ < 1` and `φ : SmoothMap T 𝕜`,
the extended-nonnegative double integral defining `gagliardoSqSeminorm T θ φ` is sandwiched between
`gagliardoLowerConst T θ` and `gagliardoUpperConst T θ` times
`homogeneousSobolevSqNorm θ (ofSmoothMap φ)`. -/
theorem SmoothMap.lintegral_gagliardo_bounds {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (φ : SmoothMap T 𝕜) :
    ENNReal.ofReal (gagliardoLowerConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap φ)) ≤
      (∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2)
          ∂haarAddCircle) ∧
    (∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2)
          ∂haarAddCircle) ≤
      ENNReal.ofReal (gagliardoUpperConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap φ)) := by
  have hsum : Summable fun ξ : ℤ ↦
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * θ)) *
        ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2 :=
    (memHomogeneousSobolev_iff θ (ofSmoothMap φ)).mp (φ.memHomogeneousSobolev θ)
  have hin : ∀ h : ℝ, ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2)
          ∂haarAddCircle =
      ∑' ξ : ℤ, ENNReal.ofReal (4 * ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2) *
        ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2) := by
    intro h; rw [lintegral_diff_sq_eq φ h, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun ξ ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  have hmeas : ∀ ξ : ℤ, AEMeasurable (fun h : ℝ ↦
      ENNReal.ofReal (4 * ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2) *
        ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * Real.sin (Real.pi * (ξ : ℝ) * h / T) ^ 2))
      (volume.restrict (Ioc (-T / 2) (T / 2))) := fun ξ ↦
    (((continuous_abs.measurable.pow_const (-1 - 2 * θ)).mul
      ((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const T)).measurable.pow_const
          2)).ennreal_ofReal.const_mul _).aemeasurable
  have htsum : (∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖φ (x + (h : AddCircle T)) - φ x‖ ^ 2)
          ∂haarAddCircle) =
      ∑' ξ : ℤ, ENNReal.ofReal (4 * ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2) *
        sinSqWeightLInt T θ ξ := by
    simp only [sinSqWeightLInt]; simp_rw [hin]; rw [lintegral_tsum hmeas]
    exact tsum_congr fun ξ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlo_term : ∀ ξ : ℤ,
      ENNReal.ofReal (gagliardoLowerConst T θ *
          ((if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * θ)) *
            ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2)) ≤
        ENNReal.ofReal (4 * ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2) *
          sinSqWeightLInt T θ ξ := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · refine (le_of_eq ?_).trans (ennreal_mul_left_mono (lintegral_rpow_sin_sq_lower hθ0 hξ))
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp [hξ]; ring
  have hhi_term : ∀ ξ : ℤ,
      ENNReal.ofReal (4 * ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2) *
          sinSqWeightLInt T θ ξ ≤
        ENNReal.ofReal (gagliardoUpperConst T θ *
          ((if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * θ)) *
            ‖distribFourierCoeffRCLike (ofSmoothMap φ) ξ‖ ^ 2)) := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; have hw0 : sinSqWeightLInt T θ 0 = 0 := by simp [sinSqWeightLInt]
      simp [hw0]
    · refine (ennreal_mul_left_mono (lintegral_rpow_sin_sq_upper hθ0 hθ1 hξ)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp [hξ]; ring
  rw [htsum, homogeneousSobolevSqNorm_def, ← tsum_mul_left, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (gagliardoLowerConst_pos (T := T) θ).le (by split_ifs <;> positivity))
      (hsum.mul_left _),
    ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (gagliardoUpperConst_pos (T := T) hθ0 hθ1).le
        (by split_ifs <;> positivity))
      (hsum.mul_left _)]
  exact ⟨CompleteLattice.summable.tsum_le_tsum hlo_term CompleteLattice.summable,
    CompleteLattice.summable.tsum_le_tsum hhi_term CompleteLattice.summable⟩

/-- **Gagliardo–Slobodeckij equivalence on the circle**: for `0 < θ < 1` and `φ : SmoothMap T 𝕜`,
`gagliardoSqSeminorm T θ φ` is equivalent to `homogeneousSobolevSqNorm θ (ofSmoothMap φ)`. -/
theorem SmoothMap.gagliardoSqSeminorm_equiv {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (φ : SmoothMap T 𝕜) :
    gagliardoLowerConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap φ) ≤
      gagliardoSqSeminorm T θ φ ∧
    gagliardoSqSeminorm T θ φ ≤
      gagliardoUpperConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap φ) := by
  obtain ⟨hlo, hhi⟩ := SmoothMap.lintegral_gagliardo_bounds hθ0 hθ1 φ
  have hlo_nn : 0 ≤ gagliardoLowerConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap φ) :=
    mul_nonneg (gagliardoLowerConst_pos (T := T) θ).le (homogeneousSobolevSqNorm_nonneg _ _)
  have hhi_nn : 0 ≤ gagliardoUpperConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap φ) :=
    mul_nonneg (gagliardoUpperConst_pos (T := T) hθ0 hθ1).le (homogeneousSobolevSqNorm_nonneg _ _)
  have hlt := hhi.trans_lt ENNReal.ofReal_lt_top
  exact ⟨by simpa [gagliardoSqSeminorm_def, ENNReal.toReal_ofReal hlo_nn] using
      ENNReal.toReal_mono hlt.ne hlo,
    by simpa [gagliardoSqSeminorm_def, ENNReal.toReal_ofReal hhi_nn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi⟩

end GagliardoEquiv

end AddCircle
end
