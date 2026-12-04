module

public import TauCeti.Analysis.Complex.Pompeiu.Holder.Operator
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Holder.Bilinear

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder-Space Beltrami Contraction and Global Cauchy Transform Regularity

Supporting Hölder-space infrastructure for `BeltramiVariation`: embedding smooth compactly
supported functions into `supportedHolderSubmodule`, solving the Beltrami fixed-point equation
`h = μ * (1 + Π h)` with quadratic remainder and Lipschitz estimates, global `C¹` diffeomorphism
bounds for `z ↦ z + T h z`, and holomorphic extension at `∞`.
-/

public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function
open scoped NNReal ContDiff BoundedContinuousFunction

namespace TauCeti.RiemannSurface

/-! ### 1. Hölder Embedding and Complex Scalar Multiplication -/

/-- The Hölder exponent `1/2` used for Beltrami perturbations. -/
def alphaHalf : ℝ≥0 := ⟨(2 : ℝ)⁻¹, by positivity⟩

private theorem alphaHalf_pos : (0 : ℝ≥0) < alphaHalf := by
  change (0 : ℝ) < (2 : ℝ)⁻¹
  positivity

private theorem alphaHalf_lt_one : alphaHalf < 1 := by
  change (2 : ℝ)⁻¹ < (1 : ℝ)
  norm_num

private def mulLeftCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ c * z
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun r x ↦ by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring }
    ‖c‖ (fun z ↦ by simp)

private theorem mulLeftCLM_apply (c z : ℂ) : mulLeftCLM c z = c * z := rfl

private theorem norm_mulLeftCLM_le (c : ℂ) : ‖mulLeftCLM c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

/-- Complex scalar multiplication on `supportedHolderSubmodule`. -/
def smulC {α : ℝ≥0} {s : Set ℂ} (c : ℂ)
    (f : supportedHolderSubmodule (Y := ℂ) α s) :
    supportedHolderSubmodule (Y := ℂ) α s :=
  ⟨HolderSpace.compLeftL (mulLeftCLM c) f.1, mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
    rw [HolderSpace.compLeftL_apply, mulLeftCLM_apply,
      mem_supportedHolderSubmodule_iff.mp f.2 z hz, mul_zero]⟩

/-- Pointwise evaluation of `smulC`. -/
@[simp] theorem smulC_apply {α : ℝ≥0} {s : Set ℂ} (c : ℂ)
    (f : supportedHolderSubmodule (Y := ℂ) α s) (z : ℂ) :
    ((smulC c f : supportedHolderSubmodule (Y := ℂ) α s) : HolderSpace α ℂ ℂ) z =
      c * (f : HolderSpace α ℂ ℂ) z := by
  simp [smulC, mulLeftCLM_apply]

/-- Norm bound for `smulC`. -/
theorem norm_smulC_le {α : ℝ≥0} {s : Set ℂ} (c : ℂ)
    (f : supportedHolderSubmodule (Y := ℂ) α s) :
    ‖smulC c f‖ ≤ ‖c‖ * ‖f‖ := by
  change ‖HolderSpace.compLeftL (mulLeftCLM c) f.1‖ ≤ ‖c‖ * ‖f.1‖
  exact ((HolderSpace.compLeftL (mulLeftCLM c)).le_opNorm f.1).trans <|
    mul_le_mul_of_nonneg_right
      ((HolderSpace.norm_compLeftL_le _).trans (norm_mulLeftCLM_le c)) (norm_nonneg f.1)

/-- Subtracting scalars in `smulC`. -/
theorem smulC_sub {α : ℝ≥0} {s : Set ℂ} (c₁ c₂ : ℂ)
    (f : supportedHolderSubmodule (Y := ℂ) α s) :
    smulC (c₁ - c₂) f = smulC c₁ f - smulC c₂ f := by
  apply Subtype.ext
  apply HolderSpace.ext
  intro z
  simp only [Submodule.coe_sub, HolderSpace.sub_apply, smulC_apply, sub_mul]

private theorem holderWith_alphaHalf_of_lipschitz {f : ℂ → ℂ} {K M : ℝ≥0}
    (hlip : LipschitzWith K f) (hbdd : ∀ z, ‖f z‖ ≤ M) :
    HolderWith (K + 2 * M) alphaHalf f := by
  intro x y
  rw [edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) (NNReal.coe_nonneg alphaHalf),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hα : (alphaHalf : ℝ) = (2 : ℝ)⁻¹ := rfl
  rw [hα]
  by_cases hle : dist x y ≤ 1
  · have hpow : dist x y ≤ dist x y ^ (2 : ℝ)⁻¹ := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
      · rw [← h0]; norm_num
      · calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y ^ (2 : ℝ)⁻¹ :=
            Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num)
    calc dist (f x) (f y) ≤ K * dist x y := hlip.dist_le_mul x y
      _ ≤ K * dist x y ^ (2 : ℝ)⁻¹ := by gcongr
      _ ≤ (K + 2 * M : ℝ≥0) * dist x y ^ (2 : ℝ)⁻¹ := by
        push_cast
        have hnn : 0 ≤ dist x y ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg dist_nonneg _
        nlinarith [NNReal.coe_nonneg M]
  · push Not at hle
    have hpow : (1 : ℝ) ≤ dist x y ^ (2 : ℝ)⁻¹ :=
      Real.one_le_rpow hle.le (by positivity)
    calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm (f x) (f y)
      _ ≤ M + M := add_le_add (hbdd x) (hbdd y)
      _ = (2 * M : ℝ) * 1 := by ring
      _ ≤ (2 * M : ℝ) * dist x y ^ (2 : ℝ)⁻¹ := by gcongr
      _ ≤ (K + 2 * M : ℝ≥0) * dist x y ^ (2 : ℝ)⁻¹ := by
        push_cast
        have hnn : 0 ≤ dist x y ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg dist_nonneg _
        nlinarith [NNReal.coe_nonneg K]

/-- Embed a `C¹` compactly supported function into `supportedHolderSubmodule`. -/
def toSupportedHolder {R : ℝ} {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : support f ⊆ closedBall (0 : ℂ) R) :
    supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) := by
  have hfc : Continuous f := hf.continuous
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hf_zero : ∀ z, z ∉ closedBall (0 : ℂ) R → f z = 0 := fun z hz ↦
    notMem_support.mp fun h ↦ hz (hsupp h)
  have hfd_zero : ∀ z, z ∉ closedBall (0 : ℂ) R → fderiv ℝ f z = 0 := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      exact hf_zero w hw
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hExM := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hfc.continuousOn
  have hExL := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hfd.continuousOn
  let M₀ : ℝ := hExM.choose
  have hM₀ : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M₀ := hExM.choose_spec
  let L₀ : ℝ := hExL.choose
  have hL₀ : ∀ z ∈ closedBall (0 : ℂ) R, ‖fderiv ℝ f z‖ ≤ L₀ := hExL.choose_spec
  let M : ℝ≥0 := Real.toNNReal (max 0 M₀)
  let K : ℝ≥0 := Real.toNNReal (max 0 L₀)
  have hM : ∀ z : ℂ, ‖f z‖ ≤ M := fun z ↦ by
    rw [Real.coe_toNNReal _ (le_max_left 0 M₀)]
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact (hM₀ z hz).trans (le_max_right 0 M₀)
    · rw [hf_zero z hz, norm_zero]
      exact le_max_left 0 M₀
  have hK : ∀ z : ℂ, ‖fderiv ℝ f z‖₊ ≤ K := fun z ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left 0 L₀)]
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact (hL₀ z hz).trans (le_max_right 0 L₀)
    · rw [hfd_zero z hz, norm_zero]
      exact le_max_left 0 L₀
  have hlip : LipschitzWith K f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) hK
  have hH : HolderWith (K + 2 * M) alphaHalf f := holderWith_alphaHalf_of_lipschitz hlip hM
  let fb : ℂ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup f hfc M hM
  have hHfb : HolderWith (K + 2 * M) alphaHalf (fb : ℂ → ℂ) := hH
  exact ⟨HolderSpace.ofBoundedContinuousFunction fb hHfb.memHolder,
    mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      rw [HolderSpace.ofBoundedContinuousFunction_apply]
      exact hf_zero z hz⟩

/-- Pointwise evaluation of `toSupportedHolder`. -/
theorem toSupportedHolder_apply {R : ℝ} {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : support f ⊆ closedBall (0 : ℂ) R) (z : ℂ) :
    ((toSupportedHolder hf hsupp :
      supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
        HolderSpace alphaHalf ℂ ℂ) z = f z := by
  simp [toSupportedHolder, HolderSpace.ofBoundedContinuousFunction_apply]

/-! ### 2. Beltrami Contraction with Quadratic Remainder and Support Preservation -/

private def beltramiPairingLocal : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp
    ((2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) - I • ContinuousLinearMap.apply ℝ ℂ I))

/-- The linear operator `h ↦ μ * Π h` on `supportedHolderSubmodule`. -/
def beltramiOp {R : ℝ} (hR : 0 ≤ R)
    (μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
    supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) →L[ℝ]
      supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) :=
  (beltramiPairingLocal.compHolder₂ExtendByZero μ).comp
    (cauchyDerivativeCLM (F := ℂ) (c := 0) alphaHalf_pos alphaHalf_lt_one hR hR)

/-- Pointwise formula for `beltramiOp` on the support ball. -/
theorem beltramiOp_apply_of_mem {R : ℝ} (hR : 0 ≤ R)
    (μ h : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    (beltramiOp hR μ h : HolderSpace alphaHalf ℂ ℂ) z =
      wirtingerDeriv (cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ)) z 1 *
        (μ : HolderSpace alphaHalf ℂ ℂ) z := by
  have hTeq : (fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ x, (w - x)⁻¹ * (h : HolderSpace alphaHalf ℂ ℂ) x) =
      cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ) :=
    funext fun w ↦ by simp [cauchyTransform_apply, smul_eq_mul]
  simp only [beltramiOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_mem _ _ _ hz,
    cauchyDerivativeCLM_apply, beltramiPairingLocal, smul_apply, sub_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_apply', wirtingerDeriv_apply,
    smul_eq_mul, mul_one]
  rw [hTeq]

private theorem beltramiOp_apply_of_notMem {R : ℝ} (hR : 0 ≤ R)
    (μ h : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R))
    {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) R) :
    (beltramiOp hR μ h : HolderSpace alphaHalf ℂ ℂ) z = 0 :=
  mem_supportedHolderSubmodule_iff.mp (beltramiOp hR μ h).2 z hz

/-- Explicit operator norm constant for `beltramiOp` on `closedBall 0 R`. -/
def beltramiConst {R : ℝ} (hR : 0 ≤ R) : ℝ :=
  ‖beltramiPairingLocal‖ *
    ‖cauchyDerivativeCLM (F := ℂ) (c := 0) alphaHalf_pos alphaHalf_lt_one hR hR‖ + 1

/-- Positivity of `beltramiConst`. -/
theorem beltramiConst_pos {R : ℝ} (hR : 0 ≤ R) : 0 < beltramiConst hR := by
  unfold beltramiConst
  positivity

private theorem norm_beltramiOp_le {R : ℝ} (hR : 0 ≤ R)
    (μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
    ‖beltramiOp hR μ‖ ≤ beltramiConst hR * ‖μ‖ := by
  have h1 : ‖beltramiOp hR μ‖ ≤ ‖beltramiPairingLocal‖ * ‖μ‖ *
      ‖cauchyDerivativeCLM (F := ℂ) (c := 0) alphaHalf_pos alphaHalf_lt_one hR hR‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      gcongr
      exact ContinuousLinearMap.norm_compHolder₂ExtendByZero_le _ _
  have h2 : ‖beltramiPairingLocal‖ * ‖μ‖ *
      ‖cauchyDerivativeCLM (F := ℂ) (c := 0) alphaHalf_pos alphaHalf_lt_one hR hR‖ ≤
      beltramiConst hR * ‖μ‖ := by
    unfold beltramiConst
    nlinarith [norm_nonneg μ]
  exact h1.trans h2

private theorem beltramiOp_sub_left {R : ℝ} (hR : 0 ≤ R)
    (μ₁ μ₂ h : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
    beltramiOp hR (μ₁ - μ₂) h = beltramiOp hR μ₁ h - beltramiOp hR μ₂ h := by
  apply Subtype.ext
  apply HolderSpace.ext
  intro z
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  · simp only [Submodule.coe_sub, HolderSpace.sub_apply, beltramiOp_apply_of_mem hR _ _ hz,
      mul_sub]
  · simp only [Submodule.coe_sub, HolderSpace.sub_apply, beltramiOp_apply_of_notMem hR _ _ hz,
      sub_self]

/-- Unique Hölder solution `h = μ + beltramiOp μ h` for small `μ`. -/
def beltramiSource {R : ℝ} (hR : 0 ≤ R)
    (μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
    supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) :=
  if h : beltramiConst hR * ‖μ‖ ≤ 4⁻¹ then
    have hA : ‖beltramiOp hR μ‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      exact (norm_beltramiOp_le hR μ).trans_lt (h.trans_lt (by norm_num))
    have hΦ : ContractingWith ‖beltramiOp hR μ‖₊ (fun k ↦ μ + beltramiOp hR μ k) :=
      ⟨hA, LipschitzWith.of_dist_le_mul fun k₁ k₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, coe_nnNorm]
        exact (beltramiOp hR μ).le_opNorm _⟩
    ContractingWith.fixedPoint _ hΦ
  else 0

/-- Fixed-point equation satisfied by `beltramiSource`. -/
theorem beltramiSource_eq {R : ℝ} (hR : 0 ≤ R)
    {μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)}
    (hμ : beltramiConst hR * ‖μ‖ ≤ 4⁻¹) :
    μ + beltramiOp hR μ (beltramiSource hR μ) = beltramiSource hR μ := by
  have hA : ‖beltramiOp hR μ‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
    exact (norm_beltramiOp_le hR μ).trans_lt (hμ.trans_lt (by norm_num))
  have hΦ : ContractingWith ‖beltramiOp hR μ‖₊ (fun k ↦ μ + beltramiOp hR μ k) :=
    ⟨hA, LipschitzWith.of_dist_le_mul fun k₁ k₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, coe_nnNorm]
      exact (beltramiOp hR μ).le_opNorm _⟩
  have hval : beltramiSource hR μ = ContractingWith.fixedPoint _ hΦ := by
    unfold beltramiSource; rw [dite_eq_left hμ]
  rw [hval]
  exact ContractingWith.fixedPoint_isFixedPt hΦ

/-- Linear norm bound `‖beltramiSource μ‖ ≤ 2 ‖μ‖`. -/
theorem norm_beltramiSource_le {R : ℝ} (hR : 0 ≤ R)
    {μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)}
    (hμ : beltramiConst hR * ‖μ‖ ≤ 4⁻¹) :
    ‖beltramiSource hR μ‖ ≤ 2 * ‖μ‖ := by
  set k := beltramiSource hR μ
  have hfix : μ + beltramiOp hR μ k = k := beltramiSource_eq hR hμ
  have hnorm : ‖k‖ ≤ ‖μ‖ + 4⁻¹ * ‖k‖ := by
    calc ‖k‖ = ‖μ + beltramiOp hR μ k‖ := by rw [hfix]
      _ ≤ ‖μ‖ + ‖beltramiOp hR μ k‖ := norm_add_le _ _
      _ ≤ ‖μ‖ + ‖beltramiOp hR μ‖ * ‖k‖ := by gcongr; exact (beltramiOp hR μ).le_opNorm k
      _ ≤ ‖μ‖ + (beltramiConst hR * ‖μ‖) * ‖k‖ := by gcongr; exact norm_beltramiOp_le hR μ
      _ ≤ ‖μ‖ + 4⁻¹ * ‖k‖ := by gcongr
  linarith [norm_nonneg μ]

/-- Quadratic remainder bound `‖beltramiSource μ - μ‖ ≤ 2 M ‖μ‖²`. -/
theorem norm_beltramiSource_sub_le {R : ℝ} (hR : 0 ≤ R)
    {μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)}
    (hμ : beltramiConst hR * ‖μ‖ ≤ 4⁻¹) :
    ‖beltramiSource hR μ - μ‖ ≤ 2 * beltramiConst hR * ‖μ‖ ^ 2 := by
  have hfix : beltramiSource hR μ - μ = beltramiOp hR μ (beltramiSource hR μ) :=
    sub_eq_of_eq_add' (beltramiSource_eq hR hμ).symm
  rw [hfix]
  have hM : 0 ≤ beltramiConst hR := (beltramiConst_pos hR).le
  calc ‖beltramiOp hR μ (beltramiSource hR μ)‖
      ≤ ‖beltramiOp hR μ‖ * ‖beltramiSource hR μ‖ := (beltramiOp hR μ).le_opNorm _
    _ ≤ (beltramiConst hR * ‖μ‖) * (2 * ‖μ‖) :=
      mul_le_mul (norm_beltramiOp_le hR μ) (norm_beltramiSource_le hR hμ)
        (norm_nonneg _) (by positivity)
    _ = 2 * beltramiConst hR * ‖μ‖ ^ 2 := by ring

/-- `beltramiSource` vanishes wherever `μ` vanishes. -/
theorem beltramiSource_eq_zero_of_eq_zero {R : ℝ} (hR : 0 ≤ R)
    {μ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)}
    (hμ : beltramiConst hR * ‖μ‖ ≤ 4⁻¹) {z : ℂ}
    (hz : (μ : HolderSpace alphaHalf ℂ ℂ) z = 0) :
    (beltramiSource hR μ : HolderSpace alphaHalf ℂ ℂ) z = 0 := by
  by_cases hmem : z ∈ closedBall (0 : ℂ) R
  · have hfix := congrArg
      (fun k : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) ↦
        (k : HolderSpace alphaHalf ℂ ℂ) z) (beltramiSource_eq hR hμ)
    simp only [Submodule.coe_add, HolderSpace.add_apply,
      beltramiOp_apply_of_mem hR _ _ hmem, hz, mul_zero, add_zero] at hfix
    exact hfix.symm
  · exact mem_supportedHolderSubmodule_iff.mp (beltramiSource hR μ).2 z hmem

/-- Lipschitz difference bound for `beltramiSource μ₁ - μ₁ - (beltramiSource μ₂ - μ₂)`. -/
theorem norm_beltramiSource_diff_le {R : ℝ} (hR : 0 ≤ R)
    {μ₁ μ₂ : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)}
    (hμ₁ : beltramiConst hR * ‖μ₁‖ ≤ 4⁻¹) (hμ₂ : beltramiConst hR * ‖μ₂‖ ≤ 4⁻¹) :
    ‖beltramiSource hR μ₁ - beltramiSource hR μ₂‖ ≤ 2 * ‖μ₁ - μ₂‖ ∧
    ‖(beltramiSource hR μ₁ - μ₁) - (beltramiSource hR μ₂ - μ₂)‖ ≤
      4 * beltramiConst hR * max ‖μ₁‖ ‖μ₂‖ * ‖μ₁ - μ₂‖ := by
  set h₁ := beltramiSource hR μ₁
  set h₂ := beltramiSource hR μ₂
  have hr₁ : h₁ - μ₁ = beltramiOp hR μ₁ h₁ :=
    sub_eq_of_eq_add' (beltramiSource_eq hR hμ₁).symm
  have hr₂ : h₂ - μ₂ = beltramiOp hR μ₂ h₂ :=
    sub_eq_of_eq_add' (beltramiSource_eq hR hμ₂).symm
  have hrem_eq : (h₁ - μ₁) - (h₂ - μ₂) =
      beltramiOp hR μ₁ (h₁ - h₂) + beltramiOp hR (μ₁ - μ₂) h₂ := by
    rw [hr₁, hr₂, map_sub, beltramiOp_sub_left hR]
    abel
  have hM : 0 ≤ beltramiConst hR := (beltramiConst_pos hR).le
  have hh₂ : ‖h₂‖ ≤ 2 * ‖μ₂‖ := norm_beltramiSource_le hR hμ₂
  have hterm1 : ‖beltramiOp hR μ₁ (h₁ - h₂)‖ ≤ beltramiConst hR * ‖μ₁‖ * ‖h₁ - h₂‖ :=
    ((beltramiOp hR μ₁).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_right (norm_beltramiOp_le hR μ₁) (norm_nonneg _)
  have hterm2 : ‖beltramiOp hR (μ₁ - μ₂) h₂‖ ≤ beltramiConst hR * ‖μ₁ - μ₂‖ * (2 * ‖μ₂‖) :=
    ((beltramiOp hR (μ₁ - μ₂)).le_opNorm _).trans <|
      mul_le_mul (norm_beltramiOp_le hR _) hh₂ (norm_nonneg _) (by positivity)
  have hdiff_eq : h₁ - h₂ = (μ₁ - μ₂) + ((h₁ - μ₁) - (h₂ - μ₂)) := by abel
  have hdiff_le : ‖h₁ - h₂‖ ≤ 2 * ‖μ₁ - μ₂‖ := by
    have hterm2' : beltramiConst hR * ‖μ₁ - μ₂‖ * (2 * ‖μ₂‖) ≤ 2⁻¹ * ‖μ₁ - μ₂‖ := by
      calc beltramiConst hR * ‖μ₁ - μ₂‖ * (2 * ‖μ₂‖)
          = (2 * (beltramiConst hR * ‖μ₂‖)) * ‖μ₁ - μ₂‖ := by ring
        _ ≤ (2 * 4⁻¹) * ‖μ₁ - μ₂‖ := by gcongr
        _ = 2⁻¹ * ‖μ₁ - μ₂‖ := by norm_num
    have h1 : ‖h₁ - h₂‖ ≤ ‖μ₁ - μ₂‖ + (4⁻¹ * ‖h₁ - h₂‖ + 2⁻¹ * ‖μ₁ - μ₂‖) := by
      calc ‖h₁ - h₂‖ = ‖(μ₁ - μ₂) + ((h₁ - μ₁) - (h₂ - μ₂))‖ := by rw [hdiff_eq]
        _ ≤ ‖μ₁ - μ₂‖ + ‖(h₁ - μ₁) - (h₂ - μ₂)‖ := norm_add_le _ _
        _ ≤ ‖μ₁ - μ₂‖ + (‖beltramiOp hR μ₁ (h₁ - h₂)‖ + ‖beltramiOp hR (μ₁ - μ₂) h₂‖) := by
          rw [hrem_eq]; gcongr; exact norm_add_le _ _
        _ ≤ ‖μ₁ - μ₂‖ + (beltramiConst hR * ‖μ₁‖ * ‖h₁ - h₂‖ +
            beltramiConst hR * ‖μ₁ - μ₂‖ * (2 * ‖μ₂‖)) := by gcongr
        _ ≤ ‖μ₁ - μ₂‖ + (4⁻¹ * ‖h₁ - h₂‖ + 2⁻¹ * ‖μ₁ - μ₂‖) := by gcongr
    linarith
  refine ⟨hdiff_le, ?_⟩
  rw [hrem_eq]
  calc ‖beltramiOp hR μ₁ (h₁ - h₂) + beltramiOp hR (μ₁ - μ₂) h₂‖
      ≤ ‖beltramiOp hR μ₁ (h₁ - h₂)‖ + ‖beltramiOp hR (μ₁ - μ₂) h₂‖ := norm_add_le _ _
    _ ≤ beltramiConst hR * ‖μ₁‖ * (2 * ‖μ₁ - μ₂‖) +
        beltramiConst hR * ‖μ₁ - μ₂‖ * (2 * ‖μ₂‖) := by
      gcongr
      exact hterm1.trans (by gcongr)
    _ ≤ beltramiConst hR * max ‖μ₁‖ ‖μ₂‖ * (2 * ‖μ₁ - μ₂‖) +
        beltramiConst hR * ‖μ₁ - μ₂‖ * (2 * max ‖μ₁‖ ‖μ₂‖) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = 4 * beltramiConst hR * max ‖μ₁‖ ‖μ₂‖ * ‖μ₁ - μ₂‖ := by ring

/-! ### 3. Derivative Off Support, Global C¹ Diffeomorphism, and Holomorphy at ∞ -/

/-- Complex differentiability of `cauchyTransform` outside `tsupport`. -/
theorem hasDerivAt_cauchyTransform_of_notMem_tsupport {f : ℂ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {w₀ : ℂ} (hw₀ : w₀ ∉ tsupport f) :
    HasDerivAt (cauchyTransform f)
      (-(Real.pi : ℂ)⁻¹ * ∫ z, ((w₀ - z) ^ 2)⁻¹ * f z) w₀ := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w₀ hw₀
  set d := r / 2
  have hd : 0 < d := half_pos hr
  have hr2d : r = 2 * d := by dsimp [d]; ring
  have hdist : ∀ w ∈ ball w₀ d, ∀ z ∈ tsupport f, d ≤ ‖w - z‖ := fun w hw z hz ↦ by
    have hrz : r ≤ ‖w₀ - z‖ := by
      by_contra hlt
      push Not at hlt
      exact hball (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hlt) hz
    have hw_lt : ‖w - w₀‖ < d := by simpa [mem_ball, dist_eq_norm] using hw
    have htri : ‖w₀ - z‖ ≤ ‖w₀ - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub w₀ w z
    rw [norm_sub_rev w₀ w] at htri
    linarith
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hfc
  let F : ℂ → ℂ → ℂ := fun w z ↦ (w - z)⁻¹ * f z
  let F' : ℂ → ℂ → ℂ := fun w z ↦ -((w - z) ^ 2)⁻¹ * f z
  let bound : ℂ → ℝ := fun z ↦ (d ^ 2)⁻¹ * ‖f z‖
  have hF_meas : ∀ w ∈ ball w₀ d, Continuous (F w) := fun w hw ↦ by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ tsupport f
    · have hne : w - z ≠ 0 := sub_ne_zero.mpr (by
        intro h; have := hdist w hw z hz; rw [h, sub_self, norm_zero] at this; linarith)
      exact ((continuousAt_const.sub continuousAt_id).inv₀ hne).mul hf.continuousAt
    · have hev : F w =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hz] with u hu
        simp [F, image_eq_zero_of_notMem_tsupport hu]
      exact continuousAt_const.congr hev.symm
  have hF'_cont : Continuous (F' w₀) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ tsupport f
    · have hne : w₀ - z ≠ 0 := sub_ne_zero.mpr (by
        intro h; have := hdist w₀ (mem_ball_self hd) z hz
        rw [h, sub_self, norm_zero] at this; linarith)
      exact ((((continuousAt_const.sub continuousAt_id).pow 2).inv₀ (pow_ne_zero 2 hne)).neg).mul
        hf.continuousAt
    · have hev : F' w₀ =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hz] with u hu
        simp [F', image_eq_zero_of_notMem_tsupport hu]
      exact continuousAt_const.congr hev.symm
  have hF_int : Integrable (F w₀) := by
    refine (hF_meas w₀ (mem_ball_self hd)).integrable_of_hasCompactSupport ?_
    exact hfc.mono (fun z hz ↦ by
      intro h0
      exact hz (by simp [F, h0]))
  have h_bound : ∀ z : ℂ, ∀ w ∈ ball w₀ d, ‖F' w z‖ ≤ bound z := fun z w hw ↦ by
    by_cases hz : z ∈ tsupport f
    · have hdz : d ≤ ‖w - z‖ := hdist w hw z hz
      simp only [F', bound, norm_mul, norm_neg, norm_inv, norm_pow]
      gcongr
    · simp [F', bound, image_eq_zero_of_notMem_tsupport hz]
  have h_diff : ∀ z : ℂ, ∀ w ∈ ball w₀ d, HasDerivAt (F · z) (F' w z) w := fun z w hw ↦ by
    by_cases hz : z ∈ tsupport f
    · have hne : w - z ≠ 0 := sub_ne_zero.mpr (by
        intro h; have := hdist w hw z hz; rw [h, sub_self, norm_zero] at this; linarith)
      have h1 : HasDerivAt (fun u : ℂ ↦ (u - z)⁻¹) (-((w - z) ^ 2)⁻¹) w := by
        have hraw : HasDerivAt (fun u : ℂ ↦ (u - z)⁻¹) (-(1 : ℂ) / (w - z) ^ 2) w :=
          ((hasDerivAt_id' w).sub_const z).inv hne
        exact hraw.congr_deriv (by ring)
      exact h1.mul_const (f z)
    · have h0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simpa [F, F', h0] using hasDerivAt_const w (0 : ℂ)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := bound) (s := ball w₀ d) (x₀ := w₀)
    (ball_mem_nhds w₀ hd)
    (Filter.eventually_of_mem (ball_mem_nhds w₀ hd) fun w hw ↦ (hF_meas w hw).aestronglyMeasurable)
    hF_int hF'_cont.aestronglyMeasurable
    (Eventually.of_forall h_bound)
    (hf_int.norm.const_mul _)
    (Eventually.of_forall h_diff)).2
  have heq : cauchyTransform f = fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ z, F w z := by
    funext w; simp [cauchyTransform_apply, F, smul_eq_mul]
  rw [heq]
  have hneg : (∫ z, F' w₀ z) = -∫ z, ((w₀ - z) ^ 2)⁻¹ * f z := by
    simp only [F', neg_mul, integral_neg]
  simpa [hneg, neg_mul, mul_neg] using hmain.const_mul (Real.pi : ℂ)⁻¹

private theorem norm_deriv_cauchyTransform_le_of_two_mul_le {R : ℝ} (hR : 0 < R)
    (h : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R))
    {w : ℂ} (hw : 2 * R ≤ ‖w‖) :
    ‖deriv (cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ)) w‖ ≤ ‖h‖ := by
  have hsupp : support (h : HolderSpace alphaHalf ℂ ℂ) ⊆ closedBall (0 : ℂ) R :=
    support_subset_of_mem_supportedHolderSubmodule h.2
  have htsupp : tsupport (h : HolderSpace alphaHalf ℂ ℂ) ⊆ closedBall (0 : ℂ) R :=
    closure_minimal hsupp isClosed_closedBall
  have hnot : w ∉ tsupport (h : HolderSpace alphaHalf ℂ ℂ) := fun hm ↦ by
    have := mem_closedBall_zero_iff.mp (htsupp hm); linarith
  have hhc : HasCompactSupport (h : HolderSpace alphaHalf ℂ ℂ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hsupp
  have hd := hasDerivAt_cauchyTransform_of_notMem_tsupport h.1.continuous hhc hnot
  rw [hd.deriv, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hset : (∫ z, ((w - z) ^ 2)⁻¹ * (h : HolderSpace alphaHalf ℂ ℂ) z) =
      ∫ z in closedBall (0 : ℂ) R, ((w - z) ^ 2)⁻¹ * (h : HolderSpace alphaHalf ℂ ℂ) z := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    rw [mem_supportedHolderSubmodule_iff.mp h.2 z hz, mul_zero]
  rw [hset]
  have hpt : ∀ z ∈ closedBall (0 : ℂ) R,
      ‖((w - z) ^ 2)⁻¹ * (h : HolderSpace alphaHalf ℂ ℂ) z‖ ≤ (R ^ 2)⁻¹ * ‖h‖ := fun z hz ↦ by
    have hzr : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hwz : R ≤ ‖w - z‖ := by
      have := norm_sub_norm_le w z; linarith
    have hhz : ‖(h : HolderSpace alphaHalf ℂ ℂ) z‖ ≤ ‖h‖ := by
      have h1 := h.1.toBoundedContinuousFunction.norm_coe_le_norm z
      have h2 := h.1.norm_toBoundedContinuousFunction_le
      simpa using h1.trans h2
    rw [norm_mul, norm_inv, norm_pow]
    exact mul_le_mul (inv_anti₀ (sq_pos_of_pos hR) (sq_le_sq' (by linarith) hwz))
      hhz (norm_nonneg _) (by positivity)
  have hint := norm_setIntegral_le_of_norm_le_const (C := (R ^ 2)⁻¹ * ‖h‖)
    (measure_closedBall_lt_top (μ := (volume : Measure ℂ)) (x := (0 : ℂ)) (r := R)) hpt
  have hvol : volume.real (closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [hvol] at hint
  calc Real.pi⁻¹ * ‖∫ z in closedBall (0 : ℂ) R, ((w - z) ^ 2)⁻¹ *
          (h : HolderSpace alphaHalf ℂ ℂ) z‖
      ≤ Real.pi⁻¹ * ((R ^ 2)⁻¹ * ‖h‖ * (R ^ 2 * Real.pi)) := by gcongr
    _ = ‖h‖ := by field_simp [Real.pi_ne_zero, hR.ne']

/-- Global `C¹` derivative bound constant for `cauchyTransform`. -/
def globalDerivConst {R : ℝ} (hR : 0 ≤ R) : ℝ :=
  max ‖cauchyDerivativeCLM (F := ℂ) (c := 0) alphaHalf_pos alphaHalf_lt_one hR
    (by positivity : 0 ≤ 2 * R)‖ 1

/-- `globalDerivConst` is at least `1`. -/
theorem globalDerivConst_ge_one {R : ℝ} (hR : 0 ≤ R) : 1 ≤ globalDerivConst hR :=
  le_max_right _ _

/-- Global `C¹` regularity, `∂̄ T h = h`, and global derivative bound for `T h`. -/
theorem cauchyTransform_global_regularity {R : ℝ} (hR : 0 < R)
    (h : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
    let T := cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ)
    ContDiff ℝ 1 T ∧
    (∀ z : ℂ, conjWirtingerDeriv T z 1 = (h : HolderSpace alphaHalf ℂ ℂ) z) ∧
    (∀ z : ℂ, ‖fderiv ℝ T z‖ ≤ globalDerivConst hR.le * ‖h‖) := by
  set T := cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ)
  have h2R : 0 ≤ 2 * R := by positivity
  obtain ⟨C₀, hC₀⟩ :=
    exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul
      (F := ℂ) alphaHalf_pos alphaHalf_lt_one 0 hR.le h2R
  obtain ⟨hTC, -, -, hTbar⟩ := hC₀ (f := (h : HolderSpace alphaHalf ℂ ℂ))
    (M := ‖(h : HolderSpace alphaHalf ℂ ℂ).toBoundedContinuousFunction‖₊)
    (support_subset_of_mem_supportedHolderSubmodule h.2) (h : HolderSpace alphaHalf ℂ ℂ).holderWith
    (fun z ↦ by
      simpa using (h : HolderSpace alphaHalf ℂ ℂ).toBoundedContinuousFunction.norm_coe_le_norm z)
  have hTeq : (fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (h : HolderSpace alphaHalf ℂ ℂ) z) = T :=
    funext fun w ↦ (cauchyTransform_apply _ w).symm
  rw [hTeq] at hTC hTbar
  have hsupp : support (h : HolderSpace alphaHalf ℂ ℂ) ⊆ closedBall (0 : ℂ) R :=
    support_subset_of_mem_supportedHolderSubmodule h.2
  have htsupp : tsupport (h : HolderSpace alphaHalf ℂ ℂ) ⊆ closedBall (0 : ℂ) R :=
    closure_minimal hsupp isClosed_closedBall
  have hhc : HasCompactSupport (h : HolderSpace alphaHalf ℂ ℂ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hsupp
  have hhol_out : DifferentiableOn ℂ T (closedBall (0 : ℂ) R)ᶜ := fun w hw ↦
    (hasDerivAt_cauchyTransform_of_notMem_tsupport h.1.continuous hhc
      (fun hm ↦ hw (htsupp hm))).differentiableAt.differentiableWithinAt
  have hcd_out : ContDiffOn ℝ 1 T (closedBall (0 : ℂ) R)ᶜ :=
    (hhol_out.contDiffOn isClosed_closedBall.isOpen_compl).restrict_scalars ℝ
  have hcd_all : ContDiff ℝ 1 T := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 2 * R + 1
    · exact hTC.contDiffAt (isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hz))
    · push Not at hz
      have hnot : z ∈ (closedBall (0 : ℂ) R)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
      exact hcd_out.contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hnot)
  refine ⟨hcd_all, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : ‖z‖ < 2 * R + 1
    · exact hTbar z (by simpa [mem_ball_zero_iff] using hz)
    · push Not at hz
      have hnot : z ∉ closedBall (0 : ℂ) R := by
        simp only [mem_closedBall_zero_iff, not_le]; linarith
      have hd : DifferentiableAt ℂ T z :=
        (hasDerivAt_cauchyTransform_of_notMem_tsupport h.1.continuous hhc
          (fun hm ↦ hnot (htsupp hm))).differentiableAt
      rw [hd.conjWirtingerDeriv_eq_zero, zero_apply,
        mem_supportedHolderSubmodule_iff.mp h.2 z hnot]
  · by_cases hz : ‖z‖ ≤ 2 * R
    · have hzmem : z ∈ closedBall (0 : ℂ) (2 * R) := mem_closedBall_zero_iff.mpr hz
      set D₂ := cauchyDerivativeCLM (F := ℂ) (c := 0) alphaHalf_pos alphaHalf_lt_one hR.le h2R
      have hfeq : fderiv ℝ T z = D₂ h ⟨z, hzmem⟩ := by
        rw [cauchyDerivativeCLM_apply, hTeq]
      rw [hfeq]
      calc ‖D₂ h ⟨z, hzmem⟩‖ ≤ ‖D₂ h‖ := (D₂ h).norm_apply_le _
        _ ≤ ‖D₂‖ * ‖h‖ := D₂.le_opNorm h
        _ ≤ globalDerivConst hR.le * ‖h‖ := by gcongr; exact le_max_left _ _
    · push Not at hz
      have hnot : z ∉ closedBall (0 : ℂ) R := by
        simp only [mem_closedBall_zero_iff, not_le]; linarith
      have hdC : HasDerivAt T (deriv T z) z :=
        (hasDerivAt_cauchyTransform_of_notMem_tsupport h.1.continuous hhc
          (fun hm ↦ hnot (htsupp hm))).differentiableAt.hasDerivAt
      have hnorm_eq : ‖fderiv ℝ T z‖ = ‖deriv T z‖ := by
        rw [(hdC.hasFDerivAt.restrictScalars ℝ).fderiv,
          ContinuousLinearMap.norm_restrictScalars,
          ContinuousLinearMap.norm_toSpanSingleton]
      rw [hnorm_eq]
      calc ‖deriv T z‖ ≤ ‖h‖ := norm_deriv_cauchyTransform_le_of_two_mul_le hR h hz.le
        _ = 1 * ‖h‖ := (one_mul _).symm
        _ ≤ globalDerivConst hR.le * ‖h‖ := by gcongr; exact globalDerivConst_ge_one hR.le

/-- Global bi-Lipschitz homeomorphism criterion `‖Df‖ ≤ 1/2`. -/
theorem global_diffeo_of_norm_fderiv_le_half {T : ℂ → ℂ} (hT : ContDiff ℝ 1 T)
    (hbound : ∀ z : ℂ, ‖fderiv ℝ T z‖ ≤ 2⁻¹) :
    let w : ℂ → ℂ := fun z ↦ z + T z
    (∀ z₁ z₂ : ℂ, 2⁻¹ * ‖z₁ - z₂‖ ≤ ‖w z₁ - w z₂‖) ∧
      Function.Bijective w ∧ Continuous (Function.invFun w) := by
  set w : ℂ → ℂ := fun z ↦ z + T z
  have hlip : LipschitzWith (2⁻¹ : ℝ≥0) T :=
    lipschitzWith_of_nnNorm_fderiv_le (hT.differentiable one_ne_zero) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hbound z
  have hlow : ∀ z₁ z₂ : ℂ, 2⁻¹ * ‖z₁ - z₂‖ ≤ ‖w z₁ - w z₂‖ := fun z₁ z₂ ↦ by
    have h1 : ‖T z₁ - T z₂‖ ≤ 2⁻¹ * ‖z₁ - z₂‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul z₁ z₂
    have h2 : ‖z₁ - z₂‖ ≤ ‖(z₁ - z₂) + (T z₁ - T z₂)‖ + ‖T z₁ - T z₂‖ := by
      have := norm_add_le ((z₁ - z₂) + (T z₁ - T z₂)) (-(T z₁ - T z₂))
      rw [add_neg_cancel_right, norm_neg] at this
      exact this
    have h3 : w z₁ - w z₂ = (z₁ - z₂) + (T z₁ - T z₂) := by simp [w]; ring
    rw [h3]; linarith
  have hinj : Function.Injective w := fun z₁ z₂ heq ↦ by
    have h0 := hlow z₁ z₂
    rw [heq, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have hsurj : Function.Surjective w := fun y ↦ by
    have hcontr : ContractingWith (2⁻¹ : ℝ≥0) (fun z ↦ y - T z) :=
      ⟨by change (2 : ℝ)⁻¹ < 1; norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        have := hlip.dist_le_mul z₁ z₂
        simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using this⟩
    refine ⟨ContractingWith.fixedPoint _ hcontr, ?_⟩
    have hfix : y - T (ContractingWith.fixedPoint _ hcontr) =
        ContractingWith.fixedPoint _ hcontr := ContractingWith.fixedPoint_isFixedPt hcontr
    simp only [w]
    linear_combination -hfix
  have hbij : Function.Bijective w := ⟨hinj, hsurj⟩
  have hcont_inv : Continuous (Function.invFun w) := by
    have hlip_inv : LipschitzWith 2 (Function.invFun w) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have h1 := hlow (Function.invFun w y₁) (Function.invFun w y₂)
      rw [Function.rightInverse_invFun hsurj y₁, Function.rightInverse_invFun hsurj y₂] at h1
      simp only [dist_eq_norm, NNReal.coe_ofNat]
      linarith
    exact hlip_inv.continuous
  exact ⟨hlow, hbij, hcont_inv⟩

/-- Holomorphy of `u ↦ (w u⁻¹)⁻¹` near `0` with derivative `1` at `0`. -/
theorem holo_at_infty_of_cauchyTransform {R : ℝ} (hR : 0 < R)
    (h : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R))
    (hh : ‖h‖ ≤ 4⁻¹) :
    let w : ℂ → ℂ := fun z ↦ z + cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ) z
    let W : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹
    DifferentiableOn ℂ W (ball (0 : ℂ) (1 / (2 * R))) ∧ W 0 = 0 ∧ deriv W 0 = 1 ∧
      ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)) \ {0}, w u⁻¹ ≠ 0 := by
  set T := cauchyTransform (h : HolderSpace alphaHalf ℂ ℂ)
  set w : ℂ → ℂ := fun z ↦ z + T z
  set W : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (w u⁻¹)⁻¹
  set F : ℂ → ℂ := fun u ↦ if u = 0 then 0 else u * T u⁻¹
  have hsupp : support (h : HolderSpace alphaHalf ℂ ℂ) ⊆ closedBall (0 : ℂ) R :=
    support_subset_of_mem_supportedHolderSubmodule h.2
  have htsupp : tsupport (h : HolderSpace alphaHalf ℂ ℂ) ⊆ closedBall (0 : ℂ) R :=
    closure_minimal hsupp isClosed_closedBall
  have hhc : HasCompactSupport (h : HolderSpace alphaHalf ℂ ℂ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hsupp
  have hhint : Integrable (h : HolderSpace alphaHalf ℂ ℂ) :=
    h.1.continuous.integrable_of_hasCompactSupport hhc
  have hL1 : ∫ z, ‖(h : HolderSpace alphaHalf ℂ ℂ) z‖ ≤ R ^ 2 * Real.pi * ‖h‖ := by
    have hset : (∫ z, ‖(h : HolderSpace alphaHalf ℂ ℂ) z‖) =
        ∫ z in closedBall (0 : ℂ) R, ‖(h : HolderSpace alphaHalf ℂ ℂ) z‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
      rw [mem_supportedHolderSubmodule_iff.mp h.2 z hz, norm_zero]
    rw [hset]
    have hpt : ∀ z ∈ closedBall (0 : ℂ) R,
        ‖‖(h : HolderSpace alphaHalf ℂ ℂ) z‖‖ ≤ ‖h‖ := fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      simpa using (h.1.toBoundedContinuousFunction.norm_coe_le_norm z).trans
        h.1.norm_toBoundedContinuousFunction_le
    have hint := norm_setIntegral_le_of_norm_le_const (C := ‖h‖)
      (measure_closedBall_lt_top (μ := (volume : Measure ℂ)) (x := (0 : ℂ)) (r := R)) hpt
    have hvol : volume.real (closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
      rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [hvol, Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall
      fun _ _ ↦ norm_nonneg _)] at hint
    linarith
  have hF_bound : ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)), ‖F u‖ ≤ 2 * R ^ 2 * ‖h‖ * ‖u‖ ^ 2 := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [F, hu0]
    · simp only [F, ite_eq_right hu0, norm_mul]
      have hu_lt : ‖u‖ < 1 / (2 * R) := mem_ball_zero_iff.mp hu
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hinv_ge : 2 * R ≤ ‖u⁻¹‖ := by
        rw [norm_inv, le_inv_comm₀ (by positivity) hu_pos]
        simpa [one_div] using hu_lt.le
      have hdec := norm_mul_norm_cauchyTransform_le hsupp hhint hinv_ge
      have hT_le : ‖u⁻¹‖ * ‖T u⁻¹‖ ≤ 2 * R ^ 2 * ‖h‖ := by
        calc ‖u⁻¹‖ * ‖T u⁻¹‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖(h : HolderSpace alphaHalf ℂ ℂ) z‖ := hdec
          _ ≤ 2 * Real.pi⁻¹ * (R ^ 2 * Real.pi * ‖h‖) := by gcongr
          _ = 2 * R ^ 2 * ‖h‖ := by field_simp [Real.pi_ne_zero]
      calc ‖u‖ * ‖T u⁻¹‖ = ‖u‖ ^ 2 * (‖u⁻¹‖ * ‖T u⁻¹‖) := by
            rw [norm_inv]; field_simp [hu_pos.ne']
        _ ≤ ‖u‖ ^ 2 * (2 * R ^ 2 * ‖h‖) := by gcongr
        _ = 2 * R ^ 2 * ‖h‖ * ‖u‖ ^ 2 := by ring
  have hF_half : ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)), ‖F u‖ ≤ 2⁻¹ := fun u hu ↦ by
    have hu_lt : ‖u‖ < 1 / (2 * R) := mem_ball_zero_iff.mp hu
    calc ‖F u‖ ≤ 2 * R ^ 2 * ‖h‖ * ‖u‖ ^ 2 := hF_bound u hu
      _ ≤ 2 * R ^ 2 * 4⁻¹ * (1 / (2 * R)) ^ 2 := by gcongr
      _ = 8⁻¹ := by field_simp [hR.ne']; ring
      _ ≤ 2⁻¹ := by norm_num
  have hF_deriv0 : HasDerivAt F 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have hC_nn : 0 ≤ 2 * R ^ 2 * ‖h‖ := by positivity
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    set r₁ := min (1 / (2 * R)) (ε / (2 * R ^ 2 * ‖h‖ + 1))
    have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
    filter_upwards [ball_mem_nhds (0 : ℂ) hr₁] with u hu
    have hu_ball : u ∈ ball (0 : ℂ) (1 / (2 * R)) :=
      ball_subset_ball (min_le_left _ _) hu
    have hu_lt : ‖u‖ < ε / (2 * R ^ 2 * ‖h‖ + 1) :=
      mem_ball_zero_iff.mp (ball_subset_ball (min_le_right _ _) hu)
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, sub_zero, smul_zero, sub_zero]
    calc ‖F u‖ ≤ 2 * R ^ 2 * ‖h‖ * ‖u‖ ^ 2 := hF_bound u hu_ball
      _ = (2 * R ^ 2 * ‖h‖ * ‖u‖) * ‖u‖ := by ring
      _ ≤ ε * ‖u‖ := by
        gcongr
        have hpos : 0 < 2 * R ^ 2 * ‖h‖ + 1 := by positivity
        have hlt2 : ‖u‖ * (2 * R ^ 2 * ‖h‖ + 1) < ε := (lt_div_iff₀ hpos).mp hu_lt
        nlinarith [norm_nonneg u]
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) (1 / (2 * R))) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; exact hF_deriv0.differentiableAt.differentiableWithinAt
    · have hu_lt : ‖u‖ < 1 / (2 * R) := mem_ball_zero_iff.mp hu
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hinv_gt : 2 * R < ‖u⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by positivity) hu_pos]
        simpa [one_div] using hu_lt
      have hnot : u⁻¹ ∉ tsupport (h : HolderSpace alphaHalf ℂ ℂ) := fun hm ↦ by
        have := mem_closedBall_zero_iff.mp (htsupp hm); linarith
      have hdT : DifferentiableAt ℂ T u⁻¹ :=
        (hasDerivAt_cauchyTransform_of_notMem_tsupport h.1.continuous hhc hnot).differentiableAt
      have hd_prod : DifferentiableAt ℂ (fun v : ℂ ↦ v * T v⁻¹) u :=
        differentiableAt_id.mul (hdT.comp u (differentiableAt_inv hu0))
      have hev : F =ᶠ[𝓝 u] fun v : ℂ ↦ v * T v⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
        simp [F, hv]
      exact (hd_prod.congr_of_eventuallyEq hev).differentiableWithinAt
  have h1F_ne : ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)), 1 + F u ≠ 0 := fun u hu h0 ↦ by
    have hnorm := hF_half u hu
    have : F u = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hnorm
    linarith
  have hW_eq : ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)), W u = u / (1 + F u) := fun u hu ↦ by
    by_cases hu0 : u = 0
    · simp [W, F, hu0]
    · simp only [W, F, ite_eq_right hu0]
      have hw_eq : w u⁻¹ = u⁻¹ * (1 + u * T u⁻¹) := by
        simp only [w]; field_simp [hu0]
      rw [hw_eq, mul_inv, inv_inv, div_eq_mul_inv]
  have hW_diff : DifferentiableOn ℂ W (ball (0 : ℂ) (1 / (2 * R))) :=
    (differentiableOn_id.div ((differentiableOn_const 1).add hF_diff) h1F_ne).congr hW_eq
  have hW_deriv0 : deriv W 0 = 1 := by
    have hev : W =ᶠ[𝓝 (0 : ℂ)] fun u ↦ u / (1 + F u) :=
      Filter.eventually_of_mem (ball_mem_nhds 0 (by positivity)) hW_eq
    have hd_num : HasDerivAt (fun u : ℂ ↦ u) 1 0 := hasDerivAt_id 0
    have hd_den : HasDerivAt (fun u : ℂ ↦ 1 + F u) 0 0 := hF_deriv0.const_add 1
    have hden0 : (1 : ℂ) + F 0 ≠ 0 := by simp [F]
    have hd_div : HasDerivAt (fun u : ℂ ↦ u / (1 + F u))
        ((1 * (1 + F 0) - 0 * 0) / (1 + F 0) ^ 2) 0 := hd_num.div hd_den hden0
    rw [hev.deriv_eq, hd_div.deriv]
    simp [F]
  have hw_ne : ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)) \ {0}, w u⁻¹ ≠ 0 := fun u hu ↦ by
    have hu0 : u ≠ 0 := hu.2
    have hw_eq : w u⁻¹ = u⁻¹ * (1 + F u) := by
      simp only [w, F, ite_eq_right hu0]; field_simp [hu0]
    rw [hw_eq]
    exact mul_ne_zero (inv_ne_zero hu0) (h1F_ne u hu.1)
  exact ⟨hW_diff, by simp, hW_deriv0, hw_ne⟩


end TauCeti.RiemannSurface
