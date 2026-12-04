module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Sanov

import PaperLib.Probability.LargeDeviations.SanovPolish
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Product Large Deviation Principles and the Product Sanov Theorem

Positive speed rescaling (`hasWeakLDP_smul_speed`, `HasLDP.smul_speed`), real-valued closed-set
LDP bounds, product large deviation principles on regular topological spaces (`hasWeakLDP_prod`,
`hasLDP_prod`), the product Sanov theorem on Polish Borel spaces
(`hasLDP_prod_empiricalMeasure_polish`), and Gaussian and escaping-Dirac examples and
counterexamples.

## Main declarations

- **Speed rescaling and closed-set bounds**:
  `PaperLib.Probability.LargeDeviations.isGoodRateFunction_const_mul`,
  `PaperLib.Probability.LargeDeviations.hasWeakLDP_smul_speed`,
  `PaperLib.Probability.LargeDeviations.HasLDP.smul_speed`,
  `PaperLib.Probability.LargeDeviations.isExponentiallyTight_smul_speed`,
  `PaperLib.Probability.LargeDeviations.HasLDP.le_liminf_neg_mul_log_of_isClosed`,
  `PaperLib.Probability.LargeDeviations.HasLDP.eventually_measureReal_le_exp_of_isClosed`,
  `PaperLib.Probability.LargeDeviations.HasLDP.limsup_mul_log_measureReal_le_of_isClosed`.
- **Product rate functions and product LDP**:
  `PaperLib.Probability.LargeDeviations.lowerSemicontinuous_add_prod`,
  `PaperLib.Probability.LargeDeviations.isGoodRateFunction_add`,
  `PaperLib.Probability.LargeDeviations.isExponentiallyTight_prod_of_limsup_univ_le_zero`,
  `PaperLib.Probability.LargeDeviations.isExponentiallyTight_prod`,
  `PaperLib.Probability.LargeDeviations.hasWeakLDP_prod`,
  `PaperLib.Probability.LargeDeviations.hasLDP_prod`,
  `PaperLib.Probability.LargeDeviations.HasLDP.prod`.
- **Product Sanov theorem on Polish Borel spaces**:
  `PaperLib.Probability.LargeDeviations.productSanovRate`,
  `PaperLib.Probability.LargeDeviations.productSanovRate_def`,
  `PaperLib.Probability.LargeDeviations.productSanovRate_apply`,
  `PaperLib.Probability.LargeDeviations.productSanovRate_self`,
  `PaperLib.Probability.LargeDeviations.productSanovRate_eq_zero_iff`,
  `PaperLib.Probability.LargeDeviations.isGoodRateFunction_productSanovRate_polish`,
  `PaperLib.Probability.LargeDeviations.isExponentiallyTight_prod_empiricalMeasure_polish`,
  `PaperLib.Probability.LargeDeviations.hasLDP_prod_empiricalMeasure_polish`,
  `PaperLib.Probability.LargeDeviations.hasLDP_prod_empiricalMeasure_polish_of_indep`,
  `PaperLib.Probability.LargeDeviations.hasLDP_prod_empiricalMeasure_polish_of_iIndepFun_prod`.
- **Gaussian and escaping-Dirac examples**:
  `PaperLib.Probability.LargeDeviations.hasLDP_prod_empiricalMeasure_gaussianReal`,
  `PaperLib.Probability.LargeDeviations.not_isExponentiallyTight_prod_dirac_escaping`,
  `PaperLib.Probability.LargeDeviations.not_hasLDP_prod_dirac_escaping`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PaperLib.Probability.LargeDeviations

/-! ### 1. Speed Rescaling and Real-Valued Asymptotic Corollaries -/

section SpeedRescaling

variable {ι X : Type*}

private def ennrealPosMulOrderIso {c : ℝ≥0} (hc : 0 < c) : ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := (c : ℝ≥0∞) * x; invFun x := (c : ℝ≥0∞)⁻¹ * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top,
      one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top,
      one_mul]
  map_rel_iff' := ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top

private def erealPosMulOrderIso {c : ℝ≥0} (hc : 0 < c) : EReal ≃o EReal where
  toFun x := ((c : ℝ) : EReal) * x; invFun x := (((c⁻¹ : ℝ≥0) : ℝ) : EReal) * x
  left_inv x := by
    dsimp only; rw [← mul_assoc, ← EReal.coe_mul, NNReal.coe_inv,
      inv_mul_cancel₀ (NNReal.coe_pos.2 hc).ne', EReal.coe_one, one_mul]
  right_inv x := by
    dsimp only; rw [← mul_assoc, ← EReal.coe_mul, NNReal.coe_inv,
      mul_inv_cancel₀ (NNReal.coe_pos.2 hc).ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := EReal.coe_mul_le_coe_mul_iff (NNReal.coe_pos.2 hc) x y

private lemma coe_mul_neg_coe_ennreal {c : ℝ≥0} (hc : 0 < c) (a : ℝ≥0∞) :
    ((c : ℝ) : EReal) * -(a : EReal) = -(((c : ℝ≥0∞) * a : ℝ≥0∞) : EReal) := by
  induction a using ENNReal.recTopCoe with
  | top => simp [EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hc)),
      ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc.ne')]
  | coe a => rw [← ENNReal.coe_mul, EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
      ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul]; congr 1; push_cast; ring

private lemma biInf_const_mul_eq {α : Type*} {c : ℝ≥0} (hc : 0 < c) (S : Set α)
    (I : α → ℝ≥0∞) :
    (⨅ x ∈ S, (c : ℝ≥0∞) * I x) = (ennrealPosMulOrderIso hc) (⨅ x ∈ S, I x) := by
  let ψ := ennrealPosMulOrderIso hc; change (⨅ x ∈ S, ψ (I x)) = ψ (⨅ x ∈ S, I x)
  rw [OrderIso.map_iInf]; exact congrArg iInf (funext fun _ ↦ (OrderIso.map_iInf ψ _).symm)

private lemma smul_speed_lower_aux [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c) (S : Set X)
    (hlow : -((⨅ x ∈ S, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l) :
    -((⨅ x ∈ S, (c : ℝ≥0∞) * I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ (((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i S)) l := by
  let φ := erealPosMulOrderIso hc; let ψ := ennrealPosMulOrderIso hc
  rw [show (fun i ↦ (((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i S)) =
      fun i ↦ φ (((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) from funext fun i ↦ by
    simp [φ, erealPosMulOrderIso, NNReal.coe_mul, EReal.coe_mul, mul_assoc],
    ← φ.liminf_apply, biInf_const_mul_eq hc]; change -(ψ (⨅ x ∈ S, I x) : EReal) ≤ _
  rw [show -(ψ (⨅ x ∈ S, I x) : EReal) = φ (-((⨅ x ∈ S, I x : ℝ≥0∞) : EReal)) from
    (coe_mul_neg_coe_ennreal hc _).symm]; exact φ.monotone hlow

private lemma smul_speed_upper_aux [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c) (S : Set X)
    (hup : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l ≤
      -((⨅ x ∈ S, I x : ℝ≥0∞) : EReal)) :
    limsup (fun i ↦ (((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i S)) l ≤
      -((⨅ x ∈ S, (c : ℝ≥0∞) * I x : ℝ≥0∞) : EReal) := by
  let φ := erealPosMulOrderIso hc; let ψ := ennrealPosMulOrderIso hc
  rw [show (fun i ↦ (((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i S)) =
      fun i ↦ φ (((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) from funext fun i ↦ by
    simp [φ, erealPosMulOrderIso, NNReal.coe_mul, EReal.coe_mul, mul_assoc],
    ← φ.limsup_apply, biInf_const_mul_eq hc]; change _ ≤ -(ψ (⨅ x ∈ S, I x) : EReal)
  rw [show -(ψ (⨅ x ∈ S, I x) : EReal) = φ (-((⨅ x ∈ S, I x : ℝ≥0∞) : EReal)) from
    (coe_mul_neg_coe_ennreal hc _).symm]; exact φ.monotone hup

/-- Scaling a good rate function by `c > 0` yields a good rate function. -/
theorem isGoodRateFunction_const_mul [TopologicalSpace X] {c : ℝ≥0} (hc : 0 < c)
    {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) :
    IsGoodRateFunction (fun x ↦ (c : ℝ≥0∞) * I x) where
  lowerSemicontinuous := (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
    hI.lowerSemicontinuous (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy bot_le)
  isCompact_sublevel α hα := by
    have h1 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
    rw [show {x : X | (c : ℝ≥0∞) * I x ≤ α} = {x : X | I x ≤ (c : ℝ≥0∞)⁻¹ * α} from by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h1 ENNReal.coe_ne_top, one_mul] :
            I x = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * I x)) ▸ mul_le_mul_of_nonneg_left h bot_le,
        fun h ↦ (mul_le_mul_of_nonneg_left h bot_le).trans_eq
          (by rw [← mul_assoc, ENNReal.mul_inv_cancel h1 ENNReal.coe_ne_top, one_mul])⟩]
    exact hI.isCompact_sublevel _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h1) hα)

/-- Scaling the speed of a weak LDP by `c > 0` scales the rate function by `c`. -/
theorem hasWeakLDP_smul_speed [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c)
    (h : HasWeakLDP l ε μ I) :
    HasWeakLDP l (fun i ↦ c * ε i) μ (fun x ↦ (c : ℝ≥0∞) * I x) where
  lowerSemicontinuous := (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
    h.lowerSemicontinuous (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy bot_le)
  lower_bound G hG := sInf_image (f := fun x ↦ (c : ℝ≥0∞) * I x) (s := G) ▸
    smul_speed_lower_aux hc G (sInf_image (f := I) (s := G) ▸ h.lower_bound G hG)
  upper_bound K hK := sInf_image (f := fun x ↦ (c : ℝ≥0∞) * I x) (s := K) ▸
    smul_speed_upper_aux hc K (sInf_image (f := I) (s := K) ▸ h.upper_bound K hK)

/-- Scaling the speed of an exponentially tight family by `c > 0` preserves tightness. -/
theorem isExponentiallyTight_smul_speed [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {c : ℝ≥0} (hc : 0 < c)
    (ht : IsExponentiallyTight l ε μ) : IsExponentiallyTight l (fun i ↦ c * ε i) μ := by
  rw [isExponentiallyTight_def] at ht ⊢; intro M; obtain ⟨K, hK, hKc⟩ := ht (c⁻¹ * M)
  refine ⟨K, hK, ?_⟩; let φ := erealPosMulOrderIso hc
  have hM : φ (-(((c⁻¹ * M : ℝ≥0) : ℝ) : EReal)) = -((M : ℝ) : EReal) := by
    have hcR : (c : ℝ) ≠ 0 := (NNReal.coe_pos.2 hc).ne'
    change ((c : ℝ) : EReal) * -(((c⁻¹ * M : ℝ≥0) : ℝ) : EReal) = -((M : ℝ) : EReal)
    rw [mul_neg, ← EReal.coe_mul, NNReal.coe_mul, NNReal.coe_inv, mul_inv_cancel_left₀ hcR]
  rw [show (fun i ↦ (((c * ε i : ℝ≥0) : ℝ) : EReal) * ENNReal.log (μ i Kᶜ)) =
      fun i ↦ φ (((ε i : ℝ) : EReal) * ENNReal.log (μ i Kᶜ)) from funext fun i ↦ by
    simp [φ, erealPosMulOrderIso, NNReal.coe_mul, EReal.coe_mul, mul_assoc],
    ← φ.limsup_apply, ← hM]
  exact φ.strictMono hKc

/-- Scaling the speed of a full LDP by `c > 0` scales the rate function by `c`. -/
theorem HasLDP.smul_speed [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) {c : ℝ≥0}
    (hc : 0 < c) : HasLDP l (fun i ↦ c * ε i) μ (fun x ↦ (c : ℝ≥0∞) * I x) where
  lowerSemicontinuous := (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
    h.lowerSemicontinuous (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy bot_le)
  lower_bound G hG := smul_speed_lower_aux hc G (h.lower_bound G hG)
  upper_bound F hF := smul_speed_upper_aux hc F (h.upper_bound F hF)

/-- Negated logarithmic asymptotic lower bound on a closed set `F` from `HasLDP`. -/
theorem HasLDP.le_liminf_neg_mul_log_of_isClosed [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I)
    {F : Set X} (hF : IsClosed F) : ((sInf (I '' F) : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ -(((ε i : ℝ) : EReal) * ENNReal.log (μ i F))) l := by
  have hneg := EReal.neg_le_neg_iff.2 (sInf_image (f := I) (s := F) ▸ h.upper_bound F hF)
  have hlim : -limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l =
      liminf (fun i ↦ -(((ε i : ℝ) : EReal) * ENNReal.log (μ i F))) l :=
    (EReal.liminf_neg (v := fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F))).symm
  simpa only [neg_neg] using hneg.trans_eq hlim

/-- Eventual exponential real-measure decay on a closed set `F` from `HasLDP`. -/
theorem HasLDP.eventually_measureReal_le_exp_of_isClosed [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I)
    (hε : ∀ᶠ i in l, 0 < ε i) (hfin : ∀ᶠ i in l, μ i Set.univ ≠ ∞)
    {F : Set X} (hF : IsClosed F) {r : ℝ}
    (hr : (r : EReal) < ((sInf (I '' F) : ℝ≥0∞) : EReal)) :
    ∀ᶠ i in l, (μ i).real F ≤ Real.exp (-r / (ε i : ℝ)) := by
  have hup : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l < ((-r : ℝ) : EReal) :=
    (sInf_image (f := I) (s := F) ▸ h.upper_bound F hF).trans_lt
      (by rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hr)
  filter_upwards [eventually_lt_of_limsup_lt hup, hε, hfin] with i hi_lt hi_pos hi_univ
  have hi_ne_top := ne_top_of_le_ne_top hi_univ (measure_mono (Set.subset_univ F))
  rcases eq_or_ne (μ i F) 0 with h0 | hne0
  · simp [Measure.real, h0, (Real.exp_pos _).le]
  · rw [ENNReal.log_pos_real hne0 hi_ne_top, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hi_lt
    exact (Real.exp_log (ENNReal.toReal_pos hne0 hi_ne_top)).symm.trans_le (Real.exp_le_exp.2
      ((le_div_iff₀ (NNReal.coe_pos.2 hi_pos)).2 (mul_comm (ε i : ℝ) _ ▸ hi_lt.le)))

/-- Real-valued closed-set `limsup` upper bound for `(ε i) * Real.log ((μ i).real F)`. -/
theorem HasLDP.limsup_mul_log_measureReal_le_of_isClosed [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {F : Set X} (hF : IsClosed F) (hpos : ∀ᶠ i in l, 0 < (μ i).real F)
    (hcob : IsCoboundedUnder (· ≤ ·) l (fun i ↦ (ε i : ℝ) * Real.log ((μ i).real F)))
    (hfin : sInf (I '' F) ≠ ∞) :
    limsup (fun i ↦ (ε i : ℝ) * Real.log ((μ i).real F)) l ≤ -(sInf (I '' F)).toReal := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le hcob ?_
  have hup : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l < (c : EReal) :=
    (sInf_image (f := I) (s := F) ▸ h.upper_bound F hF).trans_lt (by
      rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; exact hc)
  filter_upwards [eventually_lt_of_limsup_lt hup, hpos] with i hi_lt hi_pos
  have hne0 : μ i F ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hi_pos
  have hnetop : μ i F ≠ ∞ := fun htop ↦ by simp [Measure.real, htop] at hi_pos
  rw [ENNReal.log_pos_real hne0 hnetop, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hi_lt
  exact hi_lt.le

end SpeedRescaling

/-! ### 2. Product Rate Functions, Exponential Tightness, and Product LDP -/

section ProductLDP

variable {ι X Y : Type*}

/-- Lower semicontinuity is preserved under forming the additive product rate. -/
theorem lowerSemicontinuous_add_prod [TopologicalSpace X] [TopologicalSpace Y]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞} (hI₁ : LowerSemicontinuous I₁)
    (hI₂ : LowerSemicontinuous I₂) : LowerSemicontinuous (fun p : X × Y ↦ I₁ p.1 + I₂ p.2) :=
  (hI₁.comp continuous_fst).add (hI₂.comp continuous_snd)

/-- The additive product rate `(x, y) ↦ I₁ x + I₂ y` of two good rate functions is good. -/
theorem isGoodRateFunction_add [TopologicalSpace X] [TopologicalSpace Y]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞}
    (hI₁ : IsGoodRateFunction I₁) (hI₂ : IsGoodRateFunction I₂) :
    IsGoodRateFunction (fun p : X × Y ↦ I₁ p.1 + I₂ p.2) where
  lowerSemicontinuous :=
    lowerSemicontinuous_add_prod hI₁.lowerSemicontinuous hI₂.lowerSemicontinuous
  isCompact_sublevel α hα := ((hI₁.isCompact_sublevel α hα).prod
      (hI₂.isCompact_sublevel α hα)).of_isClosed_subset
    ((lowerSemicontinuous_add_prod hI₁.lowerSemicontinuous
      hI₂.lowerSemicontinuous).isClosed_preimage α)
    (fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_prod] at hp ⊢
      exact ⟨le_self_add.trans hp, le_add_self.trans hp⟩)

private lemma limsup_mul_log_mul_lt {l : Filter ι} {ε : ι → ℝ≥0} {a b : ι → ℝ≥0∞} {z : EReal}
    (ha : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l < z)
    (hb : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (b i)) l ≤ 0) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i * b i)) l < z := by
  have hmul : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i * b i)) =
      fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i) +
        ((ε i : ℝ) : EReal) * ENNReal.log (b i) := funext fun i ↦ by
    rw [ENNReal.log_mul_add]
    exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (ε i).2)
      (EReal.coe_ne_top _) _ _
  rw [hmul]; have ha_nt := (ha.trans_le le_top).ne; have hb_nt := (hb.trans_lt EReal.zero_lt_top).ne
  calc _ ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l +
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (b i)) l :=
        EReal.limsup_add_le (.inr hb_nt) (.inl ha_nt)
    _ ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l + 0 := add_le_add le_rfl hb
    _ < z := (add_zero (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l)).symm ▸ ha

/-- Product of exponentially tight families under `SFinite` second factor and nonpositive upper
logarithmic total-mass limits. -/
theorem isExponentiallyTight_prod_of_limsup_univ_le_zero [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X} {ν : ι → Measure Y} [∀ i, SFinite (ν i)]
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    (hν_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i Set.univ)) l ≤ 0) :
    IsExponentiallyTight l ε (fun i ↦ (μ i).prod (ν i)) := by
  rw [isExponentiallyTight_def] at htμ htν ⊢; intro M
  obtain ⟨K₁, hK₁, hK₁c⟩ := htμ M; obtain ⟨K₂, hK₂, hK₂c⟩ := htν M
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  have hcompl : (K₁ ×ˢ K₂)ᶜ = K₁ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ K₂ᶜ := by
    ext ⟨x, y⟩; by_cases hx : x ∈ K₁ <;> by_cases hy : y ∈ K₂ <;> simp [hx, hy]
  rw [hcompl, limsup_mul_log_measure_union hε (fun i ↦ (μ i).prod (ν i))]
  simp_rw [Measure.prod_prod]
  refine max_lt (limsup_mul_log_mul_lt hK₁c hν_univ) ?_
  simpa only [mul_comm (μ _ Set.univ)] using limsup_mul_log_mul_lt hK₂c hμ_univ

private lemma limsup_zero_le_zero (l : Filter ι) : limsup (fun _ : ι ↦ (0 : EReal)) l ≤ 0 := by
  rcases l.eq_or_neBot with rfl | _ <;> simp [limsup_const]

/-- Product of exponentially tight families of probability measures is exponentially tight. -/
theorem isExponentiallyTight_prod [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν) :
    IsExponentiallyTight l ε (fun i ↦ (μ i).prod (ν i)) :=
  isExponentiallyTight_prod_of_limsup_univ_le_zero hε htμ htν
    (by simp only [measure_univ, ENNReal.log_one, mul_zero]; exact limsup_zero_le_zero l)
    (by simp only [measure_univ, ENNReal.log_one, mul_zero]; exact limsup_zero_le_zero l)

private lemma exists_add_lt_of_ofReal_lt_add {α : ℝ} (hα : 0 < α) {a b : ℝ≥0∞}
    (h : ENNReal.ofReal α < a + b) :
    ∃ r₁ r₂ : ℝ, α < r₁ + r₂ ∧ (r₁ : EReal) < (a : EReal) ∧ (r₂ : EReal) < (b : EReal) := by
  induction a using ENNReal.recTopCoe with
  | top => induction b using ENNReal.recTopCoe with
    | top => exact ⟨α, 1, by linarith only, EReal.coe_lt_top _, EReal.coe_lt_top _⟩
    | coe b =>
      refine ⟨α - ((b : ℝ) - 1) + 1, (b : ℝ) - 1, by linarith only, EReal.coe_lt_top _, ?_⟩
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]; linarith only
  | coe a => induction b using ENNReal.recTopCoe with
    | top =>
      refine ⟨(a : ℝ) - 1, α - ((a : ℝ) - 1) + 1, by linarith only, ?_, EReal.coe_lt_top _⟩
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]; linarith only
    | coe b =>
      rw [← ENNReal.coe_add, ← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
        max_eq_left hα.le, EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff, NNReal.coe_add] at h
      set δ : ℝ := ((a : ℝ) + (b : ℝ) - α) / 3
      refine ⟨(a : ℝ) - δ, (b : ℝ) - δ, by dsimp only [δ]; linarith only [h], ?_, ?_⟩
      · rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]; dsimp only [δ]; linarith only [h]
      · rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]; dsimp only [δ]; linarith only [h]

private lemma exists_isOpen_mem_limsup_le [TopologicalSpace X] [RegularSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) {x : X} {r : ℝ} (hr : (r : EReal) < (I x : EReal)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l ≤ ((-r : ℝ) : EReal) := by
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · refine ⟨Set.univ, isOpen_univ, trivial, (h.upper_bound Set.univ isClosed_univ).trans ?_⟩
    exact (by simp [EReal.coe_ennreal_nonneg] :
      -((⨅ y ∈ (Set.univ : Set X), I y : ℝ≥0∞) : EReal) ≤ 0).trans
        (EReal.coe_nonneg.2 (neg_nonneg.2 hr_neg.le))
  · have hlt : ENNReal.ofReal r < I x := by
      rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr_nonneg]
    obtain ⟨F, ⟨hFx, hFclosed⟩, hFsub⟩ := (closed_nhds_basis x).mem_iff.1
      ((h.lowerSemicontinuous.isOpen_preimage (ENNReal.ofReal r)).mem_nhds hlt)
    refine ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.2 hFx, ?_⟩
    have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (interior F))) l ≤
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l :=
      limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono interior_subset)) (EReal.coe_nonneg.2 (ε i).2))
    refine hmono.trans ((h.upper_bound F hFclosed).trans ?_)
    rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2
      (EReal.coe_le_coe_ennreal_of_ofReal_le (le_iInf fun y ↦ le_iInf fun hyF ↦ (hFsub hyF).le))

/-- **Weak Product Large Deviation Principle on regular spaces.** -/
theorem hasWeakLDP_prod [TopologicalSpace X] [RegularSpace X] [TopologicalSpace Y] [RegularSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X} {ν : ι → Measure Y} [∀ i, SFinite (ν i)]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞} (hμ : HasLDP l ε μ I₁) (hν : HasLDP l ε ν I₂) :
    HasWeakLDP l ε (fun i ↦ (μ i).prod (ν i)) (fun p ↦ I₁ p.1 + I₂ p.2) where
  lowerSemicontinuous := lowerSemicontinuous_add_prod hμ.lowerSemicontinuous hν.lowerSemicontinuous
  lower_bound G hG := by
    rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]; refine le_iInf fun p ↦ ?_
    rw [EReal.coe_ennreal_iInf]; refine le_iInf fun hpG ↦ EReal.neg_le.1 ?_
    by_cases htop : I₁ p.1 + I₂ p.2 = ∞; · simp [htop]
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.1 hG p.1 p.2 hpG
    have hlow1 := (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (biInf_le I₁ hpU))).trans (hμ.lower_bound U hU)
    have hlow2 := (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (biInf_le I₂ hpV))).trans (hν.lower_bound V hV)
    have hadd_prod : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) +
          ((ε i : ℝ) : EReal) * ENNReal.log (ν i V)) ≤
        fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) G) := fun i ↦ calc
      _ = ((ε i : ℝ) : EReal) * (ENNReal.log (μ i U) + ENNReal.log (ν i V)) :=
          (EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (ε i).2)
            (EReal.coe_ne_top _) _ _).symm
      _ = ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) (U ×ˢ V)) := by
          rw [← ENNReal.log_mul_add, ← Measure.prod_prod]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hUV))
          (EReal.coe_nonneg.2 (ε i).2)
    calc -((I₁ p.1 + I₂ p.2 : ℝ≥0∞) : EReal) = -(I₁ p.1 : EReal) + -(I₂ p.2 : EReal) := by
          rw [EReal.coe_ennreal_add, EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _))
            (.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg]
      _ ≤ _ := (add_le_add hlow1 hlow2).trans (EReal.le_liminf_add.trans
          (liminf_le_liminf (Eventually.of_forall hadd_prod)))
  upper_bound K hK := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [show (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) ∅)) =
          fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅) from funext fun i ↦ by simp]
      simpa using hμ.upper_bound ∅ isClosed_empty
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · have hμu := (hμ.upper_bound Set.univ isClosed_univ).trans
        (by simp [EReal.coe_ennreal_nonneg] : -((⨅ x ∈ Set.univ, I₁ x : ℝ≥0∞) : EReal) ≤ 0)
      have hνu := (hν.upper_bound Set.univ isClosed_univ).trans
        (by simp [EReal.coe_ennreal_nonneg] : -((⨅ y ∈ Set.univ, I₂ y : ℝ≥0∞) : EReal) ≤ 0)
      have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) K)) l ≤
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ * ν i Set.univ)) l :=
        limsup_le_limsup (Eventually.of_forall fun i ↦ by
          rw [← Measure.prod_prod, Set.univ_prod_univ]
          exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (Set.subset_univ K)))
            (EReal.coe_nonneg.2 (ε i).2))
      have hle0 : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (μ i Set.univ * ν i Set.univ)) l ≤ 0 := EReal.le_of_forall_lt_iff_le.1
        fun w hw ↦ (limsup_mul_log_mul_lt
          (hμu.trans_lt (EReal.coe_pos.2 (EReal.coe_pos.1 hw))) hνu).le
      exact hmono.trans (hle0.trans (EReal.coe_nonneg.2 hz0))
    · set α : ℝ := -z; have hα : 0 < α := neg_pos.2 hzn
      have hinf_gt : ENNReal.ofReal α < sInf ((fun p : X × Y ↦ I₁ p.1 + I₂ p.2) '' K) := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hα.le]
        simpa [α, EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hz
      have hcov_data : ∀ p : K, ∃ U : Set X, ∃ V : Set Y, IsOpen U ∧ IsOpen V ∧
          p.1.1 ∈ U ∧ p.1.2 ∈ V ∧ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
            ENNReal.log (((μ i).prod (ν i)) (U ×ˢ V))) l ≤ (z : EReal) := by
        rintro ⟨⟨x, y⟩, hxy⟩
        obtain ⟨r₁, r₂, hr_sum, hr₁, hr₂⟩ := exists_add_lt_of_ofReal_lt_add hα
          (hinf_gt.trans_le (sInf_le (Set.mem_image_of_mem _ hxy)))
        obtain ⟨U, hUo, hxU, hUup⟩ := exists_isOpen_mem_limsup_le hμ hr₁
        obtain ⟨V, hVo, hyV, hVup⟩ := exists_isOpen_mem_limsup_le hν hr₂
        refine ⟨U, V, hUo, hVo, hxU, hyV, ?_⟩
        rw [show (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) (U ×ˢ V))) =
            fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) +
              ((ε i : ℝ) : EReal) * ENNReal.log (ν i V) from funext fun i ↦ by
          rw [Measure.prod_prod, ENNReal.log_mul_add]
          exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (ε i).2)
            (EReal.coe_ne_top _) _ _]
        exact (EReal.limsup_add_le (.inr (hVup.trans_lt (EReal.coe_lt_top _)).ne)
          (.inl (hUup.trans_lt (EReal.coe_lt_top _)).ne)).trans ((add_le_add hUup hVup).trans
          (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith only [hr_sum]))
      choose U V hUo hVo hxU hyV hUVup using hcov_data
      let W : K → Set (X × Y) := fun p ↦ U p ×ˢ V p
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun p ↦ (hUo p).prod (hVo p))
        fun p hp ↦ Set.mem_iUnion.2 ⟨⟨p, hp⟩, ⟨hxU ⟨p, hp⟩, hyV ⟨p, hp⟩⟩⟩
      have htne : t.Nonempty := by
        obtain ⟨p₀, hp₀⟩ := hKne; have hp₀' := ht hp₀
        simp only [Set.mem_iUnion] at hp₀'; exact let ⟨q, hqt, _⟩ := hp₀'; ⟨q, hqt⟩
      exact (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono ht)) (EReal.coe_nonneg.2 (ε i).2))).trans
        ((limsup_mul_log_measure_biUnion_finset_of_nonempty hε (fun i ↦ (μ i).prod (ν i))
          htne W).le.trans (Finset.sup_le fun p _ ↦ hUVup p))

/-- **Product Large Deviation Principle on regular spaces.** -/
theorem hasLDP_prod [TopologicalSpace X] [RegularSpace X] [TopologicalSpace Y] [RegularSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {μ : ι → Measure X} {ν : ι → Measure Y} [∀ i, SFinite (ν i)]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞} (hμ : HasLDP l ε μ I₁) (hν : HasLDP l ε ν I₂)
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν) :
    HasLDP l ε (fun i ↦ (μ i).prod (ν i)) (fun p ↦ I₁ p.1 + I₂ p.2) :=
  (hasWeakLDP_prod hε hμ hν).hasLDP_of_isExponentiallyTight hε
    (isExponentiallyTight_prod_of_limsup_univ_le_zero hε htμ htν
      ((hμ.upper_bound Set.univ isClosed_univ).trans (by simp [EReal.coe_ennreal_nonneg]))
      ((hν.upper_bound Set.univ isClosed_univ).trans (by simp [EReal.coe_ennreal_nonneg])))

/-- Product LDP for two `HasLDP` families under exponential tightness. -/
theorem HasLDP.prod [TopologicalSpace X] [RegularSpace X] [TopologicalSpace Y] [RegularSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {ν : ι → Measure Y} [∀ i, SFinite (ν i)]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞} (hμ : HasLDP l ε μ I₁) (hν : HasLDP l ε ν I₂)
    (hε : Tendsto ε l (𝓝 0)) (htμ : IsExponentiallyTight l ε μ)
    (htν : IsExponentiallyTight l ε ν) :
    HasLDP l ε (fun i ↦ (μ i).prod (ν i)) (fun p ↦ I₁ p.1 + I₂ p.2) :=
  hasLDP_prod hε hμ hν htμ htν

end ProductLDP

/-! ### 3. Product Sanov Theorem on Polish Borel Spaces -/

section ProductSanovTheorem

/-- Product Sanov rate functional `ν ↦ sanovRate μ₁ ν.1 + sanovRate μ₂ ν.2`. -/
def productSanovRate {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ₁ : ProbabilityMeasure E₁) (μ₂ : ProbabilityMeasure E₂)
    (ν : ProbabilityMeasure E₁ × ProbabilityMeasure E₂) : ℝ≥0∞ :=
  sanovRate μ₁ ν.1 + sanovRate μ₂ ν.2

/-- Definitional expansion of `productSanovRate`. -/
theorem productSanovRate_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ₁ : ProbabilityMeasure E₁) (μ₂ : ProbabilityMeasure E₂) (ν) :
    productSanovRate μ₁ μ₂ ν = sanovRate μ₁ ν.1 + sanovRate μ₂ ν.2 := by rfl

/-- Pointwise evaluation of `productSanovRate`. -/
@[simp, grind =] theorem productSanovRate_apply {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] (μ₁ : ProbabilityMeasure E₁) (μ₂ : ProbabilityMeasure E₂) (ν₁ ν₂) :
    productSanovRate μ₁ μ₂ (ν₁, ν₂) = sanovRate μ₁ ν₁ + sanovRate μ₂ ν₂ := by rfl

/-- `productSanovRate` vanishes at `(μ₁, μ₂)`. -/
theorem productSanovRate_self {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ₁ : ProbabilityMeasure E₁) (μ₂ : ProbabilityMeasure E₂) :
    productSanovRate μ₁ μ₂ (μ₁, μ₂) = 0 := by simp [productSanovRate_def]

/-- `productSanovRate μ₁ μ₂ ν = 0` iff `ν = (μ₁, μ₂)`. -/
@[simp, grind =] theorem productSanovRate_eq_zero_iff {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] {μ₁ : ProbabilityMeasure E₁} {μ₂ : ProbabilityMeasure E₂} {ν} :
    productSanovRate μ₁ μ₂ ν = 0 ↔ ν = (μ₁, μ₂) := by simp [productSanovRate_def, Prod.ext_iff]

private lemma speed_tendsto_zero' : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma empiricalMeasure_eq_ofFintype {α : Type*} [MeasurableSpace α]
    (x : ℕ → α) (n : ℕ) :
    empiricalMeasure x n = empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range
      (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)).symm

private lemma map_empiricalMeasure_eq_map_pi' {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map empiricalMeasureOfFintype := by
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [show (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω from
    funext fun ω ↦ empiricalMeasure_eq_ofFintype (fun k ↦ X k ω) n,
    ← AEMeasurable.map_map_of_aemeasurable measurable_empiricalMeasureOfFintype.aemeasurable
      hpi.aemeasurable, hpi.map_eq]

private lemma map_pi_prod_split {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ₁ : ProbabilityMeasure E₁) (μ₂ : ProbabilityMeasure E₂) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁).prod (μ₂ : Measure E₂)).map
        (fun f : Fin (n + 1) → E₁ × E₂ ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁)).prod
        (Measure.pi fun _ : Fin (n + 1) ↦ (μ₂ : Measure E₂)) := by
  let split : (Fin (n + 1) → E₁ × E₂) → (Fin (n + 1) → E₁) × (Fin (n + 1) → E₂) :=
    fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  let join : (Fin (n + 1) → E₁) × (Fin (n + 1) → E₂) → (Fin (n + 1) → E₁ × E₂) :=
    fun p i ↦ (p.1 i, p.2 i)
  let m₁ := Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁)
  let m₂ := Measure.pi fun _ : Fin (n + 1) ↦ (μ₂ : Measure E₂)
  let Q := Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁).prod (μ₂ : Measure E₂)
  have hsplit_meas : Measurable split :=
    (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hjoin_meas : Measurable join := measurable_pi_iff.2 fun i ↦
    (measurable_pi_apply i).comp measurable_fst |>.prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hjoin_eq : (m₁.prod m₂).map join = Q := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hjoin_meas (MeasurableSet.univ_pi hs),
      Measure.prod_apply (hjoin_meas (MeasurableSet.univ_pi hs))]
    dsimp only [m₁, m₂]
    simp_rw [show ∀ x₁ : Fin (n + 1) → E₁, Prod.mk x₁ ⁻¹' (join ⁻¹' Set.univ.pi s) =
      Set.univ.pi fun i ↦ Prod.mk (x₁ i) ⁻¹' s i from fun _ ↦ rfl, Measure.pi_pi]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁))
      fun i ↦ measurable_measure_prodMk_left (hs i)]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hs i)).symm
  change Q.map split = m₁.prod m₂; rw [← hjoin_eq, Measure.map_map hsplit_meas hjoin_meas]
  have hid : split ∘ join = id := by ext ⟨x₁, x₂⟩ i <;> rfl
  rw [hid, Measure.map_id]

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [PolishSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [TopologicalSpace E₂] [PolishSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]

/-- **Goodness of the product Sanov rate functional on Polish Borel spaces.** -/
theorem isGoodRateFunction_productSanovRate_polish (μ₁ : ProbabilityMeasure E₁)
    (μ₂ : ProbabilityMeasure E₂) : IsGoodRateFunction (productSanovRate μ₁ μ₂) := by
  rw [show productSanovRate μ₁ μ₂ = fun ν ↦ sanovRate μ₁ ν.1 + sanovRate μ₂ ν.2 from
    funext (productSanovRate_def μ₁ μ₂)]
  exact isGoodRateFunction_add (isGoodRateFunction_sanovRate_polish μ₁)
    (isGoodRateFunction_sanovRate_polish μ₂)

/-- **Exponential tightness of paired empirical measure laws on Polish Borel spaces.** -/
theorem isExponentiallyTight_prod_empiricalMeasure_polish (μ₁ : ProbabilityMeasure E₁)
    (μ₂ : ProbabilityMeasure E₂) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁)).map empiricalMeasureOfFintype).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦
          (μ₂ : Measure E₂)).map empiricalMeasureOfFintype)) :=
  isExponentiallyTight_prod speed_tendsto_zero'
    (isExponentiallyTight_empiricalMeasure_polish μ₁)
    (isExponentiallyTight_empiricalMeasure_polish μ₂)

/-- **Product (extended) Sanov theorem on Polish Borel spaces.** -/
theorem hasLDP_prod_empiricalMeasure_polish (μ₁ : ProbabilityMeasure E₁)
    (μ₂ : ProbabilityMeasure E₂) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁)).map empiricalMeasureOfFintype).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₂ : Measure E₂)).map empiricalMeasureOfFintype))
      (productSanovRate μ₁ μ₂) := by
  rw [show productSanovRate μ₁ μ₂ = fun ν ↦ sanovRate μ₁ ν.1 + sanovRate μ₂ ν.2 from
    funext (productSanovRate_def μ₁ μ₂)]
  exact hasLDP_prod speed_tendsto_zero' (hasLDP_empiricalMeasure_polish μ₁)
    (hasLDP_empiricalMeasure_polish μ₂) (isExponentiallyTight_empiricalMeasure_polish μ₁)
    (isExponentiallyTight_empiricalMeasure_polish μ₂)

/-- **Product Sanov theorem for two independent i.i.d. sequences on Polish Borel spaces.** -/
theorem hasLDP_prod_empiricalMeasure_polish_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E₁} {Y : ℕ → Ω → E₂} {μ₁ : ProbabilityMeasure E₁}
    {μ₂ : ProbabilityMeasure E₂} (hindX : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (μ₁ : Measure E₁) P) (hindY : iIndepFun Y P)
    (hY : ∀ k, HasLaw (Y k) (μ₂ : Measure E₂) P)
    (hindXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦
        (empiricalMeasure (fun k ↦ X k ω) n, empiricalMeasure (fun k ↦ Y k ω) n)))
      (productSanovRate μ₁ μ₂) := by
  have hprobP : IsProbabilityMeasure P := hindX.isProbabilityMeasure
  rw [show (fun n ↦ P.map (fun ω ↦
      (empiricalMeasure (fun k ↦ X k ω) n, empiricalMeasure (fun k ↦ Y k ω) n))) = fun n ↦
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁)).map empiricalMeasureOfFintype).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₂ : Measure E₂)).map empiricalMeasureOfFintype)
      from funext fun n ↦ by
    have hg₁ : Measurable (fun f : ℕ → E₁ ↦ empiricalMeasure f n) :=
      measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i
    have hg₂ : Measurable (fun f : ℕ → E₂ ↦ empiricalMeasure f n) :=
      measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i
    have hprod := (hindXY.comp hg₁ hg₂).map_prod_eq_prod_map_map
      (hg₁.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ (hX k).aemeasurable))
      (hg₂.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ (hY k).aemeasurable))
    change P.map (fun ω ↦ (empiricalMeasure (fun k ↦ X k ω) n,
        empiricalMeasure (fun k ↦ Y k ω) n)) =
      (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)).prod
        (P.map (fun ω ↦ empiricalMeasure (fun k ↦ Y k ω) n)) at hprod
    rwa [map_empiricalMeasure_eq_map_pi' hindX hX n, map_empiricalMeasure_eq_map_pi' hindY hY n]
      at hprod]
  exact hasLDP_prod_empiricalMeasure_polish μ₁ μ₂

/-- **Product Sanov theorem for an i.i.d. sequence of paired observations
`(X_k, Y_k) ~ μ₁ × μ₂`.** -/
theorem hasLDP_prod_empiricalMeasure_polish_of_iIndepFun_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E₁} {Y : ℕ → Ω → E₂} {μ₁ : ProbabilityMeasure E₁}
    {μ₂ : ProbabilityMeasure E₂} (hind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hXY : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) ((μ₁ : Measure E₁).prod (μ₂ : Measure E₂)) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦
        (empiricalMeasure (fun k ↦ X k ω) n, empiricalMeasure (fun k ↦ Y k ω) n)))
      (productSanovRate μ₁ μ₂) := by
  rw [show (fun n ↦ P.map (fun ω ↦
      (empiricalMeasure (fun k ↦ X k ω) n, empiricalMeasure (fun k ↦ Y k ω) n))) = fun n ↦
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁)).map empiricalMeasureOfFintype).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ₂ : Measure E₂)).map empiricalMeasureOfFintype)
      from funext fun n ↦ by
    let Z : Ω → Fin (n + 1) → E₁ × E₂ := fun ω i ↦ (X i ω, Y i ω)
    let split : (Fin (n + 1) → E₁ × E₂) → (Fin (n + 1) → E₁) × (Fin (n + 1) → E₂) :=
      fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
    let emp : (Fin (n + 1) → E₁) × (Fin (n + 1) → E₂) →
        ProbabilityMeasure E₁ × ProbabilityMeasure E₂ :=
      Prod.map empiricalMeasureOfFintype empiricalMeasureOfFintype
    have hsplit_meas : Measurable split :=
      (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    have hemp_meas : Measurable emp :=
      measurable_empiricalMeasureOfFintype.prodMap measurable_empiricalMeasureOfFintype
    have hZ : HasLaw Z
        (Measure.pi fun _ : Fin (n + 1) ↦ (μ₁ : Measure E₁).prod (μ₂ : Measure E₂)) P :=
      (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hXY i
    rw [show (fun ω ↦ (empiricalMeasure (fun k ↦ X k ω) n,
        empiricalMeasure (fun k ↦ Y k ω) n)) = (emp ∘ split) ∘ Z from funext fun ω ↦
      Prod.ext (empiricalMeasure_eq_ofFintype (fun k ↦ X k ω) n)
        (empiricalMeasure_eq_ofFintype (fun k ↦ Y k ω) n),
      ← AEMeasurable.map_map_of_aemeasurable
        (hemp_meas.comp hsplit_meas).aemeasurable hZ.aemeasurable,
      hZ.map_eq, ← Measure.map_map hemp_meas hsplit_meas, map_pi_prod_split,
      Measure.map_prod_map _ _ measurable_empiricalMeasureOfFintype
        measurable_empiricalMeasureOfFintype]]
  exact hasLDP_prod_empiricalMeasure_polish μ₁ μ₂

end ProductSanovTheorem

/-! ### 4. Gaussian Example and Escaping-Dirac Counterexamples -/

section Examples

/-- Gaussian product Sanov example: the product Sanov theorem on `ℝ × ℝ` for paired
standard Gaussian laws `gaussianReal 0 1` at speed `(n + 1)⁻¹`. -/
theorem hasLDP_prod_empiricalMeasure_gaussianReal :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦
        ((Measure.pi fun _ : Fin (n + 1) ↦
          ((gaussianReal 0 1).toProbabilityMeasure : Measure ℝ)).map empiricalMeasureOfFintype).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦
          ((gaussianReal 0 1).toProbabilityMeasure : Measure ℝ)).map empiricalMeasureOfFintype))
      (productSanovRate (gaussianReal 0 1).toProbabilityMeasure
        (gaussianReal 0 1).toProbabilityMeasure) :=
  hasLDP_prod_empiricalMeasure_polish _ _

private lemma escaping_prod_notMem_eventually {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, (0, (n : ℝ)) ∉ K := by
  obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt R
  exact eventually_atTop.2 ⟨N, fun n hn hmem ↦ by
    have hdist : |(n : ℝ)| ≤ R := by simpa [Real.dist_eq] using hR ⟨(0, (n : ℝ)), hmem, rfl⟩
    linarith only [hdist, hN, (by exact_mod_cast hn : (N : ℝ) ≤ n), le_abs_self (n : ℝ)]⟩

/-- Counterexample: pairing `Measure.dirac 0` with `n ↦ Measure.dirac (n : ℝ)` fails
exponential tightness on `ℝ × ℝ`. -/
theorem not_isExponentiallyTight_prod_dirac_escaping :
    ¬ IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n : ℕ ↦ (Measure.dirac (0 : ℝ)).prod (Measure.dirac (n : ℝ))) := by
  intro ht; rw [isExponentiallyTight_def] at ht; obtain ⟨K, hK, hKc⟩ := ht 1
  have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (((Measure.dirac (0 : ℝ)).prod (Measure.dirac (n : ℝ))) Kᶜ)) =ᶠ[atTop]
      fun _ ↦ (0 : EReal) := by
    filter_upwards [escaping_prod_notMem_eventually hK] with n hn
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _ hK.isClosed.isOpen_compl.measurableSet,
      Set.indicator_of_mem hn]; simp
  rw [limsup_congr hEq, limsup_const] at hKc
  exact absurd hKc (by rw [← EReal.coe_zero, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num)

/-- Escaping product Dirac masses `(Measure.dirac 0).prod (Measure.dirac n)` fail `HasLDP` on
`ℝ × ℝ` for every rate function `I : ℝ × ℝ → ℝ≥0∞`. -/
theorem not_hasLDP_prod_dirac_escaping (I : ℝ × ℝ → ℝ≥0∞) :
    ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.dirac (0 : ℝ)).prod (Measure.dirac (n : ℝ))) I := by
  intro h; obtain ⟨_, ⟨⟨x₀, y₀⟩, rfl⟩, hxy⟩ :=
    sInf_lt_iff.1 (by simp [h.sInf_range_eq_zero] : sInf (Set.range I) < 1)
  have hball := h.lower_bound (Metric.ball (x₀, y₀) 1) Metric.isOpen_ball
  have hzero : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (((Measure.dirac (0 : ℝ)).prod (Measure.dirac (n : ℝ)))
        (Metric.ball (x₀, y₀) 1))) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [escaping_prod_notMem_eventually (isCompact_closedBall (x₀, y₀) 1)] with n hn
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_notMem (fun hmem ↦ hn (Metric.ball_subset_closedBall hmem)),
      ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))
  rw [liminf_congr hzero, (tendsto_const_nhds (x := (⊥ : EReal))).liminf_eq] at hball
  have hle_bot : -(1 : EReal) < -((⨅ p ∈ Metric.ball (x₀, y₀) 1, I p : ℝ≥0∞) : EReal) := by
    rw [EReal.neg_lt_neg_iff]
    exact_mod_cast lt_of_le_of_lt (biInf_le I (Metric.mem_ball_self zero_lt_one)) hxy
  exact absurd (lt_of_lt_of_le hle_bot hball) (by simp)

end Examples

end PaperLib.Probability.LargeDeviations
