module

public import PaperLib.Probability.CentralLimitTheorem.NormalStein.SteinEquationFactors
public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import PaperLib.Probability.SteinMethod.ZeroBias.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
import PaperLib.Probability.SteinMethod.ExchangeablePair.SizeBias
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Zero-Bias Transformations and Exchangeable-Pair Normal `W₁` Approximation

Goldstein–Reinert zero-bias transformations (`IsZeroBiasOf W W* P`), canonical zero-bias
existence and uniqueness, the Gaussian fixed-point characterization (`W* =_d W ↔ W ~ N(0, σ²)`),
Goldstein–Reinert's `1`-Wasserstein contraction `W₁(Law(W), N(0, 1)) ≤ 2 * W₁(Law(W), Law(W*))`,
size-bias `W₁` normal approximation for nonnegative random variables, and Charles Stein's
exchangeable-pair `1`-Wasserstein normal approximation theorem
(`IsLinearRegressingExchangeablePair`) with quadratic-variation variance and cubic-increment
bounds.

## Main declarations

* `ProbabilityTheory.NormalStein.IsZeroBiasOf`: zero-bias coupling relation between `W` and `W*`
  on a probability space `(Ω, P)` (centered `W ∈ L²(P)` with variance `σ² > 0` and
  `σ² * E[f'(W*)] = E[W * f(W)]`).
* `ProbabilityTheory.NormalStein.exists_unique_zeroBias_measure`: canonical existence and
  uniqueness of the zero-bias measure `ProbabilityTheory.zeroBiasMeasure μ`.
* `ProbabilityTheory.NormalStein.zeroBias_fixedPoint_iff`: Gaussian fixed-point theorem
  (`zeroBiasMeasure μ = μ ↔ μ = gaussianReal 0 v`).
* `ProbabilityTheory.NormalStein.w1_stdNormal_le_two_mul_w1_zeroBias`: Goldstein–Reinert `W₁`
  contraction `W₁(Law(W), N(0, 1)) ≤ 2 * W₁(Law(W), Law(W*))` (and coupled `2 * E|W* - W|`
  corollary).
* `ProbabilityTheory.NormalStein.w1_stdNormal_sizeBias_bound`: size-bias `W₁` normal approximation
  bound for nonnegative random variables.
* `ProbabilityTheory.NormalStein.IsLinearRegressingExchangeablePair`,
  `ProbabilityTheory.NormalStein.w1_stdNormal_of_exchangeablePair`,
  `ProbabilityTheory.NormalStein.w1_stdNormal_of_exchangeablePair_variance`: Stein's
  exchangeable-pair `W₁` normal approximation theorem.
* `ProbabilityTheory.NormalStein.exists_isZeroBiasOf_witness`,
  `ProbabilityTheory.NormalStein.not_isZeroBiasOf_rademacher_self`,
  `ProbabilityTheory.NormalStein.exists_isLinearRegressingExchangeablePair_witness`,
  `ProbabilityTheory.NormalStein.not_isLinearRegressingExchangeablePair_self`: positive and
  negative non-vacuity witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

namespace NormalStein

/-! ### 1. Goldstein–Reinert Zero-Bias Coupling, Uniqueness, Fixed Point, and `W₁` Bound -/

section ZeroBiasCoupling

/-- Random-variable zero-bias predicate: on a probability space `(Ω, P)`, `Wstar` is a zero-bias
version of `W` (`IsZeroBiasOf W Wstar P`) when `P` is a probability measure, `W` and `Wstar` are
measurable, `W ∈ L²(P)` is centered (`E[W] = 0`) with positive variance `σ² = E[W²] > 0`, and
`E[W * f(W)] = σ² * E[f'(Wstar)]` for every `f ∈ C¹(ℝ)` with bounded derivative. -/
def IsZeroBiasOf {Ω : Type*} [MeasurableSpace Ω] (W Wstar : Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ Measurable W ∧ Measurable Wstar ∧ MemLp W 2 P ∧
    ∫ u, W u ∂P = 0 ∧ 0 < ∫ u, W u ^ 2 ∂P ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ u, W u * f (W u) ∂P = (∫ u, W u ^ 2 ∂P) * ∫ u, deriv f (Wstar u) ∂P

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.IsZeroBiasOf`. -/
lemma isZeroBiasOf_def {Ω : Type*} [MeasurableSpace Ω] (W Wstar : Ω → ℝ) (P : Measure Ω) :
    IsZeroBiasOf W Wstar P =
      (IsProbabilityMeasure P ∧ Measurable W ∧ Measurable Wstar ∧ MemLp W 2 P ∧
        ∫ u, W u ∂P = 0 ∧ 0 < ∫ u, W u ^ 2 ∂P ∧
        ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
          ∫ u, W u * f (W u) ∂P = (∫ u, W u ^ 2 ∂P) * ∫ u, deriv f (Wstar u) ∂P) := rfl

/-- Logical equivalence characterizing `IsZeroBiasOf W Wstar P`. -/
@[simp, grind =]
theorem isZeroBiasOf_iff {Ω : Type*} [MeasurableSpace Ω] {W Wstar : Ω → ℝ} {P : Measure Ω} :
    IsZeroBiasOf W Wstar P ↔
      IsProbabilityMeasure P ∧ Measurable W ∧ Measurable Wstar ∧ MemLp W 2 P ∧
        ∫ u, W u ∂P = 0 ∧ 0 < ∫ u, W u ^ 2 ∂P ∧
        ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
          ∫ u, W u * f (W u) ∂P = (∫ u, W u ^ 2 ∂P) * ∫ u, deriv f (Wstar u) ∂P := Iff.rfl

private lemma isZeroBiasOf_iff_isZeroBiasMeasure {Ω : Type*} [MeasurableSpace Ω]
    {W Wstar : Ω → ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P]
    (hW : Measurable W) (hWstar : Measurable Wstar) :
    IsZeroBiasOf W Wstar P ↔
      ProbabilityTheory.IsZeroBiasMeasure (P.map W) (P.map Wstar) := by
  have hprobW : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hprobWs : IsProbabilityMeasure (P.map Wstar) :=
    ⟨by rw [Measure.map_apply hWstar MeasurableSet.univ]; simp⟩
  have h2_iff : MemLp W 2 P ↔ MemLp id 2 (P.map W) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW.aemeasurable).symm
  have hm_eq : ∫ x, x ∂P.map W = ∫ u, W u ∂P :=
    integral_map hW.aemeasurable aestronglyMeasurable_id
  have hv_eq : ∫ x, x ^ 2 ∂P.map W = ∫ u, W u ^ 2 ∂P :=
    integral_map hW.aemeasurable (by fun_prop)
  rw [isZeroBiasOf_iff, ProbabilityTheory.isZeroBiasMeasure_iff]
  constructor
  · rintro ⟨-, -, -, h2, hm, hv, hid⟩
    refine ⟨hprobW, hprobWs, h2_iff.mp h2, hm_eq.trans hm, hv_eq ▸ hv, fun f hf hB ↦ ?_⟩
    have hmul_int : Integrable (fun x ↦ x * f x) (P.map W) := by
      obtain ⟨B, hB⟩ := hB
      have h2' := h2_iff.mp h2
      have hlip : LipschitzWith (Real.toNNReal (max 0 B)) f :=
        lipschitzWith_of_nnNorm_deriv_le hf.differentiable_one fun u ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
            Real.coe_toNNReal _ (le_max_left 0 B)]
          exact (hB u).trans (le_max_right 0 B)
      refine (((h2'.integrable one_le_two).norm.const_mul |f 0|).add
        (h2'.integrable_sq.const_mul (max 0 B))).mono'
        (continuous_id.mul hf.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      have hd := hlip.dist_le_mul x 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero, Real.coe_toNNReal _ (le_max_left 0 B)] at hd
      have hfx : |f x| ≤ |f 0| + max 0 B * |x| := by
        linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      calc |x| * |f x| ≤ |x| * (|f 0| + max 0 B * |x|) :=
            mul_le_mul_of_nonneg_left hfx (abs_nonneg x)
        _ = |f 0| * |x| + max 0 B * x ^ 2 := by rw [← sq_abs]; ring
    have hmapL : ∫ x, x * f x ∂P.map W = ∫ u, W u * f (W u) ∂P :=
      integral_map hW.aemeasurable hmul_int.1
    have hmapR : ∫ y, deriv f y ∂P.map Wstar = ∫ u, deriv f (Wstar u) ∂P :=
      integral_map hWstar.aemeasurable (hf.continuous_deriv le_rfl).aestronglyMeasurable
    rw [hmapL, hv_eq, hmapR]
    exact hid f hf hB
  · rintro ⟨-, -, h2, hm, hv, hid⟩
    refine ⟨hP, hW, hWstar, h2_iff.mpr h2, hm_eq.symm.trans hm, hv_eq.symm ▸ hv, fun f hf hB ↦ ?_⟩
    have hmapL : ∫ u, W u * f (W u) ∂P = ∫ x, x * f x ∂P.map W :=
      (integral_map hW.aemeasurable
        (continuous_id.mul hf.continuous).aestronglyMeasurable).symm
    have hmapR : ∫ u, deriv f (Wstar u) ∂P = ∫ y, deriv f y ∂P.map Wstar :=
      (integral_map hWstar.aemeasurable (hf.continuous_deriv le_rfl).aestronglyMeasurable).symm
    rw [hmapL, ← hv_eq, hmapR]
    exact hid f hf hB

/-- If `IsZeroBiasOf W Wstar P` holds, then the pushforward law `P.map Wstar` coincides with
the canonical zero-bias measure `ProbabilityTheory.zeroBiasMeasure (P.map W)`. -/
theorem IsZeroBiasOf.map_eq_zeroBiasMeasure {Ω : Type*} [MeasurableSpace Ω]
    {W Wstar : Ω → ℝ} {P : Measure Ω} (h : IsZeroBiasOf W Wstar P) :
    P.map Wstar = ProbabilityTheory.zeroBiasMeasure (P.map W) := by
  have : IsProbabilityMeasure P := h.1
  exact ((isZeroBiasOf_iff_isZeroBiasMeasure h.2.1 h.2.2.1).mp h).eq_zeroBiasMeasure

/-- **Existence and Uniqueness of the Zero-Bias Measure**: for every centered square-integrable
Borel probability measure `μ` on `ℝ` with positive variance `0 < ∫ x, x ^ 2 ∂μ`, there exists a
unique Borel probability measure `ν` (`ν = ProbabilityTheory.zeroBiasMeasure μ`) satisfying
`ProbabilityTheory.IsZeroBiasMeasure μ ν`. -/
theorem exists_unique_zeroBias_measure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    ∃! ν : Measure ℝ, ProbabilityTheory.IsZeroBiasMeasure μ ν :=
  ⟨ProbabilityTheory.zeroBiasMeasure μ,
    ProbabilityTheory.isZeroBiasMeasure_zeroBiasMeasure h2 hm hv,
    fun _ hν ↦ hν.eq_zeroBiasMeasure⟩

/-- **Gaussian Fixed-Point Property of the Zero-Bias Transform**: for a centered square-integrable
Borel probability measure `μ` on `ℝ` with positive variance `v = ∫ x, x ^ 2 ∂μ > 0`,
`zeroBiasMeasure μ = μ ↔ μ = gaussianReal 0 v`. -/
theorem zeroBias_fixedPoint_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : ∫ x, x ^ 2 ∂μ = (v : ℝ)) :
    ProbabilityTheory.zeroBiasMeasure μ = μ ↔ μ = gaussianReal 0 v :=
  ProbabilityTheory.zeroBiasMeasure_eq_self_iff_eq_gaussianReal h2 hm hv hvar

/-- **Goldstein–Reinert `W₁` Zero-Bias Normal Approximation Bound**: if `IsZeroBiasOf W Wstar P`
holds on `(Ω, P)` with unit variance `∫ u, W u ^ 2 ∂P = 1`, then
1. `W₁(P.map W, N(0, 1)) ≤ 2 * W₁(P.map W, P.map Wstar)`, and
2. `W₁(P.map W, N(0, 1)) ≤ ENNReal.ofReal (2 * ∫ u, |Wstar u - W u| ∂P)` when
   `Wstar ∈ L¹(P)`. -/
theorem w1_stdNormal_le_two_mul_w1_zeroBias {Ω : Type*} [MeasurableSpace Ω]
    {W Wstar : Ω → ℝ} {P : Measure Ω}
    (h : IsZeroBiasOf W Wstar P) (hvar : ∫ u, W u ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
        2 * TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar) ∧
      (Integrable Wstar P →
        TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
          ENNReal.ofReal (2 * ∫ u, |Wstar u - W u| ∂P)) := by
  have hmap_eq : P.map Wstar = ProbabilityTheory.zeroBiasMeasure (P.map W) :=
    h.map_eq_zeroBiasMeasure
  rcases h with ⟨hP, hW, hWs, h2, hm, hv, hid⟩
  have : IsProbabilityMeasure P := hP
  have hprobW : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have h2_map : MemLp id 2 (P.map W) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW.aemeasurable).mpr h2
  have hm_map : ∫ x, x ∂P.map W = 0 :=
    (integral_map hW.aemeasurable aestronglyMeasurable_id).trans hm
  have hvar_map : ∫ x, x ^ 2 ∂P.map W = 1 :=
    (integral_map hW.aemeasurable (by fun_prop)).trans hvar
  have hw1 : TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      2 * TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar) := by
    rw [hmap_eq]
    exact ProbabilityTheory.wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure
      h2_map hm_map hvar_map
  refine ⟨hw1, fun hWs_int ↦ ?_⟩
  let φ : Ω → ℝ × ℝ := fun u ↦ (W u, Wstar u)
  have hφ_meas : Measurable φ := hW.prodMk hWs
  let muJoint : Measure (ℝ × ℝ) := P.map φ
  have hcoup : TauCeti.IsCoupling muJoint (P.map W) (P.map Wstar) := by
    refine ⟨?_, ?_⟩
    · dsimp only [muJoint]
      rw [Measure.fst, Measure.map_map measurable_fst hφ_meas]
      rfl
    · dsimp only [muJoint]
      rw [Measure.snd, Measure.map_map measurable_snd hφ_meas]
      rfl
  have hw_le := TauCeti.wassersteinEDist_rpow_le_lintegral (X := ℝ) (p := 1)
    measurable_edist one_ne_zero ENNReal.one_ne_top hcoup
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw_le
  have hlint : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂muJoint =
      ENNReal.ofReal (∫ u, |Wstar u - W u| ∂P) := by
    dsimp only [muJoint]
    rw [lintegral_map measurable_edist hφ_meas]
    have hdiff_int : Integrable (fun u ↦ |Wstar u - W u|) P :=
      (hWs_int.sub (h2.integrable one_le_two)).abs
    have hcongr : (fun a : Ω ↦ edist (φ a).1 (φ a).2) =
        fun u : Ω ↦ ENNReal.ofReal |Wstar u - W u| := funext fun u ↦ by
      dsimp only [φ]
      rw [edist_dist, Real.dist_eq, abs_sub_comm]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1)
      ≤ 2 * TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar) := hw1
    _ ≤ 2 * ENNReal.ofReal (∫ u, |Wstar u - W u| ∂P) := by
        gcongr
        exact hw_le.trans_eq hlint
    _ = ENNReal.ofReal (2 * ∫ u, |Wstar u - W u| ∂P) := by
        rw [h2_eq, ← ENNReal.ofReal_mul zero_le_two]

/-- **Size-Bias `W₁` Normal Approximation Bound** for nonnegative random variables: if
`(Y, Ys)` is a size-bias coupling (`ProbabilityTheory.IsSizeBiasCoupling P Y Ys`) with
`Y, Ys ∈ L²(P)`, `0 < variance Y P`, and `Y` measurable with respect to a sub-σ-algebra `m ≤ m₀`,
then `W₁(Law((Y - E[Y]) / √Var(Y)), N(0, 1))` is bounded by the regression and quadratic
coupling terms. -/
theorem w1_stdNormal_sizeBias_bound {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Ys : Ω → ℝ}
    (h : ProbabilityTheory.IsSizeBiasCoupling P Y Ys) (hY2 : MemLp Y 2 P) (hYs2 : MemLp Ys 2 P)
    (hvar_pos : 0 < variance Y P) (hm : m ≤ m₀) (hYm : Measurable[m] Y) :
    let μY : ℝ := ∫ x, Y x ∂P
    let σ : ℝ := sqrt (variance Y P)
    let W : Ω → ℝ := fun x ↦ (Y x - μY) / σ
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((μY / variance Y P) * sqrt (2 / π) *
        (∫ x, |(P[fun y ↦ Ys y - Y y | m]) x - variance Y P / μY| ∂P) +
        (μY / σ ^ 3) * ∫ x, (Ys x - Y x) ^ 2 ∂P) :=
  h.wassersteinEDist_map_sub_div_gaussianReal_le hY2 hYs2 hvar_pos hm hYm

end ZeroBiasCoupling

/-! ### 2. Stein's Exchangeable-Pair `W₁` Normal Approximation Theorem -/

section ExchangeablePairStein

/-- `(W, W')` is a `lam`-linearly regressing exchangeable pair on `(Ω, m₀, P)` with respect to a
sub-σ-algebra `m ≤ m₀` if `0 < lam`, `W` is `m`-measurable, `W, W' ∈ L¹(P)`, `(W, W')` is
exchangeable under `P`, and `E[W' - W | m] = -lam * W` `P`-almost surely. -/
abbrev IsLinearRegressingExchangeablePair {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ) (W W' : Ω → ℝ) : Prop :=
  ProbabilityTheory.IsLinearSteinPair m P lam W W'

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.IsLinearRegressingExchangeablePair`. -/
lemma isLinearRegressingExchangeablePair_def {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) (lam : ℝ) (W W' : Ω → ℝ) :
    IsLinearRegressingExchangeablePair m P lam W W' =
      (m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧
        ProbabilityTheory.IsExchangeablePair P W W' ∧
          P[fun x ↦ W' x - W x | m] =ᵐ[P] fun x ↦ -lam * W x) :=
  ProbabilityTheory.isLinearSteinPair_def m P lam W W'

/-- Logical equivalence characterizing `IsLinearRegressingExchangeablePair m P lam W W'`. -/
theorem isLinearRegressingExchangeablePair_iff {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' : Ω → ℝ} :
    IsLinearRegressingExchangeablePair m P lam W W' ↔
      m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧
        ProbabilityTheory.IsExchangeablePair P W W' ∧
          P[fun x ↦ W' x - W x | m] =ᵐ[P] fun x ↦ -lam * W x :=
  ProbabilityTheory.isLinearSteinPair_iff

/-- **Stein's Exchangeable-Pair `W₁` Normal Approximation Theorem (`L¹` Quadratic-Variation Form)**:
if `(W, W')` is a `lam`-linearly regressing exchangeable pair with `W ∈ L³(P)`, then `W₁(P.map W,
N(0, 1)) ≤ √(2 / π) * E|1 - (2 * lam)⁻¹ * E[(W' - W)² | m]| + (2 * lam)⁻¹ * E|W' - W|³`. -/
theorem w1_stdNormal_of_exchangeablePair {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearRegressingExchangeablePair m P lam W W') (hW3 : MemLp W 3 P) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x| ∂P) +
        (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P) :=
  h.wassersteinEDist_map_gaussianReal_le hW3

/-- **Stein's Exchangeable-Pair `W₁` Normal Approximation Theorem (Variance Form)**: when `E[W²] =
1` and `V := (2 * lam)⁻¹ * E[(W' - W)² | m]` lies in `L²(P)`, Cauchy–Schwarz controls the
quadratic variation defect by `√(Var(V))`. -/
theorem w1_stdNormal_of_exchangeablePair_variance {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearRegressingExchangeablePair m P lam W W') (hW3 : MemLp W 3 P)
    (hV2 : MemLp (fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x) 2 P)
    (hW_sq : ∫ x, W x ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        sqrt (variance (fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x) P) +
        (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P) :=
  h.wassersteinEDist_gaussianReal_le_of_variance hW3 hV2 hW_sq

end ExchangeablePairStein

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `IsZeroBiasOf`: `(id, id)` on `(ℝ, gaussianReal 0 1)`. -/
theorem exists_isZeroBiasOf_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (W Wstar : Ω → ℝ), @IsZeroBiasOf Ω m₀ W Wstar P := by
  refine ⟨ℝ, inferInstance, inferInstance, gaussianReal 0 1, id, id, ?_⟩
  rw [isZeroBiasOf_iff_isZeroBiasMeasure measurable_id measurable_id, Measure.map_id]
  exact ProbabilityTheory.isZeroBiasMeasure_gaussianReal_self one_ne_zero

/-- Negative non-vacuity witness for `IsZeroBiasOf`: the symmetric Rademacher distribution is not
its own zero-bias law (`¬ IsZeroBiasOf id id μ_Rad`). -/
theorem not_isZeroBiasOf_rademacher_self :
    let μ : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    ∃ _ : IsProbabilityMeasure μ, ¬ IsZeroBiasOf (id : ℝ → ℝ) (id : ℝ → ℝ) μ := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← one_div]
    exact ENNReal.add_halves 1⟩
  refine ⟨hprob, fun h ↦ ?_⟩
  have hmap := h.map_eq_zeroBiasMeasure
  rw [Measure.map_id] at hmap
  exact ProbabilityTheory.zeroBiasMeasure_rademacher_ne_self hmap.symm

/-- Positive non-vacuity witness for `IsLinearRegressingExchangeablePair`: the antithetic pair
`(id, -id)` under `gaussianReal 0 1` with `lam = 2`. -/
theorem exists_isLinearRegressingExchangeablePair_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (m : MeasurableSpace Ω)
      (P : @Measure Ω m₀) (_ : IsProbabilityMeasure P) (lam : ℝ) (W W' : Ω → ℝ),
      @IsLinearRegressingExchangeablePair Ω m m₀ P lam W W' :=
  ProbabilityTheory.exists_isLinearSteinPair

/-- Negative non-vacuity witness for `IsLinearRegressingExchangeablePair`: `(id, id)` under
`gaussianReal 0 1` fails linear regression for every `lam > 0` because `W' - W = 0` while
`W ≠ 0`. -/
theorem not_isLinearRegressingExchangeablePair_self (lam : ℝ) :
    ¬ IsLinearRegressingExchangeablePair (inferInstance : MeasurableSpace ℝ)
        (gaussianReal 0 1) lam (id : ℝ → ℝ) (id : ℝ → ℝ) := by
  intro h
  rcases isLinearRegressingExchangeablePair_iff.mp h with ⟨-, hlam, -, -, -, -, hreg⟩
  have hzero : (fun x : ℝ ↦ (id x - id x)) = 0 := by ext x; simp
  rw [hzero, condExp_zero] at hreg
  have hsq : ∫ x, (0 : ℝ) * x ∂gaussianReal 0 1 = ∫ x, (-lam * x) * x ∂gaussianReal 0 1 := by
    refine integral_congr_ae (hreg.mono fun x hx ↦ ?_)
    dsimp only [Pi.zero_apply, id_eq] at hx ⊢
    rw [hx]
  have hid_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hR : ∫ x : ℝ, (-lam * x) * x ∂gaussianReal 0 1 = -lam := by
    have hfun : (fun x : ℝ ↦ (-lam * x) * x) = fun x : ℝ ↦ (-lam) * x ^ 2 := by
      ext x; ring
    rw [hfun, integral_const_mul, hid_sq, mul_one]
  simp only [zero_mul, integral_zero] at hsq
  linarith

end Witnesses

end NormalStein

end ProbabilityTheory
