module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.CoifmanFefferman
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Doubling
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Dyadic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.HagelsteinParissis
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.LogBMO
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Rubio de Francia Iteration, Coifman–Rochberg Majorants, and Peter Jones Factorization

This module formalizes the abstract Rubio de Francia sublinear iteration majorant, Coifman–Rochberg
fractional-power $A_1$ weights on doubling metric measure spaces, synthesis of $A_p$ weights from
$A_1$ pairs, and Peter Jones's factorization theorem $A_p = A_1 \cdot A_1^{1 - p}$.

## Main declarations

* `MeasureTheory.rubioMajorant`, `MeasureTheory.rubioMajorant_def`,
  `MeasureTheory.rubioMajorant_apply`, `MeasureTheory.rubioMajorant_zero`,
  `MeasureTheory.le_rubioMajorant`, `MeasureTheory.rubioMajorant_pos_of_pos`,
  `MeasureTheory.aemeasurable_rubioMajorant`, `MeasureTheory.eLpNorm_rubioMajorant_le`,
  `MeasureTheory.ae_rubioMajorant_lt_top`, `MeasureTheory.apply_rubioMajorant_le`: abstract Rubio
  de Francia iteration majorant and its pointwise, $L^q$-norm, finiteness, and eigenbound API.
* `MeasureTheory.uncenteredMaximalFunction_tsum_le`, `MeasureTheory.coifmanRochbergConst`,
  `MeasureTheory.coifmanRochbergConst_def`,
  `MeasureTheory.isMuckenhouptOneWith_rpow_uncenteredMaximalFunction`,
  `MeasureTheory.isMuckenhouptOne_rpow_uncenteredMaximalFunction`: countable subadditivity of
  `TauCeti.uncenteredMaximalFunction` and the Coifman–Rochberg theorem
  $(M_\mu^{\mathrm{u}} f)^\delta \in A_1(\mu)$ ($0 < \delta < 1$).
* `MeasureTheory.muckenhouptConst_mul_rpow_le_of_isMuckenhouptOneWith`,
  `MeasureTheory.IsMuckenhouptOne.isMuckenhouptWeight_mul_rpow`,
  `MeasureTheory.isMuckenhouptWeight_iff_exists_isMuckenhouptOne_mul_rpow`,
  `MeasureTheory.exists_isMuckenhouptOne_mul_rpow_realPowerWeight`: synthesis of $A_p$ weights from
  $A_1$ pairs, Peter Jones's factorization theorem $A_p(\mu) = A_1(\mu) \cdot A_1(\mu)^{1 - p}$, and
  nontrivial witness on $\mathbb{R}$.
* `MeasureTheory.eLpNorm_le_of_lintegral_rpow_le_rubio_de_francia`,
  `MeasureTheory.exists_measurable_pos_eLpNorm_le_one`,
  `MeasureTheory.exists_measurable_pos_ae_eq`,
  `MeasureTheory.eLpNorm_rpow_mul_uncenteredMaximalFunction_le`: reusable weighted $L^p$ and
  $\sigma$-finite positive witness helpers shared with `Extrapolation`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Abstract Rubio de Francia Majorant and Eigenbounds -/

section RubioMajorant

variable {X : Type*}

/-- The Rubio de Francia sublinear iteration majorant associated with an operator
`T : (X → ℝ≥0∞) → (X → ℝ≥0∞)` and bound parameter `B : ℝ≥0`. -/
noncomputable def rubioMajorant (T : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (B : ℝ≥0)
    (h : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' k : ℕ, T^[k] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ k

/-- Definitional unfolding of `MeasureTheory.rubioMajorant`. -/
theorem rubioMajorant_def (T : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (B : ℝ≥0) (h : X → ℝ≥0∞) :
    rubioMajorant T B h = fun x ↦ ∑' k : ℕ, T^[k] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ k := rfl

@[simp, grind =]
theorem rubioMajorant_apply (T : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (B : ℝ≥0) (h : X → ℝ≥0∞) (x : X) :
    rubioMajorant T B h x = ∑' k : ℕ, T^[k] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ k := rfl

/-- If `T 0 = 0`, the Rubio de Francia majorant of `0` vanishes identically. -/
@[simp]
theorem rubioMajorant_zero {T : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hT0 : T 0 = 0) (B : ℝ≥0) :
    rubioMajorant T B 0 = 0 := by
  ext x
  have hiter : ∀ k : ℕ, T^[k] (0 : X → ℝ≥0∞) = 0 := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hT0]
  simp [rubioMajorant_apply, hiter]

/-- Pointwise domination: `h x ≤ rubioMajorant T B h x` for all `x : X`. -/
theorem le_rubioMajorant (T : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (B : ℝ≥0) (h : X → ℝ≥0∞) (x : X) :
    h x ≤ rubioMajorant T B h x :=
  (by simp : h x = T^[0] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ 0).trans_le
    (le_tsum (fun k : ℕ ↦ T^[k] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ k) 0)

/-- Strict positivity of `rubioMajorant T B h x` whenever `0 < h x`. -/
theorem rubioMajorant_pos_of_pos (T : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (B : ℝ≥0) {h : X → ℝ≥0∞} {x : X}
    (hx : 0 < h x) : 0 < rubioMajorant T B h x :=
  hx.trans_le (le_rubioMajorant T B h x)

section Measurable

variable [MeasurableSpace X] {ν : Measure X}

private lemma aemeasurable_iterate {T : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hTm : ∀ g, AEMeasurable g ν → AEMeasurable (T g) ν) {h : X → ℝ≥0∞}
    (hh : AEMeasurable h ν) (k : ℕ) : AEMeasurable (T^[k] h) ν := by
  induction k with
  | zero => exact hh
  | succ k ih => rw [Function.iterate_succ_apply']; exact hTm _ ih

/-- Almost-everywhere measurability of `rubioMajorant T B h` when `T` preserves `AEMeasurable`. -/
theorem aemeasurable_rubioMajorant {T : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hTm : ∀ g, AEMeasurable g ν → AEMeasurable (T g) ν) (B : ℝ≥0) {h : X → ℝ≥0∞}
    (hh : AEMeasurable h ν) : AEMeasurable (rubioMajorant T B h) ν :=
  AEMeasurable.tsum fun k ↦ (aemeasurable_iterate hTm hh k).div_const _

private lemma eLpNorm_tsum_le {f : ℕ → X → ℝ≥0∞} (hf : ∀ k, AEMeasurable (f k) ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∑' k : ℕ, f k x) p ν ≤ ∑' k : ℕ, eLpNorm (f k) p ν := by
  refine TauCeti.eLpNorm_ennreal_le_of_ae_tendsto
    (u := atTop) (f := fun n x ↦ ∑ k ∈ Finset.range n, f k x)
    (fun n ↦ Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ hf k)
    (.of_forall fun x ↦ ENNReal.tendsto_nat_tsum fun k ↦ f k x)
    (Eventually.frequently <| .of_forall fun n ↦ ?_)
  rw [show (fun x ↦ ∑ k ∈ Finset.range n, f k x) = ∑ k ∈ Finset.range n, f k by ext x; simp]
  exact (eLpNorm_sum_le hp).trans (sum_le_tsum (Finset.range n))

/-- Bound `eLpNorm u (ENNReal.ofReal q) μ' ≤ B * eLpNorm v (ENNReal.ofReal q) μ'` (`0 < q`) from
`∫⁻ x, u x ^ q ∂μ' ≤ B ^ q * ∫⁻ x, v x ^ q ∂μ'`. -/
theorem eLpNorm_le_of_lintegral_rpow_le_rubio_de_francia {μ' : Measure X} {q : ℝ} (hq : 0 < q)
    {B : ℝ≥0} {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ') (hv : AEMeasurable v μ')
    (h : ∫⁻ x, u x ^ q ∂μ' ≤ (B : ℝ≥0∞) ^ q * ∫⁻ x, v x ^ q ∂μ') :
    eLpNorm u (ENNReal.ofReal q) μ' ≤ B * eLpNorm v (ENNReal.ofReal q) μ' := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hu,
    TauCeti.eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hv, ENNReal.toReal_ofReal hq.le]
  exact (ENNReal.rpow_le_rpow h (by positivity)).trans_eq <| by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Norm doubling of the Rubio de Francia majorant in `L^q(ν)` (`1 ≤ q`, `0 < B`). -/
theorem eLpNorm_rubioMajorant_le {T : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hTm : ∀ g, AEMeasurable g ν → AEMeasurable (T g) ν) {q : ℝ} (hq : 1 ≤ q)
    {B : ℝ≥0} (hB : 0 < B)
    (hTb : ∀ g, AEMeasurable g ν →
      eLpNorm (T g) (ENNReal.ofReal q) ν ≤ B * eLpNorm g (ENNReal.ofReal q) ν)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    eLpNorm (rubioMajorant T B h) (ENNReal.ofReal q) ν ≤
      2 * eLpNorm h (ENNReal.ofReal q) ν := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp1 : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hB0 : (B : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hB.ne'
  have hiter : ∀ k : ℕ, eLpNorm (T^[k] h) p ν ≤ (B : ℝ≥0∞) ^ k * eLpNorm h p ν := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hTb _ (aemeasurable_iterate hTm hh k)).trans
        ((mul_le_mul_right ih _).trans_eq (mul_assoc _ _ _).symm)
  have hterm : ∀ k : ℕ,
      eLpNorm (fun x ↦ T^[k] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ k) p ν ≤
        (2⁻¹ : ℝ≥0∞) ^ k * eLpNorm h p ν := fun k ↦ by
    let c : ℝ≥0∞ := (((2 * B : ℝ≥0) : ℝ≥0∞) ^ k)⁻¹
    have h2top : (2 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
    have hratio : c * (B : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ k := by
      dsimp [c]
      rw [mul_pow, ENNReal.mul_inv (.inl (pow_ne_zero k two_ne_zero)) (.inl h2top),
        ENNReal.inv_pow, mul_assoc,
        ENNReal.inv_mul_cancel (pow_ne_zero k hB0) (ENNReal.pow_ne_top ENNReal.coe_ne_top), mul_one]
    have hdiv : (fun x ↦ T^[k] h x / ((2 * B : ℝ≥0) : ℝ≥0∞) ^ k) = fun x ↦ c * T^[k] h x := by
      ext x; exact ENNReal.div_eq_inv_mul
    rw [hdiv, eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hq0)]
    exact (mul_le_mul_right (hiter k) _).trans_eq (by rw [← mul_assoc, hratio])
  refine (eLpNorm_tsum_le (fun k ↦ (aemeasurable_iterate hTm hh k).div_const _) hp1).trans
    ((tsum_le_tsum hterm).trans_eq ?_)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    show ((1 : ℝ≥0∞) - 2⁻¹)⁻¹ = 2 by norm_num]

/-- Almost-everywhere finiteness of `rubioMajorant T B h` when `eLpNorm h (ENNReal.ofReal q) ν < ∞`.
-/
theorem ae_rubioMajorant_lt_top {T : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hTm : ∀ g, AEMeasurable g ν → AEMeasurable (T g) ν) {q : ℝ} (hq : 1 ≤ q)
    {B : ℝ≥0} (hB : 0 < B)
    (hTb : ∀ g, AEMeasurable g ν →
      eLpNorm (T g) (ENNReal.ofReal q) ν ≤ B * eLpNorm g (ENNReal.ofReal q) ν)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) (hh_fin : eLpNorm h (ENNReal.ofReal q) ν < ∞) :
    ∀ᵐ x ∂ν, rubioMajorant T B h x < ∞ :=
  TauCeti.ae_lt_top_of_eLpNorm_ne_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
    ((eLpNorm_rubioMajorant_le hTm hq hB hTb hh).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hh_fin)).ne

/-- Eigenbound for the Rubio de Francia majorant under positive homogeneity and countable
subadditivity. -/
theorem apply_rubioMajorant_le {T : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hTm : ∀ g, AEMeasurable g ν → AEMeasurable (T g) ν) {B : ℝ≥0} (hB : 0 < B)
    (hThom : ∀ (c : ℝ≥0) (g : X → ℝ≥0∞), 0 < c → AEMeasurable g ν →
      ∀ x, T (fun y ↦ (c : ℝ≥0∞) * g y) x = (c : ℝ≥0∞) * T g x)
    (hTsub : ∀ g : ℕ → X → ℝ≥0∞, (∀ k, AEMeasurable (g k) ν) →
      ∀ x, T (fun y ↦ ∑' k : ℕ, g k y) x ≤ ∑' k : ℕ, T (g k) x)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) (x : X) :
    T (rubioMajorant T B h) x ≤ (2 * B : ℝ≥0) * rubioMajorant T B h x := by
  let r : ℝ≥0 := (2 * B)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (mul_pos zero_lt_two hB)
  have hrewrite : rubioMajorant T B h = fun y ↦ ∑' k : ℕ, ((r ^ k : ℝ≥0) : ℝ≥0∞) * T^[k] h y := by
    ext y; rw [rubioMajorant_apply]; refine tsum_congr fun k ↦ ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.coe_pow,
      ENNReal.coe_inv (mul_ne_zero two_ne_zero hB.ne'), ENNReal.inv_pow]
  rw [hrewrite]
  calc T (fun y ↦ ∑' k : ℕ, ((r ^ k : ℝ≥0) : ℝ≥0∞) * T^[k] h y) x
    _ ≤ ∑' k : ℕ, T (fun y ↦ ((r ^ k : ℝ≥0) : ℝ≥0∞) * T^[k] h y) x :=
      hTsub _ (fun k ↦ (aemeasurable_iterate hTm hh k).const_mul _) x
    _ = ∑' k : ℕ, ((r ^ k : ℝ≥0) : ℝ≥0∞) * T^[k + 1] h x := tsum_congr fun k ↦ by
      rw [hThom (r ^ k) (T^[k] h) (pow_pos hr_pos k) (aemeasurable_iterate hTm hh k) x,
        Function.iterate_succ_apply']
    _ = ((2 * B : ℝ≥0) : ℝ≥0∞) * ∑' k : ℕ, ((r ^ (k + 1) : ℝ≥0) : ℝ≥0∞) * T^[k + 1] h x := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      have h1 : ((2 * B : ℝ≥0) * r ^ (k + 1) : ℝ≥0) = r ^ k := by
        dsimp [r]; rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hB.ne'),
          one_mul]
      rw [← mul_assoc, ← ENNReal.coe_mul, h1]
    _ ≤ ((2 * B : ℝ≥0) : ℝ≥0∞) * (fun y ↦ ∑' k : ℕ, ((r ^ k : ℝ≥0) : ℝ≥0∞) * T^[k] h y) x := by
      refine mul_le_mul_right (ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_) _
      let φ : ℕ → ℝ≥0∞ := fun m ↦ ((r ^ m : ℝ≥0) : ℝ≥0∞) * T^[m] h x
      change ∑ k ∈ Finset.range n, φ (k + 1) ≤ ∑' m : ℕ, φ m
      rw [← Finset.sum_image (f := φ) fun _ _ _ _ h ↦ Nat.succ_injective h]
      exact sum_le_tsum (f := φ) ((Finset.range n).image (· + 1))

end Measurable

end RubioMajorant

/-! ### 2. Countable Subadditivity of `M^u` and Coifman–Rochberg Power $A_1$ Weights -/

section CoifmanRochberg

/-- Countable subadditivity of `TauCeti.uncenteredMaximalFunction` for countable families of
`μ`-almost everywhere measurable `ℝ≥0∞`-valued functions. -/
theorem uncenteredMaximalFunction_tsum_le {X ι : Type*} [Countable ι]
    [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {g : ι → X → ℝ≥0∞}
    (hg : ∀ i, AEMeasurable (g i) μ) (x : X) :
    TauCeti.uncenteredMaximalFunction μ (fun y ↦ ∑' i, g i y) x ≤
      ∑' i, TauCeti.uncenteredMaximalFunction μ (g i) x := by
  refine TauCeti.uncenteredMaximalFunction_le fun y r hx ↦ ?_
  simp only [eNorm_eq_self]
  rw [setLAverage_eq, lintegral_tsum fun i ↦ (hg i).restrict, ENNReal.div_eq_inv_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [← ENNReal.div_eq_inv_mul, ← setLAverage_eq]
  simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ (g i) hx

private lemma uncenteredMaximalFunction_le_indicator_add_compl {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (f : X → ℝ≥0∞) {E : Set X} (hE : MeasurableSet E)
    (y : X) :
    TauCeti.uncenteredMaximalFunction μ f y ≤
      TauCeti.uncenteredMaximalFunction μ (E.indicator f) y +
        TauCeti.uncenteredMaximalFunction μ (Eᶜ.indicator f) y := by
  refine TauCeti.uncenteredMaximalFunction_le fun z ρ hy ↦ ?_
  simp only [eNorm_eq_self]
  have hsplit : ∫⁻ w in ball z ρ, f w ∂μ =
      ∫⁻ w in ball z ρ, E.indicator f w ∂μ + ∫⁻ w in ball z ρ, Eᶜ.indicator f w ∂μ := by
    rw [setLIntegral_indicator hE, setLIntegral_indicator hE.compl,
      ← Measure.restrict_restrict hE, ← Measure.restrict_restrict hE.compl,
      ← lintegral_add_measure, Measure.restrict_add_restrict_compl hE]
  rw [setLAverage_eq, hsplit, ENNReal.add_div, ← setLAverage_eq, ← setLAverage_eq]
  exact add_le_add
    (by simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ (E.indicator f) hy)
    (by simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ (Eᶜ.indicator f) hy)

private lemma setLAverage_rpow_le_of_weak_l1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ≥0∞} (hu : AEMeasurable u μ) {B : Set X} (hBm : MeasurableSet B)
    (hB0 : 0 < μ B) (hBtop : μ B < ∞) {K : ℝ≥0∞} (hKtop : K ≠ ∞)
    (hweak : ∀ t : ℝ≥0∞, t * μ {y | t < u y} ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ⨍⁻ y in B, u y ^ δ ∂μ ≤ ENNReal.ofReal (1 / (1 - δ)) * (K / μ B) ^ δ := by
  let t₀ : ℝ := (K / μ B).toReal
  have ht₀_eq : ENNReal.ofReal t₀ = K / μ B :=
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hKtop hB0.ne')
  rw [setLAverage_eq, TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (μ.restrict B)
    hu.restrict hδ0]
  rcases eq_or_ne K 0 with rfl | hK0
  · have hu0 : ∀ t : ℝ, 0 < t → (μ.restrict B) {y | ENNReal.ofReal t < u y} = 0 := fun t ht ↦ by
      have hw := hweak (ENNReal.ofReal t)
      rw [nonpos_iff_eq_zero, mul_eq_zero] at hw
      rw [Measure.restrict_apply' hBm]
      exact measure_mono_null inter_subset_left (hw.resolve_left (ENNReal.ofReal_pos.mpr ht).ne')
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
      fun t (ht : 0 < t) ↦ by dsimp; rw [hu0 t ht, zero_mul]]
    simp [ENNReal.zero_rpow_of_pos hδ0]
  have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos (ENNReal.div_pos hK0 hBtop.ne).ne'
    (ENNReal.div_ne_top hKtop hB0.ne')
  have hsplit : Ioi (0 : ℝ) =ᵐ[volume] (Ioo (0 : ℝ) t₀ ∪ Ioi t₀ : Set ℝ) := by
    rw [(Ioc_union_Ioi_eq_Ioi ht₀_pos.le).symm]
    exact Ioo_ae_eq_Ioc.symm.union EventuallyEqSet.rfl
  have hdisj : Disjoint (Ioo (0 : ℝ) t₀) (Ioi t₀) :=
    disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt.mpr ht1.2.le ht2
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hI₁ : ∫⁻ t in Ioo (0 : ℝ) t₀,
      (μ.restrict B) {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (δ - 1)) ≤
      μ B * ENNReal.ofReal (t₀ ^ δ / δ) := by
    refine (setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ mul_le_mul_left
      ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ B)) _).trans_eq ?_
    rw [lintegral_const_mul _ (by fun_prop),
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ht₀_pos.le, sub_add_cancel]
  have hI₂ : ∫⁻ t in Ioi t₀,
      (μ.restrict B) {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (δ - 1)) ≤
      (μ B * ENNReal.ofReal t₀) * ENNReal.ofReal (t₀ ^ (δ - 1) / (1 - δ)) := by
    have hK_eq : K = μ B * ENNReal.ofReal t₀ := by
      rw [ht₀_eq, mul_comm, ENNReal.div_mul_cancel hB0.ne' hBtop.ne]
    rw [← hK_eq]
    refine (setLIntegral_mono' (g := fun t ↦ K * ENNReal.ofReal (t ^ (δ - 2)))
      measurableSet_Ioi fun t (ht : t₀ < t) ↦ ?_).trans_eq ?_
    · have ht_pos : 0 < t := ht₀_pos.trans ht
      have hw := (mul_le_mul_right (Measure.restrict_le_self (s := B) _) _).trans
        (hweak (ENNReal.ofReal t))
      have hm : (μ.restrict B) {y | ENNReal.ofReal t < u y} ≤ K * (ENNReal.ofReal t)⁻¹ := by
        calc (μ.restrict B) {y | ENNReal.ofReal t < u y}
          _ = (ENNReal.ofReal t)⁻¹ *
                (ENNReal.ofReal t * (μ.restrict B) {y | ENNReal.ofReal t < u y}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
          _ ≤ K * (ENNReal.ofReal t)⁻¹ := (mul_le_mul_right hw _).trans_eq (mul_comm _ _)
      exact (mul_le_mul_left hm _).trans_eq <| by
        rw [mul_assoc, ← ENNReal.ofReal_inv_of_pos ht_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le), ← Real.rpow_neg_one,
          ← Real.rpow_add ht_pos]
        congr 3; ring
    · rw [lintegral_const_mul _ (by fun_prop),
        TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) ht₀_pos]
      congr 2; rw [show δ - 2 + 1 = δ - 1 by ring]
      field_simp [show δ - 1 ≠ 0 by linarith, show 1 - δ ≠ 0 by linarith]; ring
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  refine (ENNReal.div_le_div_right (mul_le_mul_right (add_le_add hI₁ hI₂) _) _).trans_eq ?_
  have hnum : ENNReal.ofReal δ *
      (μ B * ENNReal.ofReal (t₀ ^ δ / δ) +
        (μ B * ENNReal.ofReal t₀) * ENNReal.ofReal (t₀ ^ (δ - 1) / (1 - δ))) =
      (ENNReal.ofReal δ *
        (ENNReal.ofReal (t₀ ^ δ / δ) +
          ENNReal.ofReal t₀ * ENNReal.ofReal (t₀ ^ (δ - 1) / (1 - δ)))) * μ B := by ring
  rw [hnum, ENNReal.mul_div_cancel_right hB0.ne' hBtop.ne, ← ht₀_eq,
    ENNReal.ofReal_rpow_of_pos ht₀_pos, ← ENNReal.ofReal_mul ht₀_pos.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hδ0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_div_assoc', ← Real.rpow_one_add' ht₀_pos.le (by linarith), show 1 + (δ - 1) = δ by ring]
  field_simp [hδ0.ne', h1δ.ne']; ring

/-- Explicit $A_1$ constant `coifmanRochbergConst D δ` for the Coifman–Rochberg theorem. -/
noncomputable def coifmanRochbergConst (D : ℝ≥0) (δ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((D : ℝ) ^ (10 * δ) / (1 - δ) + (D : ℝ) ^ (4 * δ))

/-- Definitional unfolding of `MeasureTheory.coifmanRochbergConst`. -/
theorem coifmanRochbergConst_def (D : ℝ≥0) (δ : ℝ) :
    coifmanRochbergConst D δ =
      Real.toNNReal ((D : ℝ) ^ (10 * δ) / (1 - δ) + (D : ℝ) ^ (4 * δ)) := rfl

private lemma coe_pow_rpow_eq_ofReal (D : ℝ≥0) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((D : ℝ≥0∞) ^ n) ^ δ = ENNReal.ofReal ((D : ℝ) ^ ((n : ℝ) * δ)) := by
  rw [← ENNReal.coe_pow, ← ENNReal.coe_rpow_of_nonneg _ hδ,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, NNReal.coe_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul D.coe_nonneg]

/-- **Coifman–Rochberg theorem** (`IsMuckenhouptOneWith` form): on a separable opens-measurable
pseudometric space with `IsDoublingMeasureWith D μ` and `0 < μ (ball x r) < ∞` (`0 < r`), if
`uncenteredMaximalFunction μ f x < ∞` `μ`-almost everywhere and `0 < δ < 1`, then
`fun x ↦ uncenteredMaximalFunction μ f x ^ δ` satisfies
`IsMuckenhouptOneWith (coifmanRochbergConst D δ) μ`. -/
theorem isMuckenhouptOneWith_rpow_uncenteredMaximalFunction {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {f : X → ℝ≥0∞} (hf_fin : ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ f x < ∞)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsMuckenhouptOneWith (coifmanRochbergConst D δ) μ
      (fun x ↦ TauCeti.uncenteredMaximalFunction μ f x ^ δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [isMuckenhouptOneWith_iff]
  filter_upwards [hf_fin] with x hx_fin
  refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
  simp only [eNorm_eq_self]
  have hr : 0 < r := pos_of_mem_ball hxc
  obtain ⟨hB0, hBtop⟩ := hball c hr
  obtain ⟨_, hB4_top⟩ := hball c (by positivity : 0 < 4 * r)
  let f₁ : X → ℝ≥0∞ := (ball c (4 * r)).indicator f
  let f₂ : X → ℝ≥0∞ := (ball c (4 * r))ᶜ.indicator f
  have hD1 : 1 ≤ D := hD.one_le_of_exists_closedBall_pos_ne_top ⟨c, r, hr,
    hB0.trans_le (measure_mono ball_subset_closedBall),
    (measure_mono (closedBall_subset_ball (by linarith))).trans_lt hB4_top |>.ne⟩
  have hvol_c4 : μ (ball c (4 * r)) ≤ (D : ℝ≥0∞) ^ 4 * μ (ball c r) :=
    (measure_mono ball_subset_closedBall).trans <|
      (hD.measure_closedBall_four_mul_le_ball c hr).trans <|
        mul_le_mul_left (pow_le_pow_right₀ (ENNReal.one_le_coe_iff.mpr hD1) (by norm_num)) _
  have hx_in4 : x ∈ ball c (4 * r) := ball_subset_ball (by linarith) hxc
  have hint_f₁ : ∫⁻ y, f₁ y ∂μ ≤ (D : ℝ≥0∞) ^ 4 * μ (ball c r) *
      TauCeti.uncenteredMaximalFunction μ f x := by
    rw [lintegral_indicator measurableSet_ball, ← measure_mul_setLAverage _ hB4_top.ne]
    exact mul_le_mul hvol_c4 (by simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hx_in4) zero_le zero_le
  have hK₁_fin : (D : ℝ≥0∞) ^ 6 * ∫⁻ y, f₁ y ∂μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (hint_f₁.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hBtop) hx_fin)).ne
  have havg_f₁ : ⨍⁻ y in ball c r, TauCeti.uncenteredMaximalFunction μ f₁ y ^ δ ∂μ ≤
      ENNReal.ofReal ((D : ℝ) ^ (10 * δ) / (1 - δ)) *
        TauCeti.uncenteredMaximalFunction μ f x ^ δ := by
    have hkol := setLAverage_rpow_le_of_weak_l1
      (TauCeti.measurable_uncenteredMaximalFunction μ f₁).aemeasurable measurableSet_ball
      hB0 hBtop hK₁_fin
      (fun t ↦ by simpa only [eNorm_eq_self] using
        hD.mul_measure_lt_uncenteredMaximalFunction_le f₁ t) hδ0 hδ1
    have hquot : ((D : ℝ≥0∞) ^ 6 * ∫⁻ y, f₁ y ∂μ) / μ (ball c r) ≤
        (D : ℝ≥0∞) ^ 10 * TauCeti.uncenteredMaximalFunction μ f x := by
      refine (ENNReal.div_le_div_right (mul_le_mul_right hint_f₁ _) _).trans_eq ?_
      rw [show (D : ℝ≥0∞) ^ 6 * ((D : ℝ≥0∞) ^ 4 * μ (ball c r) *
            TauCeti.uncenteredMaximalFunction μ f x) =
          ((D : ℝ≥0∞) ^ 10 * TauCeti.uncenteredMaximalFunction μ f x) * μ (ball c r) by ring,
        ENNReal.mul_div_cancel_right hB0.ne' hBtop.ne]
    refine (hkol.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hquot hδ0.le) _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0.le, ← mul_assoc,
      coe_pow_rpow_eq_ofReal D 10 hδ0.le, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have hpt_f₂ : ∀ y ∈ ball c r, TauCeti.uncenteredMaximalFunction μ f₂ y ^ δ ≤
      ENNReal.ofReal ((D : ℝ) ^ (4 * δ)) * TauCeti.uncenteredMaximalFunction μ f x ^ δ := by
    intro y hy
    have hM₂ : TauCeti.uncenteredMaximalFunction μ f₂ y ≤
        (D : ℝ≥0∞) ^ 4 * TauCeti.uncenteredMaximalFunction μ f x := by
      refine TauCeti.uncenteredMaximalFunction_le fun z ρ hyz ↦ ?_
      simp only [eNorm_eq_self]
      have hρ : 0 < ρ := pos_of_mem_ball hyz
      by_cases hsub : ball z ρ ⊆ ball c (4 * r)
      · have h0 : ∫⁻ w in ball z ρ, f₂ w ∂μ = 0 := by
          rw [setLIntegral_indicator measurableSet_ball.compl,
            disjoint_iff_inter_eq_empty.mp (Set.disjoint_compl_left_iff_subset.mpr hsub),
            Measure.restrict_empty, lintegral_zero_measure]
        simp [setLAverage_eq, h0]
      · obtain ⟨w₀, hw₀_z, hw₀_not4⟩ := Set.not_subset.mp hsub
        rw [mem_ball] at hyz hw₀_z hy hxc
        rw [mem_ball, not_lt] at hw₀_not4
        have hx_z4 : x ∈ ball z (4 * ρ) := by
          rw [mem_ball]
          linarith [dist_triangle w₀ z c, dist_triangle z y c, dist_comm z y,
            dist_triangle x c y, dist_triangle x y z, dist_comm c y]
        obtain ⟨_, hBz4_top⟩ := hball z (by positivity : 0 < 4 * ρ)
        obtain ⟨hBz0, hBz_top⟩ := hball z hρ
        have hvol_z4 : μ (ball z (4 * ρ)) ≤ (D : ℝ≥0∞) ^ 4 * μ (ball z ρ) := by
          rw [show (4 : ℝ) * ρ = 2 * (2 * ρ) by ring]
          exact (hD.measure_ball_two_mul_le z (by positivity)).trans
            ((mul_le_mul_right (hD.measure_ball_two_mul_le z hρ) _).trans_eq (by ring))
        have hf₂_le : ∫⁻ w in ball z ρ, f₂ w ∂μ ≤
            (D : ℝ≥0∞) ^ 4 * μ (ball z ρ) * TauCeti.uncenteredMaximalFunction μ f x := by
          have h1 : ∫⁻ w in ball z ρ, f₂ w ∂μ ≤ ∫⁻ w in ball z (4 * ρ), f w ∂μ :=
            (lintegral_mono fun w ↦ indicator_le_self _ _ w).trans
              (lintegral_mono_set (ball_subset_ball (by linarith)))
          exact (h1.trans_eq (measure_mul_setLAverage _ hBz4_top.ne).symm).trans
            (mul_le_mul hvol_z4 (by simpa only [eNorm_eq_self] using
              TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hx_z4) zero_le zero_le)
        rw [setLAverage_eq]
        refine (ENNReal.div_le_div_right hf₂_le _).trans_eq ?_
        rw [show ((D : ℝ≥0∞) ^ 4 * μ (ball z ρ)) * TauCeti.uncenteredMaximalFunction μ f x =
          ((D : ℝ≥0∞) ^ 4 * TauCeti.uncenteredMaximalFunction μ f x) * μ (ball z ρ) by ring,
          ENNReal.mul_div_cancel_right hBz0.ne' hBz_top.ne]
    exact (ENNReal.rpow_le_rpow hM₂ hδ0.le).trans_eq
      (by rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0.le, coe_pow_rpow_eq_ofReal D 4 hδ0.le,
        Nat.cast_ofNat])
  have havg_f₂ : ⨍⁻ y in ball c r, TauCeti.uncenteredMaximalFunction μ f₂ y ^ δ ∂μ ≤
      ENNReal.ofReal ((D : ℝ) ^ (4 * δ)) * TauCeti.uncenteredMaximalFunction μ f x ^ δ := by
    rw [setLAverage_eq]
    exact (ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hpt_f₂) _).trans_eq
      (by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hB0.ne' hBtop.ne])
  have hsub_pt : ∀ y, TauCeti.uncenteredMaximalFunction μ f y ^ δ ≤
      TauCeti.uncenteredMaximalFunction μ f₁ y ^ δ +
        TauCeti.uncenteredMaximalFunction μ f₂ y ^ δ := fun y ↦
    (ENNReal.rpow_le_rpow (uncenteredMaximalFunction_le_indicator_add_compl f measurableSet_ball y)
      hδ0.le).trans (ENNReal.rpow_add_le_add_rpow _ _ hδ0.le hδ1.le)
  calc ⨍⁻ y in ball c r, TauCeti.uncenteredMaximalFunction μ f y ^ δ ∂μ
    _ ≤ ⨍⁻ y in ball c r, TauCeti.uncenteredMaximalFunction μ f₁ y ^ δ ∂μ +
          ⨍⁻ y in ball c r, TauCeti.uncenteredMaximalFunction μ f₂ y ^ δ ∂μ := by
      refine (setLAverage_mono_ae _ (.of_forall hsub_pt)).trans_eq ?_
      rw [setLAverage_eq, lintegral_add_left'
          ((TauCeti.measurable_uncenteredMaximalFunction μ f₁).pow_const δ).aemeasurable,
        ENNReal.add_div, ← setLAverage_eq, ← setLAverage_eq]
    _ ≤ (ENNReal.ofReal ((D : ℝ) ^ (10 * δ) / (1 - δ)) + ENNReal.ofReal ((D : ℝ) ^ (4 * δ))) *
          TauCeti.uncenteredMaximalFunction μ f x ^ δ := by
      rw [add_mul]; exact add_le_add havg_f₁ havg_f₂
    _ = (coifmanRochbergConst D δ : ℝ≥0∞) * TauCeti.uncenteredMaximalFunction μ f x ^ δ := by
      rw [coifmanRochbergConst_def, ← ENNReal.ofReal_add (by positivity) (by positivity)]; rfl

/-- **Coifman–Rochberg theorem** (`IsMuckenhouptOne` form): whenever
`0 < uncenteredMaximalFunction μ f x < ∞` `μ`-almost everywhere and `0 < δ < 1`,
`fun x ↦ uncenteredMaximalFunction μ f x ^ δ` belongs to `IsMuckenhouptOne μ`. -/
theorem isMuckenhouptOne_rpow_uncenteredMaximalFunction {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {f : X → ℝ≥0∞}
    (hf : ∀ᵐ x ∂μ, 0 < TauCeti.uncenteredMaximalFunction μ f x ∧
      TauCeti.uncenteredMaximalFunction μ f x < ∞)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsMuckenhouptOne μ (fun x ↦ TauCeti.uncenteredMaximalFunction μ f x ^ δ) := by
  refine isMuckenhouptOne_iff.mpr
    ⟨((TauCeti.measurable_uncenteredMaximalFunction μ f).pow_const δ).aemeasurable, ?_,
      coifmanRochbergConst D δ,
      isMuckenhouptOneWith_rpow_uncenteredMaximalFunction hD hball (hf.mono fun _ h ↦ h.2) hδ0 hδ1⟩
  filter_upwards [hf] with x ⟨hx0, hxtop⟩
  exact ⟨ENNReal.rpow_pos hx0 hxtop.ne, ENNReal.rpow_lt_top_of_nonneg hδ0.le hxtop.ne⟩

end CoifmanRochberg

/-! ### 3. Synthesis of $A_p$ Weights and Measure Helpers -/

section JonesSynthesis

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma inv_le_div_of_le_const_mul {A C u : ℝ≥0∞} (hA0 : A ≠ 0) (hAtop : A ≠ ∞)
    (hu0 : u ≠ 0) (hutop : u ≠ ∞) (h : A ≤ C * u) : u⁻¹ ≤ C / A := by
  rw [ENNReal.div_eq_inv_mul]
  calc u⁻¹ = (A⁻¹ * A) * u⁻¹ := by rw [ENNReal.inv_mul_cancel hA0 hAtop, one_mul]
    _ ≤ (A⁻¹ * (C * u)) * u⁻¹ := mul_le_mul_left (mul_le_mul_right h _) _
    _ = A⁻¹ * C := by
      rw [show (A⁻¹ * (C * u)) * u⁻¹ = A⁻¹ * C * (u * u⁻¹) by ring,
        ENNReal.mul_inv_cancel hu0 hutop, mul_one]

/-- Synthesis of $A_p$ weights from $A_1$ pairs: if `1 < p` and `w₀, w₁ : X → ℝ≥0∞` are
`μ`-almost everywhere measurable with `0 < w₀ < ∞` and `0 < w₁ < ∞` `μ`-almost everywhere,
satisfying `IsMuckenhouptOneWith C₀ μ w₀` and `IsMuckenhouptOneWith C₁ μ w₁`, then
`muckenhouptConst μ p (fun x ↦ w₀ x * w₁ x ^ (1 - p)) ≤ C₀ * C₁ ^ (p - 1)`. -/
theorem muckenhouptConst_mul_rpow_le_of_isMuckenhouptOneWith {C₀ C₁ : ℝ≥0} {μ : Measure X}
    {w₀ w₁ : X → ℝ≥0∞} (hw₀_meas : AEMeasurable w₀ μ) (hw₁_meas : AEMeasurable w₁ μ)
    (hw₀ : ∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x < ∞) (hw₁ : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ∞)
    (h₀ : IsMuckenhouptOneWith C₀ μ w₀) (h₁ : IsMuckenhouptOneWith C₁ μ w₁)
    {p : ℝ} (hp : 1 < p) :
    muckenhouptConst μ p (fun x ↦ w₀ x * w₁ x ^ (1 - p)) ≤
      (C₀ : ℝ≥0∞) * (C₁ : ℝ≥0∞) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hA1_pos_top : ∀ {u : X → ℝ≥0∞} {C : ℝ≥0}, AEMeasurable u μ →
      (∀ᵐ x ∂μ, 0 < u x ∧ u x < ∞) → IsMuckenhouptOneWith C μ u →
      ∀ {x : X} {r : ℝ}, 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
        (⨍⁻ y in ball x r, u y ∂μ) ≠ 0 ∧ (⨍⁻ y in ball x r, u y ∂μ) ≠ ∞ :=
    fun hu_m hu_p hu_1 _ _ hr h0 htop ↦ by
      have hu_Ap := (isMuckenhouptOne_iff.mpr ⟨hu_m, hu_p, _, hu_1⟩).isMuckenhouptWeight hp
      rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
      exact ⟨(ENNReal.div_pos (hu_Ap.withDensity_ball_pos (pos_iff_ne_zero.mpr h0)).ne' htop).ne',
        ENNReal.div_ne_top (hu_Ap.withDensity_ball_lt_top hp hr (lt_top_iff_ne_top.mpr htop)).ne h0⟩
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
  let B := ball x r
  let A₀ : ℝ≥0∞ := ⨍⁻ y in B, w₀ y ∂μ
  let A₁ : ℝ≥0∞ := ⨍⁻ y in B, w₁ y ∂μ
  obtain ⟨hA₀_pos, hA₀_top⟩ := hA1_pos_top hw₀_meas hw₀ h₀ hr hB0 hBtop
  obtain ⟨hA₁_pos, hA₁_top⟩ := hA1_pos_top hw₁_meas hw₁ h₁ hr hB0 hBtop
  rw [isMuckenhouptOneWith_iff] at h₀ h₁
  have hB_ae : ∀ᵐ y ∂μ.restrict B, 0 < w₀ y ∧ w₀ y < ∞ ∧ A₀ ≤ (C₀ : ℝ≥0∞) * w₀ y ∧
      0 < w₁ y ∧ w₁ y < ∞ ∧ A₁ ≤ (C₁ : ℝ≥0∞) * w₁ y := by
    filter_upwards [ae_restrict_of_ae hw₀, ae_restrict_of_ae h₀,
      ae_restrict_of_ae hw₁, ae_restrict_of_ae h₁, ae_restrict_mem measurableSet_ball]
      with y ⟨hy0₀, hytop₀⟩ hyM₀ ⟨hy0₁, hytop₁⟩ hyM₁ hyB
    have havg₀ : A₀ ≤ TauCeti.uncenteredMaximalFunction μ w₀ y := by
      simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ w₀ hyB
    have havg₁ : A₁ ≤ TauCeti.uncenteredMaximalFunction μ w₁ y := by
      simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ w₁ hyB
    exact ⟨hy0₀, hytop₀, havg₀.trans hyM₀, hy0₁, hytop₁, havg₁.trans hyM₁⟩
  have hpt₁ : ∀ᵐ y ∂μ.restrict B,
      w₀ y * w₁ y ^ (1 - p) ≤ ((C₁ : ℝ≥0∞) / A₁) ^ (p - 1) * w₀ y := by
    filter_upwards [hB_ae] with y ⟨_, _, _, hy0₁, hytop₁, hyA₁⟩
    have hpow₁ : w₁ y ^ (1 - p) ≤ ((C₁ : ℝ≥0∞) / A₁) ^ (p - 1) := by
      rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
      exact ENNReal.rpow_le_rpow
        (inv_le_div_of_le_const_mul hA₁_pos hA₁_top hy0₁.ne' hytop₁.ne hyA₁) hp1.le
    exact (mul_le_mul_right hpow₁ (w₀ y)).trans_eq (mul_comm _ _)
  have hc₁_fin : ((C₁ : ℝ≥0∞) / A₁) ^ (p - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp1.le (ENNReal.div_ne_top ENNReal.coe_ne_top hA₁_pos)
  have havg_w : ⨍⁻ y in B, w₀ y * w₁ y ^ (1 - p) ∂μ ≤ ((C₁ : ℝ≥0∞) / A₁) ^ (p - 1) * A₀ := by
    rw [setLAverage_eq]
    exact (ENNReal.div_le_div_right (lintegral_mono_ae hpt₁) _).trans_eq
      (by rw [lintegral_const_mul' _ _ hc₁_fin, mul_div_assoc, ← setLAverage_eq])
  have hpt₀ : ∀ᵐ y ∂μ.restrict B,
      (w₀ y * w₁ y ^ (1 - p)) ^ (-(1 / (p - 1))) ≤ ((C₀ : ℝ≥0∞) / A₀) ^ (1 / (p - 1)) * w₁ y := by
    filter_upwards [hB_ae] with y ⟨hy0₀, hytop₀, hyA₀, hy0₁, hytop₁, _⟩
    rw [ENNReal.mul_rpow_of_ne_zero hy0₀.ne' (ENNReal.rpow_pos hy0₁ hytop₁.ne).ne',
      ← ENNReal.rpow_mul, show (1 - p) * -(1 / (p - 1)) = 1 by field_simp [hp1.ne']; ring,
      ENNReal.rpow_one, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow
      (inv_le_div_of_le_const_mul hA₀_pos hA₀_top hy0₀.ne' hytop₀.ne hyA₀) (by positivity)) (w₁ y)
  have hc₀_fin : ((C₀ : ℝ≥0∞) / A₀) ^ (1 / (p - 1)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top ENNReal.coe_ne_top hA₀_pos)
  have havg_σ : (⨍⁻ y in B, (w₀ y * w₁ y ^ (1 - p)) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      ((C₀ : ℝ≥0∞) / A₀) * A₁ ^ (p - 1) := by
    have h1 : ⨍⁻ y in B, (w₀ y * w₁ y ^ (1 - p)) ^ (-(1 / (p - 1))) ∂μ ≤
        ((C₀ : ℝ≥0∞) / A₀) ^ (1 / (p - 1)) * A₁ := by
      rw [setLAverage_eq]
      exact (ENNReal.div_le_div_right (lintegral_mono_ae hpt₀) _).trans_eq
        (by rw [lintegral_const_mul' _ _ hc₀_fin, mul_div_assoc, ← setLAverage_eq])
    exact (ENNReal.rpow_le_rpow h1 hp1.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp1.ne', ENNReal.rpow_one]
  refine (mul_le_mul havg_w havg_σ zero_le zero_le).trans_eq ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ hp1.le,
    show ((C₁ : ℝ≥0∞) ^ (p - 1) / A₁ ^ (p - 1) * A₀) * ((C₀ : ℝ≥0∞) / A₀ * A₁ ^ (p - 1)) =
      (A₀ * ((C₀ : ℝ≥0∞) / A₀)) * (A₁ ^ (p - 1) * ((C₁ : ℝ≥0∞) ^ (p - 1) / A₁ ^ (p - 1))) by ring,
    ENNReal.mul_div_cancel hA₀_pos hA₀_top,
    ENNReal.mul_div_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA₁_pos) hA₁_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp1.le hA₁_top)]

/-- Synthesis of $A_p$ weights from $A_1$ pairs: if `1 < p` and `w₀, w₁ ∈ A_1(μ)`, then
`fun x ↦ w₀ x * w₁ x ^ (1 - p)` belongs to $A_p(\mu)$. -/
theorem IsMuckenhouptOne.isMuckenhouptWeight_mul_rpow {μ : Measure X} {w₀ w₁ : X → ℝ≥0∞}
    (hw₀ : IsMuckenhouptOne μ w₀) (hw₁ : IsMuckenhouptOne μ w₁) {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptWeight μ p (fun x ↦ w₀ x * w₁ x ^ (1 - p)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases isMuckenhouptOne_iff.mp hw₀ with ⟨hm₀, hpos₀, C₀, hC₀⟩
  rcases isMuckenhouptOne_iff.mp hw₁ with ⟨hm₁, hpos₁, C₁, hC₁⟩
  refine isMuckenhouptWeight_iff.mpr ⟨hm₀.mul (hm₁.pow_const (1 - p)), ?_, ?_⟩
  · filter_upwards [hpos₀, hpos₁] with x ⟨hx0₀, hxtop₀⟩ ⟨hx0₁, hxtop₁⟩
    have hw₁_top : w₁ x ^ (1 - p) < ∞ := by
      rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg]
      exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0₁ hxtop₁.ne)
    exact ⟨ENNReal.mul_pos hx0₀.ne' (ENNReal.rpow_pos hx0₁ hxtop₁.ne).ne',
      ENNReal.mul_lt_top hxtop₀ hw₁_top⟩
  · exact (muckenhouptConst_mul_rpow_le_of_isMuckenhouptOneWith hm₀ hm₁ hpos₀ hpos₁ hC₀ hC₁
      hp).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp1.le ENNReal.coe_ne_top))

end JonesSynthesis


section MeasureHelpers

private lemma rpow_setLAverage_tsum_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} {r : ℝ} (hr : 1 ≤ r) {g : ℕ → X → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) :
    (⨍⁻ z in B, (∑' k : ℕ, g k z) ^ r ∂μ) ^ (1 / r) ≤
      ∑' k : ℕ, (⨍⁻ z in B, g k z ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]; exact zero_le
  rcases eq_or_ne (μ B) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]
    exact zero_le
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp1 : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hpr : p.toReal = r := ENNReal.toReal_ofReal hr0.le
  have hmink := eLpNorm_tsum_le (fun k ↦ (hg k).restrict (s := B)) hp1
  have htsum_m : AEMeasurable (fun z ↦ ∑' k : ℕ, g k z) (μ.restrict B) :=
    AEMeasurable.tsum (L := SummationFilter.unconditional ℕ) fun k ↦ (hg k).restrict
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top htsum_m, hpr] at hmink
  simp_rw [fun k ↦ (TauCeti.eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top
    ((hg k).restrict (s := B))).trans (by rw [hpr])] at hmink
  simp_rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (one_div_pos.mpr hr0).le,
    ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hmink _

/-- On any `σ`-finite measure space `(α, ν)`, for every `0 < p`, there exists an everywhere
measurable function `ψ : α → ℝ≥0∞` satisfying `0 < ψ x < ∞` everywhere and
`eLpNorm ψ (ENNReal.ofReal p) ν ≤ 1`. -/
theorem exists_measurable_pos_eLpNorm_le_one {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {p : ℝ} (hp : 0 < p) :
    ∃ ψ : α → ℝ≥0∞, Measurable ψ ∧ (∀ x, 0 < ψ x ∧ ψ x < ∞) ∧
      eLpNorm ψ (ENNReal.ofReal p) ν ≤ 1 := by
  obtain ⟨g₀, hg₀_pos, hg₀_meas, hg₀_int⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite ν (ε := 1) one_ne_zero
  let ψ : α → ℝ≥0∞ := fun x ↦ (g₀ x : ℝ≥0∞) ^ (1 / p)
  have hψ_m : Measurable ψ := hg₀_meas.coe_nnreal_ennreal.pow_const (1 / p)
  refine ⟨ψ, hψ_m, fun x ↦ ⟨ENNReal.rpow_pos (ENNReal.coe_pos.mpr (hg₀_pos x)) ENNReal.coe_ne_top,
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top⟩, ?_⟩
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hψ_m.aemeasurable, ENNReal.toReal_ofReal hp.le,
    show (fun x ↦ ψ x ^ p) = fun x ↦ (g₀ x : ℝ≥0∞) by
      ext x; dsimp [ψ]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]]
  exact (ENNReal.rpow_le_rpow hg₀_int.le (by positivity)).trans_eq (ENNReal.one_rpow _)

/-- Every `μ`-almost everywhere measurable `w : α → ℝ≥0∞` with `0 < w < ∞` `μ`-almost everywhere
agrees `μ`-almost everywhere with an everywhere measurable representative `w'` satisfying
`0 < w' x < ∞` for all `x`. -/
theorem exists_measurable_pos_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_m : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    ∃ w' : α → ℝ≥0∞, Measurable w' ∧ (∀ x, 0 < w' x ∧ w' x < ∞) ∧ w =ᵐ[μ] w' := by
  let w_mk : α → ℝ≥0∞ := hw_m.mk w
  let w' : α → ℝ≥0∞ := fun x ↦ if 0 < w_mk x ∧ w_mk x < ∞ then w_mk x else 1
  refine ⟨w', Measurable.ite ((measurableSet_lt measurable_const hw_m.measurable_mk).inter
      (measurableSet_lt hw_m.measurable_mk measurable_const)) hw_m.measurable_mk measurable_const,
    fun x ↦ by dsimp [w']; split_ifs with h; exacts [h, ⟨zero_lt_one, ENNReal.one_lt_top⟩], ?_⟩
  filter_upwards [hw_m.ae_eq_mk, hw_pos] with x hmk hx
  have hx' : 0 < w_mk x ∧ w_mk x < ∞ := by dsimp [w_mk]; rwa [← hmk]
  dsimp [w', w_mk] at hx' ⊢
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx').elim, ← hmk]


end MeasureHelpers

/-! ### 4. Peter Jones Factorization Theorem -/

section JonesSublinearHelper

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma jones_sublinear_sub_two_le {μ : Measure X} {p : ℝ} (hp_pos : 0 < p)
    (hp1_ge : 1 ≤ p - 1) {w' : X → ℝ≥0∞} (hw'_m : Measurable w')
    {g : ℕ → X → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) (x : X) :
    w' x ^ (-(1 / (p * (p - 1)))) *
        TauCeti.uncenteredMaximalFunction μ
          (fun z ↦ (∑' k : ℕ, g k z) ^ (p - 1) * w' z ^ (1 / p)) x ^ (1 / (p - 1)) ≤
      ∑' k : ℕ, w' x ^ (-(1 / (p * (p - 1)))) *
        TauCeti.uncenteredMaximalFunction μ
          (fun z ↦ g k z ^ (p - 1) * w' z ^ (1 / p)) x ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := zero_lt_one.trans_le hp1_ge
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  rw [TauCeti.uncenteredMaximalFunction_def, ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_le fun c ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]; refine iSup_le fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]; refine iSup_le fun hxc ↦ ?_
  simp only [eNorm_eq_self]
  let u : ℕ → X → ℝ≥0∞ := fun k z ↦ g k z * w' z ^ (1 / (p * (p - 1)))
  have hpow_u : ∀ (v : ℝ≥0∞) (z : X), (v * w' z ^ (1 / (p * (p - 1)))) ^ (p - 1) =
      v ^ (p - 1) * w' z ^ (1 / p) := fun v z ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul,
      show 1 / (p * (p - 1)) * (p - 1) = 1 / p by field_simp [hp_pos.ne', hp1.ne']]
  simp_rw [show ∀ z, (∑' k : ℕ, g k z) ^ (p - 1) * w' z ^ (1 / p) = (∑' k : ℕ, u k z) ^ (p - 1)
    from fun z ↦ by dsimp [u]; rw [ENNReal.tsum_mul_right, hpow_u]]
  refine (rpow_setLAverage_tsum_rpow_le hp1_ge fun k ↦ (hg k).mul
    (hw'_m.pow_const _).aemeasurable).trans (tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow ?_
      (by positivity))
  have hpt_k : (fun z ↦ (g k * fun x ↦ w' x ^ (1 / (p * (p - 1)))) z ^ (p - 1)) =
      fun z ↦ g k z ^ (p - 1) * w' z ^ (1 / p) := by
    ext z; exact hpow_u (g k z) z
  rw [hpt_k]
  simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ
    (fun z ↦ g k z ^ (p - 1) * w' z ^ (1 / p)) hxc

end JonesSublinearHelper

section ExtrapolationAndFactorization

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Weighted `L^s` boundedness of a power-conjugated uncentered maximal operator
`x ↦ w' x ^ α * M_μ^u (u · * w' · ^ β) x` between measures `ν_L` and `ν_R` whose power-rescaled
integrals reduce to `μ.withDensity ρ` for an $A_s(\mu)$ weight `ρ`. -/
theorem eLpNorm_rpow_mul_uncenteredMaximalFunction_le {D : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {s : ℝ} (hs : 1 < s) {ρ : X → ℝ≥0∞} (hρ_wt : IsMuckenhouptWeight μ s ρ)
    {κ_ρ : ℝ≥0} (hκ_ρ : muckenhouptConst μ s ρ ≤ κ_ρ) {w' : X → ℝ≥0∞} (hw'_m : Measurable w')
    {ν_L ν_R : Measure X} {α β : ℝ}
    (h_dens_L : ∀ g : X → ℝ≥0∞, ∫⁻ x, (w' x ^ α * g x) ^ s ∂ν_L = ∫⁻ x, g x ^ s ∂(μ.withDensity ρ))
    (h_dens_R : ∀ u : X → ℝ≥0∞, ∫⁻ z, (u z * w' z ^ β) ^ s ∂(μ.withDensity ρ) = ∫⁻ z, u z ^ s ∂ν_R)
    {u : X → ℝ≥0∞} (hu_R : AEMeasurable u ν_R) (hu_μ : AEMeasurable u μ) :
    eLpNorm (fun x ↦ w' x ^ α *
        TauCeti.uncenteredMaximalFunction μ (fun z ↦ u z * w' z ^ β) x)
        (ENNReal.ofReal s) ν_L ≤
      muckenhouptMaximalBound D s κ_ρ * eLpNorm u (ENNReal.ofReal s) ν_R := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hLHS_m : AEMeasurable (fun x ↦ w' x ^ α *
      TauCeti.uncenteredMaximalFunction μ (fun z ↦ u z * w' z ^ β) x) ν_L :=
    ((hw'_m.pow_const α).mul (TauCeti.measurable_uncenteredMaximalFunction μ _)).aemeasurable
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hs0 ENNReal.ofReal_ne_top hLHS_m,
    TauCeti.eLpNorm_eq_lintegral_rpow hs0 ENNReal.ofReal_ne_top hu_R,
    ENNReal.toReal_ofReal hs_pos.le, h_dens_L]
  have hint := lintegral_rpow_uncenteredMaximalFunction_withDensity_le
    (f := fun z ↦ u z * w' z ^ β) hD hball hs hρ_wt hκ_ρ
    (by simp only [eNorm_eq_self]; exact hu_μ.mul (hw'_m.pow_const β).aemeasurable)
  simp only [eNorm_eq_self] at hint
  rw [h_dens_R] at hint
  exact (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq <| by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]

private lemma jones_sublinear_lp_bound {D : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w' : X → ℝ≥0∞} (hw'_m : Measurable w')
    (hw'_pos : ∀ x, 0 < w' x ∧ w' x < ∞) (hw'_wt : IsMuckenhouptWeight μ p w')
    {κ : ℝ≥0} (hκ : muckenhouptConst μ p w' ≤ κ) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    let q : ℝ := p / (p - 1)
    let B₁ : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) ^ (1 / (p - 1))
    let B₂ : ℝ≥0 := muckenhouptMaximalBound D p κ
    let S₁ : X → ℝ≥0∞ := fun x ↦ w' x ^ (-(1 / (p * (p - 1)))) *
      TauCeti.uncenteredMaximalFunction μ (fun z ↦ g z ^ (p - 1) * w' z ^ (1 / p)) x ^
        (1 / (p - 1))
    let S₂ : X → ℝ≥0∞ := fun x ↦ w' x ^ (1 / p) *
      TauCeti.uncenteredMaximalFunction μ (fun z ↦ g z * w' z ^ (-(1 / p))) x
    eLpNorm (fun x ↦ S₁ x + S₂ x) (ENNReal.ofReal p) μ ≤
      (B₁ + B₂ + 1 : ℝ≥0) * eLpNorm g (ENNReal.ofReal p) μ := by
  intro q B₁ B₂ S₁ S₂
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let σ' : X → ℝ≥0∞ := fun x ↦ w' x ^ (-(1 / (p - 1)))
  have hσ'_wt : IsMuckenhouptWeight μ q σ' :=
    (isMuckenhouptWeight_dual_iff hpq hw'_m.aemeasurable (.of_forall hw'_pos)).mpr hw'_wt
  have hσ'_κ : muckenhouptConst μ q σ' ≤ (κ ^ (q - 1) : ℝ≥0) := by
    rw [muckenhouptConst_dual_eq hpq (.of_forall hw'_pos), ENNReal.coe_rpow_of_nonneg _ hq1.le]
    exact ENNReal.rpow_le_rpow hκ hq1.le
  rcases isMuckenhouptWeight_iff.mp hσ'_wt with ⟨hσ'_m, hσ'_p, _⟩
  rcases isMuckenhouptWeight_iff.mp hw'_wt with ⟨hw'_aem, hw'_aep, _⟩
  have hS₁_b : eLpNorm S₁ (ENNReal.ofReal p) μ ≤ B₁ * eLpNorm g (ENNReal.ofReal p) μ := by
    refine eLpNorm_le_of_lintegral_rpow_le_rubio_de_francia hp_pos
      (((hw'_m.pow_const _).mul
        ((TauCeti.measurable_uncenteredMaximalFunction μ _).pow_const _)).aemeasurable) hg ?_
    have hL : ∫⁻ x, S₁ x ^ p ∂μ = ∫⁻ x, TauCeti.uncenteredMaximalFunction μ
        (fun z ↦ g z ^ (p - 1) * w' z ^ (1 / p)) x ^ q ∂(μ.withDensity σ') := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ'_m (hσ'_p.mono fun _ s ↦ s.2)]
      refine lintegral_congr fun x ↦ ?_; dsimp [S₁, σ']
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show -(1 / (p * (p - 1))) * p = -(1 / (p - 1)) by field_simp [hp_pos.ne', hp1.ne'],
        show 1 / (p - 1) * p = q by dsimp [q]; ring]
    have hR : ∫⁻ z, ‖g z ^ (p - 1) * w' z ^ (1 / p)‖ₑ ^ q ∂(μ.withDensity σ') =
        ∫⁻ z, g z ^ p ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ'_m (hσ'_p.mono fun _ s ↦ s.2)]
      refine lintegral_congr fun z ↦ ?_; simp only [Pi.mul_apply, eNorm_eq_self, σ']
      obtain ⟨hz0, hztop⟩ := hw'_pos z
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        hpq.sub_one_mul_conj,
        show w' z ^ (-(1 / (p - 1))) * (g z ^ p * w' z ^ (1 / p * q)) =
          (w' z ^ (-(1 / (p - 1))) * w' z ^ (1 / p * q)) * g z ^ p by ring,
        ← ENNReal.rpow_add _ _ hz0.ne' hztop.ne,
        show -(1 / (p - 1)) + 1 / p * q = 0 by dsimp [q]; field_simp [hp_pos.ne', hp1.ne']; ring,
        ENNReal.rpow_zero, one_mul]
    rw [hL, show (B₁ : ℝ≥0∞) ^ p = (muckenhouptMaximalBound D q (κ ^ (q - 1)) : ℝ≥0∞) ^ q by
      dsimp [B₁]; rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul,
        show 1 / (p - 1) * p = q by dsimp [q]; ring], ← hR]
    exact lintegral_rpow_uncenteredMaximalFunction_withDensity_le
      (f := fun z ↦ g z ^ (p - 1) * w' z ^ (1 / p)) hD hball hq hσ'_wt hσ'_κ
      (by simp only [eNorm_eq_self]; exact (hg.pow_const _).mul (hw'_m.pow_const _).aemeasurable)
  have hS₂_b : eLpNorm S₂ (ENNReal.ofReal p) μ ≤ B₂ * eLpNorm g (ENNReal.ofReal p) μ :=
    eLpNorm_rpow_mul_uncenteredMaximalFunction_le hD hball hp hw'_wt hκ hw'_m
      (fun u ↦ by
        rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_aem
          (hw'_aep.mono fun _ s ↦ s.2)]
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]; rfl)
      (fun u ↦ by
        rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_aem
          (hw'_aep.mono fun _ s ↦ s.2)]
        refine lintegral_congr fun z ↦ ?_; obtain ⟨hz0, hztop⟩ := hw'_pos z
        simp only [Pi.mul_apply]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
          show -(1 / p) * p = -1 by field_simp [hp_pos.ne'],
          show w' z * (u z ^ p * w' z ^ (-1 : ℝ)) = (w' z * w' z ^ (-1 : ℝ)) * u z ^ p by ring,
          ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hz0.ne' hztop.ne, one_mul])
      hg hg
  have hhp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  refine (eLpNorm_add_le hhp1).trans ((add_le_add hS₁_b hS₂_b).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_left (by exact_mod_cast le_self_add (a := B₁ + B₂) (b := 1)) _

private lemma exists_isMuckenhouptOne_mul_rpow_of_two_le {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp2 : 2 ≤ p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) :
    ∃ w₀ w₁ : X → ℝ≥0∞, IsMuckenhouptOne μ w₀ ∧ IsMuckenhouptOne μ w₁ ∧
      (w =ᵐ[μ] fun x ↦ w₀ x * w₁ x ^ (1 - p)) := by
  have hp : 1 < p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_ge : 1 ≤ p - 1 := by linarith
  have hp1 : 0 < p - 1 := zero_lt_one.trans_le hp1_ge
  rcases isMuckenhouptWeight_iff.mp hw with ⟨hw_meas, hw_pos, _⟩
  obtain ⟨w', hw'_meas, hw'_pos, hw_ae⟩ := exists_measurable_pos_ae_eq hw_meas hw_pos
  have hw'_wt : IsMuckenhouptWeight μ p w' := hw.congr_ae hw_ae
  let κ : ℝ≥0 := (muckenhouptConst μ p w').toNNReal
  have hκ : muckenhouptConst μ p w' ≤ κ :=
    le_of_eq (ENNReal.coe_toNNReal (isMuckenhouptWeight_iff.mp hw'_wt).2.2.ne).symm
  let S₁ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun h x ↦
    w' x ^ (-(1 / (p * (p - 1)))) *
      TauCeti.uncenteredMaximalFunction μ (fun z ↦ h z ^ (p - 1) * w' z ^ (1 / p)) x ^
        (1 / (p - 1))
  let S₂ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun h x ↦
    w' x ^ (1 / p) * TauCeti.uncenteredMaximalFunction μ (fun z ↦ h z * w' z ^ (-(1 / p))) x
  let S : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun h x ↦ S₁ h x + S₂ h x
  have hSm : ∀ g, AEMeasurable g μ → AEMeasurable (S g) μ := fun _ _ ↦
    (((hw'_meas.pow_const _).mul
      ((TauCeti.measurable_uncenteredMaximalFunction μ _).pow_const _)).add
      ((hw'_meas.pow_const _).mul
        (TauCeti.measurable_uncenteredMaximalFunction μ _))).aemeasurable
  have hShom : ∀ (c : ℝ≥0) (g : X → ℝ≥0∞), 0 < c → AEMeasurable g μ →
      ∀ x, S (fun y ↦ (c : ℝ≥0∞) * g y) x = (c : ℝ≥0∞) * S g x := fun c g _ _ x ↦ by
    have hS₁ : S₁ (fun y ↦ (c : ℝ≥0∞) * g y) x = (c : ℝ≥0∞) * S₁ g x := by
      dsimp [S₁]
      let c_p : ℝ≥0 := c ^ (p - 1)
      have hsmul : (fun z ↦ ((c : ℝ≥0∞) * g z) ^ (p - 1) * w' z ^ (1 / p)) =
          c_p • fun z ↦ g z ^ (p - 1) * w' z ^ (1 / p) := by
        ext z; simp [Pi.smul_apply, ENNReal.smul_def, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
          mul_assoc, c_p, ENNReal.coe_rpow_of_nonneg _ hp1.le]
      rw [hsmul, TauCeti.uncenteredMaximalFunction_const_smul,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), show ‖c_p‖ₑ = (c_p : ℝ≥0∞) by simp,
        ENNReal.coe_rpow_of_nonneg _ hp1.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne',
        ENNReal.rpow_one, mul_left_comm]
    have hS₂ : S₂ (fun y ↦ (c : ℝ≥0∞) * g y) x = (c : ℝ≥0∞) * S₂ g x := by
      dsimp [S₂]
      rw [show (fun z ↦ ((c : ℝ≥0∞) * g z) * w' z ^ (-(1 / p))) =
        c • fun z ↦ g z * w' z ^ (-(1 / p)) by ext z; simp [ENNReal.smul_def, mul_assoc],
        TauCeti.uncenteredMaximalFunction_const_smul]; simp [mul_left_comm]
    dsimp [S]; rw [hS₁, hS₂, mul_add]
  have hSsub : ∀ g : ℕ → X → ℝ≥0∞, (∀ k, AEMeasurable (g k) μ) →
      ∀ x, S (fun y ↦ ∑' k : ℕ, g k y) x ≤ ∑' k : ℕ, S (g k) x := fun g hg x ↦ by
    have hS₂_sub : S₂ (fun y ↦ ∑' k : ℕ, g k y) x ≤ ∑' k : ℕ, S₂ (g k) x := by
      dsimp [S₂]; rw [ENNReal.tsum_mul_left]; refine mul_le_mul_right ?_ _
      rw [show (fun z ↦ (∑' k : ℕ, g k z) * w' z ^ (-(1 / p))) =
        fun z ↦ ∑' k : ℕ, (g k z * w' z ^ (-(1 / p))) by ext z; exact ENNReal.tsum_mul_right.symm]
      exact uncenteredMaximalFunction_tsum_le
        (fun k ↦ (hg k).mul (hw'_meas.pow_const _).aemeasurable) x
    exact (add_le_add (jones_sublinear_sub_two_le hp_pos hp1_ge hw'_meas hg x) hS₂_sub).trans_eq
      tsum_add.symm
  let q : ℝ := p / (p - 1)
  let B : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) ^ (1 / (p - 1)) +
    muckenhouptMaximalBound D p κ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hSb : ∀ g, AEMeasurable g μ →
      eLpNorm (S g) (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ := fun g hg ↦
    jones_sublinear_lp_bound hD hball hp hw'_meas hw'_pos hw'_wt hκ hg
  obtain ⟨ψ, hψ_meas, hψ_pos, hψ_norm⟩ := exists_measurable_pos_eLpNorm_le_one μ hp_pos
  let η : X → ℝ≥0∞ := rubioMajorant S B ψ
  have hη_meas : AEMeasurable η μ := aemeasurable_rubioMajorant hSm B hψ_meas.aemeasurable
  have hη_fin : ∀ᵐ x ∂μ, η x < ∞ :=
    ae_rubioMajorant_lt_top hSm hp.le hB_pos hSb hψ_meas.aemeasurable
      (hψ_norm.trans_lt ENNReal.one_lt_top)
  have hη_pos : ∀ x, 0 < η x := fun x ↦ rubioMajorant_pos_of_pos S B (hψ_pos x).1
  have hη_eigen : ∀ x, S η x ≤ (2 * B : ℝ≥0) * η x :=
    apply_rubioMajorant_le hSm hB_pos hShom hSsub hψ_meas.aemeasurable
  let w₀ : X → ℝ≥0∞ := fun x ↦ η x ^ (p - 1) * w' x ^ (1 / p)
  let w₁ : X → ℝ≥0∞ := fun x ↦ η x * w' x ^ (-(1 / p))
  have hw₀_A1 : IsMuckenhouptOne μ w₀ := by
    let C₀ : ℝ≥0 := (2 * B) ^ (p - 1)
    refine isMuckenhouptOne_iff.mpr ⟨(hη_meas.pow_const _).mul (hw'_meas.pow_const _).aemeasurable,
      ?_, C₀, isMuckenhouptOneWith_iff.mpr ?_⟩
    · filter_upwards [hη_fin] with x hx_top
      obtain ⟨hw0, hwtop⟩ := hw'_pos x
      exact ⟨ENNReal.mul_pos (ENNReal.rpow_pos (hη_pos x) hx_top.ne).ne'
        (ENNReal.rpow_pos hw0 hwtop.ne).ne',
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le hx_top.ne)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hwtop.ne)⟩
    · filter_upwards [hη_fin] with x _
      obtain ⟨hw0, hwtop⟩ := hw'_pos x
      have hpow_le := ENNReal.rpow_le_rpow
        ((le_self_add : S₁ η x ≤ S₁ η x + S₂ η x).trans (hη_eigen x)) hp1.le
      dsimp [S₁] at hpow_le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp1.ne', ENNReal.rpow_one,
        show -(1 / (p * (p - 1))) * (p - 1) = -(1 / p) by field_simp [hp_pos.ne', hp1.ne'],
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le] at hpow_le
      have hC₀_coe : (C₀ : ℝ≥0∞) = ((2 * B : ℝ≥0) : ℝ≥0∞) ^ (p - 1) :=
        ENNReal.coe_rpow_of_nonneg (2 * B) hp1.le
      calc TauCeti.uncenteredMaximalFunction μ w₀ x
        _ = w' x ^ (1 / p) * (w' x ^ (-(1 / p)) * TauCeti.uncenteredMaximalFunction μ w₀ x) := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ hw0.ne' hwtop.ne, add_neg_cancel,
            ENNReal.rpow_zero, one_mul]
        _ ≤ w' x ^ (1 / p) * (((2 * B : ℝ≥0) : ℝ≥0∞) ^ (p - 1) * η x ^ (p - 1)) :=
          mul_le_mul_right hpow_le _
        _ = (C₀ : ℝ≥0∞) * w₀ x := by rw [hC₀_coe]; dsimp [w₀]; ring
  have hw₁_A1 : IsMuckenhouptOne μ w₁ := by
    refine isMuckenhouptOne_iff.mpr ⟨hη_meas.mul (hw'_meas.pow_const _).aemeasurable, ?_,
      2 * B, isMuckenhouptOneWith_iff.mpr ?_⟩
    · filter_upwards [hη_fin] with x hx_top
      obtain ⟨hw0, hwtop⟩ := hw'_pos x
      have hwn_top : w' x ^ (-(1 / p)) < ∞ := by
        rw [ENNReal.rpow_neg]; exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hw0 hwtop.ne)
      exact ⟨ENNReal.mul_pos (hη_pos x).ne' (ENNReal.rpow_pos hw0 hwtop.ne).ne',
        ENNReal.mul_lt_top hx_top hwn_top⟩
    · filter_upwards [hη_fin] with x _
      obtain ⟨hw0, hwtop⟩ := hw'_pos x
      have hS₂_le := (le_add_self : S₂ η x ≤ S₁ η x + S₂ η x).trans (hη_eigen x)
      dsimp [S₂] at hS₂_le
      calc TauCeti.uncenteredMaximalFunction μ w₁ x
        _ = w' x ^ (-(1 / p)) * (w' x ^ (1 / p) * TauCeti.uncenteredMaximalFunction μ w₁ x) := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ hw0.ne' hwtop.ne, neg_add_cancel,
            ENNReal.rpow_zero, one_mul]
        _ ≤ w' x ^ (-(1 / p)) * (((2 * B : ℝ≥0) : ℝ≥0∞) * η x) := mul_le_mul_right hS₂_le _
        _ = ((2 * B : ℝ≥0) : ℝ≥0∞) * w₁ x := by dsimp [w₁]; ring
  refine ⟨w₀, w₁, hw₀_A1, hw₁_A1, ?_⟩
  filter_upwards [hw_ae, hη_fin] with x hwx hx_top
  obtain ⟨hw0, hwtop⟩ := hw'_pos x
  dsimp [w₀, w₁]
  rw [hwx, ENNReal.mul_rpow_of_ne_zero (hη_pos x).ne' (ENNReal.rpow_pos hw0 hwtop.ne).ne',
    ← ENNReal.rpow_mul,
    show (η x ^ (p - 1) * w' x ^ (1 / p)) * (η x ^ (1 - p) * w' x ^ (-(1 / p) * (1 - p))) =
      (η x ^ (p - 1) * η x ^ (1 - p)) * (w' x ^ (1 / p) * w' x ^ (-(1 / p) * (1 - p))) by ring,
    ← ENNReal.rpow_add _ _ (hη_pos x).ne' hx_top.ne,
    show (p - 1) + (1 - p) = 0 by ring, ENNReal.rpow_zero, one_mul,
    ← ENNReal.rpow_add _ _ hw0.ne' hwtop.ne,
    show 1 / p + -(1 / p) * (1 - p) = 1 by field_simp [hp_pos.ne']; ring, ENNReal.rpow_one]

/-- **Peter Jones factorization theorem**: on a separable opens-measurable pseudometric space with
`[SigmaFinite μ]`, `IsDoublingMeasureWith D μ`, and `0 < μ (ball x r) < ∞` (`0 < r`), for every
`1 < p` and every `μ`-almost everywhere measurable weight `w : X → ℝ≥0∞` with `0 < w < ∞`
`μ`-almost everywhere, `IsMuckenhouptWeight μ p w` holds if and only if
`w =ᵐ[μ] fun x ↦ w₀ x * w₁ x ^ (1 - p)` for some `w₀, w₁ ∈ A_1(μ)`. -/
theorem isMuckenhouptWeight_iff_exists_isMuckenhouptOne_mul_rpow
    {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ] (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    IsMuckenhouptWeight μ p w ↔
      ∃ w₀ w₁ : X → ℝ≥0∞, IsMuckenhouptOne μ w₀ ∧ IsMuckenhouptOne μ w₁ ∧
        (w =ᵐ[μ] fun x ↦ w₀ x * w₁ x ^ (1 - p)) := by
  refine ⟨fun hw ↦ ?_, fun ⟨w₀, w₁, hw₀, hw₁, heq⟩ ↦
    (hw₀.isMuckenhouptWeight_mul_rpow hw₁ hp).congr_ae heq.symm⟩
  rcases le_or_gt 2 p with hp2 | hp2
  · exact exists_isMuckenhouptOne_mul_rpow_of_two_le hD hball hp2 hw
  · let q : ℝ := p / (p - 1)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    have hq2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ hp1]; linarith
    obtain ⟨u₀, u₁, hu₀, hu₁, hσ_eq⟩ := exists_isMuckenhouptOne_mul_rpow_of_two_le hD hball hq2
      ((isMuckenhouptWeight_dual_iff hpq hw_meas hw_pos).mpr hw)
    refine ⟨u₁, u₀, hu₁, hu₀, ?_⟩
    filter_upwards [hw_pos, (isMuckenhouptOne_iff.mp hu₀).2.1,
      (isMuckenhouptOne_iff.mp hu₁).2.1, hσ_eq] with x _ ⟨hu₀0, _⟩ ⟨hu₁0, hu₁top⟩ hσx
    calc w x = (w x ^ (-(1 / (p - 1)))) ^ (-(p - 1)) := by
          rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * -(p - 1) = 1 by field_simp [hp1.ne'],
            ENNReal.rpow_one]
      _ = (u₀ x * u₁ x ^ (1 - q)) ^ (-(p - 1)) := by rw [hσx]
      _ = u₁ x * u₀ x ^ (1 - p) := by
        rw [ENNReal.mul_rpow_of_ne_zero hu₀0.ne' (ENNReal.rpow_pos hu₁0 hu₁top.ne).ne',
          ← ENNReal.rpow_mul, show (1 - q) * -(p - 1) = 1 by dsimp [q]; field_simp [hp1.ne']; ring,
          ENNReal.rpow_one, show -(p - 1) = 1 - p by ring, mul_comm]


/-- Nontrivial witness on `ℝ`: the non-$A_1$ weight `realPowerWeight (1 / 2)`
(`\lvert x \rvert^{1/2} \in A_2(\mathbb{R}) \setminus A_1(\mathbb{R})`) admits a Peter Jones
factorization `realPowerWeight (1 / 2) =ᵐ[volume] fun x ↦ w₀ x * w₁ x ^ (1 - 2)` with
`w₀, w₁ ∈ A_1(volume)`. -/
theorem exists_isMuckenhouptOne_mul_rpow_realPowerWeight :
    ¬ IsMuckenhouptOne volume (realPowerWeight (1 / 2)) ∧
      ∃ w₀ w₁ : ℝ → ℝ≥0∞, IsMuckenhouptOne volume w₀ ∧ IsMuckenhouptOne volume w₁ ∧
        (realPowerWeight (1 / 2) =ᵐ[volume] fun x ↦ w₀ x * w₁ x ^ (1 - (2 : ℝ))) := by
  have hw2 : IsMuckenhouptWeight volume 2 (realPowerWeight (1 / 2)) :=
    isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
  have hball_real : ∀ (x : ℝ) {r : ℝ}, 0 < r →
      0 < (volume : Measure ℝ) (ball x r) ∧ (volume : Measure ℝ) (ball x r) < ∞ := fun x r hr ↦ by
    rw [Real.volume_ball]
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩
  refine ⟨not_isMuckenhouptOne_realPowerWeight_of_pos (by norm_num), ?_⟩
  exact (isMuckenhouptWeight_iff_exists_isMuckenhouptOne_mul_rpow
    isDoublingMeasureWith_two_volume_real hball_real one_lt_two
    (isMuckenhouptWeight_iff.mp hw2).1 (isMuckenhouptWeight_iff.mp hw2).2.1).mp hw2

end ExtrapolationAndFactorization

end MeasureTheory

end
