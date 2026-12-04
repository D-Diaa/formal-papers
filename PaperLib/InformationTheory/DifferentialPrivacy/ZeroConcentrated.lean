module

public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Gaussian
public import PaperLib.InformationTheory.Renyi.Divergence

import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.RenyiBridge
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Zero-Concentrated Differential Privacy

This module formalizes zero-concentrated differential privacy (zCDP) in the sense of
Bun and Steinke (2016) on general measurable spaces, strictly under standard Lean axioms.

## Main declarations

- `InformationTheory.IsZCDP`, `InformationTheory.isZCDP_def`, `InformationTheory.isZCDP_iff`,
  `InformationTheory.isZCDP_iff_forall_isRenyiDP`, `InformationTheory.isZCDP_iff_hammingDistOne`,
  `InformationTheory.IsZCDP.mono`, `InformationTheory.IsZCDP.renyiDiv_le`,
  `InformationTheory.isZCDP_const`, `InformationTheory.IsZCDP.map`,
  `InformationTheory.IsZCDP.comp_kernel`, `InformationTheory.IsGDP.isZCDP`:
  definition, Rényi-DP and Hamming-distance characterizations, post-processing invariance, and
  conversion from Gaussian differential privacy.
- `InformationTheory.measureReal_le_exp_mul_add_of_forall_renyiDiv_le`,
  `InformationTheory.isApproxIndistinguishable_of_forall_renyiDiv_le`,
  `InformationTheory.IsZCDP.isDifferentiallyPrivate_of_pos`,
  `InformationTheory.IsZCDP.isDifferentiallyPrivate_of_half_sq`:
  conversion from $\rho$-zCDP to $(\varepsilon, \delta)$-differential privacy.
- `InformationTheory.isZCDP_gaussianScalar`, `InformationTheory.isZCDP_gaussianScalar_of_le`,
  `InformationTheory.isZCDP_gaussianEuclidean`, `InformationTheory.isZCDP_gaussianEuclidean_of_le`:
  scalar and isotropic multivariate Gaussian mechanisms for zCDP.
- `InformationTheory.renyiDiv_compProd_le`, `InformationTheory.IsZCDP.compProd`,
  `InformationTheory.IsZCDP.comp_bind`, `InformationTheory.isZCDP_adaptiveTranscriptMeasure`,
  `InformationTheory.isZCDP_adaptiveTranscriptMeasure_uniform`:
  supercritical Rényi divergence chain inequality for kernel composition-products and two-step and
  $T$-step adaptive sequential composition for zCDP.
- `InformationTheory.exists_isZCDP_gaussianEuclidean`,
  `InformationTheory.not_isZCDP_dirac_eval_zero`,
  `InformationTheory.not_isZCDP_gaussianScalar_lt`:
  non-vacuity and sharp Gaussian-constant witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Private Rényi/Hellinger and algebraic helpers -/

section PrivateHelpers

private lemma ennreal_mul_rpow_sub_one_eq {q : ℝ} (hq : 1 < q) (a : ℝ≥0∞) :
    a * a ^ (q - 1) = a ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [ENNReal.zero_rpow_of_pos hq1, ENNReal.zero_rpow_of_pos hq0, mul_zero]
  rcases eq_or_ne a ∞ with rfl | hatop
  · rw [ENNReal.top_rpow_of_pos hq1, ENNReal.top_rpow_of_pos hq0, ENNReal.top_mul_top]
  · conv_lhs => arg 1; rw [← ENNReal.rpow_one a]
    rw [← ENNReal.rpow_add 1 (q - 1) ha0 hatop, add_sub_cancel]

private lemma ennreal_rpow_sub_one_mul_eq {q : ℝ} (hq : 1 < q) (a : ℝ≥0∞) :
    a ^ (q - 1) * a = a ^ q := by
  rw [mul_comm, ennreal_mul_rpow_sub_one_eq hq]

private lemma ennreal_young_mul_rpow_sub_one {q : ℝ} (hq : 1 < q) (t s : ℝ≥0∞) :
    ENNReal.ofReal q * (t * s ^ (q - 1)) ≤ t ^ q + ENNReal.ofReal (q - 1) * s ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let w₁ : ℝ≥0 := ⟨q⁻¹, inv_nonneg.mpr hq0.le⟩
  let w₂ : ℝ≥0 := ⟨1 - q⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le)⟩
  have hgm := ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂ (t ^ q) (s ^ q)
    (Subtype.ext (add_sub_cancel q⁻¹ 1))
  have hlhs : (t ^ q) ^ (w₁ : ℝ) * (s ^ q) ^ (w₂ : ℝ) = t * s ^ (q - 1) := by
    change (t ^ q) ^ q⁻¹ * (s ^ q) ^ (1 - q⁻¹) = _
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
      mul_sub, mul_one, mul_inv_cancel₀ hq0.ne']
  rw [hlhs] at hgm
  have hw₁ : (w₁ : ℝ≥0∞) = ENNReal.ofReal q⁻¹ :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hq0.le)).symm
  have hw₂ : (w₂ : ℝ≥0∞) = ENNReal.ofReal (1 - q⁻¹) :=
    (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le))).symm
  refine (mul_le_mul_right hgm _).trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, hw₁, hw₂, ← ENNReal.ofReal_mul hq0.le,
    mul_inv_cancel₀ hq0.ne', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hq0.le,
    mul_sub, mul_one, mul_inv_cancel₀ hq0.ne']

private lemma hellingerIntegral_eq_ofReal_exp_of_renyiDiv_ne_top {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q : ℝ} (hq : 1 < q) (hfin : renyiDiv (ENNReal.ofReal q) P Q ≠ ∞) :
    hellingerIntegral q P Q =
      ENNReal.ofReal (Real.exp ((q - 1) * (renyiDiv (ENNReal.ofReal q) P Q).toReal)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hα1 : ENNReal.ofReal q ≠ 1 := by
    intro h
    have hq1 : q = 1 := by
      have := congrArg ENNReal.toReal h
      simpa [ENNReal.toReal_ofReal hq0.le] using this
    exact hq.ne' hq1
  have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hα0 hα1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq0.le] at hexp
  have hcoe : (renyiDiv (ENNReal.ofReal q) P Q : EReal) =
      ((renyiDiv (ENNReal.ofReal q) P Q).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [← hexp, hcoe, ← EReal.coe_mul, EReal.exp_coe]

private lemma hellingerIntegral_le_ofReal_exp_of_renyiDiv_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q c : ℝ} (hq : 1 < q) (hc : 0 ≤ c)
    (hle : renyiDiv (ENNReal.ofReal q) P Q ≤ ENNReal.ofReal c) :
    hellingerIntegral q P Q ≤ ENNReal.ofReal (Real.exp ((q - 1) * c)) := by
  have hfin : renyiDiv (ENNReal.ofReal q) P Q ≠ ∞ :=
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  rw [hellingerIntegral_eq_ofReal_exp_of_renyiDiv_ne_top hq hfin]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have htr : (renyiDiv (ENNReal.ofReal q) P Q).toReal ≤ c := by
    simpa [ENNReal.toReal_ofReal hc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact mul_le_mul_of_nonneg_left htr (sub_pos.mpr hq).le

private lemma ac_of_renyiDiv_ofReal_lt_top {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q : ℝ} (hq : 1 < q) (hfin : renyiDiv (ENNReal.ofReal q) P Q ≠ ∞) : P ≪ Q := by
  by_contra hnot
  have hH : hellingerIntegral q P Q = ∞ := hellingerIntegral_of_one_lt_of_not_ac hq hnot
  rw [hellingerIntegral_eq_ofReal_exp_of_renyiDiv_ne_top hq hfin] at hH
  exact ENNReal.ofReal_ne_top hH

private lemma absolutelyContinuous_compProd_of_forall {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {P Q : Measure X}
    [SFinite P] [SFinite Q] {κ₁ κ₂ : Kernel X Y} [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    (hPQ : P ≪ Q) (hκ : ∀ x, κ₁ x ≪ κ₂ x) : P ⊗ₘ κ₁ ≪ Q ⊗ₘ κ₂ := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hQ ↦ ?_
  rw [Measure.compProd_apply hE] at hQ ⊢
  have hmeas2 : Measurable fun x ↦ κ₂ x (Prod.mk x ⁻¹' E) :=
    Kernel.measurable_kernel_prodMk_left hE
  have hzeroQ : ∀ᵐ x ∂Q, κ₂ x (Prod.mk x ⁻¹' E) = 0 :=
    (lintegral_eq_zero_iff hmeas2).mp hQ
  have hzeroP : ∀ᵐ x ∂P, κ₁ x (Prod.mk x ⁻¹' E) = 0 := by
    filter_upwards [hPQ.ae_le hzeroQ] with x hx
    exact hκ x hx
  exact (lintegral_congr_ae hzeroP).trans lintegral_zero

private lemma lintegral_compProd_rnDeriv_left {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q)
    (κ : Kernel X Y) [IsMarkovKernel κ] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(P ⊗ₘ κ) = ∫⁻ p, P.rnDeriv Q p.1 * f p ∂(Q ⊗ₘ κ) := by
  have hmeas_inner : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂κ x :=
    hf.lintegral_kernel_prod_right'
  have hmeas_prod : Measurable fun p : X × Y ↦ P.rnDeriv Q p.1 * f p :=
    ((Measure.measurable_rnDeriv P Q).comp measurable_fst).mul hf
  rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hmeas_prod]
  rw [← lintegral_rnDeriv_mul hPQ hmeas_inner.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hmx : Measurable fun y ↦ f (x, y) := hf.comp measurable_prodMk_left
  exact (lintegral_const_mul (P.rnDeriv Q x) hmx).symm

private lemma hellingerIntegral_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {q : ℝ} (hq : 1 < q) {C : ℝ≥0∞} (hC : C ≠ ∞) (hPQ : P ≪ Q)
    (hκ : ∀ x, hellingerIntegral q (κ₁ x) (κ₂ x) ≤ C) :
    hellingerIntegral q (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ hellingerIntegral q P Q * C := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hκ_ac : ∀ x, κ₁ x ≪ κ₂ x := fun x ↦ by
    by_contra hnot
    have hinf : hellingerIntegral q (κ₁ x) (κ₂ x) = ∞ :=
      hellingerIntegral_of_one_lt_of_not_ac hq hnot
    exact hC (top_unique (hinf ▸ hκ x))
  have h_ac_right : P ⊗ₘ κ₁ ≪ P ⊗ₘ κ₂ :=
    absolutelyContinuous_compProd_of_forall Measure.AbsolutelyContinuous.rfl hκ_ac
  have h_ac_both : P ⊗ₘ κ₁ ≪ Q ⊗ₘ κ₂ :=
    absolutelyContinuous_compProd_of_forall hPQ hκ_ac
  let r : X → ℝ≥0∞ := P.rnDeriv Q
  let f : X × Y → ℝ≥0∞ := (P ⊗ₘ κ₁).rnDeriv (P ⊗ₘ κ₂)
  have hmr : Measurable r := Measure.measurable_rnDeriv P Q
  have hmf : Measurable f := Measure.measurable_rnDeriv (P ⊗ₘ κ₁) (P ⊗ₘ κ₂)
  let A : ℕ → Set X := fun m ↦ {x | r x ≤ m}
  let B : ℕ → Set (X × Y) := fun n ↦ {p | f p ≤ n}
  have hA : ∀ m, MeasurableSet (A m) := fun m ↦ measurableSet_le hmr measurable_const
  have hB : ∀ n, MeasurableSet (B n) := fun n ↦ measurableSet_le hmf measurable_const
  let a : ℕ → X → ℝ≥0∞ := fun m x ↦ (A m).indicator (fun x ↦ r x ^ (q - 1)) x
  let g : ℕ → X × Y → ℝ≥0∞ := fun n p ↦ (B n).indicator f p
  have hma : ∀ m, Measurable (a m) := fun m ↦ (hmr.pow_const (q - 1)).indicator (hA m)
  have hmg : ∀ n, Measurable (g n) := fun n ↦ hmf.indicator (hB n)
  have hstep : ∀ m n : ℕ,
      ∫⁻ p, a m p.1 * g n p ^ q ∂(P ⊗ₘ κ₂) ≤
        (∫⁻ x, a m x ∂P) * C := fun m n ↦ by
    let I : ℝ≥0∞ := ∫⁻ p, a m p.1 * g n p ^ q ∂(P ⊗ₘ κ₂)
    let J : ℝ≥0∞ := ∫⁻ x, a m x ∂P
    have hI_ne_top : I ≠ ∞ := by
      have hbd : I ≤ ∫⁻ _ : X × Y, (m : ℝ≥0∞) ^ (q - 1) * (n : ℝ≥0∞) ^ q ∂(P ⊗ₘ κ₂) := by
        refine lintegral_mono fun p ↦ mul_le_mul' ?_ ?_
        · by_cases hp : p.1 ∈ A m
          · rw [show a m p.1 = r p.1 ^ (q - 1) from indicator_of_mem hp _]
            exact ENNReal.rpow_le_rpow hp hq1.le
          · rw [show a m p.1 = 0 from indicator_of_notMem hp _]; exact zero_le
        · by_cases hp : p ∈ B n
          · rw [show g n p = f p from indicator_of_mem hp _]
            exact ENNReal.rpow_le_rpow hp hq0.le
          · rw [show g n p = 0 from indicator_of_notMem hp _, ENNReal.zero_rpow_of_pos hq0]
            exact zero_le
      have htop : ∫⁻ _ : X × Y, (m : ℝ≥0∞) ^ (q - 1) * (n : ℝ≥0∞) ^ q ∂(P ⊗ₘ κ₂) < ∞ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq1.le (ENNReal.natCast_ne_top m))
          (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.natCast_ne_top n))
      exact (lt_of_le_of_lt hbd htop).ne
    have hg_eq : ∀ p : X × Y, g n p ^ (q - 1) * f p = g n p ^ q := fun p ↦ by
      by_cases hp : p ∈ B n
      · simp only [g, indicator_of_mem hp, ennreal_rpow_sub_one_mul_eq hq]
      · simp only [g, indicator_of_notMem hp, ENNReal.zero_rpow_of_pos hq1,
          ENNReal.zero_rpow_of_pos hq0, zero_mul]
    have hmeas_ag : Measurable fun p : X × Y ↦ a m p.1 * g n p ^ (q - 1) :=
      ((hma m).comp measurable_fst).mul ((hmg n).pow_const (q - 1))
    have hmeas_agq : Measurable fun p : X × Y ↦ a m p.1 * g n p ^ q :=
      ((hma m).comp measurable_fst).mul ((hmg n).pow_const q)
    have hI_eq_lhs : ∫⁻ x, a m x * (∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x) ∂P = I := by
      calc ∫⁻ x, a m x * (∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x) ∂P
          = ∫⁻ x, ∫⁻ y, a m x * g n (x, y) ^ (q - 1) ∂κ₁ x ∂P := by
            refine lintegral_congr fun x ↦ ?_
            have hmx : Measurable fun y ↦ g n (x, y) ^ (q - 1) :=
              ((hmg n).pow_const (q - 1)).comp measurable_prodMk_left
            exact (lintegral_const_mul (a m x) hmx).symm
        _ = ∫⁻ p, a m p.1 * g n p ^ (q - 1) ∂(P ⊗ₘ κ₁) :=
            (Measure.lintegral_compProd hmeas_ag).symm
        _ = ∫⁻ p, f p * (a m p.1 * g n p ^ (q - 1)) ∂(P ⊗ₘ κ₂) :=
            (lintegral_rnDeriv_mul h_ac_right hmeas_ag.aemeasurable).symm
        _ = I := by
            refine lintegral_congr fun p ↦ ?_
            calc f p * (a m p.1 * g n p ^ (q - 1))
                = a m p.1 * (g n p ^ (q - 1) * f p) := by ring
              _ = a m p.1 * g n p ^ q := by rw [hg_eq]
    have hinner : ∀ x : X,
        ENNReal.ofReal q * (∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x) ≤
          C + ENNReal.ofReal (q - 1) * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x := fun x ↦ by
      have hm_y : Measurable fun y ↦ g n (x, y) ^ (q - 1) :=
        ((hmg n).pow_const (q - 1)).comp measurable_prodMk_left
      have hm_yq : Measurable fun y ↦ g n (x, y) ^ q :=
        ((hmg n).pow_const q).comp measurable_prodMk_left
      have hm_rk : Measurable fun y ↦ (κ₁ x).rnDeriv (κ₂ x) y :=
        Measure.measurable_rnDeriv (κ₁ x) (κ₂ x)
      have hm_prod : Measurable fun y ↦ (κ₁ x).rnDeriv (κ₂ x) y * g n (x, y) ^ (q - 1) :=
        hm_rk.mul hm_y
      rw [← lintegral_rnDeriv_mul (hκ_ac x) hm_y.aemeasurable,
        ← lintegral_const_mul (ENNReal.ofReal q) hm_prod]
      calc ∫⁻ y, ENNReal.ofReal q * ((κ₁ x).rnDeriv (κ₂ x) y * g n (x, y) ^ (q - 1)) ∂κ₂ x
          ≤ ∫⁻ y, ((κ₁ x).rnDeriv (κ₂ x) y ^ q +
              ENNReal.ofReal (q - 1) * g n (x, y) ^ q) ∂κ₂ x :=
            lintegral_mono fun y ↦ ennreal_young_mul_rpow_sub_one hq _ _
        _ = (∫⁻ y, (κ₁ x).rnDeriv (κ₂ x) y ^ q ∂κ₂ x) +
              ENNReal.ofReal (q - 1) * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x := by
            rw [lintegral_add_left (hm_rk.pow_const q), lintegral_const_mul _ hm_yq]
        _ = hellingerIntegral q (κ₁ x) (κ₂ x) +
              ENNReal.ofReal (q - 1) * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x := by
            rw [hellingerIntegral_of_one_lt_of_ac hq (hκ_ac x)]
        _ ≤ C + ENNReal.ofReal (q - 1) * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x :=
            add_le_add_left (hκ x) _
    have hkey : ENNReal.ofReal q * I ≤ J * C + ENNReal.ofReal (q - 1) * I := by
      have hm_inner1 : Measurable fun x ↦ ∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x :=
        ((hmg n).pow_const (q - 1)).lintegral_kernel_prod_right'
      have hm_inner2 : Measurable fun x ↦ ∫⁻ y, g n (x, y) ^ q ∂κ₂ x :=
        ((hmg n).pow_const q).lintegral_kernel_prod_right'
      have hm_am1 : Measurable fun x ↦ a m x * ∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x :=
        (hma m).mul hm_inner1
      have hm_am2 : Measurable fun x ↦ a m x * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x :=
        (hma m).mul hm_inner2
      have hm_amC : Measurable fun x ↦ a m x * C := (hma m).mul measurable_const
      calc ENNReal.ofReal q * I
          = ENNReal.ofReal q * ∫⁻ x, a m x * (∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x) ∂P := by
            rw [hI_eq_lhs]
        _ = ∫⁻ x, a m x * (ENNReal.ofReal q * ∫⁻ y, g n (x, y) ^ (q - 1) ∂κ₁ x) ∂P := by
            rw [← lintegral_const_mul (ENNReal.ofReal q) hm_am1]
            refine lintegral_congr fun x ↦ by ring
        _ ≤ ∫⁻ x, a m x * (C + ENNReal.ofReal (q - 1) * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x) ∂P :=
            lintegral_mono fun x ↦ mul_le_mul_right (hinner x) _
        _ = ∫⁻ x, (a m x * C + ENNReal.ofReal (q - 1) *
              (a m x * ∫⁻ y, g n (x, y) ^ q ∂κ₂ x)) ∂P := by
            refine lintegral_congr fun x ↦ by ring
        _ = (∫⁻ x, a m x * C ∂P) +
              ENNReal.ofReal (q - 1) * ∫⁻ x, a m x * (∫⁻ y, g n (x, y) ^ q ∂κ₂ x) ∂P := by
            rw [lintegral_add_left hm_amC, lintegral_const_mul (ENNReal.ofReal (q - 1)) hm_am2]
        _ = J * C + ENNReal.ofReal (q - 1) * I := by
            rw [lintegral_mul_const _ (hma m)]
            congr 2
            calc ∫⁻ x, a m x * (∫⁻ y, g n (x, y) ^ q ∂κ₂ x) ∂P
                = ∫⁻ x, ∫⁻ y, a m x * g n (x, y) ^ q ∂κ₂ x ∂P := by
                  refine lintegral_congr fun x ↦ ?_
                  have hmx : Measurable fun y ↦ g n (x, y) ^ q :=
                    ((hmg n).pow_const q).comp measurable_prodMk_left
                  exact (lintegral_const_mul (a m x) hmx).symm
              _ = I := (Measure.lintegral_compProd hmeas_agq).symm
    have hsplit : ENNReal.ofReal q * I = I + ENNReal.ofReal (q - 1) * I := by
      have hq_eq : ENNReal.ofReal q = 1 + ENNReal.ofReal (q - 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hq1.le, add_sub_cancel]
      rw [hq_eq, add_mul, one_mul]
    rw [hsplit] at hkey
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_ne_top)).mp hkey
  have hJ_le : ∀ m : ℕ, ∫⁻ x, a m x ∂P ≤ hellingerIntegral q P Q := fun m ↦ by
    rw [hellingerIntegral_of_one_lt_of_ac hq hPQ, ← lintegral_rnDeriv_mul hPQ (hma m).aemeasurable]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ A m
    · rw [show a m x = r x ^ (q - 1) from indicator_of_mem hx _,
        ennreal_mul_rpow_sub_one_eq hq]
    · rw [show a m x = 0 from indicator_of_notMem hx _, mul_zero]; exact zero_le
  have hstep' : ∀ m n : ℕ,
      ∫⁻ p, a m p.1 * g n p ^ q ∂(P ⊗ₘ κ₂) ≤ hellingerIntegral q P Q * C := fun m n ↦
    (hstep m n).trans (mul_le_mul_left (hJ_le m) C)
  have hmono_g : ∀ m, Monotone fun n p ↦ a m p.1 * g n p ^ q := fun m n₁ n₂ hn p ↦
    mul_le_mul_right (ENNReal.rpow_le_rpow
      (indicator_le_indicator_of_subset
        (fun z hz ↦ le_trans (show f z ≤ n₁ from hz) (Nat.cast_le.mpr hn))
        (fun _ ↦ zero_le) p) hq0.le) _
  have hsup_n : ∀ m : ℕ,
      ∫⁻ p, a m p.1 * f p ^ q ∂(P ⊗ₘ κ₂) ≤ hellingerIntegral q P Q * C := fun m ↦ by
    have hae : (fun p ↦ ⨆ n : ℕ, a m p.1 * g n p ^ q) =ᵐ[P ⊗ₘ κ₂]
        fun p ↦ a m p.1 * f p ^ q := by
      filter_upwards [Measure.rnDeriv_ne_top (P ⊗ₘ κ₁) (P ⊗ₘ κ₂)] with p hp
      have hfin_f : f p ≠ ∞ := hp
      obtain ⟨N, hN⟩ := exists_nat_gt (f p).toReal
      refine le_antisymm (iSup_le fun n ↦ mul_le_mul_right
        (ENNReal.rpow_le_rpow (indicator_le_self _ _ _) hq0.le) _) ?_
      refine le_iSup_of_le N ?_
      have hmem : p ∈ B N := by
        change f p ≤ N
        rw [← ENNReal.ofReal_toReal hfin_f, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hN.le
      simp only [g, indicator_of_mem hmem, le_rfl]
    calc ∫⁻ p, a m p.1 * f p ^ q ∂(P ⊗ₘ κ₂)
        = ∫⁻ p, ⨆ n : ℕ, a m p.1 * g n p ^ q ∂(P ⊗ₘ κ₂) := (lintegral_congr_ae hae).symm
      _ = ⨆ n : ℕ, ∫⁻ p, a m p.1 * g n p ^ q ∂(P ⊗ₘ κ₂) :=
          lintegral_iSup (fun n ↦ ((hma m).comp measurable_fst).mul ((hmg n).pow_const q))
            (hmono_g m)
      _ ≤ hellingerIntegral q P Q * C := iSup_le (hstep' m)
  have hmono_a : Monotone fun m p ↦ a m p.1 * f p ^ q := fun m₁ m₂ hm p ↦
    mul_le_mul_left (indicator_le_indicator_of_subset
      (fun z hz ↦ le_trans (show r z ≤ m₁ from hz) (Nat.cast_le.mpr hm))
      (fun _ ↦ zero_le) p.1) _
  have hae_m : (fun p ↦ ⨆ m : ℕ, a m p.1 * f p ^ q) =ᵐ[P ⊗ₘ κ₂]
      fun p ↦ r p.1 ^ (q - 1) * f p ^ q := by
    have hP_ne_top : ∀ᵐ x ∂P, r x ≠ ∞ := hPQ.ae_le (Measure.rnDeriv_ne_top P Q)
    have hprod_ne_top : ∀ᵐ p ∂(P ⊗ₘ κ₂), r p.1 ≠ ∞ :=
      Measure.ae_compProd_of_ae_fst κ₂
        (measurableSet_eq_fun hmr (measurable_const (a := ∞))).compl hP_ne_top
    filter_upwards [hprod_ne_top] with p hp
    obtain ⟨M, hM⟩ := exists_nat_gt (r p.1).toReal
    refine le_antisymm (iSup_le fun m ↦ mul_le_mul_left (indicator_le_self _ _ _) _) ?_
    refine le_iSup_of_le M ?_
    have hmem : p.1 ∈ A M := by
      change r p.1 ≤ M
      rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hM.le
    simp only [a, indicator_of_mem hmem, le_rfl]
  have hlim : ∫⁻ p, r p.1 ^ (q - 1) * f p ^ q ∂(P ⊗ₘ κ₂) ≤ hellingerIntegral q P Q * C := by
    calc ∫⁻ p, r p.1 ^ (q - 1) * f p ^ q ∂(P ⊗ₘ κ₂)
        = ∫⁻ p, ⨆ m : ℕ, a m p.1 * f p ^ q ∂(P ⊗ₘ κ₂) := (lintegral_congr_ae hae_m).symm
      _ = ⨆ m : ℕ, ∫⁻ p, a m p.1 * f p ^ q ∂(P ⊗ₘ κ₂) :=
          lintegral_iSup (fun m ↦ ((hma m).comp measurable_fst).mul (hmf.pow_const q)) hmono_a
      _ ≤ hellingerIntegral q P Q * C := iSup_le hsup_n
  rw [hellingerIntegral_of_one_lt_of_ac hq h_ac_both]
  refine (le_of_eq ?_).trans hlim
  calc ∫⁻ p, (P ⊗ₘ κ₁).rnDeriv (Q ⊗ₘ κ₂) p ^ q ∂(Q ⊗ₘ κ₂)
      = ∫⁻ p, (r p.1 * f p) ^ q ∂(Q ⊗ₘ κ₂) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_compProd h_ac_right Q] with p hp
        dsimp [r, f]; rw [hp]
    _ = ∫⁻ p, r p.1 * (r p.1 ^ (q - 1) * f p ^ q) ∂(Q ⊗ₘ κ₂) := by
        refine lintegral_congr fun p ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← mul_assoc, ennreal_mul_rpow_sub_one_eq hq]
    _ = ∫⁻ p, r p.1 ^ (q - 1) * f p ^ q ∂(P ⊗ₘ κ₂) :=
        (lintegral_compProd_rnDeriv_left hPQ κ₂
          (((hmr.comp measurable_fst).pow_const (q - 1)).mul (hmf.pow_const q))).symm

end PrivateHelpers

/-! ### Definition and basic API of zero-concentrated differential privacy -/

section BasicZCDP

variable {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- A randomized mechanism $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ satisfies
$\rho$-zero-concentrated differential privacy ($\rho$-zCDP) if for all adjacent datasets $S, S'$
and all real orders $\alpha > 1$, the Rényi divergence of order $\alpha$ satisfies
$D_\alpha(M(S) \Vert M(S')) \le \rho \alpha$. -/
def IsZCDP (ρ : ℝ) (M : (Fin n → Z) → Measure Y) : Prop :=
  ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
    ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) (M S) (M S') ≤ ENNReal.ofReal (ρ * α)

/-- Unfolding formula for `InformationTheory.IsZCDP`. -/
lemma isZCDP_def (ρ : ℝ) (M : (Fin n → Z) → Measure Y) :
    IsZCDP ρ M =
      (∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
        ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) (M S) (M S') ≤ ENNReal.ofReal (ρ * α)) := by
  rfl

/-- Characterization of `InformationTheory.IsZCDP`. -/
@[simp, grind =] lemma isZCDP_iff {ρ : ℝ} {M : (Fin n → Z) → Measure Y} :
    IsZCDP ρ M ↔
      ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
        ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) (M S) (M S') ≤ ENNReal.ofReal (ρ * α) :=
  Iff.rfl

/-- Equivalence between $\rho$-zCDP and $(\alpha, \rho \alpha)$-Rényi differential privacy across
all real orders $\alpha > 1$. -/
theorem isZCDP_iff_forall_isRenyiDP {ρ : ℝ} {M : (Fin n → Z) → Measure Y} :
    IsZCDP ρ M ↔ ∀ α : ℝ, 1 < α → IsRenyiDP (ENNReal.ofReal α) (ρ * α) M := by
  simp only [isZCDP_iff, isRenyiDP_iff]
  exact ⟨fun h α hα _ _ hAdj ↦ h hAdj α hα, fun h _ _ hAdj α hα ↦ h α hα hAdj⟩

/-- For probability mechanisms, $\rho$-zCDP reduces to checking pairs of datasets at Hamming
distance $1$. -/
theorem isZCDP_iff_hammingDistOne {ρ : ℝ} {M : (Fin n → Z) → Measure Y}
    [∀ S, IsProbabilityMeasure (M S)] :
    IsZCDP ρ M ↔
      ∀ ⦃S S' : Fin n → Z⦄, HammingDistOne S S' →
        ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) (M S) (M S') ≤ ENNReal.ofReal (ρ * α) := by
  refine ⟨fun h _ _ hH α hα ↦ (isZCDP_iff.mp h) hH.adjacentDatasets α hα, fun h ↦ ?_⟩
  refine isZCDP_iff.mpr fun S S' hAdj α hα ↦ ?_
  rcases hAdj.eq_or_hammingDistOne with rfl | hH
  · simp [renyiDiv_self]
  · exact h hH α hα

/-- Monotonicity of `InformationTheory.IsZCDP` in the privacy parameter $\rho$. -/
lemma IsZCDP.mono {ρ₁ ρ₂ : ℝ} {M : (Fin n → Z) → Measure Y}
    (h : IsZCDP ρ₁ M) (hρ : ρ₁ ≤ ρ₂) : IsZCDP ρ₂ M :=
  isZCDP_iff.mpr fun _ _ hAdj α hα ↦
    ((isZCDP_iff.mp h) hAdj α hα).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ (zero_lt_one.trans hα).le))

/-- Pointwise Rényi-divergence bound extracted from `InformationTheory.IsZCDP`. -/
lemma IsZCDP.renyiDiv_le {ρ : ℝ} {M : (Fin n → Z) → Measure Y}
    (h : IsZCDP ρ M) {S S' : Fin n → Z} (hAdj : AdjacentDatasets S S')
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (M S) (M S') ≤ ENNReal.ofReal (ρ * α) :=
  (isZCDP_iff.mp h) hAdj α hα

/-- Every dataset-independent probability mechanism satisfies $\rho$-zCDP. -/
lemma isZCDP_const (ρ : ℝ) (P : Measure Y) [IsProbabilityMeasure P] :
    IsZCDP ρ (fun (_ : Fin n → Z) ↦ P) :=
  isZCDP_iff.mpr fun _ _ _ _ _ ↦ by simp [renyiDiv_self]

/-- **Deterministic post-processing invariance for zCDP**: pushing a $\rho$-zCDP probability
mechanism forward along any measurable map preserves $\rho$-zCDP. -/
theorem IsZCDP.map {Y' : Type*} [MeasurableSpace Y'] {ρ : ℝ} {M : (Fin n → Z) → Measure Y}
    [∀ S, IsProbabilityMeasure (M S)] (h : IsZCDP ρ M) {g : Y → Y'} (hg : Measurable g) :
    IsZCDP ρ (fun S ↦ (M S).map g) :=
  isZCDP_iff.mpr fun _ _ hAdj α hα ↦
    (renyiDiv_map_le (ENNReal.ofReal α) hg).trans (h.renyiDiv_le hAdj hα)

/-- **Randomized post-processing invariance for zCDP**: composing a $\rho$-zCDP probability
mechanism with any Markov kernel preserves $\rho$-zCDP. -/
theorem IsZCDP.comp_kernel {Y' : Type*} [MeasurableSpace Y'] {ρ : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsZCDP ρ M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsZCDP ρ (fun S ↦ κ ∘ₘ M S) :=
  isZCDP_iff.mpr fun _ _ hAdj α hα ↦
    (renyiDiv_comp_right_le (ENNReal.ofReal α) κ).trans (h.renyiDiv_le hAdj hα)

/-- **Conversion from $\mu$-GDP to $\frac{1}{2}\mu^2$-zCDP**: every $\mu$-GDP probability
mechanism ($\mu \ge 0$) satisfies $(\mu^2 / 2)$-zCDP. -/
theorem IsGDP.isZCDP {μ : ℝ} (hμ : 0 ≤ μ) {M : (Fin n → Z) → Measure Y}
    [∀ S, IsProbabilityMeasure (M S)] (h : IsGDP μ M) : IsZCDP (μ ^ 2 / 2) M := by
  refine isZCDP_iff_forall_isRenyiDP.mpr fun α hα ↦ ?_
  have hRDP := h.isRenyiDP hμ hα
  have hparam : 1 / 2 * μ ^ 2 * α = μ ^ 2 / 2 * α := by ring
  rwa [hparam] at hRDP

end BasicZCDP

/-! ### Conversion from zCDP to approximate differential privacy -/

section ApproxDPConversion

/-- **One-sided zCDP-to-$(\varepsilon, \delta)$ tail bound**: if probability measures $P, Q$
satisfy $D_\alpha(P \Vert Q) \le \rho \alpha$ for all $\alpha > 1$ ($\rho \ge 0$), then for every
$\delta > 0$ and measurable event $E$,
$P(E) \le \exp(\rho + 2 \sqrt{\rho \log(1 / \delta)}) Q(E) + \delta$. -/
theorem measureReal_le_exp_mul_add_of_forall_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hPQ : ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal (ρ * α))
    {E : Set Y} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) * Q.real E + δ := by
  set ε : ℝ := ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))
  by_cases hδ1 : 1 ≤ δ
  · have hP1 : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    have hQnn : 0 ≤ Real.exp ε * Q.real E := mul_nonneg (Real.exp_pos ε).le measureReal_nonneg
    linarith
  push Not at hδ1
  rcases hρ.eq_or_lt with rfl | hρpos
  · have h2 : renyiDiv (ENNReal.ofReal 2) P Q = 0 :=
      le_antisymm (by simpa using hPQ 2 (by norm_num)) zero_le
    have hPeqQ : P = Q :=
      (renyiDiv_eq_zero_iff (α := ENNReal.ofReal 2) (by norm_num)).mp h2
    subst hPeqQ
    have hε0 : ε = 0 := by simp [ε]
    rw [hε0, Real.exp_zero, one_mul]
    linarith
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ hδ1)
  let t : ℝ := Real.sqrt (Real.log (1 / δ) / ρ)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hlog hρpos)
  have ht_sq : t ^ 2 = Real.log (1 / δ) / ρ := Real.sq_sqrt (div_pos hlog hρpos).le
  have hρt : ρ * t = Real.sqrt (ρ * Real.log (1 / δ)) := by
    have h1 : ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρpos.le).symm
    conv_lhs => rw [h1]
    rw [← Real.sqrt_mul (sq_nonneg ρ)]
    congr 1
    field_simp [hρpos.ne']
  let α : ℝ := 1 + t
  have hα : 1 < α := lt_add_of_pos_right 1 ht
  have hα_sub : α - 1 = t := add_sub_cancel_left 1 t
  have hH_le : hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * (ρ * α))) :=
    hellingerIntegral_le_ofReal_exp_of_renyiDiv_le hα
      (mul_nonneg hρpos.le (zero_lt_one.trans hα).le) (hPQ α hα)
  have hPQ_ac : P ≪ Q :=
    ac_of_renyiDiv_ofReal_lt_top hα (lt_of_le_of_lt (hPQ α hα) ENNReal.ofReal_lt_top).ne
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  let A : Set Y := E ∩ {y | P.rnDeriv Q y ≤ c}
  let B : Set Y := E ∩ {y | c < P.rnDeriv Q y}
  have hA : MeasurableSet A := hE.inter (measurableSet_le (Measure.measurable_rnDeriv P Q)
    measurable_const)
  have hB : MeasurableSet B := hE.inter (measurableSet_lt measurable_const
    (Measure.measurable_rnDeriv P Q))
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (show P.rnDeriv Q _ ≤ c from h1.2) (show c < P.rnDeriv Q _ from h2.2)
  have hunion : A ∪ B = E := by
    ext y
    simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases le_or_gt (P.rnDeriv Q y) c with hle | hlt
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr ⟨hy, hlt⟩
  have hPA : P A ≤ c * Q E := by
    calc P A = ∫⁻ y in A, P.rnDeriv Q y ∂Q :=
          (Measure.setLIntegral_rnDeriv hPQ_ac A).symm
      _ ≤ ∫⁻ _ in A, c ∂Q := setLIntegral_mono' hA fun _ hy ↦ hy.2
      _ = c * Q A := by rw [setLIntegral_const]
      _ ≤ c * Q E := mul_le_mul_right (measure_mono inter_subset_left) c
  have hct_eq : c ^ (α - 1) = ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
    rw [show c = ENNReal.ofReal (Real.exp ε) from rfl,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul, mul_comm ε]
  have hPB_mul : c ^ (α - 1) * P B ≤ ENNReal.ofReal (Real.exp ((α - 1) * (ρ * α))) := by
    calc c ^ (α - 1) * P B
        = c ^ (α - 1) * ∫⁻ y in B, P.rnDeriv Q y ∂Q := by
          rw [Measure.setLIntegral_rnDeriv hPQ_ac B]
      _ = ∫⁻ y in B, c ^ (α - 1) * P.rnDeriv Q y ∂Q :=
          (lintegral_const_mul _ (Measure.measurable_rnDeriv P Q)).symm
      _ ≤ ∫⁻ y in B, P.rnDeriv Q y ^ α ∂Q := by
          refine setLIntegral_mono' hB fun y hy ↦ ?_
          have hpow : c ^ (α - 1) ≤ P.rnDeriv Q y ^ (α - 1) :=
            ENNReal.rpow_le_rpow (le_of_lt hy.2) (sub_pos.mpr hα).le
          exact (mul_le_mul_left hpow _).trans_eq (ennreal_rpow_sub_one_mul_eq hα _)
      _ ≤ ∫⁻ y, P.rnDeriv Q y ^ α ∂Q := setLIntegral_le_lintegral B _
      _ = hellingerIntegral α P Q := (hellingerIntegral_of_one_lt_of_ac hα hPQ_ac).symm
      _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * (ρ * α))) := hH_le
  have hPB : P B ≤ ENNReal.ofReal δ := by
    have hct_pos : c ^ (α - 1) ≠ 0 := by
      rw [hct_eq]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hct_top : c ^ (α - 1) ≠ ∞ := by rw [hct_eq]; exact ENNReal.ofReal_ne_top
    have hinv : (c ^ (α - 1))⁻¹ = ENNReal.ofReal (Real.exp (-((α - 1) * ε))) := by
      rw [hct_eq, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
    have hexp_δ : Real.exp (-((α - 1) * ε)) * Real.exp ((α - 1) * (ρ * α)) = δ := by
      rw [← Real.exp_add]
      have harg : -((α - 1) * ε) + (α - 1) * (ρ * α) = Real.log δ := by
        have h1 : -((α - 1) * ε) + (α - 1) * (ρ * α) = -(ρ * t ^ 2) := by
          rw [hα_sub]
          dsimp only [ε, α]
          rw [← hρt]
          ring
        rw [h1, ht_sq, mul_div_cancel₀ _ hρpos.ne', one_div, Real.log_inv, neg_neg]
      rw [harg, Real.exp_log hδ]
    calc P B = (c ^ (α - 1))⁻¹ * (c ^ (α - 1) * P B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hct_pos hct_top, one_mul]
      _ ≤ (c ^ (α - 1))⁻¹ * ENNReal.ofReal (Real.exp ((α - 1) * (ρ * α))) :=
          mul_le_mul_right hPB_mul _
      _ = ENNReal.ofReal δ := by
          rw [hinv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp_δ]
  have hPE : P E ≤ c * Q E + ENNReal.ofReal δ := by
    conv_lhs => rw [← hunion]
    rw [measure_union hdisj hB]
    exact add_le_add hPA hPB
  have hRHS_ne_top : c * Q E + ENNReal.ofReal δ ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E), ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hRHS_ne_top hPE
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal hδ.le] at htoReal
  exact htoReal

/-- **Distribution-level zCDP-to-approximate-indistinguishability conversion**: if probability
measures $P, Q$ satisfy $D_\alpha(P \Vert Q) \le \rho \alpha$ and
$D_\alpha(Q \Vert P) \le \rho \alpha$ for all $\alpha > 1$ ($\rho \ge 0$), then for every
$\delta > 0$, $P$ and $Q$ are $(\rho + 2 \sqrt{\rho \log(1 / \delta)}, \delta)$-indistinguishable.
-/
theorem isApproxIndistinguishable_of_forall_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hPQ : ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal (ρ * α))
    (hQP : ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) Q P ≤ ENNReal.ofReal (ρ * α)) :
    IsApproxIndistinguishable (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ P Q := by
  refine (isApproxIndistinguishable_iff_forall _ _ P Q).mpr fun E hE ↦
    (approxIndistinguishableReal_iff _ _ _ _).mpr
      ⟨measureReal_le_exp_mul_add_of_forall_renyiDiv_le hρ hδ hPQ hE,
        measureReal_le_exp_mul_add_of_forall_renyiDiv_le hρ hδ hQP hE⟩

/-- **Conversion from $\rho$-zCDP to $(\varepsilon, \delta)$-DP** (Bun–Steinke, Prop. 1.3):
every $\rho$-zCDP probability mechanism ($\rho \ge 0$) is
$(\rho + 2 \sqrt{\rho \log(1 / \delta)}, \delta)$-differentially private for all $\delta > 0$. -/
theorem IsZCDP.isDifferentiallyPrivate_of_pos {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hM : IsZCDP ρ M) :
    IsDifferentiallyPrivate M (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ :=
  (isDifferentiallyPrivate_iff _ _ _).mpr fun _ _ hAdj ↦
    isApproxIndistinguishable_of_forall_renyiDiv_le hρ hδ
      (fun _ hα ↦ hM.renyiDiv_le hAdj hα) (fun _ hα ↦ hM.renyiDiv_le hAdj.symm hα)

/-- **Standard quadratic-regime $(\varepsilon, \delta)$-DP corollary**: if
$0 \le \varepsilon \le \sqrt{\log(1 / \delta)}$ ($\delta > 0$) and $M$ is
$(\varepsilon^2 / 2)$-zCDP, then $M$ is
$(2 \varepsilon \sqrt{\log(1 / \delta)}, \delta)$-differentially private. -/
theorem IsZCDP.isDifferentiallyPrivate_of_half_sq {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hbound : ε ≤ Real.sqrt (Real.log (1 / δ)))
    (hM : IsZCDP (ε ^ 2 / 2) M) :
    IsDifferentiallyPrivate M (2 * ε * Real.sqrt (Real.log (1 / δ))) δ := by
  rcases eq_or_lt_of_le hε with rfl | hεpos
  · simpa using hM.isDifferentiallyPrivate_of_pos (by positivity) hδ
  have hbase := hM.isDifferentiallyPrivate_of_pos (by positivity) hδ
  refine hbase.mono ?_ le_rfl
  set L : ℝ := Real.sqrt (Real.log (1 / δ))
  have hL_pos : 0 < L := lt_of_lt_of_le hεpos hbound
  have hlog_pos : 0 < Real.log (1 / δ) := by
    by_contra hle
    push Not at hle
    have : L = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hL_sq : L ^ 2 = Real.log (1 / δ) := Real.sq_sqrt hlog_pos.le
  have hsqrt_eq : Real.sqrt (ε ^ 2 / 2 * Real.log (1 / δ)) = ε * L / Real.sqrt 2 := by
    rw [← hL_sq, show ε ^ 2 / 2 * L ^ 2 = (ε * L) ^ 2 / 2 by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos hεpos hL_pos).le]
  have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have h2 : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] using Real.sqrt_le_sqrt h2
  have h2_div : 2 * (ε * L / Real.sqrt 2) = Real.sqrt 2 * (ε * L) := by
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2pos.ne']
    linarith [mul_comm (Real.sqrt 2 * Real.sqrt 2) (ε * L),
      show Real.sqrt 2 * (ε * L) * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * (ε * L) by ring,
      hsq]
  rw [hsqrt_eq, h2_div]
  have hε_sq : ε ^ 2 / 2 ≤ (1 / 2) * (ε * L) := by nlinarith
  have hmul : Real.sqrt 2 * (ε * L) ≤ (3 / 2) * (ε * L) :=
    mul_le_mul_of_nonneg_right hsq2_le (mul_pos hεpos hL_pos).le
  linarith

end ApproxDPConversion

/-! ### Gaussian mechanism for zero-concentrated differential privacy -/

section GaussianMechanism

/-- **Scalar Gaussian mechanism for zCDP**: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has
global sensitivity at most $\Delta$ and $\sigma > 0$, then
$S \mapsto \mathcal{N}(q(S), \sigma^2)$ satisfies $(\Delta^2 / (2 \sigma^2))$-zCDP. -/
theorem isZCDP_gaussianScalar {Z : Type*} {n : ℕ} {q : (Fin n → Z) → ℝ}
    {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → |q S - q S'| ≤ Δ) :
    IsZCDP (Δ ^ 2 / (2 * σ ^ 2))
      (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  refine isZCDP_iff.mpr fun S S' hAdj α hα ↦ ?_
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [renyiDiv_gaussianReal_same_var (q S) (q S') hv hα0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (q S - q S') ^ 2 ≤ Δ ^ 2 := by
    have habs : |q S - q S'| ≤ Δ := hq S S' hAdj
    have hΔ : 0 ≤ Δ := (abs_nonneg _).trans habs
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hden : 0 < 2 * σ ^ 2 := by positivity
  calc α * (q S - q S') ^ 2 / (2 * (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))
      = (q S - q S') ^ 2 / (2 * σ ^ 2) * α := by ring
    _ ≤ Δ ^ 2 / (2 * σ ^ 2) * α :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq hden.le) hα0.le

/-- **Variance-calibrated scalar Gaussian mechanism for zCDP**: if $\rho > 0$, $\sigma > 0$, and
$\Delta^2 / (2 \rho) \le \sigma^2$, then $S \mapsto \mathcal{N}(q(S), \sigma^2)$ satisfies
$\rho$-zCDP. -/
theorem isZCDP_gaussianScalar_of_le {Z : Type*} {n : ℕ} {q : (Fin n → Z) → ℝ}
    {Δ σ ρ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hcal : Δ ^ 2 / (2 * ρ) ≤ σ ^ 2)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → |q S - q S'| ≤ Δ) :
    IsZCDP ρ (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  refine (isZCDP_gaussianScalar hσ hq).mono ?_
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hmul : Δ ^ 2 ≤ σ ^ 2 * (2 * ρ) := (div_le_iff₀ (by positivity)).mp hcal
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- **Isotropic Euclidean Gaussian mechanism for zCDP**: if
$q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has
$\ell_2$-sensitivity at most $\Delta$ and $\sigma > 0$, then
$S \mapsto \mathcal{N}(q(S), \sigma^2 I)$ satisfies $(\Delta^2 / (2 \sigma^2))$-zCDP. -/
theorem isZCDP_gaussianEuclidean {Z ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ) :
    IsZCDP (Δ ^ 2 / (2 * σ ^ 2))
      (fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  refine isZCDP_iff.mpr fun S S' hAdj α hα ↦ ?_
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [renyiDiv_multivariateGaussian_smul_one (q S) (q S') hσ.ne' hα0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖q S - q S'‖ ^ 2 ≤ Δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hq S S' hAdj) 2
  have hden : 0 < 2 * σ ^ 2 := by positivity
  calc α * ‖q S - q S'‖ ^ 2 / (2 * σ ^ 2)
      = ‖q S - q S'‖ ^ 2 / (2 * σ ^ 2) * α := by ring
    _ ≤ Δ ^ 2 / (2 * σ ^ 2) * α :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq hden.le) hα0.le

/-- **Variance-calibrated Euclidean Gaussian mechanism for zCDP**: if $\rho > 0$, $\sigma > 0$, and
$\Delta^2 / (2 \rho) \le \sigma^2$, then $S \mapsto \mathcal{N}(q(S), \sigma^2 I)$ satisfies
$\rho$-zCDP. -/
theorem isZCDP_gaussianEuclidean_of_le {Z ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ σ ρ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hcal : Δ ^ 2 / (2 * ρ) ≤ σ ^ 2)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ) :
    IsZCDP ρ (fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  refine (isZCDP_gaussianEuclidean hσ hq).mono ?_
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hmul : Δ ^ 2 ≤ σ ^ 2 * (2 * ρ) := (div_le_iff₀ (by positivity)).mp hcal
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end GaussianMechanism

/-! ### Adaptive composition for Rényi divergence and zCDP -/

section AdaptiveComposition

/-- **Supercritical Rényi divergence chain inequality for kernel composition-products**: for
probability measures $P, Q$, Markov kernels $\kappa_1, \kappa_2$, and real order $q > 1$, if
$D_q(\kappa_1(x) \Vert \kappa_2(x)) \le c_2$ for all $x$, then
$D_q(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le D_q(P \Vert Q) + c_2$. -/
theorem renyiDiv_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ₁ κ₂ : Kernel X Y} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {q : ℝ} (hq : 1 < q) {c₂ : ℝ≥0∞}
    (hκ : ∀ x : X, renyiDiv (ENNReal.ofReal q) (κ₁ x) (κ₂ x) ≤ c₂) :
    renyiDiv (ENNReal.ofReal q) (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤
      renyiDiv (ENNReal.ofReal q) P Q + c₂ := by
  set c₁ : ℝ≥0∞ := renyiDiv (ENNReal.ofReal q) P Q
  by_cases hc₁ : c₁ = ∞
  · rw [hc₁, top_add]; exact le_top
  by_cases hc₂ : c₂ = ∞
  · rw [hc₂, add_top]; exact le_top
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hPQ : P ≪ Q := ac_of_renyiDiv_ofReal_lt_top hq hc₁
  have hH_P : hellingerIntegral q P Q = ENNReal.ofReal (Real.exp ((q - 1) * c₁.toReal)) :=
    hellingerIntegral_eq_ofReal_exp_of_renyiDiv_ne_top hq hc₁
  have hH_κ : ∀ x : X,
      hellingerIntegral q (κ₁ x) (κ₂ x) ≤ ENNReal.ofReal (Real.exp ((q - 1) * c₂.toReal)) :=
    fun x ↦ hellingerIntegral_le_ofReal_exp_of_renyiDiv_le hq ENNReal.toReal_nonneg
      (by simpa [ENNReal.ofReal_toReal hc₂] using hκ x)
  have hH_comp : hellingerIntegral q (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤
      ENNReal.ofReal (Real.exp ((q - 1) * (c₁.toReal + c₂.toReal))) := by
    refine (hellingerIntegral_compProd_le hq ENNReal.ofReal_ne_top hPQ hH_κ).trans_eq ?_
    rw [hH_P, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  rw [renyiDiv_ofReal hq0 hq.ne']
  have hlog_le : ENNReal.log (hellingerIntegral q (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂)) ≤
      (((q - 1) * (c₁.toReal + c₂.toReal) : ℝ) : EReal) := by
    have hmon := ENNReal.log_monotone hH_comp
    rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hmon
  have hmul_le : (((q - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (hellingerIntegral q (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂)) ≤
      ((c₁.toReal + c₂.toReal : ℝ) : EReal) := by
    calc (((q - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral q (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂))
        ≤ (((q - 1)⁻¹ : ℝ) : EReal) * (((q - 1) * (c₁.toReal + c₂.toReal) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr (inv_nonneg.mpr hq1.le))
      _ = ((c₁.toReal + c₂.toReal : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hq1.ne', one_mul]
  calc ((((q - 1)⁻¹ : ℝ) : EReal) *
          ENNReal.log (hellingerIntegral q (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂))).toENNReal
      ≤ ((c₁.toReal + c₂.toReal : ℝ) : EReal).toENNReal := EReal.toENNReal_le_toENNReal hmul_le
    _ = ENNReal.ofReal (c₁.toReal + c₂.toReal) := EReal.real_coe_toENNReal _
    _ = c₁ + c₂ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hc₁, ENNReal.ofReal_toReal hc₂]

/-- **Two-step adaptive composition for zCDP**: if $M_1$ is $\rho_1$-zCDP and every conditional
slice $S \mapsto \kappa_S(y_1)$ is $\rho_2$-zCDP ($\rho_1, \rho_2 \ge 0$), then the joint
composition-product $S \mapsto M_1(S) \otimes \kappa_S$ is $(\rho_1 + \rho_2)$-zCDP. -/
theorem IsZCDP.compProd {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {M₁ : (Fin n → Z) → Measure Y₁} {κ : (Fin n → Z) → Kernel Y₁ Y₂}
    [∀ S, IsProbabilityMeasure (M₁ S)] [∀ S, IsMarkovKernel (κ S)]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hM₁ : IsZCDP ρ₁ M₁) (hκ : ∀ y₁ : Y₁, IsZCDP ρ₂ (fun S ↦ κ S y₁)) :
    IsZCDP (ρ₁ + ρ₂) (fun S ↦ (M₁ S) ⊗ₘ (κ S)) := by
  refine isZCDP_iff.mpr fun S S' hAdj α hα ↦ ?_
  have hα0 : 0 < α := zero_lt_one.trans hα
  calc renyiDiv (ENNReal.ofReal α) ((M₁ S) ⊗ₘ (κ S)) ((M₁ S') ⊗ₘ (κ S'))
      ≤ renyiDiv (ENNReal.ofReal α) (M₁ S) (M₁ S') + ENNReal.ofReal (ρ₂ * α) :=
        renyiDiv_compProd_le hα fun y₁ ↦ (hκ y₁).renyiDiv_le hAdj hα
    _ ≤ ENNReal.ofReal (ρ₁ * α) + ENNReal.ofReal (ρ₂ * α) :=
        add_le_add_left (hM₁.renyiDiv_le hAdj hα) _
    _ = ENNReal.ofReal ((ρ₁ + ρ₂) * α) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hρ₁ hα0.le) (mul_nonneg hρ₂ hα0.le), add_mul]

/-- **Marginal two-step adaptive composition for zCDP**: under the hypotheses of
`InformationTheory.IsZCDP.compProd`, the second-stage marginal $S \mapsto \kappa_S \circ M_1(S)$ is
$(\rho_1 + \rho_2)$-zCDP. -/
theorem IsZCDP.comp_bind {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {M₁ : (Fin n → Z) → Measure Y₁} {κ : (Fin n → Z) → Kernel Y₁ Y₂}
    [∀ S, IsProbabilityMeasure (M₁ S)] [∀ S, IsMarkovKernel (κ S)]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hM₁ : IsZCDP ρ₁ M₁) (hκ : ∀ y₁ : Y₁, IsZCDP ρ₂ (fun S ↦ κ S y₁)) :
    IsZCDP (ρ₁ + ρ₂) (fun S ↦ (κ S) ∘ₘ (M₁ S)) := by
  have hmap := (hM₁.compProd hρ₁ hρ₂ hκ).map measurable_snd
  have heq : (fun S ↦ ((M₁ S) ⊗ₘ (κ S)).map Prod.snd) = fun S ↦ (κ S) ∘ₘ (M₁ S) := by
    funext S
    rw [← Measure.snd, Measure.snd_compProd]
  rwa [heq] at hmap

/-- **$T$-step adaptive sequential composition for zCDP**: if round $t < T$ uses Markov kernels
whose conditional slices are $\rho_t$-zCDP ($\rho_t \ge 0$), then the $T$-step adaptive transcript
is $(\sum_{t < T} \rho_t)$-zCDP. -/
theorem isZCDP_adaptiveTranscriptMeasure {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} (T : ℕ)
    {step : ∀ t : ℕ, (Fin n → Z) → Kernel (Fin t → Y) Y} {ρ : ℕ → ℝ}
    (hρ : ∀ t < T, 0 ≤ ρ t)
    (hMarkov : ∀ t < T, ∀ S : Fin n → Z, IsMarkovKernel (step t S))
    (hZCDP : ∀ t < T, ∀ hist : Fin t → Y, IsZCDP (ρ t) (fun S ↦ step t S hist)) :
    IsZCDP (∑ t ∈ Finset.range T, ρ t) (adaptiveTranscriptMeasure T step) := by
  induction T with
  | zero =>
    have hconst : adaptiveTranscriptMeasure 0 step =
        fun (_ : Fin n → Z) ↦ Measure.dirac (Fin.elim0 : Fin 0 → Y) := by
      funext S
      exact adaptiveTranscriptMeasure_zero step S
    rw [Finset.sum_range_zero, hconst]
    exact isZCDP_const 0 (Measure.dirac Fin.elim0)
  | succ T ih =>
    have hProb : ∀ S : Fin n → Z, IsProbabilityMeasure (adaptiveTranscriptMeasure T step S) :=
      fun S ↦ isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt
        fun t ht ↦ hMarkov t (Nat.lt_succ_of_lt ht) S
    have hMK : ∀ S : Fin n → Z, IsMarkovKernel (step T S) :=
      fun S ↦ hMarkov T (Nat.lt_succ_self T) S
    have hprev := ih (fun t ht ↦ hρ t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hMarkov t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hZCDP t (Nat.lt_succ_of_lt ht))
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ρ t :=
      Finset.sum_nonneg fun t ht ↦ hρ t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))
    have hcomp := hprev.compProd hsum_nn (hρ T (Nat.lt_succ_self T))
      (hZCDP T (Nat.lt_succ_self T))
    have hmap := hcomp.map (measurable_snoc_uncurry T)
    rw [Finset.sum_range_succ]
    refine isZCDP_iff.mpr fun S S' hAdj α hα ↦ ?_
    simpa [adaptiveTranscriptMeasure_succ] using hmap.renyiDiv_le hAdj hα

/-- **Uniform $T$-step adaptive sequential composition for zCDP**: composing $T$ adaptive
$\rho$-zCDP rounds ($\rho \ge 0$) yields $(T \rho)$-zCDP. -/
theorem isZCDP_adaptiveTranscriptMeasure_uniform {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (T : ℕ) {step : ∀ t : ℕ, (Fin n → Z) → Kernel (Fin t → Y) Y} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hMarkov : ∀ t < T, ∀ S : Fin n → Z, IsMarkovKernel (step t S))
    (hZCDP : ∀ t < T, ∀ hist : Fin t → Y, IsZCDP ρ (fun S ↦ step t S hist)) :
    IsZCDP ((T : ℝ) * ρ) (adaptiveTranscriptMeasure T step) := by
  have hsum : (∑ _ ∈ Finset.range T, ρ) = (T : ℝ) * ρ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact hsum ▸ isZCDP_adaptiveTranscriptMeasure T (fun _ _ ↦ hρ) hMarkov hZCDP

end AdaptiveComposition

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness**: the two-dimensional isotropic unit-variance Gaussian mechanism on
binary datasets `Fin 2 → Bool` is a probability mechanism satisfying $(1 / 2)$-zCDP. -/
theorem exists_isZCDP_gaussianEuclidean :
    ∃ (q : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) (ρ σ : ℝ),
      0 < ρ ∧ 0 < σ ∧
      (∀ S, IsProbabilityMeasure (multivariateGaussian (q S)
        ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ∧
      IsZCDP ρ (fun S ↦ multivariateGaussian (q S)
        ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let q : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun S ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0
  refine ⟨q, 1 / 2, 1, by norm_num, by norm_num, fun _ ↦ inferInstance, ?_⟩
  have h1 : (1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
  rw [← h1]
  refine isZCDP_gaussianEuclidean (Δ := 1) (σ := 1) (by norm_num) fun S S' hAdj ↦ ?_
  rcases (adjacentDatasets_iff S S').mp hAdj with ⟨i₀, hEq⟩
  have hsq : ‖q S - q S'‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fin.sum_univ_two]
    fin_cases i₀
    · have h1eq : S 1 = S' 1 := hEq 1 (by decide)
      simp only [q, PiLp.sub_apply, h1eq, sub_self, Real.norm_eq_abs, abs_zero,
        sq, zero_mul, add_zero]
      cases S 0 <;> cases S' 0 <;> norm_num
    · have h0eq : S 0 = S' 0 := hEq 0 (by decide)
      simp only [q, PiLp.sub_apply, h0eq, sub_self, Real.norm_eq_abs, abs_zero,
        sq, zero_mul, zero_add]
      cases S 1 <;> cases S' 1 <;> norm_num
  nlinarith [norm_nonneg (q S - q S')]

/-- **Non-tautology witness**: releasing the first coordinate deterministically on `Fin 2 → Bool`
fails $\rho$-zCDP for every $\rho \in \mathbb{R}$. -/
theorem not_isZCDP_dirac_eval_zero (ρ : ℝ) :
    ¬ IsZCDP ρ (fun S : Fin 2 → Bool ↦ Measure.dirac (S 0)) := by
  intro hZCDP
  let S : Fin 2 → Bool := fun _ ↦ true
  have hle := hZCDP.renyiDiv_le (adjacentDatasets_update S 0 false) (α := 2) (by norm_num)
  have hnot_ac : ¬ Measure.dirac true ≪ Measure.dirac false := by
    intro hac
    have h0 : Measure.dirac true ({true} : Set Bool) = 0 := hac (by simp)
    simp at h0
  have htop : renyiDiv (ENNReal.ofReal 2) (Measure.dirac true) (Measure.dirac false) = ∞ := by
    rw [renyiDiv_ofReal (by norm_num) (by norm_num),
      hellingerIntegral_of_one_lt_of_not_ac (by norm_num) hnot_ac, ENNReal.log_top]
    have hpos : (0 : EReal) < (((2 - 1)⁻¹ : ℝ) : EReal) := by norm_num
    rw [EReal.mul_top_of_pos hpos, EReal.toENNReal_top]
  have hS : S 0 = true := rfl
  have hS' : Function.update S 0 false 0 = false := by simp
  rw [hS, hS', htop] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

/-- **Sharpness witness for the scalar Gaussian mechanism**: on `Fin 2 → Bool`, perturbing the
first-coordinate indicator with Gaussian noise of standard deviation $\sigma > 0$ fails $\rho$-zCDP
for every $\rho < 1 / (2 \sigma^2)$. -/
theorem not_isZCDP_gaussianScalar_lt {σ ρ : ℝ} (hσ : 0 < σ) (hρ : ρ < 1 / (2 * σ ^ 2)) :
    ¬ IsZCDP ρ (fun S : Fin 2 → Bool ↦
      gaussianReal (if S 0 then (1 : ℝ) else 0) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  intro hZCDP
  let S : Fin 2 → Bool := fun _ ↦ true
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hle : renyiDiv (ENNReal.ofReal 2)
      (gaussianReal (if S 0 then (1 : ℝ) else 0) v)
      (gaussianReal (if Function.update S 0 false 0 then (1 : ℝ) else 0) v) ≤
      ENNReal.ofReal (ρ * 2) :=
    hZCDP.renyiDiv_le (adjacentDatasets_update S 0 false) (α := 2) (by norm_num)
  have hv : v ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have hS : (if S 0 then (1 : ℝ) else 0) = 1 := rfl
  have hS' : (if Function.update S 0 false 0 then (1 : ℝ) else 0) = 0 := by simp
  rw [hS, hS', renyiDiv_gaussianReal_same_var (1 : ℝ) (0 : ℝ) hv (by norm_num)] at hle
  have hval : 2 * ((1 : ℝ) - 0) ^ 2 / (2 * (v : ℝ)) = 1 / σ ^ 2 := by
    change 2 * ((1 : ℝ) - 0) ^ 2 / (2 * σ ^ 2) = 1 / σ ^ 2
    field_simp [hσ.ne']
    ring
  rw [hval] at hle
  have hlt : ρ * 2 < 1 / σ ^ 2 := by
    have h2 : ρ * 2 < (1 / (2 * σ ^ 2)) * 2 := by linarith
    have heq : (1 / (2 * σ ^ 2)) * 2 = 1 / σ ^ 2 := by field_simp [hσ.ne']
    linarith
  have hlt_enn : ENNReal.ofReal (ρ * 2) < ENNReal.ofReal (1 / σ ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
  exact not_le_of_gt hlt_enn hle

end Witnesses

end InformationTheory
