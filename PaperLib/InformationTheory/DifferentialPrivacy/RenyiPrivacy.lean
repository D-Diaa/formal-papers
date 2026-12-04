module

public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.InformationTheory.Renyi.Monotonicity

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Rényi Differential Privacy: Relational Calculus, Adaptive Composition, and Conversion

This module develops the measure-theoretic calculus of Rényi differential privacy (Mironov 2017,
*Rényi Differential Privacy*, IEEE CSF 2017) on arbitrary measurable spaces:

1. **Relational Rényi DP**: `InformationTheory.IsRelationRenyiDP`, budget/order monotonicity,
   measurable and Markov-kernel post-processing, relation contravariance, constant mechanisms,
   and equivalence with `InformationTheory.IsRenyiDP` under `AdjacentDatasets`.
2. **Adaptive composition (Mironov 2017, Proposition 2)**: `hellingerIntegral_compProd_le`,
   `maxDiv_compProd_le`, and `renyiDiv_compProd_le` for $\alpha \ge 1$, yielding two-step,
   $T$-step (`adaptiveTranscriptMeasure`), and finite-product (`pi`) composition.
3. **RDP-to-$(\varepsilon, \delta)$-DP conversion (Mironov 2017, Proposition 3)**:
   `measureReal_le_exp_add_of_renyiDiv_le`, `isApproxIndistinguishable_of_renyiDiv_le`,
   `IsRenyiDP.isDifferentiallyPrivate`, and `IsRelationRenyiDP.isRelationDP`.
4. **Gaussian mechanisms and witnesses**: scalar/multivariate Gaussian RDP mechanisms and
   strict sharpness (`not_isRenyiDP_gaussianScalar_of_lt`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Relational Rényi differential privacy and basic calculus -/

section RelationalRenyiDP

variable {D Y : Type*} [MeasurableSpace Y]

/-- Relational $(\alpha, \varepsilon)$-Rényi differential privacy with respect to relation $R$:
$D_\alpha(M(d) \Vert M(d')) \le \varepsilon$ whenever $R(d, d')$. -/
def IsRelationRenyiDP (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ) (M : D → Measure Y) : Prop :=
  ∀ d d' : D, R d d' → renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε

/-- Characterization of `InformationTheory.IsRelationRenyiDP`. -/
@[simp, grind =] lemma isRelationRenyiDP_iff (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ)
    (M : D → Measure Y) :
    IsRelationRenyiDP R α ε M ↔
      ∀ d d' : D, R d d' → renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε := Iff.rfl

/-- Definitional unfolding formula for `InformationTheory.IsRelationRenyiDP`. -/
lemma isRelationRenyiDP_def (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ) (M : D → Measure Y) :
    IsRelationRenyiDP R α ε M =
      (∀ d d' : D, R d d' → renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε) :=
  propext (isRelationRenyiDP_iff R α ε M)

/-- Pairwise Rényi divergence bound from `InformationTheory.IsRelationRenyiDP`. -/
lemma IsRelationRenyiDP.apply {R : D → D → Prop} {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R α ε M) {d d' : D} (hd : R d d') :
    renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε :=
  (isRelationRenyiDP_iff R α ε M).mp h d d' hd

/-- Pairwise Rényi divergence bound from `InformationTheory.IsRelationRenyiDP`. -/
lemma IsRelationRenyiDP.renyiDiv_le {R : D → D → Prop} {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R α ε M) {d d' : D} (hd : R d d') :
    renyiDiv α (M d) (M d') ≤ ENNReal.ofReal ε := h.apply hd

/-- Monotonicity of `InformationTheory.IsRelationRenyiDP` in the budget $\varepsilon$. -/
lemma IsRelationRenyiDP.mono {R : D → D → Prop} {α : ℝ≥0∞} {ε₁ ε₂ : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R α ε₁ M) (hε : ε₁ ≤ ε₂) : IsRelationRenyiDP R α ε₂ M :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ (h.apply hd).trans (ENNReal.ofReal_le_ofReal hε)

/-- Order monotonicity for `InformationTheory.IsRelationRenyiDP` on probability mechanisms:
$(\alpha_2, \varepsilon)$-RDP implies $(\alpha_1, \varepsilon)$-RDP for $\alpha_1 \le \alpha_2$. -/
lemma IsRelationRenyiDP.mono_order {R : D → D → Prop} {α₁ α₂ : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    [∀ d, IsProbabilityMeasure (M d)] (h : IsRelationRenyiDP R α₂ ε M) (hα : α₁ ≤ α₂) :
    IsRelationRenyiDP R α₁ ε M :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦
    (renyiDiv_le_renyiDiv (μ := M d) (ν := M d') hα).trans (h.apply hd)

/-- Measurable post-processing invariance for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.map {Y' : Type*} [MeasurableSpace Y'] {R : D → D → Prop} {α : ℝ≥0∞}
    {ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (h : IsRelationRenyiDP R α ε M) {f : Y → Y'} (hf : Measurable f) :
    IsRelationRenyiDP R α ε (fun d ↦ (M d).map f) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ (renyiDiv_map_le α hf).trans (h.apply hd)

/-- Markov-kernel post-processing invariance for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.comp_right {Y' : Type*} [MeasurableSpace Y'] {R : D → D → Prop}
    {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (h : IsRelationRenyiDP R α ε M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsRelationRenyiDP R α ε (fun d ↦ κ ∘ₘ M d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ (renyiDiv_comp_right_le α κ).trans (h.apply hd)

/-- Contravariance of `InformationTheory.IsRelationRenyiDP` in the relation $R$. -/
lemma IsRelationRenyiDP.anti_rel {R₁ R₂ : D → D → Prop} {α : ℝ≥0∞} {ε : ℝ} {M : D → Measure Y}
    (h : IsRelationRenyiDP R₂ α ε M) (hR : ∀ d d' : D, R₁ d d' → R₂ d d') :
    IsRelationRenyiDP R₁ α ε M :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦ h.apply (hR d d' hd)

/-- Any constant probability-measure mechanism is relationally $(\alpha, \varepsilon)$-RDP. -/
lemma isRelationRenyiDP_const (R : D → D → Prop) (α : ℝ≥0∞) (ε : ℝ) (μ : Measure Y)
    [IsProbabilityMeasure μ] : IsRelationRenyiDP R α ε (fun _ ↦ μ) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ _ ↦ by rw [renyiDiv_self]; exact zero_le

/-- Equivalence between `InformationTheory.IsRenyiDP` on `Fin n → Z` and
`InformationTheory.IsRelationRenyiDP` under `InformationTheory.AdjacentDatasets`. -/
lemma isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets {Z : Type*} {n : ℕ}
    (α : ℝ≥0∞) (ε : ℝ) (M : (Fin n → Z) → Measure Y) :
    IsRenyiDP α ε M ↔ IsRelationRenyiDP AdjacentDatasets α ε M := by
  rw [isRenyiDP_iff, isRelationRenyiDP_iff]

/-- Order monotonicity for `InformationTheory.IsRenyiDP`. -/
lemma IsRenyiDP.mono_order {Z : Type*} {n : ℕ} {α₁ α₂ : ℝ≥0∞} {ε : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsRenyiDP α₂ ε M) (hα : α₁ ≤ α₂) : IsRenyiDP α₁ ε M :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α₁ ε M).mpr
    (((isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α₂ ε M).mp h).mono_order hα)

/-- Measurable post-processing invariance for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.map {Z Y' : Type*} {n : ℕ} [MeasurableSpace Y'] {α : ℝ≥0∞} {ε : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsRenyiDP α ε M) {f : Y → Y'} (hf : Measurable f) :
    IsRenyiDP α ε (fun S ↦ (M S).map f) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε _).mpr
    (((isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε M).mp h).map hf)

/-- Markov-kernel post-processing invariance for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.comp_right {Z Y' : Type*} {n : ℕ} [MeasurableSpace Y'] {α : ℝ≥0∞} {ε : ℝ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (h : IsRenyiDP α ε M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsRenyiDP α ε (fun S ↦ κ ∘ₘ M S) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε _).mpr
    (((isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α ε M).mp h).comp_right κ)

end RelationalRenyiDP

/-! ### Adaptive sequential composition (Mironov 2017, Proposition 2) -/

section AdaptiveComposition

private lemma hellingerIntegral_le_of_renyiDiv_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ≥0∞} (hα_gt : 1 < α) (hα_top : α ≠ ∞) {t : ℝ} (ht : 0 ≤ t)
    (hdiv : renyiDiv α P Q ≤ ENNReal.ofReal t) :
    hellingerIntegral α.toReal P Q ≤ ENNReal.ofReal (Real.exp ((α.toReal - 1) * t)) := by
  have hα₀ : α ≠ 0 := (zero_lt_one.trans hα_gt).ne'
  have ha_gt : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hα_top).mpr hα_gt
  have h1 : (renyiDiv α P Q : EReal) ≤ (t : EReal) := by
    rw [← max_eq_left ht, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hdiv
  have h2 : (((α.toReal - 1 : ℝ) : EReal) * (renyiDiv α P Q : EReal)) ≤
      (((α.toReal - 1) * t : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (sub_pos.mpr ha_gt).le)
  have hexp := EReal.exp_monotone h2
  rw [exp_mul_renyiDiv hα₀ hα_gt.ne' hα_top, EReal.exp_coe] at hexp
  exact hexp

/-- **Supercritical Hellinger composition-product inequality**: for probability measures $P, Q$,
Markov kernels $\kappa_1, \kappa_2$, and $\alpha > 1$, if
$H_\alpha(\kappa_1(x) \Vert \kappa_2(x)) \le C$ for all $x \in X$, then
$H_\alpha(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le C \, H_\alpha(P \Vert Q)$. -/
theorem hellingerIntegral_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α : ℝ} (hα : 1 < α) {C : ℝ≥0∞}
    (hκ : ∀ x : X, hellingerIntegral α (κ₁ x) (κ₂ x) ≤ C) :
    hellingerIntegral α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ C * hellingerIntegral α P Q := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hHPQ_ge1 : (1 : ℝ≥0∞) ≤ hellingerIntegral α P Q := one_le_hellingerIntegral hα
  obtain ⟨x₀⟩ : Nonempty X := by
    by_contra hne; rw [not_nonempty_iff] at hne
    simpa [Set.univ_eq_empty_iff.mpr hne] using IsProbabilityMeasure.measure_univ (μ := P)
  by_cases hPQ : P ≪ Q
  swap
  · have hC_ge1 := (one_le_hellingerIntegral (μ := κ₁ x₀) (ν := κ₂ x₀) hα).trans (hκ x₀)
    rw [hellingerIntegral_of_one_lt_of_not_ac hα hPQ,
      ENNReal.mul_top (zero_lt_one.trans_le hC_ge1).ne']; exact le_top
  by_cases hC_top : C = ∞
  · rw [hC_top, ENNReal.top_mul (zero_lt_one.trans_le hHPQ_ge1).ne']; exact le_top
  have hκ_ac : ∀ x : X, κ₁ x ≪ κ₂ x := fun x ↦ by
    by_contra hnot
    exact hC_top (top_unique (hellingerIntegral_of_one_lt_of_not_ac hα hnot ▸ hκ x))
  have hprod_ac : P ⊗ₘ κ₁ ≪ Q ⊗ₘ κ₂ := hPQ.compProd (Filter.Eventually.of_forall hκ_ac)
  let f : X × Y → ℝ≥0∞ := (P ⊗ₘ κ₁).rnDeriv (Q ⊗ₘ κ₂)
  have hf_meas : Measurable f := Measure.measurable_rnDeriv _ _
  let φ : ℕ → X × Y → ℝ≥0∞ := fun n p ↦ min (f p) (n : ℝ≥0∞) ^ (α - 1)
  have hφ_meas : ∀ n : ℕ, Measurable (φ n) := fun n ↦
    (hf_meas.min measurable_const).pow_const (α - 1)
  have hα_inv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα₀.le
  have h1α_inv_nn : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
  have hexp_sum : α⁻¹ + (1 - α⁻¹) = 1 := add_sub_cancel α⁻¹ 1
  have hpow_conj : (α - 1) * (α / (α - 1)) = α := by field_simp [hα1.ne']
  have hconj_prod : (α / (α - 1)) * (1 - α⁻¹) = 1 := by field_simp [hα₀.ne', hα1.ne']
  have hIn_le : ∀ n : ℕ, ∫⁻ p, φ n p ∂(P ⊗ₘ κ₁) ≤ C * hellingerIntegral α P Q := fun n ↦ by
    set I : ℝ≥0∞ := ∫⁻ p, φ n p ∂(P ⊗ₘ κ₁)
    have hI_lt_top : I < ∞ :=
      (lintegral_mono fun p ↦ ENNReal.rpow_le_rpow (min_le_right _ _) hα1.le).trans_lt
        (by simpa using ENNReal.rpow_lt_top_of_nonneg hα1.le (ENNReal.natCast_ne_top n))
    rcases eq_or_ne I 0 with hI0 | hI0
    · simp [hI0]
    have hinner : ∀ x : X, ∫⁻ y, φ n (x, y) ∂(κ₁ x) ≤
        C ^ α⁻¹ * (∫⁻ y, φ n (x, y) ^ (α / (α - 1)) ∂(κ₂ x)) ^ (1 - α⁻¹) := fun x ↦ by
      have hchg : ∫⁻ y, φ n (x, y) ∂(κ₁ x) =
          ∫⁻ y, (κ₁ x).rnDeriv (κ₂ x) y * φ n (x, y) ∂(κ₂ x) :=
        (MeasureTheory.lintegral_rnDeriv_mul (hκ_ac x)
          ((hφ_meas n).comp measurable_prodMk_left).aemeasurable).symm
      let F₁ : Y → ℝ≥0∞ := fun y ↦ (κ₁ x).rnDeriv (κ₂ x) y ^ α
      let G₁ : Y → ℝ≥0∞ := fun y ↦ φ n (x, y) ^ (α / (α - 1))
      have hF₁ : Measurable F₁ := (Measure.measurable_rnDeriv (κ₁ x) (κ₂ x)).pow_const α
      have hG₁ : Measurable G₁ :=
        ((hφ_meas n).comp measurable_prodMk_left).pow_const (α / (α - 1))
      have hpt : ∀ y, (κ₁ x).rnDeriv (κ₂ x) y * φ n (x, y) = F₁ y ^ α⁻¹ * G₁ y ^ (1 - α⁻¹) :=
        fun y ↦ by dsimp only [F₁, G₁]; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one, hconj_prod, ENNReal.rpow_one]
      calc ∫⁻ y, φ n (x, y) ∂(κ₁ x)
          = ∫⁻ y, F₁ y ^ α⁻¹ * G₁ y ^ (1 - α⁻¹) ∂(κ₂ x) := hchg.trans (lintegral_congr hpt)
        _ ≤ (∫⁻ y, F₁ y ∂(κ₂ x)) ^ α⁻¹ * (∫⁻ y, G₁ y ∂(κ₂ x)) ^ (1 - α⁻¹) :=
            ENNReal.lintegral_mul_norm_pow_le hF₁.aemeasurable hG₁.aemeasurable
              hα_inv_nn h1α_inv_nn hexp_sum
        _ ≤ C ^ α⁻¹ * (∫⁻ y, φ n (x, y) ^ (α / (α - 1)) ∂(κ₂ x)) ^ (1 - α⁻¹) := by
            rw [← hellingerIntegral_of_one_lt_of_ac hα (hκ_ac x)]
            exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hκ x) hα_inv_nn) zero_le
    let G₂ : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, φ n (x, y) ^ (α / (α - 1)) ∂(κ₂ x)
    have hG₂_meas : Measurable G₂ :=
      ((hφ_meas n).pow_const (α / (α - 1))).lintegral_kernel_prod_right
    let F₂ : X → ℝ≥0∞ := fun x ↦ P.rnDeriv Q x ^ α
    have hF₂_meas : Measurable F₂ := (Measure.measurable_rnDeriv P Q).pow_const α
    have hφ_pow_le : ∀ p, φ n p ^ (α / (α - 1)) ≤ f p * φ n p := fun p ↦ by
      dsimp only [φ]; rw [← ENNReal.rpow_mul, hpow_conj]
      rcases eq_or_ne (min (f p) (n : ℝ≥0∞)) 0 with h0 | h0
      · simp [h0, ENNReal.zero_rpow_of_pos hα₀]
      · have hne_top : min (f p) (n : ℝ≥0∞) ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
        conv_lhs => rw [show α = (α - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ h0 hne_top, ENNReal.rpow_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
    have hG₂_int : ∫⁻ x, G₂ x ∂Q ≤ I :=
      (Measure.lintegral_compProd ((hφ_meas n).pow_const (α / (α - 1)))).symm.trans_le
        ((lintegral_mono hφ_pow_le).trans_eq
          (MeasureTheory.lintegral_rnDeriv_mul hprod_ac (hφ_meas n).aemeasurable))
    have hI_bound : I ≤ (C * hellingerIntegral α P Q) ^ α⁻¹ * I ^ (1 - α⁻¹) := by
      calc I = ∫⁻ x, ∫⁻ y, φ n (x, y) ∂(κ₁ x) ∂P := Measure.lintegral_compProd (hφ_meas n)
        _ = ∫⁻ x, P.rnDeriv Q x * ∫⁻ y, φ n (x, y) ∂(κ₁ x) ∂Q :=
            (MeasureTheory.lintegral_rnDeriv_mul hPQ
              (hφ_meas n).lintegral_kernel_prod_right.aemeasurable).symm
        _ ≤ ∫⁻ x, P.rnDeriv Q x * (C ^ α⁻¹ * G₂ x ^ (1 - α⁻¹)) ∂Q :=
            lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left (hinner x) zero_le
        _ = C ^ α⁻¹ * ∫⁻ x, F₂ x ^ α⁻¹ * G₂ x ^ (1 - α⁻¹) ∂Q := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine lintegral_congr fun x ↦ ?_
            dsimp only [F₂]
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]; ring
        _ ≤ C ^ α⁻¹ * ((∫⁻ x, F₂ x ∂Q) ^ α⁻¹ * (∫⁻ x, G₂ x ∂Q) ^ (1 - α⁻¹)) :=
            mul_le_mul_of_nonneg_left (ENNReal.lintegral_mul_norm_pow_le
              hF₂_meas.aemeasurable hG₂_meas.aemeasurable hα_inv_nn h1α_inv_nn hexp_sum) zero_le
        _ = (C * hellingerIntegral α P Q) ^ α⁻¹ * (∫⁻ x, G₂ x ∂Q) ^ (1 - α⁻¹) := by
            rw [hellingerIntegral_of_one_lt_of_ac hα hPQ,
              ENNReal.mul_rpow_of_nonneg _ _ hα_inv_nn, mul_assoc]
        _ ≤ (C * hellingerIntegral α P Q) ^ α⁻¹ * I ^ (1 - α⁻¹) :=
            mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hG₂_int h1α_inv_nn) zero_le
    have hcancel : I ^ α⁻¹ ≤ (C * hellingerIntegral α P Q) ^ α⁻¹ :=
      (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_lt_top.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg h1α_inv_nn hI_lt_top.ne).ne).mp
        ((le_of_eq (by rw [← ENNReal.rpow_add _ _ hI0 hI_lt_top.ne, add_sub_cancel,
          ENNReal.rpow_one])).trans hI_bound)
    simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hα₀.ne'] using
      ENNReal.rpow_le_rpow hcancel hα₀.le
  have hiSup : (fun p ↦ ⨆ n : ℕ, φ n p) =ᵐ[P ⊗ₘ κ₁] fun p ↦ f p ^ (α - 1) := by
    filter_upwards [hprod_ac (Measure.rnDeriv_ne_top (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂))] with p hp_top
    refine le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hα1.le) ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hp_top
    exact le_iSup_of_le N (by dsimp only [φ, f]; rw [min_eq_left hN.le])
  have hfinal : hellingerIntegral α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) = ∫⁻ p, f p ^ (α - 1) ∂(P ⊗ₘ κ₁) := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hprod_ac,
      ← MeasureTheory.lintegral_rnDeriv_mul hprod_ac (hf_meas.pow_const (α - 1)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂)] with p hp_top
    rcases eq_or_ne (f p) 0 with h0 | h0
    · simp [f, h0, ENNReal.zero_rpow_of_pos hα₀, ENNReal.zero_rpow_of_pos hα1]
    · conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [ENNReal.rpow_add _ _ h0 hp_top, ENNReal.rpow_one]
  rw [hfinal, ← lintegral_congr_ae hiSup, lintegral_iSup' (fun n ↦ (hφ_meas n).aemeasurable)
    (ae_of_all _ fun p _ _ hmn ↦
      ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.mpr hmn)) hα1.le)]
  exact iSup_le hIn_le

private lemma klDiv_compProd_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (κ₁ κ₂ : Kernel X Y)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {C : ℝ≥0∞}
    (hκ : ∀ x : X, klDiv (κ₁ x) (κ₂ x) ≤ C) :
    klDiv (P ⊗ₘ κ₁) (P ⊗ₘ κ₂) ≤ C := by
  by_cases hC_top : C = ∞
  · rw [hC_top]; exact le_top
  set c : ℝ := C.toReal
  have hC_eq : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hC_top).symm
  rw [hC_eq, TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨B, hB⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_int : Integrable f (P ⊗ₘ κ₁) := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hexp_int : Integrable (fun p : X × Y ↦ Real.exp (f p) - 1) (P ⊗ₘ κ₂) :=
    .of_bound (hf.exp.sub measurable_const).aestronglyMeasurable (Real.exp B + 1)
      (ae_of_all _ fun p ↦ by
        simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add
          ((abs_of_pos (Real.exp_pos _)).le.trans (Real.exp_le_exp.mpr (le_of_abs_le (hB p))))
          (by norm_num)))
  have hpt : ∀ x : X, ∫ y, f (x, y) ∂(κ₁ x) - ∫ y, (Real.exp (f (x, y)) - 1) ∂(κ₂ x) ≤ c :=
    fun x ↦ by
      have hfx_m : Measurable (fun y ↦ f (x, y)) := hf.comp measurable_prodMk_left
      have hvar := (TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
        (.of_bound hfx_m.aestronglyMeasurable B (ae_of_all _ fun y ↦ hB (x, y)))
        (.of_bound hfx_m.exp.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (le_of_abs_le (hB (x, y)))))).trans
        ((hκ x).trans_eq hC_eq)
      by_contra hgt; push Not at hgt
      exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hgt)).mpr hgt).not_ge
        hvar
  have h1_int : Integrable (fun x ↦ ∫ y, f (x, y) ∂(κ₁ x)) P := by
    simpa [Measure.compProd] using hf_int.integral_compProd
  have h2_int : Integrable (fun x ↦ ∫ y, (Real.exp (f (x, y)) - 1) ∂(κ₂ x)) P := by
    simpa [Measure.compProd] using hexp_int.integral_compProd
  rw [Measure.integral_compProd hf_int, Measure.integral_compProd hexp_int,
    ← integral_sub h1_int h2_int]
  exact (integral_mono (h1_int.sub h2_int) (integrable_const c) hpt).trans_eq (by simp)

/-- **Max-divergence composition-product inequality**: for finite measures $P, Q$, finite kernels
$\kappa_1, \kappa_2$, and $C \in [0, \infty]$, if $D_\infty(\kappa_1(x) \Vert \kappa_2(x)) \le C$
for all $x \in X$, then
$D_\infty(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le D_\infty(P \Vert Q) + C$. -/
theorem maxDiv_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] {C : ℝ≥0∞}
    (hκ : ∀ x : X, maxDiv (κ₁ x) (κ₂ x) ≤ C) :
    maxDiv (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ maxDiv P Q + C := by
  by_cases hPQ_top : maxDiv P Q = ∞
  · rw [hPQ_top, top_add]; exact le_top
  by_cases hC_top : C = ∞
  · rw [hC_top, add_top]; exact le_top
  set r : ℝ := (maxDiv P Q).toReal; set c : ℝ := C.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg; have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hPQ_dom := (maxDiv_le_ofReal_iff hr).mp (ENNReal.ofReal_toReal hPQ_top).symm.le
  have hκ_dom : ∀ x : X, κ₁ x ≤ ENNReal.ofReal (Real.exp c) • κ₂ x := fun x ↦
    (maxDiv_le_ofReal_iff hc).mp ((hκ x).trans_eq (ENNReal.ofReal_toReal hC_top).symm)
  have hprod_dom : P ⊗ₘ κ₁ ≤ ENNReal.ofReal (Real.exp (r + c)) • (Q ⊗ₘ κ₂) := by
    rw [Measure.le_iff]
    intro E hE
    rw [Measure.compProd_apply hE, _root_.smul_apply, smul_eq_mul, Measure.compProd_apply hE]
    have hstep1 : ∫⁻ x, κ₁ x (Prod.mk x ⁻¹' E) ∂P ≤
        ENNReal.ofReal (Real.exp c) * ∫⁻ x, κ₂ x (Prod.mk x ⁻¹' E) ∂P := by
      rw [← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hE)]
      exact lintegral_mono fun x ↦ by simpa [_root_.smul_apply, smul_eq_mul] using hκ_dom x _
    have hstep2 : ∫⁻ x, κ₂ x (Prod.mk x ⁻¹' E) ∂P ≤
        ENNReal.ofReal (Real.exp r) * ∫⁻ x, κ₂ x (Prod.mk x ⁻¹' E) ∂Q :=
      (lintegral_mono' hPQ_dom le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])
    refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 zero_le)).trans_eq ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp c)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg r), ← Real.exp_add]
  exact ((maxDiv_le_ofReal_iff (add_nonneg hr hc)).mpr hprod_dom).trans_eq (by
    rw [ENNReal.ofReal_add hr hc, ENNReal.ofReal_toReal hPQ_top, ENNReal.ofReal_toReal hC_top])

/-- **Adaptive composition of Rényi divergence (Mironov 2017, Proposition 2)**: for probability
measures $P, Q$, Markov kernels $\kappa_1, \kappa_2$, and $\alpha \in [1, \infty]$, if
$D_\alpha(\kappa_1(x) \Vert \kappa_2(x)) \le C$ for all $x \in X$, then
$D_\alpha(P \otimes \kappa_1 \Vert Q \otimes \kappa_2) \le D_\alpha(P \Vert Q) + C$. -/
private theorem renyiDiv_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α C : ℝ≥0∞} (hα : 1 ≤ α) (hκ : ∀ x : X, renyiDiv α (κ₁ x) (κ₂ x) ≤ C) :
    renyiDiv α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ renyiDiv α P Q + C := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [renyiDiv_one, renyiDiv_one, klDiv_compProd_eq_add]
    exact add_le_add_right (klDiv_compProd_right_le P κ₁ κ₂ fun x ↦ by
      simpa [renyiDiv_one] using hκ x) _
  by_cases hα_top : α = ∞
  · subst hα_top; simpa [renyiDiv_top] using maxDiv_compProd_le P Q κ₁ κ₂ fun x ↦ by
      simpa [renyiDiv_top] using hκ x
  by_cases hPQ_top : renyiDiv α P Q = ∞
  · rw [hPQ_top, top_add]; exact le_top
  by_cases hC_top : C = ∞
  · rw [hC_top, add_top]; exact le_top
  have hα₀ : α ≠ 0 := (zero_lt_one.trans hα_gt).ne'
  have ha_gt : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hα_top).mpr hα_gt
  have ha1 : 0 < α.toReal - 1 := sub_pos.mpr ha_gt
  set r : ℝ := (renyiDiv α P Q).toReal; set c : ℝ := C.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg; have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hC_eq : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hC_top).symm
  have hPQ_eq : renyiDiv α P Q = ENNReal.ofReal r := (ENNReal.ofReal_toReal hPQ_top).symm
  have hH_prod := (hellingerIntegral_compProd_le P Q κ₁ κ₂ ha_gt fun x ↦
    hellingerIntegral_le_of_renyiDiv_le hα_gt hα_top hc ((hκ x).trans_eq hC_eq)).trans
    (mul_le_mul_of_nonneg_left
      (hellingerIntegral_le_of_renyiDiv_le hα_gt hα_top hr hPQ_eq.le) zero_le)
  have hH_exp : ENNReal.ofReal (Real.exp ((α.toReal - 1) * c)) *
      ENNReal.ofReal (Real.exp ((α.toReal - 1) * r)) =
      ENNReal.ofReal (Real.exp ((α.toReal - 1) * (r + c))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  rw [hH_exp] at hH_prod
  have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hH_prod)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr ha1.le))
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
    ← mul_assoc, inv_mul_cancel₀ ha1.ne', one_mul] at hlog
  have hto := EReal.toENNReal_le_toENNReal hlog
  rw [EReal.real_coe_toENNReal, ← renyiDiv_of_ne hα₀ hα_gt.ne' hα_top] at hto
  exact hto.trans_eq (by rw [ENNReal.ofReal_add hr hc, hPQ_eq, hC_eq])

/-- Real-budget adaptive composition of Rényi divergence for $\alpha \ge 1$ and
$\varepsilon_1, \varepsilon_2 \ge 0$. -/
private theorem renyiDiv_compProd_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hPQ : renyiDiv α P Q ≤ ENNReal.ofReal ε₁)
    (hκ : ∀ x : X, renyiDiv α (κ₁ x) (κ₂ x) ≤ ENNReal.ofReal ε₂) :
    renyiDiv α (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) ≤ ENNReal.ofReal (ε₁ + ε₂) :=
  (renyiDiv_compProd_le P Q κ₁ κ₂ hα hκ).trans
    ((add_le_add hPQ le_rfl).trans_eq (ENNReal.ofReal_add hε₁ hε₂).symm)

/-- Two-step adaptive composition of `InformationTheory.IsRenyiDP` (kernel form). -/
theorem IsRenyiDP.compProd_kernel {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {n : ℕ} {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : (Fin n → Z) → Kernel Y₁ Y₂} [∀ S, IsMarkovKernel (M₂ S)]
    (h₁ : IsRenyiDP α ε₁ M₁) (h₂ : ∀ y₁ : Y₁, IsRenyiDP α ε₂ (fun S ↦ M₂ S y₁)) :
    IsRenyiDP α (ε₁ + ε₂) (fun S ↦ M₁ S ⊗ₘ M₂ S) :=
  isRenyiDP_iff.mpr fun _ _ hAdj ↦ renyiDiv_compProd_le_add _ _ _ _ hα hε₁ hε₂
    (h₁.renyiDiv_le hAdj) fun y₁ ↦ (h₂ y₁).renyiDiv_le hAdj

/-- Two-step adaptive composition of `InformationTheory.IsRenyiDP` (measurable family form). -/
theorem IsRenyiDP.compProd {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : Y₁ → (Fin n → Z) → Measure Y₂} (hM₂ : ∀ S, Measurable (fun y₁ ↦ M₂ y₁ S))
    (hProb₂ : ∀ y₁ S, IsProbabilityMeasure (M₂ y₁ S))
    (h₁ : IsRenyiDP α ε₁ M₁) (h₂ : ∀ y₁ : Y₁, IsRenyiDP α ε₂ (M₂ y₁)) :
    IsRenyiDP α (ε₁ + ε₂) (fun S ↦ M₁ S ⊗ₘ ⟨fun y₁ ↦ M₂ y₁ S, hM₂ S⟩) := by
  have _ : ∀ S, IsMarkovKernel ⟨fun y₁ ↦ M₂ y₁ S, hM₂ S⟩ := fun S ↦ ⟨fun y₁ ↦ hProb₂ y₁ S⟩
  exact InformationTheory.IsRenyiDP.compProd_kernel hα hε₁ hε₂ h₁ h₂

/-- Two-step adaptive composition of `InformationTheory.IsRelationRenyiDP` (kernel form). -/
theorem IsRelationRenyiDP.compProd_kernel {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {R : D → D → Prop} {α : ℝ≥0∞} (hα : 1 ≤ α)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : D → Measure Y₁} [∀ d, IsProbabilityMeasure (M₁ d)]
    {M₂ : D → Kernel Y₁ Y₂} [∀ d, IsMarkovKernel (M₂ d)]
    (h₁ : IsRelationRenyiDP R α ε₁ M₁)
    (h₂ : ∀ y₁ : Y₁, IsRelationRenyiDP R α ε₂ (fun d ↦ M₂ d y₁)) :
    IsRelationRenyiDP R α (ε₁ + ε₂) (fun d ↦ M₁ d ⊗ₘ M₂ d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ renyiDiv_compProd_le_add _ _ _ _ hα hε₁ hε₂
    (h₁.apply hd) fun y₁ ↦ (h₂ y₁).apply hd

/-- Two-step adaptive composition of `InformationTheory.IsRelationRenyiDP` (measurable family). -/
theorem IsRelationRenyiDP.compProd {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {R : D → D → Prop} {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : D → Measure Y₁} [∀ d, IsProbabilityMeasure (M₁ d)]
    {M₂ : Y₁ → D → Measure Y₂} (hM₂ : ∀ d, Measurable (fun y₁ ↦ M₂ y₁ d))
    (hProb₂ : ∀ y₁ d, IsProbabilityMeasure (M₂ y₁ d))
    (h₁ : IsRelationRenyiDP R α ε₁ M₁) (h₂ : ∀ y₁ : Y₁, IsRelationRenyiDP R α ε₂ (M₂ y₁)) :
    IsRelationRenyiDP R α (ε₁ + ε₂) (fun d ↦ M₁ d ⊗ₘ ⟨fun y₁ ↦ M₂ y₁ d, hM₂ d⟩) := by
  have _ : ∀ d, IsMarkovKernel ⟨fun y₁ ↦ M₂ y₁ d, hM₂ d⟩ := fun d ↦ ⟨fun y₁ ↦ hProb₂ y₁ d⟩
  exact h₁.compProd_kernel hα hε₁ hε₂ h₂

/-- $T$-step adaptive sequential composition for Rényi divergence on `adaptiveTranscriptMeasure`
for $\alpha \ge 1$. -/
theorem renyiDiv_adaptiveTranscriptMeasure {D Y : Type*} [MeasurableSpace Y] (T : ℕ)
    {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {α : ℝ≥0∞} (hα : 1 ≤ α)
    {C : ℕ → ℝ≥0∞} {d d' : D}
    (hMd : ∀ t < T, IsMarkovKernel (step t d)) (hMd' : ∀ t < T, IsMarkovKernel (step t d'))
    (hstep : ∀ t < T, ∀ hist : Fin t → Y, renyiDiv α (step t d hist) (step t d' hist) ≤ C t) :
    renyiDiv α (adaptiveTranscriptMeasure T step d) (adaptiveTranscriptMeasure T step d') ≤
      ∑ t ∈ Finset.range T, C t := by
  induction T with
  | zero => simp [adaptiveTranscriptMeasure_zero]
  | succ T ih =>
    have _ := hMd T (Nat.lt_succ_self T)
    have _ := hMd' T (Nat.lt_succ_self T)
    have _ := isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt fun t ht ↦
      hMd t (Nat.lt_succ_of_lt ht)
    have _ := isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt fun t ht ↦
      hMd' t (Nat.lt_succ_of_lt ht)
    have hprev := ih (fun t ht ↦ hMd t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hMd' t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
    rw [Finset.sum_range_succ, adaptiveTranscriptMeasure_succ, adaptiveTranscriptMeasure_succ]
    exact (renyiDiv_map_le α (measurable_snoc_uncurry T)).trans
      ((renyiDiv_compProd_le _ _ _ _ hα (hstep T (Nat.lt_succ_self T))).trans
        (add_le_add hprev le_rfl))

/-- $T$-step adaptive sequential composition for `InformationTheory.IsRelationRenyiDP`. -/
theorem isRelationRenyiDP_adaptiveTranscriptMeasure {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} (T : ℕ) {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y}
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε : ℕ → ℝ} (hε : ∀ t < T, 0 ≤ ε t)
    (hMarkov : ∀ t < T, ∀ d : D, IsMarkovKernel (step t d))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y, IsRelationRenyiDP R α (ε t) (fun d ↦ step t d hist)) :
    IsRelationRenyiDP R α (∑ t ∈ Finset.range T, ε t) (adaptiveTranscriptMeasure T step) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦
    (renyiDiv_adaptiveTranscriptMeasure T hα (fun t ht ↦ hMarkov t ht _)
      (fun t ht ↦ hMarkov t ht _) fun t ht hist ↦ (hDP t ht hist).apply hd).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun t ht ↦ hε t (Finset.mem_range.mp ht)).symm

/-- $T$-step adaptive sequential composition for `InformationTheory.IsRenyiDP`. -/
theorem isRenyiDP_adaptiveTranscriptMeasure {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (T : ℕ) {step : ∀ t : ℕ, (Fin n → Z) → Kernel (Fin t → Y) Y}
    {α : ℝ≥0∞} (hα : 1 ≤ α) {ε : ℕ → ℝ} (hε : ∀ t < T, 0 ≤ ε t)
    (hMarkov : ∀ t < T, ∀ S : Fin n → Z, IsMarkovKernel (step t S))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y, IsRenyiDP α (ε t) (fun S ↦ step t S hist)) :
    IsRenyiDP α (∑ t ∈ Finset.range T, ε t) (adaptiveTranscriptMeasure T step) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mpr
    (isRelationRenyiDP_adaptiveTranscriptMeasure T hα hε hMarkov fun t ht hist ↦
      (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mp (hDP t ht hist))

/-- Non-adaptive finite-product composition for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.pi {D ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {R : D → D → Prop} {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ι → ℝ} (hε : ∀ i : ι, 0 ≤ ε i) {M : ∀ i : ι, D → Measure (X i)}
    [∀ i d, IsProbabilityMeasure (M i d)]
    (hM : ∀ i : ι, IsRelationRenyiDP R α (ε i) (M i)) :
    IsRelationRenyiDP R α (∑ i : ι, ε i) (fun d ↦ Measure.pi fun i ↦ M i d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ by
    rw [renyiDiv_pi _ _ hα, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hε i]
    exact Finset.sum_le_sum fun i _ ↦ (hM i).apply hd

/-- Uniform-budget finite-product composition for `InformationTheory.IsRelationRenyiDP`. -/
theorem IsRelationRenyiDP.pi_const {D ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {R : D → D → Prop} {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ℝ} {M : ∀ i : ι, D → Measure (X i)} [∀ i d, IsProbabilityMeasure (M i d)]
    (hM : ∀ i : ι, IsRelationRenyiDP R α ε (M i)) :
    IsRelationRenyiDP R α ((Fintype.card ι : ℝ) * ε) (fun d ↦ Measure.pi fun i ↦ M i d) :=
  (isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hd ↦ by
    rw [renyiDiv_pi _ _ hα]
    calc ∑ i : ι, renyiDiv α (M i _) (M i _)
        ≤ ∑ _ : ι, ENNReal.ofReal ε := Finset.sum_le_sum fun i _ ↦ (hM i).apply hd
      _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * ε) := by
          rcases le_total ε 0 with hle | hge
          · simp [ENNReal.ofReal_eq_zero.mpr hle]
          · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Non-adaptive finite-product composition for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.pi {Z ι : Type*} {n : ℕ} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ι → ℝ} (hε : ∀ i : ι, 0 ≤ ε i) {M : ∀ i : ι, (Fin n → Z) → Measure (X i)}
    [∀ i S, IsProbabilityMeasure (M i S)] (hM : ∀ i : ι, IsRenyiDP α (ε i) (M i)) :
    IsRenyiDP α (∑ i : ι, ε i) (fun S ↦ Measure.pi fun i ↦ M i S) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mpr
    (IsRelationRenyiDP.pi hα hε fun i ↦
      (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mp (hM i))

/-- Uniform-budget finite-product composition for `InformationTheory.IsRenyiDP`. -/
theorem IsRenyiDP.pi_const {Z ι : Type*} {n : ℕ} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {α : ℝ≥0∞} (hα : α ≠ 0)
    {ε : ℝ} {M : ∀ i : ι, (Fin n → Z) → Measure (X i)}
    [∀ i S, IsProbabilityMeasure (M i S)] (hM : ∀ i : ι, IsRenyiDP α ε (M i)) :
    IsRenyiDP α ((Fintype.card ι : ℝ) * ε) (fun S ↦ Measure.pi fun i ↦ M i S) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mpr
    (IsRelationRenyiDP.pi_const hα fun i ↦
      (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets α _ _).mp (hM i))

end AdaptiveComposition

/-! ### Conversion from $(\alpha, \varepsilon)$-RDP to $(\varepsilon', \delta)$-DP -/

section RDPToApproxDP

/-- **Eventwise RDP-to-$(\varepsilon, \delta)$ bound (Mironov 2017, Proposition 3)**: if
$D_\alpha(P \Vert Q) \le \varepsilon$ ($\alpha > 1$, $\varepsilon \ge 0$), then for every
$\delta > 0$ and measurable event $E$,
$P(E) \le \exp(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}) Q(E) + \delta$. -/
theorem measureReal_le_exp_add_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hDiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε)
    {E : Set Y} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (ε + Real.log (1 / δ) / (α - 1)) * Q.real E + δ := by
  rcases le_or_gt (P.real E) δ with hle | hgt
  · exact hle.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg))
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hPQ : P ≪ Q := by
    by_contra hnot
    have htop : renyiDiv (ENNReal.ofReal α) P Q = ∞ := by
      rw [renyiDiv_ofReal hα₀ hα.ne', hellingerIntegral_of_one_lt_of_not_ac hα hnot,
        ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hα1), EReal.toENNReal_top]
    exact not_le_of_gt ENNReal.ofReal_lt_top (htop ▸ hDiv)
  have hH_le : hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
    simpa [ENNReal.toReal_ofReal hα₀.le] using hellingerIntegral_le_of_renyiDiv_le
      (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hα₀]; exact hα)
      ENNReal.ofReal_ne_top hε hDiv
  have hrpow_real : P.real E ^ α ≤ Q.real E ^ (α - 1) * Real.exp ((α - 1) * ε) := by
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_lt_top_of_nonneg hα1.le (measure_ne_top Q E)).ne ENNReal.ofReal_ne_top)
        ((measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hPQ hE).trans
          (mul_le_mul_of_nonneg_left hH_le zero_le))
  have hrpow_inv : P.real E ^ (α * (α - 1)⁻¹) ≤ Q.real E * Real.exp ε :=
    ((Real.rpow_mul measureReal_nonneg α (α - 1)⁻¹).trans_le (Real.rpow_le_rpow
      (Real.rpow_nonneg measureReal_nonneg _) hrpow_real (inv_pos.mpr hα1).le)).trans_eq (by
      rw [Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (Real.exp_nonneg _),
        ← Real.rpow_mul measureReal_nonneg, mul_inv_cancel₀ hα1.ne', Real.rpow_one,
        ← Real.exp_mul, show ((α - 1) * ε) * (α - 1)⁻¹ = ε by field_simp [hα1.ne']])
  have hsplit : P.real E ^ (α * (α - 1)⁻¹) = P.real E * P.real E ^ (α - 1)⁻¹ := by
    rw [show α * (α - 1)⁻¹ = 1 + (α - 1)⁻¹ by field_simp [hα1.ne']; ring,
      Real.rpow_add (hδ.trans hgt), Real.rpow_one]
  have hmul_le : P.real E * δ ^ (α - 1)⁻¹ ≤ Q.real E * Real.exp ε :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hgt.le (inv_pos.mpr hα1).le)
      measureReal_nonneg).trans (hsplit ▸ hrpow_inv)
  have h1δ_pos : 0 < 1 / δ := one_div_pos.mpr hδ
  have hcancel : P.real E ≤ Real.exp (Real.log (1 / δ) / (α - 1)) * (Q.real E * Real.exp ε) := by
    rw [div_eq_mul_inv (Real.log (1 / δ)), ← Real.rpow_def_of_pos h1δ_pos]
    calc P.real E = (P.real E * δ ^ (α - 1)⁻¹) * (1 / δ) ^ (α - 1)⁻¹ := by
          rw [mul_assoc, ← Real.mul_rpow hδ.le h1δ_pos.le, mul_one_div_cancel hδ.ne',
            Real.one_rpow, mul_one]
      _ ≤ (1 / δ) ^ (α - 1)⁻¹ * (Q.real E * Real.exp ε) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmul_le (Real.rpow_nonneg h1δ_pos.le _)
  exact (hcancel.trans_eq (by
    rw [mul_comm (Q.real E), ← mul_assoc, ← Real.exp_add, add_comm _ ε])).trans
    (le_add_of_nonneg_right hδ.le)

/-- Symmetric conversion from Rényi divergence ($\alpha > 1$, $\varepsilon \ge 0$) to
$(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}, \delta)$-approximate indistinguishability. -/
private theorem isApproxIndistinguishable_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hPQ : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε)
    (hQP : renyiDiv (ENNReal.ofReal α) Q P ≤ ENNReal.ofReal ε) :
    IsApproxIndistinguishable (ε + Real.log (1 / δ) / (α - 1)) δ P Q :=
  (isApproxIndistinguishable_iff_forall _ _ _ _).mpr fun _ hE ↦
    ⟨measureReal_le_exp_add_of_renyiDiv_le hα hε hδ hPQ hE,
      measureReal_le_exp_add_of_renyiDiv_le hα hε hδ hQP hE⟩

/-- **Mironov (2017), Proposition 3**: every $(\alpha, \varepsilon)$-RDP mechanism ($\alpha > 1$,
$\varepsilon \ge 0$) satisfies $(\varepsilon + \frac{\log(1/\delta)}{\alpha - 1}, \delta)$-DP for
every $\delta > 0$. -/
theorem IsRenyiDP.isDifferentiallyPrivate {Z Y : Type*} {n : ℕ} [MeasurableSpace Y]
    {α ε : ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (hM : IsRenyiDP (ENNReal.ofReal α) ε M) (hα : 1 < α) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    IsDifferentiallyPrivate M (ε + Real.log (1 / δ) / (α - 1)) δ :=
  (isDifferentiallyPrivate_iff _ _ _).mpr fun _ _ hAdj ↦
    isApproxIndistinguishable_of_renyiDiv_le hα hε hδ
      (hM.renyiDiv_le hAdj) (hM.renyiDiv_le hAdj.symm)

/-- Pairwise approximate indistinguishability conversion from `InformationTheory.IsRelationRenyiDP`
for a mutually-related pair $(d, d')$. -/
lemma IsRelationRenyiDP.isApproxIndistinguishable {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} {α ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsRelationRenyiDP R (ENNReal.ofReal α) ε M) (hα : 1 < α) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) {d d' : D} (hdd' : R d d') (hd'd : R d' d) :
    IsApproxIndistinguishable (ε + Real.log (1 / δ) / (α - 1)) δ (M d) (M d') :=
  isApproxIndistinguishable_of_renyiDiv_le hα hε hδ (hM.apply hdd') (hM.apply hd'd)

/-- Relational RDP-to-$(\varepsilon, \delta)$-DP conversion for a symmetric relation $R$. -/
theorem IsRelationRenyiDP.isRelationDP {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} {α ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsRelationRenyiDP R (ENNReal.ofReal α) ε M)
    (hR : ∀ d d' : D, R d d' → R d' d) (hα : 1 < α) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    IsRelationDP R M (ε + Real.log (1 / δ) / (α - 1)) δ :=
  (isRelationDP_iff _ _ _ _).mpr fun d d' hd ↦
    hM.isApproxIndistinguishable hα hε hδ hd (hR d d' hd)

end RDPToApproxDP

/-! ### Gaussian Rényi differential privacy and concrete witnesses -/

section GaussianAndWitnesses

/-- **Relational scalar Gaussian mechanism in RDP**: adding $\mathcal{N}(0, \sigma^2)$ noise
($\sigma > 0$) to a query with $R$-sensitivity $\le \Delta$ achieves relational
$(\alpha, \frac{\alpha \Delta^2}{2\sigma^2})$-RDP for $\alpha > 0$. -/
theorem isRelationRenyiDP_gaussianScalar {D : Type*} {R : D → D → Prop} (q : D → ℝ)
    {Δ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hq : ∀ d d' : D, R d d' → |q d - q d'| ≤ Δ) :
    IsRelationRenyiDP R (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun d ↦ gaussianReal (q d) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  refine (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦ ?_
  rw [renyiDiv_gaussianReal_same_var (q d) (q d') hv hα]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  have hsq : (q d - q d') ^ 2 ≤ Δ ^ 2 := by
    calc (q d - q d') ^ 2 = |q d - q d'| ^ 2 := (sq_abs _).symm
      _ ≤ Δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hq d d' hd) 2
  exact mul_le_mul_of_nonneg_left hsq hα.le

/-- **Scalar Gaussian mechanism in RDP** on `Fin n → Z`. -/
theorem isRenyiDP_gaussianScalar {Z : Type*} {n : ℕ} (q : (Fin n → Z) → ℝ)
    {Δ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hq : ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' → |q S - q S'| ≤ Δ) :
    IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets _ _ _).mpr
    (isRelationRenyiDP_gaussianScalar q hσ hα fun _ _ hd ↦ hq hd)

/-- **Relational isotropic multivariate Gaussian mechanism in RDP**: adding
$\mathcal{N}(0, \sigma^2 I)$ ($\sigma \neq 0$) achieves relational
$(\alpha, \frac{\alpha \Delta^2}{2\sigma^2})$-RDP for $\alpha > 0$. -/
theorem isRelationRenyiDP_multivariateGaussian {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : D → D → Prop} (q : D → EuclideanSpace ℝ ι) {Δ σ α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α)
    (hq : ∀ d d' : D, R d d' → ‖q d - q d'‖ ≤ Δ) :
    IsRelationRenyiDP R (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun d ↦ multivariateGaussian (q d) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  refine (isRelationRenyiDP_iff _ _ _ _).mpr fun d d' hd ↦ ?_
  rw [renyiDiv_multivariateGaussian_smul_one (q d) (q d') hσ hα]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hq d d' hd) 2) hα.le)
    (by positivity))

/-- **Isotropic multivariate Gaussian mechanism in RDP** on `Fin n → Z`. -/
theorem isRenyiDP_multivariateGaussian {Z ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (q : (Fin n → Z) → EuclideanSpace ℝ ι) {Δ σ α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α)
    (hq : ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ) :
    IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2))
      (fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) :=
  (isRenyiDP_iff_isRelationRenyiDP_adjacentDatasets _ _ _).mpr
    (isRelationRenyiDP_multivariateGaussian q hσ hα fun _ _ hd ↦ hq hd)

/-- Positive witness for `InformationTheory.IsRelationRenyiDP`. -/
lemma exists_isRelationRenyiDP (α : ℝ≥0∞) (ε : ℝ) :
    ∃ (D : Type) (R : D → D → Prop) (Y : Type) (_ : MeasurableSpace Y) (M : D → Measure Y),
      (∀ d, IsProbabilityMeasure (M d)) ∧ IsRelationRenyiDP R α ε M :=
  ⟨Bool, Eq, Bool, inferInstance, fun _ ↦ Measure.dirac true, fun _ ↦ inferInstance,
    isRelationRenyiDP_const Eq α ε (Measure.dirac true)⟩

/-- Negative witness for `InformationTheory.IsRelationRenyiDP`. -/
lemma exists_not_isRelationRenyiDP (α : ℝ≥0∞) (ε : ℝ) :
    ∃ (R : Bool → Bool → Prop) (M : Bool → Measure Bool),
      (∀ d, IsProbabilityMeasure (M d)) ∧ ¬ IsRelationRenyiDP R α ε M := by
  refine ⟨fun d d' ↦ d ≠ d', fun d ↦ Measure.dirac d, fun _ ↦ inferInstance, fun hRDP ↦ ?_⟩
  have hle := hRDP.apply (by decide : (true : Bool) ≠ false)
  have hnot_ac : ¬ Measure.dirac true ≪ Measure.dirac false := fun hac ↦ by
    have h0 : Measure.dirac true ({true} : Set Bool) = 0 := hac (by simp); simp at h0
  have htop : renyiDiv α (Measure.dirac true) (Measure.dirac false) = ∞ := by
    rcases lt_or_ge α 1 with hlt | hge
    · exact (renyiDiv_eq_top_iff_mutuallySingular hlt).mpr
        ⟨{false}, MeasurableSet.singleton false, by simp, by simp⟩
    · exact top_unique ((klDiv_of_not_ac hnot_ac).symm.trans_le
        ((renyiDiv_one _ _).symm.trans_le (renyiDiv_le_renyiDiv hge)))
  exact not_le_of_gt ENNReal.ofReal_lt_top (htop ▸ hle)

/-- Sharpness witness for the scalar Gaussian mechanism: for $\sigma > 0$, $\alpha > 0$, and
$\varepsilon' < \frac{\alpha}{2\sigma^2}$, the Boolean indicator mechanism fails
$(\alpha, \varepsilon')$-RDP. -/
theorem not_isRenyiDP_gaussianScalar_of_lt {σ α ε' : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hε' : ε' < α / (2 * σ ^ 2)) :
    let q : (Fin 2 → Bool) → ℝ := fun S ↦ if S 0 then 1 else 0
    ¬ IsRenyiDP (ENNReal.ofReal α) ε' (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  intro q hRDP
  let S : Fin 2 → Bool := fun _ ↦ true; let S' : Fin 2 → Bool := Function.update S 0 false
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hle : renyiDiv (ENNReal.ofReal α) (gaussianReal (q S) v) (gaussianReal (q S') v) ≤
      ENNReal.ofReal ε' := hRDP.renyiDiv_le (adjacentDatasets_update S 0 false)
  rw [renyiDiv_gaussianReal_same_var (q S) (q S') hv hα,
    show α * (q S - q S') ^ 2 / (2 * (v : ℝ)) = α / (2 * σ ^ 2) by
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [hv_coe]; simp [q, S, S']] at hle
  exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos hα (by positivity))).mpr hε').not_ge hle

end GaussianAndWitnesses

end InformationTheory
