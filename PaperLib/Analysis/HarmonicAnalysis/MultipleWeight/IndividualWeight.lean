module

public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.MaximalFunction

import TauCeti.MeasureTheory.Integral.Average

/-!
# Individual-Weight Characterization of Multiple Muckenhoupt Weights

This module proves the Lerner–Ombrosi–Pérez–Torres–Trujillo-González (LOPTT) individual-weight
characterization of multiple Muckenhoupt weights $A_{\vec{p}}(\mu)$ on second-countable
opens-measurable pseudometric spaces:
$$\vec{w} \in A_{\vec{p}}(\mu) \iff v_{\vec{w}} \in A_{m P}(\mu) \;\land\;
  \forall j,\, w_j^{1 - p_j'} \in A_{m p_j'}(\mu),$$
where $P = (\sum_j p_j^{-1})^{-1}$, $v_{\vec{w}} = \prod_j w_j^{P / p_j}$, $v_{\vec{w}} \in A_{m P}$
is interpreted as $v_{\vec{w}} \in A_1$ when $m P = 1$ (all $p_j = 1$), and
$w_j^{1 - p_j'} \in A_{m p_j'}$ is interpreted as $w_j^{1 / m} \in A_1$ when $p_j = 1$.

## Main declarations

* `MeasureTheory.mul_essInf_inv_le_of_isMuckenhouptOneWith`,
  `MeasureTheory.ae_uncenteredMaximalFunction_le_of_ball_essInf_le`,
  `MeasureTheory.isMultipleMuckenhouptWeight_one_iff_isMuckenhouptOne`: ball-`essInf`
  characterization of scalar $A_1(\mu)$ and $m = 1$, $p_0 = 1$ reduction of $A_{\vec{p}}(\mu)$.
* `MeasureTheory.IsMultipleMuckenhouptComponent`,
  `MeasureTheory.IsMultipleMuckenhouptProductWeight`: individual component and product-weight
  conditions with `_def` and `@[simp, grind =]` specialization APIs.
* `MeasureTheory.isMultipleMuckenhouptWeight_iff_individual`: full LOPTT equivalence between
  `IsMultipleMuckenhouptWeight μ p w` and the joint product- and individual-weight conditions, plus
  projection lemmas `product_isMuckenhouptWeight`, `product_isMuckenhouptOne`,
  `dual_isMuckenhouptWeight`, and `rpow_inv_isMuckenhouptOne`.
* `MeasureTheory.exists_isMultipleMuckenhouptComponent_real`,
  `MeasureTheory.exists_not_isMultipleMuckenhouptComponent_real`,
  `MeasureTheory.exists_isMultipleMuckenhouptProductWeight_real`,
  `MeasureTheory.exists_not_isMultipleMuckenhouptProductWeight_real`: nontrivial positive and
  negative witnesses on $(\mathbb{R}, \mathrm{volume})$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma ennreal_prod_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne')

private lemma ennreal_prod_rpow_sum {ι : Type*} (s : Finset ι) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (e : ι → ℝ) : ∏ i ∈ s, c ^ e i = c ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hc₀ hc_top]

private lemma laverage_prod_norm_pow_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ)
    {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) :
    ⨍⁻ a, ∏ i ∈ s, f i a ^ q i ∂μ ≤ ∏ i ∈ s, (⨍⁻ a, f i a ∂μ) ^ q i := by
  rw [laverage_eq]
  rcases eq_or_ne (μ univ) 0 with h0 | h0; · rw [Measure.measure_univ_eq_zero.mp h0]; simp
  rcases eq_or_ne (μ univ) ∞ with htop | htop; · simp [htop]
  refine (ENNReal.div_le_div_right (ENNReal.lintegral_prod_norm_pow_le s hf hq hq0) _).trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, show (μ univ)⁻¹ = ∏ i ∈ s, (μ univ)⁻¹ ^ q i by
    rw [ennreal_prod_rpow_sum s (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0), hq,
      ENNReal.rpow_one], ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [laverage_eq, ENNReal.div_eq_inv_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (hq0 i hi)]

private lemma ae_pos_lt_top_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) (s : ℝ) :
    ∀ᵐ x ∂μ, 0 < w x ^ s ∧ w x ^ s < ∞ :=
  hw.mono fun _ ⟨h0, htop⟩ ↦
    ⟨ENNReal.rpow_pos h0 htop.ne, lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg' h0 htop.ne)⟩

private lemma essInf_rpow_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} {s : ℝ} (hs : 0 < s) : essInf (fun x ↦ w x ^ s) μ = essInf w μ ^ s := by
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := (· ^ s), invFun := (· ^ s⁻¹)
      left_inv := fun a ↦ by simp [← ENNReal.rpow_mul, hs.ne']
      right_inv := fun b ↦ by simp [← ENNReal.rpow_mul, hs.ne']
      map_rel_iff' := ⟨fun h ↦ by
        simpa [← ENNReal.rpow_mul, hs.ne'] using ENNReal.rpow_le_rpow h (inv_nonneg.mpr hs.le),
        fun h ↦ ENNReal.rpow_le_rpow h hs.le⟩ }
  exact (e.essInf_apply (μ := μ) (f := w)).symm

private lemma laverage_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hB0 : μ s ≠ 0) (hBtop : μ s ≠ ∞) {f : α → ℝ≥0∞}
    (hf_meas : AEMeasurable f (μ.restrict s)) (hf_pos : ∀ᵐ y ∂μ.restrict s, 0 < f y) :
    0 < ⨍⁻ y in s, f y ∂μ := by
  rw [setLAverage_eq]; refine ENNReal.div_pos (fun h0 ↦ ?_) hBtop
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB0)
  obtain ⟨_, h1, h2⟩ := (hf_pos.and ((lintegral_eq_zero_iff' hf_meas).mp h0)).exists
  exact h1.ne' h2

private lemma essInf_lt_top_of_ae_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hB0 : μ s ≠ 0) {w : α → ℝ≥0∞} (hw : ∀ᵐ y ∂μ.restrict s, w y < ∞) :
    essInf w (μ.restrict s) < ∞ := by
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB0)
  obtain ⟨_, h1, h2⟩ := ((ae_essInf_le (f := w) (μ := μ.restrict s)).and hw).exists
  exact h1.trans_lt h2

end Helpers

section EssInfA1

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For an $A_1(\mu)$ weight with constant `C`, the ball-average times inverse essential infimum
is bounded by `C` on every open ball `ball x r`. -/
theorem mul_essInf_inv_le_of_isMuckenhouptOneWith [OpensMeasurableSpace X]
    {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞} (h1 : IsMuckenhouptOneWith C μ w) (x : X) (r : ℝ) :
    (⨍⁻ y in ball x r, w y ∂μ) * (essInf w (μ.restrict (ball x r)))⁻¹ ≤ C := by
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
  have hB_ae : ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ (C : ℝ≥0∞) * w y := by
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_ball] with y hy1 hyB
    exact (by simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hyB :
        ⨍⁻ z in ball x r, w z ∂μ ≤ TauCeti.uncenteredMaximalFunction μ w y).trans hy1
  rcases eq_or_ne C 0 with rfl | hC0
  · have : (ae (μ.restrict (ball x r))).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB0)
    obtain ⟨_, hy⟩ :=
      (hB_ae.mono fun _ hy ↦ (by simpa using hy : ⨍⁻ z in ball x r, w z ∂μ ≤ 0)).exists
    rw [le_antisymm hy zero_le, zero_mul]; exact zero_le
  · have hinf_ge : (⨍⁻ z in ball x r, w z ∂μ) / (C : ℝ≥0∞) ≤ essInf w (μ.restrict (ball x r)) :=
      le_essInf_of_ae_le _ (hB_ae.mono fun _ hy ↦ ENNReal.div_le_of_le_mul (by rwa [mul_comm]))
    rcases eq_or_ne (essInf w (μ.restrict (ball x r))) 0 with he0 | he0
    · rw [he0, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hinf_ge
      rw [hinf_ge.resolve_right ENNReal.coe_ne_top, zero_mul]; exact zero_le
    rcases eq_or_ne (essInf w (μ.restrict (ball x r))) ∞ with hetop | hetop
    · rw [hetop, ENNReal.inv_top, mul_zero]; exact zero_le
    · have hmul : ⨍⁻ z in ball x r, w z ∂μ ≤ (C : ℝ≥0∞) * essInf w (μ.restrict (ball x r)) := by
        rwa [ENNReal.div_le_iff_le_mul (.inl (ENNReal.coe_ne_zero.mpr hC0))
          (.inl ENNReal.coe_ne_top), mul_comm] at hinf_ge
      exact (mul_le_mul_left hmul _).trans_eq (by
        rw [mul_assoc, ENNReal.mul_inv_cancel he0 hetop, mul_one])

/-- On a second-countable opens-measurable space, a uniform bound
`(⨍⁻_B w) * (essInf_B w)⁻¹ ≤ K` over all open balls `B = ball x r` (`0 < r`) implies the pointwise
a.e. $A_1$ inequality `uncenteredMaximalFunction μ w ≤ᵐ[μ] K * w`. -/
theorem ae_uncenteredMaximalFunction_le_of_ball_essInf_le
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {K : ℝ≥0∞} (hK_top : K ≠ ∞)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, w y ∂μ) * (essInf w (μ.restrict (ball x r)))⁻¹ ≤ K) :
    ∀ᵐ z ∂μ, TauCeti.uncenteredMaximalFunction μ w z ≤ K * w z := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_count.to_subtype
  have hall : ∀ᵐ z ∂μ, ∀ (c : D) (q : ℚ), (0 : ℚ) < q →
      z ∈ ball (c : X) (q : ℝ) → ⨍⁻ y in ball (c : X) (q : ℝ), w y ∂μ ≤ K * w z := by
    refine ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun q ↦ ?_
    by_cases hq : (0 : ℚ) < q
    · refine ((ae_restrict_iff' measurableSet_ball).mp ?_).mono fun z hz _ hzm ↦ hz hzm
      rcases eq_or_ne (μ (ball (c : X) (q : ℝ))) 0 with hB0 | hB0
      · rw [Measure.restrict_eq_zero.mpr hB0]; simp
      have hinf_lt := essInf_lt_top_of_ae_lt_top hB0 (ae_restrict_of_ae (hw.mono fun _ h ↦ h.2))
      have hbd := hball c (Rat.cast_pos.mpr hq)
      filter_upwards [ae_essInf_le (f := w) (μ := μ.restrict (ball (c : X) (q : ℝ)))] with z hz
      rcases eq_or_ne (essInf w (μ.restrict (ball (c : X) (q : ℝ)))) 0 with he0 | he0
      · rcases eq_or_ne (⨍⁻ y in ball (c : X) (q : ℝ), w y ∂μ) 0 with h0 | ha0
        · rw [h0]; exact zero_le
        · rw [he0, ENNReal.inv_zero, ENNReal.mul_top ha0] at hbd
          exact (hK_top (top_le_iff.mp hbd)).elim
      · rw [← mul_one (⨍⁻ y in ball (c : X) (q : ℝ), w y ∂μ),
          ← ENNReal.inv_mul_cancel he0 hinf_lt.ne, ← mul_assoc]
        exact (mul_le_mul_left hbd _).trans (mul_le_mul_right hz K)
    · exact .of_forall fun _ hq' ↦ (hq hq').elim
  filter_upwards [hall] with z hz
  rw [← TauCeti.multilinearMaximalFunction_one μ (fun _ : Fin 1 ↦ w) z,
    TauCeti.multilinearMaximalFunction_eq_iSup_dense_rat hD_dense]
  exact iSup_le fun c ↦ iSup_le fun q ↦ iSup_le fun hq ↦ iSup_le fun hzc ↦ by
    simpa [Fin.prod_univ_one] using hz c q hq hzc

/-- For `m = 1` and `p 0 = 1`, on a second-countable opens-measurable space,
`IsMultipleMuckenhouptWeight μ p w` coincides with `IsMuckenhouptOne μ (w 0)`. -/
theorem isMultipleMuckenhouptWeight_one_iff_isMuckenhouptOne
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} {p : Fin 1 → ℝ} (hp : p 0 = 1) {w : Fin 1 → X → ℝ≥0∞} :
    IsMultipleMuckenhouptWeight μ p w ↔ IsMuckenhouptOne μ (w 0) := by
  have hp0 : p 0 ≠ 0 := by rw [hp]; norm_num
  rw [isMultipleMuckenhouptWeight_iff, isMuckenhouptOne_iff]
  refine ⟨fun ⟨hm, hpos, hfin⟩ ↦ ⟨hm 0, hpos 0, (multipleMuckenhouptConst μ p w).toNNReal, ?_⟩,
    fun ⟨hm, hpos, C, hC⟩ ↦ ⟨fun j ↦ Fin.eq_zero j ▸ hm, fun j ↦ Fin.eq_zero j ▸ hpos,
      (multipleMuckenhouptConst_le_iff.mpr fun x r _ ↦ by
        simp only [Fin.prod_univ_one, multipleWeightExp_one, hp, multipleMuckenhouptFactor_one,
          ENNReal.rpow_one]
        rw [laverage_congr (.of_forall fun y ↦ multipleWeightProduct_one hp0 w y)]
        exact mul_essInf_inv_le_of_isMuckenhouptOneWith hC x r).trans_lt ENNReal.coe_lt_top⟩⟩
  rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hfin.ne]
  refine ae_uncenteredMaximalFunction_le_of_ball_essInf_le (hpos 0) hfin.ne fun x r hr ↦ ?_
  have hbd := mul_prod_multipleMuckenhouptFactor_le μ p w x hr
  simp only [Fin.prod_univ_one, multipleWeightExp_one, hp, multipleMuckenhouptFactor_one,
    ENNReal.rpow_one] at hbd
  rwa [laverage_congr (.of_forall fun y ↦ multipleWeightProduct_one hp0 w y)] at hbd

end EssInfA1

/-! ### 1. Individual Component and Product-Weight Conditions -/

section LOPTTDefinitions

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The $j$-th individual weight condition in the LOPTT individual-weight characterization:
for `q > 1`, $w^{1 - q'} \in A_{m q'}$; for `q ≤ 1`, $w^{1/m} \in A_1$. -/
def IsMultipleMuckenhouptComponent (μ : Measure X) (m : ℕ) (q : ℝ) (w : X → ℝ≥0∞) : Prop :=
  if 1 < q then IsMuckenhouptWeight μ ((m : ℝ) * (q / (q - 1))) (fun x ↦ w x ^ (-(1 / (q - 1))))
  else IsMuckenhouptOne μ (fun x ↦ w x ^ (1 / (m : ℝ)))

/-- Definitional unfolding of `MeasureTheory.IsMultipleMuckenhouptComponent`. -/
theorem isMultipleMuckenhouptComponent_def (μ : Measure X) (m : ℕ) (q : ℝ) (w : X → ℝ≥0∞) :
    IsMultipleMuckenhouptComponent μ m q w =
      if 1 < q then IsMuckenhouptWeight μ ((m : ℝ) * (q / (q - 1))) (fun x ↦ w x ^ (-(1 / (q - 1))))
      else IsMuckenhouptOne μ (fun x ↦ w x ^ (1 / (m : ℝ))) := rfl

@[simp, grind =]
theorem isMultipleMuckenhouptComponent_of_one_lt (μ : Measure X) (m : ℕ) {q : ℝ} (hq : 1 < q)
    (w : X → ℝ≥0∞) :
    IsMultipleMuckenhouptComponent μ m q w ↔
      IsMuckenhouptWeight μ ((m : ℝ) * (q / (q - 1))) (fun x ↦ w x ^ (-(1 / (q - 1)))) := by
  rw [isMultipleMuckenhouptComponent_def, ite_eq_left_iff.mpr fun h ↦ (h hq).elim]

@[simp, grind =]
theorem isMultipleMuckenhouptComponent_one (μ : Measure X) (m : ℕ) (w : X → ℝ≥0∞) :
    IsMultipleMuckenhouptComponent μ m 1 w ↔
      IsMuckenhouptOne μ (fun x ↦ w x ^ (1 / (m : ℝ))) := by
  rw [isMultipleMuckenhouptComponent_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 1 h).elim]

/-- The product-weight condition in the LOPTT individual-weight characterization:
$v_{\vec{w}} \in A_{m P}$ when $m P > 1$, and $v_{\vec{w}} \in A_1$ when $m P \le 1$. -/
def IsMultipleMuckenhouptProductWeight (μ : Measure X) (p : Fin m → ℝ)
    (w : Fin m → X → ℝ≥0∞) : Prop :=
  if 1 < (m : ℝ) * multipleWeightExp p then
    IsMuckenhouptWeight μ ((m : ℝ) * multipleWeightExp p) (multipleWeightProduct p w)
  else IsMuckenhouptOne μ (multipleWeightProduct p w)

/-- Definitional unfolding of `MeasureTheory.IsMultipleMuckenhouptProductWeight`. -/
theorem isMultipleMuckenhouptProductWeight_def (μ : Measure X) (p : Fin m → ℝ)
    (w : Fin m → X → ℝ≥0∞) :
    IsMultipleMuckenhouptProductWeight μ p w =
      if 1 < (m : ℝ) * multipleWeightExp p then
        IsMuckenhouptWeight μ ((m : ℝ) * multipleWeightExp p) (multipleWeightProduct p w)
      else IsMuckenhouptOne μ (multipleWeightProduct p w) := rfl

@[simp, grind =]
theorem isMultipleMuckenhouptProductWeight_of_one_lt (μ : Measure X) {p : Fin m → ℝ}
    (h : 1 < (m : ℝ) * multipleWeightExp p) (w : Fin m → X → ℝ≥0∞) :
    IsMultipleMuckenhouptProductWeight μ p w ↔
      IsMuckenhouptWeight μ ((m : ℝ) * multipleWeightExp p) (multipleWeightProduct p w) := by
  rw [isMultipleMuckenhouptProductWeight_def, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]

@[simp, grind =]
theorem isMultipleMuckenhouptProductWeight_of_le_one (μ : Measure X) {p : Fin m → ℝ}
    (h : (m : ℝ) * multipleWeightExp p ≤ 1) (w : Fin m → X → ℝ≥0∞) :
    IsMultipleMuckenhouptProductWeight μ p w ↔ IsMuckenhouptOne μ (multipleWeightProduct p w) := by
  rw [isMultipleMuckenhouptProductWeight_def, ite_eq_right_iff.mpr fun hn ↦ (not_lt.mpr h hn).elim]

end LOPTTDefinitions

/-! ### 2. Generalized Hölder Estimates for Product and Component Averages -/

section HolderEstimates

variable {m : ℕ} {X : Type*} [MeasurableSpace X]

/-- Generalized Hölder step for the product weight dual average: for `1 ≤ p j` with some `p j > 1`,
`(⨍⁻_s v_w ^ (-(1 / (mP - 1)))) ^ (mP - 1) ≤ ∏ j, Φ_j(s)`. -/
private lemma setLAverage_product_rpow_le_prod_factor [NeZero m] {μ : Measure X}
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) (hstrict : ∃ j, 1 < p j)
    {w : Fin m → X → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) (s : Set X) :
    (⨍⁻ y in s, multipleWeightProduct p w y ^ (-(1 / ((m : ℝ) * multipleWeightExp p - 1))) ∂μ) ^
        ((m : ℝ) * multipleWeightExp p - 1) ≤
      ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) s := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hmP1_pos : 0 < (m : ℝ) * P - 1 :=
    sub_pos.mpr (one_lt_natCast_mul_multipleWeightExp hp hstrict)
  rcases eq_or_ne (μ s) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos hmP1_pos]; exact zero_le
  rcases eq_or_ne (μ s) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, ENNReal.zero_rpow_of_pos hmP1_pos]; exact zero_le
  let D : ℝ := (m : ℝ) * P - 1
  let θ : Fin m → ℝ := fun j ↦ P * (1 - (p j)⁻¹) / D
  have hθ0 : ∀ j, 0 ≤ θ j := fun j ↦
    div_nonneg (mul_nonneg hP_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp j)))) hmP1_pos.le
  have hθ_sum : ∑ j : Fin m, θ j = 1 := by
    dsimp [θ, D]; rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← inv_multipleWeightExp p,
      mul_sub, mul_inv_cancel₀ hP_pos.ne', mul_comm P (m : ℝ), div_self hmP1_pos.ne']
  let F : Fin m → X → ℝ≥0∞ := fun j y ↦ if 1 < p j then w j y ^ (-(1 / (p j - 1))) else 1
  have hF_meas : ∀ j ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (F j) (μ.restrict s) :=
    fun j _ ↦ by dsimp [F]; split_ifs; exacts [(hw_meas j).restrict.pow_const _, aemeasurable_const]
  let cFac : Fin m → ℝ≥0∞ := fun j ↦
    if 1 < p j then 1 else (essInf (w j) (μ.restrict s))⁻¹ ^ (P / D)
  let C₁ : ℝ≥0∞ := ∏ j : Fin m, cFac j
  rcases eq_or_ne C₁ ∞ with hC1_top | hC1_fin
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, cFac j = ∞ := by
      by_contra h; push Not at h
      exact (ENNReal.prod_lt_top fun j _ ↦ lt_top_iff_ne_top.mpr (h j)).ne hC1_top
    have hj₀_le : ¬ 1 < p j₀ := fun h ↦ by simp [cFac, h] at hj₀
    have hj₀_inf : (essInf (w j₀) (μ.restrict s))⁻¹ = ∞ := by
      dsimp [cFac] at hj₀; rw [ite_eq_right_iff.mpr fun h ↦ (hj₀_le h).elim] at hj₀
      exact by_contra fun hfin ↦
        ENNReal.rpow_ne_top_of_nonneg (div_nonneg hP_pos.le hmP1_pos.le) hfin hj₀
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), multipleMuckenhouptFactor_def,
      ite_eq_right_iff.mpr fun h ↦ (hj₀_le h).elim, hj₀_inf, ENNReal.top_rpow_of_pos hP_pos,
      ENNReal.top_mul (ennreal_prod_pos _ fun j _ ↦
        multipleMuckenhouptFactor_pos hP_pos (hw_meas j) (hw_pos j) hB0 hBtop).ne']
    exact le_top
  · have hpt : ∀ᵐ y ∂μ.restrict s,
        multipleWeightProduct p w y ^ (-(1 / D)) ≤ C₁ * ∏ j : Fin m, F j y ^ θ j := by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hw_pos),
        ae_all_iff.mpr fun j ↦ ae_essInf_le (f := w j) (μ := μ.restrict s)] with y hypos hyinf
      rw [multipleWeightProduct_apply, ENNReal.rpow_neg, ← ENNReal.inv_rpow,
        ENNReal.prod_inv_distrib fun i _ _ _ _ ↦
          Or.inl (ENNReal.rpow_pos (hypos i).1 (hypos i).2.ne).ne',
        ← ENNReal.prod_rpow_of_nonneg (by positivity), ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun j _ ↦ ?_
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul,
        show multipleWeightExp p / p j * -(1 / D) = -(P / p j / D) by ring]
      dsimp only [cFac, F]; split_ifs with hj
      · rw [one_mul, ← ENNReal.rpow_mul]; refine le_of_eq (congrArg (w j y ^ ·) ?_)
        dsimp only [θ]; have hj1 : p j - 1 ≠ 0 := (sub_pos.mpr hj).ne'
        field_simp [hj1, (hp_pos j).ne', hmP1_pos.ne']
      · have hj_eq : p j = 1 := le_antisymm (not_lt.mp hj) (hp j)
        rw [show θ j = 0 by dsimp [θ]; rw [hj_eq, inv_one, sub_self, mul_zero, zero_div],
          ENNReal.rpow_zero, mul_one, hj_eq, div_one, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (hyinf j)) (by positivity)
    have havg := (laverage_mono_ae hpt).trans <| (TauCeti.laverage_const_mul hC1_fin _).trans_le <|
      mul_le_mul_right (laverage_prod_norm_pow_le Finset.univ hF_meas hθ_sum fun j _ ↦ hθ0 j) C₁
    refine (ENNReal.rpow_le_rpow havg hmP1_pos.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hmP1_pos.le, ← ENNReal.prod_rpow_of_nonneg hmP1_pos.le,
      ← ENNReal.prod_rpow_of_nonneg hmP1_pos.le, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [multipleMuckenhouptFactor_def]; dsimp only [cFac, F]; split_ifs with hj
    · rw [ENNReal.one_rpow, one_mul, ← ENNReal.rpow_mul]; congr 1; dsimp [θ, D]
      rw [div_mul_cancel₀ _ hmP1_pos.ne']; field_simp [(hp_pos j).ne']
    · have hj_eq : p j = 1 := le_antisymm (not_lt.mp hj) (hp j)
      rw [show θ j = 0 by dsimp [θ]; rw [hj_eq, inv_one, sub_self, mul_zero, zero_div],
        ENNReal.rpow_zero, ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hmP1_pos.ne']

/-- Unified component bound in the LOPTT individual-weight characterization: for any `k : Fin m`
and `M = m * p k - (p k - 1)`,
`⨍⁻_s w_k ^ (1 / M) ≤ (⨍⁻_s v_w) ^ (p k / (P * M)) * ∏_{j ≠ k} Φ_j ^ (p k / (P * M))`. -/
private lemma setLAverage_component_rpow_le [NeZero m] {μ : Measure X}
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) {w : Fin m → X → ℝ≥0∞}
    (hw_meas : ∀ j, AEMeasurable (w j) μ) (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞)
    (k : Fin m) {s : Set X} (hB0 : μ s ≠ 0) (hBtop : μ s ≠ ∞) :
    let a := p k; let M := (m : ℝ) * a - (a - 1)
    ⨍⁻ y in s, w k y ^ (1 / M) ∂μ ≤
      (⨍⁻ y in s, multipleWeightProduct p w y ∂μ) ^ (a / (multipleWeightExp p * M)) *
        ∏ j ∈ Finset.univ.erase k,
          multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) s ^
            (a / (multipleWeightExp p * M)) := by
  intro a M
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have ha_pos : 0 < a := hp_pos k
  have hM_pos : 0 < M := by have := hp k; dsimp [M]; nlinarith
  let η0 : ℝ := a / (P * M)
  let η : Fin m → ℝ := fun j ↦ if j = k then 0 else a * (1 - (p j)⁻¹) / M
  have hη0_nonneg : 0 ≤ η0 := by positivity
  have hη_nonneg : ∀ j, 0 ≤ η j := fun j ↦ by
    dsimp [η]; split_ifs
    exacts [le_rfl,
      div_nonneg (mul_nonneg ha_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp j)))) hM_pos.le]
  have hη_sum : η0 + ∑ j : Fin m, η j = 1 := by
    have h1 : ∑ j : Fin m, η j = ∑ j ∈ Finset.univ.erase k, a * (1 - (p j)⁻¹) / M := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [η, ite_true, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim
    have hcard : ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (NeZero.pos m), Nat.cast_one]
    have hinv_erase : ∑ j ∈ Finset.univ.erase k, (p j)⁻¹ = P⁻¹ - a⁻¹ := by
      have htot := Finset.add_sum_erase Finset.univ (fun j ↦ (p j)⁻¹) (Finset.mem_univ k)
      rw [← inv_multipleWeightExp p, ← hP_def] at htot; dsimp [a]; linarith
    rw [h1, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, hcard, hinv_erase]
    dsimp [η0, M]; rw [← div_div, ← add_div,
      show a / P + a * ((m : ℝ) - 1 - (P⁻¹ - a⁻¹)) = (m : ℝ) * a - (a - 1) by
        field_simp [hP_pos.ne', ha_pos.ne']; ring, div_self hM_pos.ne']
  let G : Option (Fin m) → X → ℝ≥0∞
    | none, y => multipleWeightProduct p w y
    | some j, y => if j = k then 1 else if 1 < p j then w j y ^ (-(1 / (p j - 1))) else 1
  let eOpt : Option (Fin m) → ℝ | none => η0 | some j => η j
  have heOpt_sum : ∑ o : Option (Fin m), eOpt o = 1 := by rw [Fintype.sum_option]; exact hη_sum
  have heOpt_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ eOpt o := by
    rintro (_ | j) _; exacts [hη0_nonneg, hη_nonneg j]
  have hG_meas : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))),
      AEMeasurable (G o) (μ.restrict s) := by
    rintro (_ | j) _
    · exact (aemeasurable_multipleWeightProduct p hw_meas).restrict
    · dsimp [G]; split_ifs <;>
        first | exact aemeasurable_const | exact (hw_meas j).restrict.pow_const _
  let cFac : Fin m → ℝ≥0∞ := fun j ↦
    if j = k then 1 else if 1 < p j then 1 else (essInf (w j) (μ.restrict s))⁻¹ ^ (a / M)
  let C₁ : ℝ≥0∞ := ∏ j : Fin m, cFac j
  rcases eq_or_ne C₁ ∞ with hC1_top | hC1_fin
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, cFac j = ∞ := by
      by_contra h; push Not at h
      exact (ENNReal.prod_lt_top fun j _ ↦ lt_top_iff_ne_top.mpr (h j)).ne hC1_top
    have hj₀_ne : j₀ ≠ k := fun h ↦ by simp [cFac, h] at hj₀
    have hj₀_le : ¬ 1 < p j₀ := fun h ↦ by simp [cFac, hj₀_ne, h] at hj₀
    have hj₀_inf : (essInf (w j₀) (μ.restrict s))⁻¹ = ∞ := by
      dsimp [cFac] at hj₀
      rw [ite_eq_right_iff.mpr fun h ↦ (hj₀_ne h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hj₀_le h).elim] at hj₀
      exact by_contra fun hfin ↦
        ENNReal.rpow_ne_top_of_nonneg (div_nonneg ha_pos.le hM_pos.le) hfin hj₀
    have havgv_pos : 0 < ⨍⁻ y in s, multipleWeightProduct p w y ∂μ :=
      laverage_pos_of_ae_pos hB0 hBtop (aemeasurable_multipleWeightProduct p hw_meas).restrict
        (ae_restrict_of_ae ((ae_pos_lt_top_multipleWeightProduct hp_pos hw_pos).mono fun _ h ↦ h.1))
    have hη0_pos : 0 < η0 := by positivity
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩),
      multipleMuckenhouptFactor_def, ite_eq_right_iff.mpr fun h ↦ (hj₀_le h).elim, hj₀_inf,
      ENNReal.top_rpow_of_pos hP_pos, ENNReal.top_rpow_of_pos hη0_pos,
      ENNReal.top_mul (ennreal_prod_pos _ fun j _ ↦ ENNReal.rpow_pos_of_nonneg
        (multipleMuckenhouptFactor_pos hP_pos (hw_meas j) (hw_pos j) hB0 hBtop) hη0_pos.le).ne',
      ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg havgv_pos hη0_pos.le).ne']
    exact le_top
  · have hpt : ∀ᵐ y ∂μ.restrict s,
        w k y ^ (1 / M) ≤ C₁ * ∏ o : Option (Fin m), G o y ^ eOpt o := by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hw_pos),
        ae_all_iff.mpr fun j ↦ ae_essInf_le (f := w j) (μ := μ.restrict s)] with y hypos hyinf
      rw [Fintype.prod_option]; dsimp only [G, eOpt]
      have hv_pow : multipleWeightProduct p w y ^ η0 =
          w k y ^ (1 / M) * ∏ j ∈ Finset.univ.erase k, w j y ^ (a / (p j * M)) := by
        rw [multipleWeightProduct_apply, ← hP_def, ← ENNReal.prod_rpow_of_nonneg hη0_nonneg,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
        · rw [← ENNReal.rpow_mul]; congr 1; dsimp [η0, a]
          field_simp [hP_pos.ne', (hp_pos k).ne', hM_pos.ne']
        · rw [← ENNReal.rpow_mul]; congr 1; dsimp [η0]
          field_simp [hP_pos.ne', (hp_pos j).ne', hM_pos.ne']
      have hterm_ge : ∀ j ∈ Finset.univ.erase k,
          1 ≤ w j y ^ (a / (p j * M)) * (cFac j * G (some j) y ^ η j) := fun j hj ↦ by
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        dsimp only [G, cFac, η]
        rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
        split_ifs with hpj
        · rw [one_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ (hypos j).1.ne' (hypos j).2.ne,
            show a / (p j * M) + -(1 / (p j - 1)) * (a * (1 - (p j)⁻¹) / M) = 0 by
              have hj1 : p j - 1 ≠ 0 := (sub_pos.mpr hpj).ne'
              field_simp [hj1, (hp_pos j).ne', hM_pos.ne']; ring, ENNReal.rpow_zero]
        · rw [le_antisymm (not_lt.mp hpj) (hp j), inv_one, sub_self, mul_zero, zero_div,
            ENNReal.rpow_zero, mul_one, one_mul]
          refine (ENNReal.mul_inv_cancel (a := w j y ^ (a / M))
            (ENNReal.rpow_pos (hypos j).1 (hypos j).2.ne).ne'
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hypos j).2.ne)).symm.trans_le ?_
          rw [← ENNReal.inv_rpow]
          exact mul_le_mul_right
            (ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (hyinf j)) (by positivity)) _
      have hprod_ge : 1 ≤ (∏ j ∈ Finset.univ.erase k, w j y ^ (a / (p j * M))) *
          (C₁ * ∏ j : Fin m, G (some j) y ^ η j) := by
        rw [show C₁ * ∏ j : Fin m, G (some j) y ^ η j =
            ∏ j ∈ Finset.univ.erase k, (cFac j * G (some j) y ^ η j) by
          rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp [cFac, G, η], ← Finset.prod_mul_distrib]
        exact Finset.one_le_prod hterm_ge
      exact ((mul_one _).symm.trans_le (mul_le_mul_right hprod_ge _)).trans_eq
        (by rw [hv_pow]; ring)
    refine ((laverage_mono_ae hpt).trans <| (TauCeti.laverage_const_mul hC1_fin _).trans_le <|
      mul_le_mul_right (laverage_prod_norm_pow_le Finset.univ hG_meas heOpt_sum heOpt_nonneg)
        C₁).trans_eq ?_
    rw [Fintype.prod_option]; dsimp only [G, eOpt]; rw [mul_left_comm]; congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      show cFac k * (⨍⁻ y in s, (if k = k then 1
        else if 1 < p k then w k y ^ (-(1 / (p k - 1))) else 1) ∂μ) ^ η k = 1 by simp [cFac, η],
      one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hG_some : (fun y ↦ if j = k then 1
        else if 1 < p j then w j y ^ (-(1 / (p j - 1))) else 1) =
        fun y ↦ if 1 < p j then w j y ^ (-(1 / (p j - 1))) else 1 := by
      ext y; exact ite_eq_right_iff.mpr fun h ↦ (hjk h).elim
    dsimp only [cFac, η]
    rw [multipleMuckenhouptFactor_def, hG_some, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
    split_ifs with hpj
    · rw [one_mul, ← ENNReal.rpow_mul]; congr 1; field_simp [hP_pos.ne', (hp_pos j).ne', hM_pos.ne']
    · rw [le_antisymm (not_lt.mp hpj) (hp j), inv_one, sub_self, mul_zero, zero_div,
        ENNReal.rpow_zero, mul_one, ← ENNReal.rpow_mul]
      congr 1; field_simp [hP_pos.ne', hM_pos.ne']

end HolderEstimates

/-! ### 3. LOPTT Individual-Weight Characterization and Projections -/

section LOPTTCharacterization

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] [MeasurableSpace X] in
private lemma eq_one_of_not_one_lt_natCast_mul_multipleWeightExp [NeZero m] {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) (h : ¬ 1 < (m : ℝ) * multipleWeightExp p) (j : Fin m) : p j = 1 :=
  by_contra fun hne ↦ h (one_lt_natCast_mul_multipleWeightExp hp
    ⟨j, lt_of_le_of_ne (hp j) (Ne.symm hne)⟩)

private lemma productWeight_of_multipleMuckenhoupt [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) :
    IsMultipleMuckenhouptProductWeight μ p w := by
  rcases hw with ⟨hw_meas, hw_pos, hw_fin⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hv_meas := aemeasurable_multipleWeightProduct p hw_meas
  have hv_pos := ae_pos_lt_top_multipleWeightProduct hp_pos hw_pos
  rw [isMultipleMuckenhouptProductWeight_def]; split_ifs with hmP_gt
  · have hstrict : ∃ j, 1 < p j := by
      by_contra hall; push Not at hall
      have hp1 : ∀ j, p j = 1 := fun j ↦ le_antisymm (hall j) (hp j)
      have hP_eq : P = (m : ℝ)⁻¹ := by rw [hP_def, multipleWeightExp_def]; simp [hp1]
      rw [← hP_def, hP_eq, mul_inv_cancel₀ hm_pos.ne'] at hmP_gt; exact lt_irrefl 1 hmP_gt
    refine ⟨hv_meas, hv_pos, (muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_).trans_lt hw_fin⟩
    exact (mul_le_mul_right
      (setLAverage_product_rpow_le_prod_factor hp hstrict hw_meas hw_pos _) _).trans
      (mul_prod_multipleMuckenhouptFactor_le μ p w x hr)
  · have hp1 := eq_one_of_not_one_lt_natCast_mul_multipleWeightExp hp hmP_gt
    refine ⟨hv_meas, hv_pos, (multipleMuckenhouptConst μ p w).toNNReal, ?_⟩
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hw_fin.ne]
    refine ae_uncenteredMaximalFunction_le_of_ball_essInf_le hv_pos hw_fin.ne fun x r hr ↦ ?_
    have hinf_prod : (essInf (multipleWeightProduct p w) (μ.restrict (ball x r)))⁻¹ ≤
        ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball x r) := by
      have hinf_ge : ∏ j : Fin m, essInf (w j) (μ.restrict (ball x r)) ^ P ≤
          essInf (multipleWeightProduct p w) (μ.restrict (ball x r)) :=
        le_essInf_of_ae_le _ <| (ae_all_iff.mpr fun j ↦
          ae_essInf_le (f := w j) (μ := μ.restrict (ball x r))).mono fun y hy ↦ by
            rw [multipleWeightProduct_apply, ← hP_def]; exact Finset.prod_le_prod fun j _ ↦ by
              rw [hp1 j, div_one]; exact ENNReal.rpow_le_rpow (hy j) hP_pos.le
      rw [Finset.prod_congr rfl fun j _ ↦ by
        rw [hp1 j, multipleMuckenhouptFactor_one, ENNReal.inv_rpow]]
      rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
      · rw [Measure.restrict_eq_zero.mpr hB0, essInf_measure_zero, ENNReal.inv_top]; exact zero_le
      · rw [← ENNReal.prod_inv_distrib fun _ _ j _ _ ↦ Or.inr <|
          ENNReal.rpow_ne_top_of_nonneg hP_pos.le (essInf_lt_top_of_ae_lt_top hB0
            (ae_restrict_of_ae ((hw_pos j).mono fun _ h ↦ h.2))).ne]
        exact ENNReal.inv_le_inv.mpr hinf_ge
    exact (mul_le_mul_right hinf_prod _).trans (mul_prod_multipleMuckenhouptFactor_le μ p w x hr)

private lemma component_of_multipleMuckenhoupt [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w)
    (k : Fin m) : IsMultipleMuckenhouptComponent μ m (p k) (w k) := by
  rcases hw with ⟨hw_meas, hw_pos, hw_fin⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  rw [isMultipleMuckenhouptComponent_def]; split_ifs with hk
  · have hk1 : 0 < p k - 1 := sub_pos.mpr hk
    have hpk_pos : 0 < p k := hp_pos k
    have hα_pos : 0 < p k / (P * (p k - 1)) := by positivity
    let qk := (m : ℝ) * (p k / (p k - 1)); let M := (m : ℝ) * p k - (p k - 1)
    have hM_pos : 0 < M := by dsimp [M]; nlinarith
    have hqk1_eq : qk - 1 = M / (p k - 1) := by dsimp [qk, M]; field_simp [hk1.ne']
    have hqk1_pos : 0 < qk - 1 := by rw [hqk1_eq]; positivity
    refine ⟨(hw_meas k).pow_const _, ae_pos_lt_top_rpow (hw_pos k) _,
      (muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg hα_pos.le hw_fin.ne)⟩
    let s := ball x r
    rcases eq_or_ne (μ s) 0 with hB0 | hB0
    · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
      exact zero_le
    rcases eq_or_ne (μ s) ∞ with hBtop | hBtop
    · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
    have hcomp_avg := setLAverage_component_rpow_le hp hw_meas hw_pos k hB0 hBtop
    dsimp only at hcomp_avg; rw [← hP_def] at hcomp_avg
    have hrew : ⨍⁻ y in s, (w k y ^ (-(1 / (p k - 1)))) ^ (-(1 / (qk - 1))) ∂μ =
        ⨍⁻ y in s, w k y ^ (1 / M) ∂μ := laverage_congr (.of_forall fun y ↦ by
      dsimp; rw [← ENNReal.rpow_mul, hqk1_eq]; congr 1; field_simp [hk1.ne', hM_pos.ne'])
    have hrpow := ENNReal.rpow_le_rpow (hrew.trans_le hcomp_avg) hqk1_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqk1_pos.le, ← ENNReal.rpow_mul,
      ← ENNReal.prod_rpow_of_nonneg hqk1_pos.le] at hrpow
    have hexp_qk : p k / (P * M) * (qk - 1) = p k / (P * (p k - 1)) := by
      rw [hqk1_eq]; field_simp [hP_pos.ne', hk1.ne', hM_pos.ne']
    have hrpow' : (⨍⁻ y in s, (w k y ^ (-(1 / (p k - 1)))) ^ (-(1 / (qk - 1))) ∂μ) ^ (qk - 1) ≤
        (⨍⁻ y in s, multipleWeightProduct p w y ∂μ) ^ (p k / (P * (p k - 1))) *
          ∏ j ∈ Finset.univ.erase k,
            multipleMuckenhouptFactor μ P (p j) (w j) s ^ (p k / (P * (p k - 1))) :=
      hrpow.trans_eq <| by rw [hexp_qk]; exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
        rw [← ENNReal.rpow_mul, hexp_qk])
    have hfk : ⨍⁻ y in s, w k y ^ (-(1 / (p k - 1))) ∂μ =
        multipleMuckenhouptFactor μ P (p k) (w k) s ^ (p k / (P * (p k - 1))) := by
      rw [multipleMuckenhouptFactor_of_one_lt _ _ hk, ← ENNReal.rpow_mul,
        show P * (p k - 1) / p k * (p k / (P * (p k - 1))) = 1 by
          field_simp [hP_pos.ne', hk1.ne', hpk_pos.ne'], ENNReal.rpow_one]
    refine ((mul_le_mul_right hrpow' _).trans_eq ?_).trans
      (ENNReal.rpow_le_rpow (mul_prod_multipleMuckenhouptFactor_le μ p w x hr) hα_pos.le)
    rw [hfk, ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le, ← ENNReal.prod_rpow_of_nonneg hα_pos.le,
      ← hP_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; ring
  · have hk_eq : p k = 1 := le_antisymm (not_lt.mp hk) (hp k)
    have hα_pos : 0 < 1 / ((m : ℝ) * P) := by positivity
    have hpow_fin : multipleMuckenhouptConst μ p w ^ (1 / ((m : ℝ) * P)) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hα_pos.le hw_fin.ne
    refine ⟨(hw_meas k).pow_const _, ae_pos_lt_top_rpow (hw_pos k) _,
      (multipleMuckenhouptConst μ p w ^ (1 / ((m : ℝ) * P))).toNNReal, ?_⟩
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hpow_fin.ne]
    refine ae_uncenteredMaximalFunction_le_of_ball_essInf_le
      (ae_pos_lt_top_rpow (hw_pos k) _) hpow_fin.ne fun x r hr ↦ ?_
    let s := ball x r
    rcases eq_or_ne (μ s) 0 with hB0 | hB0
    · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
      exact zero_le
    rcases eq_or_ne (μ s) ∞ with hBtop | hBtop
    · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
    have hcomp_avg := setLAverage_component_rpow_le hp hw_meas hw_pos k hB0 hBtop
    dsimp only at hcomp_avg
    rw [hk_eq, sub_self, sub_zero, mul_one, ← hP_def, mul_comm P (m : ℝ)] at hcomp_avg
    have hinf_k : (essInf (fun y ↦ w k y ^ (1 / (m : ℝ))) (μ.restrict s))⁻¹ =
        multipleMuckenhouptFactor μ P (p k) (w k) s ^ (1 / ((m : ℝ) * P)) := by
      rw [essInf_rpow_of_pos (by positivity), hk_eq, multipleMuckenhouptFactor_one,
        ← ENNReal.inv_rpow, ← ENNReal.rpow_mul]; congr 1; field_simp [hP_pos.ne', hm_pos.ne']
    refine ((mul_le_mul_left hcomp_avg _).trans_eq ?_).trans
      (ENNReal.rpow_le_rpow (mul_prod_multipleMuckenhouptFactor_le μ p w x hr) hα_pos.le)
    rw [hinf_k, ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le,
      ← ENNReal.prod_rpow_of_nonneg hα_pos.le, ← hP_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; ring

omit [PseudoMetricSpace X] in
private lemma one_le_product_dual_mul_prod_comp [NeZero m] {μ : Measure X} {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) {w : Fin m → X → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) {s : Set X} (hB0 : μ s ≠ 0) (hBtop : μ s ≠ ∞) :
    (if 1 < (m : ℝ) * multipleWeightExp p then
        (⨍⁻ y in s, multipleWeightProduct p w y ^
          (-(1 / ((m : ℝ) * multipleWeightExp p - 1))) ∂μ) ^ ((m : ℝ) * multipleWeightExp p - 1)
      else (essInf (multipleWeightProduct p w) (μ.restrict s))⁻¹) *
      ∏ j : Fin m, (if 1 < p j then
          (⨍⁻ y in s, (w j y ^ (-(1 / (p j - 1)))) ^
            (-(1 / ((m : ℝ) * (p j / (p j - 1)) - 1))) ∂μ) ^ ((m : ℝ) * (p j / (p j - 1)) - 1)
        else ⨍⁻ y in s, w j y ^ (1 / (m : ℝ)) ∂μ) ^
          (if 1 < p j then multipleWeightExp p * (p j - 1) / p j
            else (m : ℝ) * multipleWeightExp p) ≥ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  let c : Fin m → ℝ := fun j ↦ P * ((m : ℝ) - 1 + (p j)⁻¹)
  have hc_pos : ∀ j, 0 < c j := fun j ↦
    mul_pos hP_pos (by linarith [sub_nonneg.mpr hm_ge1, inv_pos.mpr (hp_pos j)])
  have hsum_c : ∑ j : Fin m, c j = (m : ℝ) * ((m : ℝ) - 1) * P + 1 := by
    dsimp [c]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← inv_multipleWeightExp p, ← hP_def, mul_add,
      mul_inv_cancel₀ hP_pos.ne']; ring
  let g : Fin m → X → ℝ≥0∞ := fun j y ↦
    if 1 < p j then (w j y ^ (-(1 / (p j - 1)))) ^ (-(1 / ((m : ℝ) * (p j / (p j - 1)) - 1)))
    else w j y ^ (1 / (m : ℝ))
  have hg_meas : ∀ j, AEMeasurable (g j) (μ.restrict s) := fun j ↦ by
    dsimp [g]; split_ifs
    exacts [((hw_meas j).restrict.pow_const _).pow_const _, (hw_meas j).restrict.pow_const _]
  have hBcomp_eq : ∀ j : Fin m, (if 1 < p j then
      (⨍⁻ y in s, (w j y ^ (-(1 / (p j - 1)))) ^
        (-(1 / ((m : ℝ) * (p j / (p j - 1)) - 1))) ∂μ) ^ ((m : ℝ) * (p j / (p j - 1)) - 1)
    else ⨍⁻ y in s, w j y ^ (1 / (m : ℝ)) ∂μ) ^
      (if 1 < p j then P * (p j - 1) / p j else (m : ℝ) * P) =
      (⨍⁻ y in s, g j y ∂μ) ^ c j := fun j ↦ by
    dsimp only [g, c]; split_ifs with hpj
    · rw [← ENNReal.rpow_mul]; congr 1
      have hj1 : p j - 1 ≠ 0 := (sub_pos.mpr hpj).ne'; field_simp [hj1, (hp_pos j).ne']; ring
    · congr 1; rw [le_antisymm (not_lt.mp hpj) (hp j)]; ring
  have hg_rpow : ∀ (j : Fin m) (y : X), g j y ^ c j = w j y ^ (P / p j) := fun j y ↦ by
    dsimp only [g, c]; split_ifs with hpj
    · have hj1 : p j - 1 ≠ 0 := (sub_pos.mpr hpj).ne'
      have hMj_pos : 0 < (m : ℝ) * p j - (p j - 1) := by nlinarith [sub_pos.mpr hpj]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1
      rw [show (m : ℝ) * (p j / (p j - 1)) - 1 = ((m : ℝ) * p j - (p j - 1)) / (p j - 1) by
        field_simp [hj1]]
      field_simp [hj1, (hp_pos j).ne', hMj_pos.ne']
      rw [show p j * ((m : ℝ) - 1) + 1 = p j * (m : ℝ) - (p j - 1) by ring]
      exact div_self (by linarith)
    · rw [← ENNReal.rpow_mul, le_antisymm (not_lt.mp hpj) (hp j), inv_one, sub_add_cancel, div_one]
      congr 1; field_simp [hm_pos.ne']
  simp_rw [hBcomp_eq]; split_ifs with hmP_gt
  · have hmP1_pos : 0 < (m : ℝ) * P - 1 := sub_pos.mpr hmP_gt
    let S : ℝ := (m : ℝ) ^ 2 * P
    have hS_pos : 0 < S := by positivity
    let Fopt : Option (Fin m) → X → ℝ≥0∞
      | none, y => multipleWeightProduct p w y ^ (-(1 / ((m : ℝ) * P - 1)))
      | some j, y => g j y
    let qopt : Option (Fin m) → ℝ | none => ((m : ℝ) * P - 1) / S | some j => c j / S
    have hqopt_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ qopt o := by
      rintro (_ | j) _
      exacts [div_nonneg hmP1_pos.le hS_pos.le, div_nonneg (hc_pos j).le hS_pos.le]
    have hqopt_sum : ∑ o : Option (Fin m), qopt o = 1 := by
      rw [Fintype.sum_option]; dsimp [qopt, S]; rw [← Finset.sum_div, hsum_c, ← add_div,
        show (m : ℝ) * P - 1 + ((m : ℝ) * ((m : ℝ) - 1) * P + 1) = (m : ℝ) ^ 2 * P by ring,
        div_self hS_pos.ne']
    have hFopt_meas : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))),
        AEMeasurable (Fopt o) (μ.restrict s) := by
      rintro (_ | j) _
      exacts [(aemeasurable_multipleWeightProduct p hw_meas).restrict.pow_const _, hg_meas j]
    have h1_ae : (fun _ : X ↦ (1 : ℝ≥0∞)) =ᵐ[μ.restrict s]
        fun y ↦ ∏ o : Option (Fin m), Fopt o y ^ qopt o := by
      filter_upwards [ae_restrict_of_ae (ae_pos_lt_top_multipleWeightProduct hp_pos hw_pos)]
        with y ⟨hy0, hytop⟩
      rw [Fintype.prod_option]; dsimp only [Fopt, qopt]
      rw [show ∏ j : Fin m, g j y ^ (c j / S) = multipleWeightProduct p w y ^ (1 / S) by
          rw [multipleWeightProduct_apply, ← hP_def, ← ENNReal.prod_rpow_of_nonneg (by positivity)]
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [div_eq_mul_inv, ENNReal.rpow_mul, hg_rpow j y, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, one_div],
        ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne,
        show -(1 / ((m : ℝ) * P - 1)) * (((m : ℝ) * P - 1) / S) + 1 / S = 0 by
          field_simp [hmP1_pos.ne', hS_pos.ne']; ring, ENNReal.rpow_zero]
    have h1_avg : 1 ≤ ∏ o : Option (Fin m), (⨍⁻ y in s, Fopt o y ∂μ) ^ qopt o :=
      (by rw [setLAverage_eq, setLIntegral_const, one_mul, ENNReal.div_self hB0 hBtop] :
        (1 : ℝ≥0∞) = ⨍⁻ _y in s, (1 : ℝ≥0∞) ∂μ).trans_le <| (laverage_congr h1_ae).trans_le
          (laverage_prod_norm_pow_le Finset.univ hFopt_meas hqopt_sum hqopt_nonneg)
    have hpow := ENNReal.rpow_le_rpow h1_avg hS_pos.le
    rw [ENNReal.one_rpow, Fintype.prod_option, ENNReal.mul_rpow_of_nonneg _ _ hS_pos.le,
      ← ENNReal.prod_rpow_of_nonneg hS_pos.le] at hpow
    refine hpow.trans_eq ?_; dsimp only [Fopt, qopt]
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hS_pos.ne']
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hS_pos.ne'])
  · have hp1 := eq_one_of_not_one_lt_natCast_mul_multipleWeightExp hp hmP_gt
    have hP_eq : P = (m : ℝ)⁻¹ := by rw [hP_def, multipleWeightExp_def]; simp [hp1]
    have hc_eq : ∀ j, c j = 1 := fun j ↦ by
      dsimp [c]; rw [hP_eq, hp1 j, inv_one, sub_add_cancel, inv_mul_cancel₀ hm_pos.ne']
    have hq_sum : ∑ _j : Fin m, (1 / (m : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hm_pos.ne']
    let E₀ := essInf (multipleWeightProduct p w) (μ.restrict s) ^ (1 / (m : ℝ))
    have hinf_le : E₀ ≤ ∏ j : Fin m, (⨍⁻ y in s, g j y ∂μ) ^ (1 / (m : ℝ)) := by
      have hpt_inf : ∀ᵐ y ∂μ.restrict s, E₀ ≤ ∏ j : Fin m, g j y ^ (1 / (m : ℝ)) :=
        (ae_essInf_le (f := multipleWeightProduct p w) (μ := μ.restrict s)).mono fun y hy ↦
          (ENNReal.rpow_le_rpow hy (by positivity)).trans_eq <| by
            rw [multipleWeightProduct_apply, ← hP_def,
              ← ENNReal.prod_rpow_of_nonneg (by positivity)]
            exact Finset.prod_congr rfl fun j _ ↦ by rw [← hg_rpow j y, hc_eq j, ENNReal.rpow_one]
      exact (by rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop] :
        E₀ = ⨍⁻ _y in s, E₀ ∂μ).trans_le <| (laverage_mono_ae hpt_inf).trans <|
          laverage_prod_norm_pow_le Finset.univ (fun j _ ↦ hg_meas j) hq_sum
            (fun _ _ ↦ by positivity)
    have hinf_le' : essInf (multipleWeightProduct p w) (μ.restrict s) ≤
        ∏ j : Fin m, (⨍⁻ y in s, g j y ∂μ) ^ c j := by
      have hpow := ENNReal.rpow_le_rpow hinf_le hm_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one,
        ← ENNReal.prod_rpow_of_nonneg hm_pos.le] at hpow
      exact hpow.trans_eq (Finset.prod_congr rfl fun j _ ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', hc_eq j, ENNReal.rpow_one])
    have hinf_lt := essInf_lt_top_of_ae_lt_top hB0 <| ae_restrict_of_ae (s := s)
      ((ae_pos_lt_top_multipleWeightProduct hp_pos hw_pos).mono fun _ h ↦ h.2)
    rcases eq_or_ne (essInf (multipleWeightProduct p w) (μ.restrict s)) 0 with he0 | he0
    · rw [he0, ENNReal.inv_zero, ENNReal.top_mul (ennreal_prod_pos _ fun j _ ↦ by
        rw [hc_eq j, ENNReal.rpow_one]
        exact laverage_pos_of_ae_pos hB0 hBtop (hg_meas j) <| by
          rw [show g j = fun y ↦ w j y ^ (1 / (m : ℝ)) by
            ext y; dsimp [g]
            exact ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) (hp1 j ▸ h)).elim]
          exact ae_restrict_of_ae ((ae_pos_lt_top_rpow (hw_pos j) _).mono fun _ h ↦ h.1)).ne']
      exact le_top
    · exact (ENNReal.inv_mul_cancel he0 hinf_lt.ne).symm.trans_le (mul_le_mul_right hinf_le' _)

/-- **LOPTT Individual-Weight Characterization** (Lerner–Ombrosi–Pérez–Torres–Trujillo-González):
for $m \ge 1$ and $1 \le p_1, \dots, p_m < \infty$ with $1/P = \sum_j 1/p_j$,
$$\vec{w} \in A_{\vec{p}}(\mu) \iff v_{\vec{w}} \in A_{m P}(\mu) \;\land\;
  \forall j,\, w_j^{1 - p_j'} \in A_{m p_j'}(\mu),$$
where $v_{\vec{w}} \in A_{m P}$ means $v_{\vec{w}} \in A_1$ when $m P = 1$ (all $p_j = 1$) and
$w_j^{1 - p_j'} \in A_{m p_j'}$ means $w_j^{1/m} \in A_1$ when $p_j = 1$. -/
theorem isMultipleMuckenhouptWeight_iff_individual [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) {w : Fin m → X → ℝ≥0∞} :
    IsMultipleMuckenhouptWeight μ p w ↔
      IsMultipleMuckenhouptProductWeight μ p w ∧
        ∀ j : Fin m, IsMultipleMuckenhouptComponent μ m (p j) (w j) := by
  refine ⟨fun hw ↦ ⟨productWeight_of_multipleMuckenhoupt hp hw,
    component_of_multipleMuckenhoupt hp hw⟩, fun ⟨hv_cond, hcomp⟩ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p with hP_def
  have hw_meas : ∀ j, AEMeasurable (w j) μ := fun j ↦ by
    have hj := hcomp j; rw [isMultipleMuckenhouptComponent_def] at hj; split_ifs at hj with hpj
    · have h1 := hj.1.pow_const (-(p j - 1)); have hne : p j - 1 ≠ 0 := (sub_pos.mpr hpj).ne'
      rwa [show (fun x ↦ (w j x ^ (-(1 / (p j - 1)))) ^ (-(p j - 1))) = w j by
        ext x; rw [← ENNReal.rpow_mul, show -(1 / (p j - 1)) * -(p j - 1) = 1 by field_simp [hne],
          ENNReal.rpow_one]] at h1
    · have h1 := hj.1.pow_const (m : ℝ)
      rwa [show (fun x ↦ (w j x ^ (1 / (m : ℝ))) ^ (m : ℝ)) = w j by
        ext x; rw [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one]] at h1
  have hw_pos : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞ := fun j ↦ by
    have hj := hcomp j; rw [isMultipleMuckenhouptComponent_def] at hj; split_ifs at hj with hpj
    · have hne : p j - 1 ≠ 0 := (sub_pos.mpr hpj).ne'
      exact (ae_pos_lt_top_rpow hj.2.1 (-(p j - 1))).mono fun x hx ↦ by
        rwa [← ENNReal.rpow_mul, show -(1 / (p j - 1)) * -(p j - 1) = 1 by field_simp [hne],
          ENNReal.rpow_one] at hx
    · exact (ae_pos_lt_top_rpow hj.2.1 (m : ℝ)).mono fun x hx ↦ by
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one] at hx
  refine ⟨hw_meas, hw_pos, ?_⟩
  have hKv : ∃ Kv : ℝ≥0∞, Kv < ∞ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, multipleWeightProduct p w y ∂μ) *
        (if 1 < (m : ℝ) * P then (⨍⁻ y in ball x r,
            multipleWeightProduct p w y ^ (-(1 / ((m : ℝ) * P - 1))) ∂μ) ^ ((m : ℝ) * P - 1)
          else (essInf (multipleWeightProduct p w) (μ.restrict (ball x r)))⁻¹) ≤ Kv := by
    rw [isMultipleMuckenhouptProductWeight_def, ← hP_def] at hv_cond
    split_ifs at hv_cond with hmP_gt
    · refine ⟨muckenhouptConst μ ((m : ℝ) * P) (multipleWeightProduct p w), hv_cond.2.2,
        fun x r hr ↦ by
          simp only [hmP_gt, ↓reduceIte]; exact mul_rpow_setLAverage_le_muckenhouptConst μ _ _ x hr⟩
    · obtain ⟨_, _, C, hC⟩ := hv_cond
      refine ⟨(C : ℝ≥0∞), ENNReal.coe_lt_top, fun x r _ ↦ by
        simp only [hmP_gt, ↓reduceIte]; exact mul_essInf_inv_le_of_isMuckenhouptOneWith hC x r⟩
  obtain ⟨Kv, hKv_lt, hKv_bd⟩ := hKv
  have hKj : ∀ j : Fin m, ∃ Kj : ℝ≥0∞, Kj < ∞ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      (if 1 < p j then (⨍⁻ y in ball x r, w j y ^ (-(1 / (p j - 1))) ∂μ) *
          (⨍⁻ y in ball x r, (w j y ^ (-(1 / (p j - 1)))) ^
            (-(1 / ((m : ℝ) * (p j / (p j - 1)) - 1))) ∂μ) ^ ((m : ℝ) * (p j / (p j - 1)) - 1)
        else (⨍⁻ y in ball x r, w j y ^ (1 / (m : ℝ)) ∂μ) *
          (essInf (fun y ↦ w j y ^ (1 / (m : ℝ))) (μ.restrict (ball x r)))⁻¹) ≤ Kj := fun j ↦ by
    have hj := hcomp j; rw [isMultipleMuckenhouptComponent_def] at hj; split_ifs at hj with hpj
    · refine ⟨muckenhouptConst μ ((m : ℝ) * (p j / (p j - 1)))
        (fun x ↦ w j x ^ (-(1 / (p j - 1)))), hj.2.2, fun x r hr ↦ by
          simp only [hpj, ↓reduceIte]; exact mul_rpow_setLAverage_le_muckenhouptConst μ _ _ x hr⟩
    · obtain ⟨_, _, C, hC⟩ := hj
      refine ⟨(C : ℝ≥0∞), ENNReal.coe_lt_top, fun x r _ ↦ by
        simp only [hpj, ↓reduceIte]; exact mul_essInf_inv_le_of_isMuckenhouptOneWith hC x r⟩
  choose Kj hKj_lt hKj_bd using hKj
  let β : Fin m → ℝ := fun j ↦ if 1 < p j then P * (p j - 1) / p j else (m : ℝ) * P
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ by
    dsimp [β]; split_ifs with hpj
    · have : 0 < p j - 1 := sub_pos.mpr hpj; have := hp_pos j; positivity
    · positivity
  have hKtot_lt : Kv * ∏ j : Fin m, Kj j ^ β j < ∞ :=
    ENNReal.mul_lt_top hKv_lt <|
      ENNReal.prod_lt_top fun j _ ↦ ENNReal.rpow_lt_top_of_nonneg (hβ_pos j).le (hKj_lt j).ne
  refine (multipleMuckenhouptConst_le_iff.mpr fun x r hr ↦ ?_).trans_lt hKtot_lt
  let s := ball x r
  rcases eq_or_ne (μ s) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
    exact zero_le
  rcases eq_or_ne (μ s) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
  let Bcomp : Fin m → ℝ≥0∞ := fun j ↦
    if 1 < p j then (⨍⁻ y in s, (w j y ^ (-(1 / (p j - 1)))) ^
        (-(1 / ((m : ℝ) * (p j / (p j - 1)) - 1))) ∂μ) ^ ((m : ℝ) * (p j / (p j - 1)) - 1)
    else ⨍⁻ y in s, w j y ^ (1 / (m : ℝ)) ∂μ
  have h1_le := one_le_product_dual_mul_prod_comp hp hw_meas hw_pos hB0 hBtop
  have hfac_mul_B : ∀ j : Fin m,
      multipleMuckenhouptFactor μ P (p j) (w j) s * Bcomp j ^ β j ≤ Kj j ^ β j := fun j ↦ by
    refine le_trans ?_ (ENNReal.rpow_le_rpow (hKj_bd j x hr) (hβ_pos j).le)
    rw [multipleMuckenhouptFactor_def]; dsimp only [Bcomp, β, s]; split_ifs with hpj
    · exact le_of_eq (ENNReal.mul_rpow_of_nonneg _ _ (by
        have : 0 < p j - 1 := sub_pos.mpr hpj; have := hp_pos j; positivity)).symm
    · refine le_of_eq ?_; rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm]; congr 1
      rw [essInf_rpow_of_pos (by positivity), ← ENNReal.inv_rpow, ← ENNReal.rpow_mul]
      congr 1; field_simp [hm_pos.ne']
  exact ((by simpa only [mul_one] using mul_le_mul_right h1_le.le _ :
      (⨍⁻ y in s, multipleWeightProduct p w y ∂μ) *
        ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) s ≤ _).trans_eq
    (by dsimp only [Bcomp, β, P]; rw [Finset.prod_mul_distrib]; ring)).trans
    (mul_le_mul' (hKv_bd x hr) (Finset.prod_le_prod fun j _ ↦ hfac_mul_B j))

/-- Projection of `IsMultipleMuckenhouptWeight` to $v_{\vec{w}} \in A_{m P}$ when $m P > 1$. -/
theorem IsMultipleMuckenhouptWeight.product_isMuckenhouptWeight [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) (hp : ∀ j, 1 ≤ p j)
    (hstrict : ∃ j, 1 < p j) :
    IsMuckenhouptWeight μ ((m : ℝ) * multipleWeightExp p) (multipleWeightProduct p w) :=
  (isMultipleMuckenhouptProductWeight_of_one_lt _
    (one_lt_natCast_mul_multipleWeightExp hp hstrict) _).mp
    ((isMultipleMuckenhouptWeight_iff_individual hp).mp hw).1

/-- Projection of `IsMultipleMuckenhouptWeight` to $v_{\vec{w}} \in A_1$ when all `p j = 1`. -/
theorem IsMultipleMuckenhouptWeight.product_isMuckenhouptOne [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) (hp : ∀ j, p j = 1) :
    IsMuckenhouptOne μ (multipleWeightProduct p w) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  exact (isMultipleMuckenhouptProductWeight_of_le_one _
    (by rw [multipleWeightExp_def]; simp [hp, mul_inv_cancel₀ hm_pos.ne']) _).mp
    ((isMultipleMuckenhouptWeight_iff_individual fun j ↦ (hp j).ge).mp hw).1

/-- Projection of `IsMultipleMuckenhouptWeight` to $w_j^{1 - p_j'} \in A_{m p_j'}$ (`p j > 1`). -/
theorem IsMultipleMuckenhouptWeight.dual_isMuckenhouptWeight [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) (hp : ∀ j, 1 ≤ p j)
    {j : Fin m} (hj : 1 < p j) :
    IsMuckenhouptWeight μ ((m : ℝ) * (p j / (p j - 1))) (fun x ↦ w j x ^ (-(1 / (p j - 1)))) :=
  (isMultipleMuckenhouptComponent_of_one_lt _ _ hj _).mp
    (((isMultipleMuckenhouptWeight_iff_individual hp).mp hw).2 j)

/-- Projection of `IsMultipleMuckenhouptWeight` to $w_j^{1 / m} \in A_1$ (`p j = 1`). -/
theorem IsMultipleMuckenhouptWeight.rpow_inv_isMuckenhouptOne [NeZero m]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) (hp : ∀ j, 1 ≤ p j)
    {j : Fin m} (hj : p j = 1) :
    IsMuckenhouptOne μ (fun x ↦ w j x ^ (1 / (m : ℝ))) := by
  simpa [hj] using ((isMultipleMuckenhouptWeight_iff_individual hp).mp hw).2 j

end LOPTTCharacterization

/-! ### 4. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

variable {m : ℕ}

/-- Positive witness on `ℝ` for `IsMultipleMuckenhouptComponent`. -/
theorem exists_isMultipleMuckenhouptComponent_real [NeZero m] {q : ℝ} (hq : 1 ≤ q) :
    ∃ w : ℝ → ℝ≥0∞, IsMultipleMuckenhouptComponent (volume : Measure ℝ) m q w :=
  ⟨fun _ ↦ 1, ((isMultipleMuckenhouptWeight_iff_individual (p := fun _ : Fin m ↦ q)
    (fun _ ↦ hq)).mp (isMultipleMuckenhouptWeight_const volume (fun _ ↦ hq)
      zero_lt_one ENNReal.one_lt_top)).2 ⟨0, NeZero.pos m⟩⟩

/-- Negative witness on `ℝ` for `IsMultipleMuckenhouptComponent` among a.e. positive finite
measurable weights. -/
theorem exists_not_isMultipleMuckenhouptComponent_real [NeZero m] {q : ℝ} (hq : 1 ≤ q) :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w (volume : Measure ℝ) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      ¬ IsMultipleMuckenhouptComponent (volume : Measure ℝ) m q w := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  by_cases hq1 : 1 < q
  · have hqsub : 0 < q - 1 := sub_pos.mpr hq1
    have hr : 1 < (m : ℝ) * (q / (q - 1)) := by
      have : 1 < q / (q - 1) := (one_lt_div hqsub).mpr (by linarith); nlinarith
    obtain ⟨u, hu_meas, hu_pos, hu_not⟩ := exists_not_isMultipleMuckenhouptWeight_real (m := 1)
      (p := fun _ ↦ (m : ℝ) * (q / (q - 1))) (fun _ ↦ hr.le)
    refine ⟨fun x ↦ u 0 x ^ (-(q - 1)), (hu_meas 0).pow_const _, ae_pos_lt_top_rpow (hu_pos 0) _,
      fun hcomp ↦ hu_not ((isMultipleMuckenhouptWeight_one_iff_of_one_lt hr).mpr ?_)⟩
    rw [isMultipleMuckenhouptComponent_of_one_lt _ _ hq1] at hcomp
    rwa [show (fun x ↦ (u 0 x ^ (-(q - 1))) ^ (-(1 / (q - 1)))) = u 0 by
      ext x; rw [← ENNReal.rpow_mul, show -(q - 1) * -(1 / (q - 1)) = 1 by field_simp [hqsub.ne'],
        ENNReal.rpow_one]] at hcomp
  · obtain ⟨u, hu_meas, hu_pos, hu_not⟩ :=
      exists_not_isMultipleMuckenhouptWeight_real (m := 1) (p := fun _ ↦ 1) (fun _ ↦ le_rfl)
    refine ⟨fun x ↦ u 0 x ^ (m : ℝ), (hu_meas 0).pow_const _, ae_pos_lt_top_rpow (hu_pos 0) _,
      fun hcomp ↦ hu_not ((isMultipleMuckenhouptWeight_one_iff_isMuckenhouptOne rfl).mpr ?_)⟩
    rw [le_antisymm (not_lt.mp hq1) hq, isMultipleMuckenhouptComponent_one] at hcomp
    rwa [show (fun x ↦ (u 0 x ^ (m : ℝ)) ^ (1 / (m : ℝ))) = u 0 by
      ext x; rw [← ENNReal.rpow_mul, mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one]] at hcomp

/-- Positive witness on `ℝ` for `IsMultipleMuckenhouptProductWeight`. -/
theorem exists_isMultipleMuckenhouptProductWeight_real [NeZero m] {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) :
    ∃ w : Fin m → ℝ → ℝ≥0∞, IsMultipleMuckenhouptProductWeight (volume : Measure ℝ) p w :=
  ⟨fun _ _ ↦ 1, ((isMultipleMuckenhouptWeight_iff_individual hp).mp
    (isMultipleMuckenhouptWeight_const volume hp zero_lt_one ENNReal.one_lt_top)).1⟩

/-- Negative witness on `ℝ` for `IsMultipleMuckenhouptProductWeight` among a.e. positive finite
measurable weight tuples. -/
theorem exists_not_isMultipleMuckenhouptProductWeight_real [NeZero m] {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) :
    ∃ w : Fin m → ℝ → ℝ≥0∞,
      (∀ j, AEMeasurable (w j) (volume : Measure ℝ)) ∧
      (∀ j, ∀ᵐ x ∂(volume : Measure ℝ), 0 < w j x ∧ w j x < ∞) ∧
      ¬ IsMultipleMuckenhouptProductWeight (volume : Measure ℝ) p w := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set r := (m : ℝ) * multipleWeightExp p
  have hr : 1 ≤ r := one_le_natCast_mul_multipleWeightExp hp
  obtain ⟨u, hu_meas, hu_pos, hu_not⟩ :=
    exists_not_isMultipleMuckenhouptWeight_real (m := 1) (p := fun _ ↦ r) (fun _ ↦ hr)
  refine ⟨fun _ ↦ u 0, fun _ ↦ hu_meas 0, fun _ ↦ hu_pos 0, fun hprod ↦ hu_not ?_⟩
  have hveq : multipleWeightProduct p (fun _ ↦ u 0) =ᵐ[volume] u 0 :=
    (hu_pos 0).mono fun x ⟨h0, htop⟩ ↦ multipleWeightProduct_const hp_pos h0.ne' htop.ne x
  by_cases hr1 : 1 < r
  · rw [isMultipleMuckenhouptProductWeight_of_one_lt _ hr1] at hprod
    exact (isMultipleMuckenhouptWeight_one_iff_of_one_lt hr1).mpr (hprod.congr_ae hveq)
  · rw [isMultipleMuckenhouptProductWeight_of_le_one _ (not_lt.mp hr1)] at hprod
    exact ((isMultipleMuckenhouptWeight_one_iff_isMuckenhouptOne
      (le_antisymm (not_lt.mp hr1) hr)).mpr hprod).congr_ae fun j ↦ Fin.eq_zero j ▸ hveq

end Witnesses

end MeasureTheory

end
