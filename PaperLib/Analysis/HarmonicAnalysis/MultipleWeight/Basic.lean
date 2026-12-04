module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.MeasureTheory.Integral.Average

/-!
# Multiple Muckenhoupt Weights: Characteristics, Algebra, Dilation, and Geometry

This module develops the foundational Lerner–Ombrosi–Pérez–Torres–Trujillo-González (LOPTT) theory
of multiple Muckenhoupt weights $A_{\vec{p}}(\mu)$ on pseudometric measure spaces: the harmonic
target exponent $P = (\sum_j p_j^{-1})^{-1}$, the product weight
$v_{\vec{w}} = \prod_j w_j^{P/p_j}$, the $A_{\vec{p}}$ characteristic $[\vec{w}]_{A_{\vec{p}}}$
unifying $p_j > 1$ and the endpoint $p_j = 1$ (via essential infimum), positive scalar and power
identities, $m = 1$ reduction to scalar $A_p$ / $A_1$, ball–cube equivalence on $\mathbb{R}^d$
(comparing Euclidean balls with axis-aligned cubes), diagonal exponent dilation
$A_{\vec{p}} \subseteq A_{r \vec{p}}$ ($r \ge 1$), and nontrivial positive and negative witnesses
on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.multipleWeightExp`, `MeasureTheory.multipleWeightProduct`: the harmonic-sum target
  exponent $P = (\sum_{j : \mathrm{Fin}\,m} p_j^{-1})^{-1}$ and product weight
  $v_{\vec{w}}(x) = \prod_j w_j(x)^{P / p_j}$, with `_def`, `_apply`, scaling, power,
  measurability, positivity, and $m = 1$ / constant-weight APIs.
* `MeasureTheory.multipleMuckenhouptFactor`, `MeasureTheory.multipleMuckenhouptConst`,
  `MeasureTheory.IsMultipleMuckenhouptWeight`: the LOPTT $A_{\vec{p}}(\mu)$ characteristic
  $[\vec{w}]_{A_{\vec{p}}(\mu)}$ and weight class, with `_def`, `_iff`, ball-bound, positivity,
  almost-everywhere congruence, positive scalar invariance, $m = 1$ equivalence with
  `IsMuckenhouptWeight`, and constant-weight membership.
* `MeasureTheory.multipleMuckenhouptCubeConst`,
  `MeasureTheory.multipleMuckenhouptConst_le_mul_cubeConst`,
  `MeasureTheory.multipleMuckenhouptCubeConst_le_mul_const`,
  `MeasureTheory.isMultipleMuckenhouptWeight_iff_cubeConst_lt_top`: cube characteristic on
  `EuclideanSpace ℝ (Fin d)` and equivalence between ball and cube definitions of $A_{\vec{p}}$.
* `MeasureTheory.multipleMuckenhouptConst_dilate_le`,
  `MeasureTheory.IsMultipleMuckenhouptWeight.dilate_exponent`: quantitative diagonal dilation
  inclusion $A_{\vec{p}}(\mu) \subseteq A_{r \vec{p}}(\mu)$ for $r \ge 1$.
* `MeasureTheory.exists_isMultipleMuckenhouptWeight_real`,
  `MeasureTheory.exists_not_isMultipleMuckenhouptWeight_real`: nontrivial positive and negative
  witnesses on $(\mathbb{R}, \mathrm{volume})$.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma ennreal_prod_rpow_sum {ι : Type*} (s : Finset ι) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (e : ι → ℝ) :
    ∏ i ∈ s, c ^ e i = c ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hc₀ hc_top]

private lemma ennreal_prod_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne')

private lemma ae_pos_lt_top_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) (s : ℝ) :
    ∀ᵐ x ∂μ, 0 < w x ^ s ∧ w x ^ s < ∞ :=
  hw.mono fun _ ⟨h0, htop⟩ ↦
    ⟨ENNReal.rpow_pos h0 htop.ne, lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg' h0 htop.ne)⟩

private lemma laverage_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hB0 : μ s ≠ 0) (hBtop : μ s ≠ ∞) {f : α → ℝ≥0∞}
    (hf_meas : AEMeasurable f (μ.restrict s)) (hf_pos : ∀ᵐ y ∂μ.restrict s, 0 < f y) :
    0 < ⨍⁻ y in s, f y ∂μ := by
  rw [setLAverage_eq]
  refine ENNReal.div_pos (fun h0 ↦ ?_) hBtop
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

/-! ### 1. Harmonic Exponent and Product Weight -/

section ProductWeight

variable {m : ℕ} {X : Type*}

/-- The harmonic-sum exponent $P = (\sum_{j : \mathrm{Fin}\,m} p_j^{-1})^{-1}$ associated with
exponents `p : Fin m → ℝ`. -/
noncomputable def multipleWeightExp (p : Fin m → ℝ) : ℝ := (∑ j : Fin m, (p j)⁻¹)⁻¹

/-- Definitional unfolding of `MeasureTheory.multipleWeightExp`. -/
theorem multipleWeightExp_def (p : Fin m → ℝ) :
    multipleWeightExp p = (∑ j : Fin m, (p j)⁻¹)⁻¹ := rfl

@[simp, grind =]
theorem inv_multipleWeightExp (p : Fin m → ℝ) :
    (multipleWeightExp p)⁻¹ = ∑ j : Fin m, (p j)⁻¹ := inv_inv _

/-- Positivity of `multipleWeightExp p` when `m ≥ 1` and `0 < p j` for all `j`. -/
theorem multipleWeightExp_pos [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) :
    0 < multipleWeightExp p :=
  inv_pos.mpr <| Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp j)) Finset.univ_nonempty

/-- Lower bound `1 ≤ m * multipleWeightExp p` when `m ≥ 1` and `1 ≤ p j` for all `j`. -/
theorem one_le_natCast_mul_multipleWeightExp [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) :
    1 ≤ (m : ℝ) * multipleWeightExp p := by
  rw [multipleWeightExp_def, ← div_eq_mul_inv, one_le_div <|
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (zero_lt_one.trans_le (hp j))) Finset.univ_nonempty]
  exact (Finset.sum_le_sum fun j _ ↦ inv_le_one_of_one_le₀ (hp j)).trans_eq (by simp)

/-- Strict lower bound `1 < m * multipleWeightExp p` when `1 ≤ p j` and some `p j > 1`. -/
theorem one_lt_natCast_mul_multipleWeightExp [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j)
    (hstrict : ∃ j, 1 < p j) : 1 < (m : ℝ) * multipleWeightExp p := by
  obtain ⟨j₀, hj₀⟩ := hstrict
  rw [multipleWeightExp_def, ← div_eq_mul_inv, one_lt_div <|
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (zero_lt_one.trans_le (hp j))) Finset.univ_nonempty]
  exact (Finset.sum_lt_sum (fun j _ ↦ inv_le_one_of_one_le₀ (hp j))
    ⟨j₀, Finset.mem_univ j₀, inv_lt_one_of_one_lt₀ hj₀⟩).trans_eq (by simp)

/-- The normalized ratios `multipleWeightExp p / p j` sum to `1`. -/
theorem sum_multipleWeightExp_div [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) :
    ∑ j : Fin m, multipleWeightExp p / p j = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum, multipleWeightExp_def]
  exact inv_mul_cancel₀ (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hp j)) Finset.univ_nonempty).ne'

@[simp]
theorem multipleWeightExp_const_mul (r : ℝ) (p : Fin m → ℝ) :
    multipleWeightExp (fun j ↦ r * p j) = r * multipleWeightExp p := by
  simp only [multipleWeightExp_def, mul_inv, ← Finset.mul_sum, inv_inv]

@[simp, grind =]
theorem multipleWeightExp_one (p : Fin 1 → ℝ) : multipleWeightExp p = p 0 := by
  simp [multipleWeightExp_def]

/-- The product weight $v_{\vec{w}}(x) = \prod_{j : \mathrm{Fin}\,m} w_j(x)^{P / p_j}$ associated
with exponents `p : Fin m → ℝ` and weights `w : Fin m → X → ℝ≥0∞`. -/
noncomputable def multipleWeightProduct (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∏ j : Fin m, w j x ^ (multipleWeightExp p / p j)

/-- Definitional unfolding of `MeasureTheory.multipleWeightProduct`. -/
theorem multipleWeightProduct_def (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) :
    multipleWeightProduct p w = fun x ↦ ∏ j : Fin m, w j x ^ (multipleWeightExp p / p j) := rfl

@[simp, grind =]
theorem multipleWeightProduct_apply (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) (x : X) :
    multipleWeightProduct p w x = ∏ j : Fin m, w j x ^ (multipleWeightExp p / p j) := rfl

/-- Scaling the exponent vector by `r ≠ 0` leaves `multipleWeightProduct` unchanged. -/
theorem multipleWeightProduct_const_mul_exp {r : ℝ} (hr : r ≠ 0) (p : Fin m → ℝ)
    (w : Fin m → X → ℝ≥0∞) :
    multipleWeightProduct (fun j ↦ r * p j) w = multipleWeightProduct p w := by
  ext x; simp [multipleWeightProduct_apply, multipleWeightExp_const_mul, mul_div_mul_left _ _ hr]

/-- For `m = 1` and `p 0 ≠ 0`, `multipleWeightProduct p w x = w 0 x`. -/
theorem multipleWeightProduct_one {p : Fin 1 → ℝ} (hp : p 0 ≠ 0) (w : Fin 1 → X → ℝ≥0∞) (x : X) :
    multipleWeightProduct p w x = w 0 x := by simp [multipleWeightProduct_apply, div_self hp]

/-- Constant-weight evaluation of `multipleWeightProduct`. -/
theorem multipleWeightProduct_const [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (x : X) :
    multipleWeightProduct p (fun _ _ ↦ c) x = c := by
  rw [multipleWeightProduct_apply, ennreal_prod_rpow_sum _ hc₀ hc_top,
    sum_multipleWeightExp_div hp, ENNReal.rpow_one]

/-- Positive-scalar homogeneity of `multipleWeightProduct`: scaling each `w j` by `c j` multiplies
the product weight by `∏ j, c j ^ (P / p j)`. -/
theorem multipleWeightProduct_const_mul {p : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (c : Fin m → ℝ≥0∞) (w : Fin m → X → ℝ≥0∞) (x : X) :
    multipleWeightProduct p (fun j y ↦ c j * w j y) x =
      (∏ j : Fin m, c j ^ (multipleWeightExp p / p j)) * multipleWeightProduct p w x := by
  have hP : 0 ≤ multipleWeightExp p :=
    inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hp j).le)
  simp only [multipleWeightProduct_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hP (hp j).le)

/-- Power compatibility `v_{w^s} = v_w^s` for `s ≥ 0`. -/
theorem multipleWeightProduct_rpow (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) {s : ℝ} (hs : 0 ≤ s)
    (x : X) :
    multipleWeightProduct p (fun j y ↦ w j y ^ s) x = multipleWeightProduct p w x ^ s := by
  simp only [multipleWeightProduct_apply, ← ENNReal.prod_rpow_of_nonneg hs]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]

/-- Almost-everywhere measurability of `multipleWeightProduct p w`. -/
theorem aemeasurable_multipleWeightProduct [MeasurableSpace X] {μ : Measure X}
    (p : Fin m → ℝ) {w : Fin m → X → ℝ≥0∞} (hw : ∀ j, AEMeasurable (w j) μ) :
    AEMeasurable (multipleWeightProduct p w) μ :=
  Finset.aemeasurable_fun_prod _ fun j _ ↦ (hw j).pow_const _

/-- Measurability of `multipleWeightProduct p w`. -/
@[fun_prop]
theorem measurable_multipleWeightProduct [MeasurableSpace X]
    (p : Fin m → ℝ) {w : Fin m → X → ℝ≥0∞} (hw : ∀ j, Measurable (w j)) :
    Measurable (multipleWeightProduct p w) :=
  Finset.measurable_prod _ fun j _ ↦ (hw j).pow_const _

/-- Almost-everywhere positivity and finiteness of `multipleWeightProduct p w`. -/
theorem ae_pos_lt_top_multipleWeightProduct [MeasurableSpace X] {μ : Measure X}
    {p : Fin m → ℝ} (hp : ∀ j, 0 < p j) {w : Fin m → X → ℝ≥0∞}
    (hw : ∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) :
    ∀ᵐ x ∂μ, 0 < multipleWeightProduct p w x ∧ multipleWeightProduct p w x < ∞ := by
  have hP : 0 ≤ multipleWeightExp p :=
    inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hp j).le)
  exact (ae_all_iff.mpr hw).mono fun x hx ↦
    ⟨ennreal_prod_pos _ fun j _ ↦ ENNReal.rpow_pos (hx j).1 (hx j).2.ne,
      ENNReal.prod_lt_top fun j _ ↦ lt_top_iff_ne_top.mpr <|
        ENNReal.rpow_ne_top_of_nonneg (div_nonneg hP (hp j).le) (hx j).2.ne⟩

/-- Almost-everywhere congruence of `multipleWeightProduct`. -/
theorem multipleWeightProduct_congr_ae [MeasurableSpace X] {μ : Measure X}
    (p : Fin m → ℝ) {w₁ w₂ : Fin m → X → ℝ≥0∞} (h : ∀ j, w₁ j =ᵐ[μ] w₂ j) :
    multipleWeightProduct p w₁ =ᵐ[μ] multipleWeightProduct p w₂ :=
  (ae_all_iff.mpr h).mono fun _ hx ↦ Finset.prod_congr rfl fun j _ ↦ by simp [hx j]

end ProductWeight

/-! ### 2. Multiple Muckenhoupt Factors, Characteristics, and Weight Classes -/

section Factor

variable {X : Type*} [MeasurableSpace X]

/-- The $j$-th dual average factor in the $A_{\vec{p}}(\mu)$ characteristic on a set `s`:
for `q > 1`, `(⨍⁻ y in s, w y ^ (-(1 / (q - 1))) ∂μ) ^ (P * (q - 1) / q)`;
for `q ≤ 1`, `(essInf w (μ.restrict s))⁻¹ ^ P`. -/
noncomputable def multipleMuckenhouptFactor (μ : Measure X) (P q : ℝ) (w : X → ℝ≥0∞)
    (s : Set X) : ℝ≥0∞ :=
  if 1 < q then (⨍⁻ y in s, w y ^ (-(1 / (q - 1))) ∂μ) ^ (P * (q - 1) / q)
  else (essInf w (μ.restrict s))⁻¹ ^ P

/-- Definitional unfolding of `MeasureTheory.multipleMuckenhouptFactor`. -/
theorem multipleMuckenhouptFactor_def (μ : Measure X) (P q : ℝ) (w : X → ℝ≥0∞) (s : Set X) :
    multipleMuckenhouptFactor μ P q w s =
      if 1 < q then (⨍⁻ y in s, w y ^ (-(1 / (q - 1))) ∂μ) ^ (P * (q - 1) / q)
      else (essInf w (μ.restrict s))⁻¹ ^ P := rfl

@[simp, grind =]
theorem multipleMuckenhouptFactor_of_one_lt (μ : Measure X) (P : ℝ) {q : ℝ} (hq : 1 < q)
    (w : X → ℝ≥0∞) (s : Set X) :
    multipleMuckenhouptFactor μ P q w s =
      (⨍⁻ y in s, w y ^ (-(1 / (q - 1))) ∂μ) ^ (P * (q - 1) / q) :=
  ite_eq_left_iff.mpr fun h ↦ (h hq).elim

@[simp, grind =]
theorem multipleMuckenhouptFactor_one (μ : Measure X) (P : ℝ) (w : X → ℝ≥0∞) (s : Set X) :
    multipleMuckenhouptFactor μ P 1 w s = (essInf w (μ.restrict s))⁻¹ ^ P :=
  ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 1 h).elim

/-- Almost-everywhere congruence of `multipleMuckenhouptFactor`. -/
theorem multipleMuckenhouptFactor_congr_ae {μ : Measure X} {P q : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : w₁ =ᵐ[μ] w₂) (s : Set X) :
    multipleMuckenhouptFactor μ P q w₁ s = multipleMuckenhouptFactor μ P q w₂ s := by
  have hs : w₁ =ᵐ[μ.restrict s] w₂ := ae_restrict_of_ae h
  rw [multipleMuckenhouptFactor_def, multipleMuckenhouptFactor_def]; split_ifs
  · exact congrArg (· ^ _) (laverage_congr (hs.mono fun y hy ↦ by dsimp; rw [hy]))
  · rw [essInf_congr_ae hs]

/-- Strict positivity of `multipleMuckenhouptFactor` on a set of positive finite measure when
`0 < P` and `0 < w < ∞` almost everywhere. -/
theorem multipleMuckenhouptFactor_pos {μ : Measure X} {P q : ℝ}
    (hP : 0 < P) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : Set X} (hB0 : μ s ≠ 0) (hBtop : μ s ≠ ∞) :
    0 < multipleMuckenhouptFactor μ P q w s := by
  rw [multipleMuckenhouptFactor_def]; split_ifs with hq1
  · have hexp : 0 < P * (q - 1) / q := by
      have : 0 < q - 1 := sub_pos.mpr hq1; have : 0 < q := zero_lt_one.trans hq1; positivity
    exact ENNReal.rpow_pos_of_nonneg
      (laverage_pos_of_ae_pos hB0 hBtop ((hw_meas.restrict).pow_const _)
        (ae_restrict_of_ae ((ae_pos_lt_top_rpow hw_pos _).mono fun _ h ↦ h.1))) hexp.le
  · exact ENNReal.rpow_pos_of_nonneg (ENNReal.inv_pos.mpr
      (essInf_lt_top_of_ae_lt_top hB0 (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))).ne) hP.le

/-- Subset comparison for `multipleMuckenhouptFactor`: if `s ⊆ t` with `μ t ≠ ∞`, `0 < P`, and
`1 ≤ q`, then `Φ(s) ≤ (μ t / μ s) ^ P * Φ(t)`. -/
theorem multipleMuckenhouptFactor_le_of_subset {μ : Measure X} {P q : ℝ}
    (hP : 0 < P) (hq : 1 ≤ q) (w : X → ℝ≥0∞) {s t : Set X} (hst : s ⊆ t) (ht_fin : μ t ≠ ∞) :
    multipleMuckenhouptFactor μ P q w s ≤
      (μ t / μ s) ^ P * multipleMuckenhouptFactor μ P q w t := by
  rw [multipleMuckenhouptFactor_def, multipleMuckenhouptFactor_def]
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · split_ifs with hq1
    · have hexp_pos : 0 < P * (q - 1) / q := by
        have : 0 < q - 1 := sub_pos.mpr hq1; have : 0 < q := zero_lt_one.trans hq1; positivity
      rw [setLAverage_eq, setLIntegral_measure_zero _ _ hs0, ENNReal.zero_div,
        ENNReal.zero_rpow_of_pos hexp_pos]; exact zero_le
    · rw [Measure.restrict_eq_zero.mpr hs0, essInf_measure_zero, ENNReal.inv_top,
        ENNReal.zero_rpow_of_pos hP]; exact zero_le
  · have hs_fin : μ s ≠ ∞ := ne_top_of_le_ne_top ht_fin (measure_mono hst)
    have hge1 : 1 ≤ μ t / μ s := by
      rw [ENNReal.le_div_iff_mul_le (.inl hs0) (.inl hs_fin), one_mul]
      exact measure_mono hst
    split_ifs with hq1
    · have hq0 : 0 < q := zero_lt_one.trans hq1
      have hexp_nonneg : 0 ≤ P * (q - 1) / q := by
        have : 0 < q - 1 := sub_pos.mpr hq1; positivity
      have hexp_le : P * (q - 1) / q ≤ P := by rw [div_le_iff₀ hq0]; nlinarith
      refine ((ENNReal.rpow_le_rpow
        (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hst ht_fin) hexp_nonneg).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hexp_nonneg)).trans
        (mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le hge1 hexp_le) _)
    · have hinf : essInf w (μ.restrict t) ≤ essInf w (μ.restrict s) :=
        le_essInf_of_ae_le _ (ae_restrict_of_ae_restrict_of_subset hst
          (ae_essInf_le (f := w) (μ := μ.restrict t)))
      exact ((ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr hinf) hP.le).trans_eq
        (one_mul _).symm).trans (mul_le_mul_left (ENNReal.one_le_rpow hge1 hP) _)

end Factor

section MultipleMuckenhoupt

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The multiple Muckenhoupt $A_{\vec{p}}(\mu)$ characteristic $[\vec{w}]_{A_{\vec{p}}(\mu)}$ of
weights `w : Fin m → X → ℝ≥0∞` for exponents `p : Fin m → ℝ`. -/
noncomputable def multipleMuckenhouptConst (μ : Measure X) (p : Fin m → ℝ)
    (w : Fin m → X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    (⨍⁻ y in ball x r, multipleWeightProduct p w y ∂μ) *
      ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) (ball x r)

/-- Definitional unfolding of `MeasureTheory.multipleMuckenhouptConst`. -/
theorem multipleMuckenhouptConst_def (μ : Measure X) (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) :
    multipleMuckenhouptConst μ p w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        (⨍⁻ y in ball x r, multipleWeightProduct p w y ∂μ) *
          ∏ j : Fin m,
            multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) (ball x r) := rfl

/-- Every open ball `ball x r` (`0 < r`) has $A_{\vec{p}}$ product at most
`multipleMuckenhouptConst μ p w`. -/
theorem mul_prod_multipleMuckenhouptFactor_le (μ : Measure X) (p : Fin m → ℝ)
    (w : Fin m → X → ℝ≥0∞) (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in ball x r, multipleWeightProduct p w y ∂μ) *
      ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) (ball x r) ≤
        multipleMuckenhouptConst μ p w :=
  le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦ _) hr)

/-- Universal ball-product bound characterization of `MeasureTheory.multipleMuckenhouptConst`. -/
theorem multipleMuckenhouptConst_le_iff {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} {K : ℝ≥0∞} :
    multipleMuckenhouptConst μ p w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, multipleWeightProduct p w y ∂μ) *
        ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) (ball x r) ≤
          K :=
  ⟨fun h x _ hr ↦ (mul_prod_multipleMuckenhouptFactor_le μ p w x hr).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- Almost-everywhere congruence of `multipleMuckenhouptConst`. -/
theorem multipleMuckenhouptConst_congr_ae {μ : Measure X} {p : Fin m → ℝ}
    {w₁ w₂ : Fin m → X → ℝ≥0∞} (h : ∀ j, w₁ j =ᵐ[μ] w₂ j) :
    multipleMuckenhouptConst μ p w₁ = multipleMuckenhouptConst μ p w₂ := by
  rw [multipleMuckenhouptConst_def, multipleMuckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae (multipleWeightProduct_congr_ae p h))]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ multipleMuckenhouptFactor_congr_ae (h j) _)

/-- A tuple of weights `w : Fin m → X → ℝ≥0∞` belongs to the multiple Muckenhoupt class
$A_{\vec{p}}(\mu)$ if each `w j` is `μ`-almost everywhere measurable, `0 < w j x < ∞` `μ`-almost
everywhere, and `multipleMuckenhouptConst μ p w < ∞`. -/
def IsMultipleMuckenhouptWeight (μ : Measure X) (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) : Prop :=
  (∀ j, AEMeasurable (w j) μ) ∧ (∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
    multipleMuckenhouptConst μ p w < ∞

/-- Definitional unfolding of `MeasureTheory.IsMultipleMuckenhouptWeight`. -/
theorem isMultipleMuckenhouptWeight_def (μ : Measure X) (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) :
    IsMultipleMuckenhouptWeight μ p w =
      ((∀ j, AEMeasurable (w j) μ) ∧ (∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
        multipleMuckenhouptConst μ p w < ∞) := rfl

@[simp, grind =]
theorem isMultipleMuckenhouptWeight_iff {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} :
    IsMultipleMuckenhouptWeight μ p w ↔
      (∀ j, AEMeasurable (w j) μ) ∧ (∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
        multipleMuckenhouptConst μ p w < ∞ := Iff.rfl

/-- Almost-everywhere congruence of `IsMultipleMuckenhouptWeight`. -/
theorem IsMultipleMuckenhouptWeight.congr_ae {μ : Measure X} {p : Fin m → ℝ}
    {w₁ w₂ : Fin m → X → ℝ≥0∞} (h : IsMultipleMuckenhouptWeight μ p w₁)
    (heq : ∀ j, w₁ j =ᵐ[μ] w₂ j) : IsMultipleMuckenhouptWeight μ p w₂ :=
  ⟨fun j ↦ (h.1 j).congr (heq j),
    fun j ↦ by filter_upwards [h.2.1 j, heq j] with x hx hxw; rwa [← hxw],
    multipleMuckenhouptConst_congr_ae heq ▸ h.2.2⟩

/-- Positive-scalar invariance of `multipleMuckenhouptConst`: multiplying each `w j` by a positive
finite constant `c j` leaves `multipleMuckenhouptConst μ p w` unchanged for `1 ≤ p j`. -/
theorem multipleMuckenhouptConst_const_mul (μ : Measure X) {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j)
    {c : Fin m → ℝ≥0∞} (hc₀ : ∀ j, 0 < c j) (hc_top : ∀ j, c j < ∞) (w : Fin m → X → ℝ≥0∞) :
    multipleMuckenhouptConst μ p (fun j y ↦ c j * w j y) = multipleMuckenhouptConst μ p w := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  have hP_nonneg : 0 ≤ multipleWeightExp p :=
    inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hp_pos j).le)
  rw [multipleMuckenhouptConst_def, multipleMuckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hC_fin : ∏ j : Fin m, c j ^ (multipleWeightExp p / p j) ≠ ∞ :=
    (ENNReal.prod_lt_top fun j _ ↦ lt_top_iff_ne_top.mpr <|
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg hP_nonneg (hp_pos j).le) (hc_top j).ne).ne
  have hv : ⨍⁻ y in ball x r, multipleWeightProduct p (fun j z ↦ c j * w j z) y ∂μ =
      (∏ j : Fin m, c j ^ (multipleWeightExp p / p j)) *
        ⨍⁻ y in ball x r, multipleWeightProduct p w y ∂μ := by
    rw [laverage_congr (.of_forall fun y ↦ multipleWeightProduct_const_mul hp_pos c w y),
      TauCeti.laverage_const_mul hC_fin]
  have hfac : ∀ j : Fin m,
      multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (fun z ↦ c j * w j z) (ball x r) =
        (c j ^ (multipleWeightExp p / p j))⁻¹ *
          multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) (ball x r) := fun j ↦ by
    rw [multipleMuckenhouptFactor_def, multipleMuckenhouptFactor_def]
    split_ifs with hpj
    · have hj1 : 0 < p j - 1 := sub_pos.mpr hpj
      have hmul : (fun y ↦ (c j * w j y) ^ (-(1 / (p j - 1)))) =
          fun y ↦ c j ^ (-(1 / (p j - 1))) * w j y ^ (-(1 / (p j - 1))) := by
        ext y; simp [ENNReal.mul_rpow_eq_ite, (hc₀ j).ne', (hc_top j).ne]
      rw [hmul, TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg' (hc₀ j) (hc_top j).ne),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_neg]
      congr 2; field_simp [hj1.ne', (hp_pos j).ne']
    · let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
        { toFun := (c j * ·), invFun := ((c j)⁻¹ * ·)
          left_inv := fun a ↦ by
            dsimp only; rw [← mul_assoc, ENNReal.inv_mul_cancel (hc₀ j).ne' (hc_top j).ne, one_mul]
          right_inv := fun b ↦ by
            dsimp only; rw [← mul_assoc, ENNReal.mul_inv_cancel (hc₀ j).ne' (hc_top j).ne, one_mul]
          map_rel_iff' := ENNReal.mul_le_mul_iff_right (hc₀ j).ne' (hc_top j).ne }
      rw [show essInf (fun z ↦ c j * w j z) (μ.restrict (ball x r)) =
          c j * essInf (w j) (μ.restrict (ball x r)) from (e.essInf_apply _ _).symm,
        ENNReal.mul_inv (.inl (hc₀ j).ne') (.inl (hc_top j).ne),
        ENNReal.mul_rpow_of_nonneg _ _ hP_nonneg, ENNReal.inv_rpow,
        le_antisymm (not_lt.mp hpj) (hp j), div_one]
  rw [hv, Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_mul_distrib, mul_mul_mul_comm]
  have hcancel : (∏ j : Fin m, c j ^ (multipleWeightExp p / p j)) *
      (∏ j : Fin m, (c j ^ (multipleWeightExp p / p j))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ ENNReal.mul_inv_cancel
      (ENNReal.rpow_pos (hc₀ j) (hc_top j).ne).ne'
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hP_nonneg (hp_pos j).le) (hc_top j).ne)
  rw [hcancel, one_mul]

/-- For `m = 1` and `1 < p 0`, `multipleMuckenhouptConst μ p w = muckenhouptConst μ (p 0) (w 0)`. -/
theorem multipleMuckenhouptConst_one_of_one_lt (μ : Measure X) {p : Fin 1 → ℝ} (hp : 1 < p 0)
    (w : Fin 1 → X → ℝ≥0∞) :
    multipleMuckenhouptConst μ p w = muckenhouptConst μ (p 0) (w 0) := by
  have hp0 : p 0 ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [multipleMuckenhouptConst_def, muckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  simp only [Fin.prod_univ_one, multipleWeightExp_one, multipleMuckenhouptFactor_of_one_lt _ _ hp,
    mul_div_cancel_left₀ _ hp0]
  exact congrArg (· * _) (laverage_congr (.of_forall fun y ↦ multipleWeightProduct_one hp0 w y))

/-- For `m = 1` and `1 < p 0`, `IsMultipleMuckenhouptWeight` coincides with `IsMuckenhouptWeight`.
-/
theorem isMultipleMuckenhouptWeight_one_iff_of_one_lt {μ : Measure X} {p : Fin 1 → ℝ}
    (hp : 1 < p 0) {w : Fin 1 → X → ℝ≥0∞} :
    IsMultipleMuckenhouptWeight μ p w ↔ IsMuckenhouptWeight μ (p 0) (w 0) := by
  rw [isMultipleMuckenhouptWeight_iff, isMuckenhouptWeight_iff,
    multipleMuckenhouptConst_one_of_one_lt μ hp w]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1 0, h2 0, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ Fin.eq_zero j ▸ h1, fun j ↦ Fin.eq_zero j ▸ h2, h3⟩⟩

/-- Constant positive finite weights belong to $A_{\vec{p}}(\mu)$ for all `1 ≤ p j`. -/
theorem isMultipleMuckenhouptWeight_const [NeZero m] (μ : Measure X) {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMultipleMuckenhouptWeight μ p (fun _ _ ↦ c) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  refine ⟨fun _ ↦ aemeasurable_const, fun _ ↦ .of_forall fun _ ↦ ⟨hc₀, hc_top⟩,
    (multipleMuckenhouptConst_le_iff.mpr fun x r _ ↦ ?_).trans_lt ENNReal.one_lt_top⟩
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
  have hv : ⨍⁻ y in ball x r, multipleWeightProduct p (fun _ _ ↦ c) y ∂μ = c := by
    rw [laverage_congr (.of_forall fun y ↦ multipleWeightProduct_const hp_pos hc₀.ne' hc_top.ne y),
      setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop]
  have hfac : ∀ j : Fin m,
      multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (fun _ ↦ c) (ball x r) =
        c ^ (-(multipleWeightExp p / p j)) := fun j ↦ by
    rw [multipleMuckenhouptFactor_def]
    split_ifs with hj
    · have hj1 : 0 < p j - 1 := sub_pos.mpr hj
      rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop,
        ← ENNReal.rpow_mul]
      congr 1; field_simp [hj1.ne', (hp_pos j).ne']
    · rw [essInf_const c (mt Measure.restrict_eq_zero.mp hB0), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
        le_antisymm (not_lt.mp hj) (hp j), div_one]
  rw [hv, Finset.prod_congr rfl fun j _ ↦ hfac j, ennreal_prod_rpow_sum _ hc₀.ne' hc_top.ne,
    Finset.sum_neg_distrib, sum_multipleWeightExp_div hp_pos, ENNReal.rpow_neg_one,
    ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne]

/-! ### 3. Diagonal Dilation Inclusion ($A_{\vec{p}} \subseteq A_{r \vec{p}}$) -/

section DilationInclusion

/-- Quantitative diagonal dilation monotonicity for the multiple Muckenhoupt characteristic:
for $1 \le p_1, \dots, p_m < \infty$ and $r \ge 1$,
$[\vec{w}]_{A_{r \vec{p}}(\mu)} \le [\vec{w}]_{A_{\vec{p}}(\mu)}$. -/
theorem multipleMuckenhouptConst_dilate_le (μ : Measure X) {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) {r : ℝ} (hr : 1 ≤ r) (w : Fin m → X → ℝ≥0∞) :
    multipleMuckenhouptConst μ (fun j ↦ r * p j) w ≤ multipleMuckenhouptConst μ p w := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp [one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [multipleMuckenhouptConst_def]
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hP_pos : 0 < multipleWeightExp p := multipleWeightExp_pos hp_pos
  refine multipleMuckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
  rw [multipleWeightProduct_const_mul_exp hr_pos.ne']
  refine (mul_le_mul_right ?_ _).trans (mul_prod_multipleMuckenhouptFactor_le μ p w x hρ)
  refine Finset.prod_le_prod fun j _ ↦ ?_
  have hrpj_gt : 1 < r * p j := by nlinarith [hp j]
  have hrpj1_pos : 0 < r * p j - 1 := sub_pos.mpr hrpj_gt
  rw [multipleWeightExp_const_mul, multipleMuckenhouptFactor_of_one_lt _ _ hrpj_gt,
    multipleMuckenhouptFactor_def]
  split_ifs with hpj
  · have hpj1_pos : 0 < p j - 1 := sub_pos.mpr hpj
    have hs_ge : 1 ≤ (r * p j - 1) / (p j - 1) := (one_le_div hpj1_pos).mpr (by nlinarith [hp j])
    have hjensen :
        (⨍⁻ y in ball x ρ, w j y ^ (-(1 / (r * p j - 1))) ∂μ) ^ ((r * p j - 1) / (p j - 1)) ≤
          ⨍⁻ y in ball x ρ, w j y ^ (-(1 / (p j - 1))) ∂μ :=
      (TauCeti.rpow_laverage_le_laverage_rpow hs_ge).trans_eq <|
        laverage_congr (.of_forall fun y ↦ by
          dsimp; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hrpj1_pos.ne', hpj1_pos.ne'])
    rw [show r * multipleWeightExp p * (r * p j - 1) / (r * p j) =
        ((r * p j - 1) / (p j - 1)) * (multipleWeightExp p * (p j - 1) / p j) by
      field_simp [hr_pos.ne', hpj1_pos.ne', (hp_pos j).ne'], ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow hjensen (by positivity)
  · rw [le_antisymm (not_lt.mp hpj) (hp j), mul_one]
    have hpt : ∀ᵐ y ∂μ.restrict (ball x ρ),
        w j y ^ (-(1 / (r - 1))) ≤ (essInf (w j) (μ.restrict (ball x ρ)))⁻¹ ^ (1 / (r - 1)) :=
      (ae_essInf_le (f := w j) (μ := μ.restrict (ball x ρ))).mono fun y hy ↦ by
        rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr hy) (by positivity)
    have havg : ⨍⁻ y in ball x ρ, w j y ^ (-(1 / (r - 1))) ∂μ ≤
        (essInf (w j) (μ.restrict (ball x ρ)))⁻¹ ^ (1 / (r - 1)) := by
      rcases eq_or_ne (μ (ball x ρ)) 0 with hB0 | hB0
      · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div]; exact zero_le
      rcases eq_or_ne (μ (ball x ρ)) ∞ with hBtop | hBtop
      · rw [setLAverage_eq, hBtop, ENNReal.div_top]; exact zero_le
      exact (laverage_mono_ae hpt).trans_eq <| by
        rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop]
    have hr1 : 0 < r - 1 := sub_pos.mpr hr_gt
    refine (ENNReal.rpow_le_rpow havg (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul]; congr 1; field_simp [hr_pos.ne', hr1.ne']

/-- Diagonal dilation inclusion $A_{\vec{p}}(\mu) \subseteq A_{r \vec{p}}(\mu)$ for $r \ge 1$. -/
theorem IsMultipleMuckenhouptWeight.dilate_exponent {μ : Measure X} {p : Fin m → ℝ}
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w)
    (hp : ∀ j, 1 ≤ p j) {r : ℝ} (hr : 1 ≤ r) :
    IsMultipleMuckenhouptWeight μ (fun j ↦ r * p j) w :=
  ⟨hw.1, hw.2.1, (multipleMuckenhouptConst_dilate_le μ hp hr w).trans_lt hw.2.2⟩

end DilationInclusion

/-! ### 4. Ball–Cube Equivalence on Finite-Dimensional Real Normed Spaces -/

section BallCubeEquivalence

omit [PseudoMetricSpace X] in
private lemma mul_prod_factor_le_of_subset {μ : Measure X} {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) (w : Fin m → X → ℝ≥0∞) {s t : Set X} (hst : s ⊆ t) (ht_fin : μ t ≠ ∞)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) (hrat : μ t / μ s ≤ C) :
    (⨍⁻ y in s, multipleWeightProduct p w y ∂μ) *
        ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) s ≤
      C ^ (1 + (m : ℝ) * multipleWeightExp p) *
        ((⨍⁻ y in t, multipleWeightProduct p w y ∂μ) *
          ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) t) := by
  have hv : ⨍⁻ y in s, multipleWeightProduct p w y ∂μ ≤
      C * ⨍⁻ y in t, multipleWeightProduct p w y ∂μ :=
    (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hst ht_fin).trans (mul_le_mul_left hrat _)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simpa [ENNReal.rpow_one] using hv
  · have : NeZero m := ⟨hm_pos.ne'⟩
    have hP_pos : 0 < multipleWeightExp p :=
      multipleWeightExp_pos fun j ↦ zero_lt_one.trans_le (hp j)
    refine (mul_le_mul' hv <| Finset.prod_le_prod fun j _ ↦
      (multipleMuckenhouptFactor_le_of_subset hP_pos (hp j) (w j) hst ht_fin).trans
        (mul_le_mul_left (ENNReal.rpow_le_rpow hrat hP_pos.le) _)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (multipleWeightExp p),
      ENNReal.rpow_add 1 _ hC0 hCtop, ENNReal.rpow_one]; ring

/-- Open axis-aligned cube of center `x` and half-sidelength `r` in `EuclideanSpace ℝ (Fin d)`. -/
def openEuclidCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, |y i - x i| < r}

/-- Definitional unfolding of `MeasureTheory.openEuclidCube`. -/
theorem openEuclidCube_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openEuclidCube x r = {y | ∀ i : Fin d, |y i - x i| < r} := rfl

@[simp, grind =]
theorem mem_openEuclidCube_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    y ∈ openEuclidCube x r ↔ ∀ i : Fin d, |y i - x i| < r := Iff.rfl

/-- Every Euclidean ball `ball x r` is contained in the axis-aligned cube `openEuclidCube x r`. -/
theorem ball_subset_openEuclidCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ball x r ⊆ openEuclidCube x r := fun y hy i ↦ by
  simpa [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (y - x) i).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hy)

/-- Every axis-aligned cube `openEuclidCube x r` (`0 < r`) is contained in the Euclidean ball
`ball x ((√d + 1) * r)`. -/
theorem openEuclidCube_subset_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    openEuclidCube x r ⊆ ball x ((Real.sqrt d + 1) * r) := fun y hy ↦ by
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖(y - x) i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc ∑ i : Fin d, ‖(y - x) i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : ‖(y - x) i‖ < r := by simpa [Real.norm_eq_abs] using hy i
          nlinarith [norm_nonneg ((y - x) i)]
      _ = (d : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖(y - x) i‖ ^ 2)
    _ ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]
    _ < (Real.sqrt d + 1) * r := by nlinarith

/-- The cube-based multiple Muckenhoupt characteristic on `EuclideanSpace ℝ (Fin d)`: supremum of
the $A_{\vec{p}}$ average products over all open axis-aligned cubes `openEuclidCube x r`
(`0 < r`). -/
noncomputable def multipleMuckenhouptCubeConst {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (p : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : 0 < r),
    (⨍⁻ y in openEuclidCube x r, multipleWeightProduct p w y ∂μ) *
      ∏ j : Fin m,
        multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) (openEuclidCube x r)

/-- Definitional unfolding of `MeasureTheory.multipleMuckenhouptCubeConst`. -/
theorem multipleMuckenhouptCubeConst_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (p : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    multipleMuckenhouptCubeConst μ p w =
      ⨆ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : 0 < r),
        (⨍⁻ y in openEuclidCube x r, multipleWeightProduct p w y ∂μ) *
          ∏ j : Fin m,
            multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j)
              (openEuclidCube x r) := rfl

private lemma volume_ball_dilate_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [μ.IsAddHaarMeasure] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    μ (ball x ((Real.sqrt d + 1) * r)) =
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) * μ (ball x r) := by
  have hc_pos : 0 < Real.sqrt d + 1 := by positivity
  rw [μ.addHaar_ball_of_pos x (mul_pos hc_pos hr), μ.addHaar_ball_of_pos x hr,
    finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (pow_nonneg hc_pos.le _), mul_assoc]

/-- Ball-to-cube comparison for the multiple Muckenhoupt characteristic on
`EuclideanSpace ℝ (Fin d)` equipped with additive Haar measure `μ`. -/
theorem multipleMuckenhouptConst_le_mul_cubeConst {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure]
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) (w : Fin m → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    multipleMuckenhouptConst μ p w ≤
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ (1 + (m : ℝ) * multipleWeightExp p) *
        multipleMuckenhouptCubeConst μ p w := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d + 1) ^ d)
  refine multipleMuckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  have hQsub := openEuclidCube_subset_ball x hr
  have hrat : μ (openEuclidCube x r) / μ (ball x r) ≤ C :=
    (ENNReal.div_le_div_right (measure_mono hQsub) _).trans_eq <| by
      rw [volume_ball_dilate_eq μ x hr,
        ENNReal.mul_div_cancel_right (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne]
  exact (mul_prod_factor_le_of_subset hp w (ball_subset_openEuclidCube x r)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hQsub))
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top hrat).trans <|
    mul_le_mul_right (le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦ _) hr)) _

/-- Cube-to-ball comparison for the multiple Muckenhoupt characteristic on
`EuclideanSpace ℝ (Fin d)` equipped with additive Haar measure `μ`. -/
theorem multipleMuckenhouptCubeConst_le_mul_const {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure]
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) (w : Fin m → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    multipleMuckenhouptCubeConst μ p w ≤
      ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ (1 + (m : ℝ) * multipleWeightExp p) *
        multipleMuckenhouptConst μ p w := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d + 1) ^ d)
  rw [multipleMuckenhouptCubeConst_def]
  refine iSup₂_le fun x r ↦ iSup_le fun hr ↦ ?_
  have hrat : μ (ball x ((Real.sqrt d + 1) * r)) / μ (openEuclidCube x r) ≤ C :=
    (ENNReal.div_le_div_left (measure_mono (ball_subset_openEuclidCube x r)) _).trans_eq <| by
      rw [volume_ball_dilate_eq μ x hr,
        ENNReal.mul_div_cancel_right (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne]
  exact (mul_prod_factor_le_of_subset hp w (openEuclidCube_subset_ball x hr) measure_ball_lt_top.ne
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top hrat).trans <|
    mul_le_mul_right (mul_prod_multipleMuckenhouptFactor_le μ p w x (mul_pos (by positivity) hr)) _

/-- Equivalence between ball-based and cube-based $A_{\vec{p}}$ weight membership on
`EuclideanSpace ℝ (Fin d)` with additive Haar measure `μ`. -/
theorem isMultipleMuckenhouptWeight_iff_cubeConst_lt_top {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) {w : Fin m → EuclideanSpace ℝ (Fin d) → ℝ≥0∞} :
    IsMultipleMuckenhouptWeight μ p w ↔
      (∀ j, AEMeasurable (w j) μ) ∧ (∀ j, ∀ᵐ x ∂μ, 0 < w j x ∧ w j x < ∞) ∧
        multipleMuckenhouptCubeConst μ p w < ∞ := by
  have hP_nonneg : 0 ≤ multipleWeightExp p :=
    inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (zero_lt_one.trans_le (hp j)).le)
  have hC_lt : ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ (1 + (m : ℝ) * multipleWeightExp p) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [isMultipleMuckenhouptWeight_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (multipleMuckenhouptCubeConst_le_mul_const μ hp w).trans_lt (ENNReal.mul_lt_top hC_lt h)
  · exact (multipleMuckenhouptConst_le_mul_cubeConst μ hp w).trans_lt (ENNReal.mul_lt_top hC_lt h)

end BallCubeEquivalence

/-! ### 5. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: for any `m ≥ 1` and `1 ≤ p j`, there exists a tuple of weights in
$A_{\vec{p}}(\mathrm{volume})$. -/
theorem exists_isMultipleMuckenhouptWeight_real [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) :
    ∃ w : Fin m → ℝ → ℝ≥0∞, IsMultipleMuckenhouptWeight (volume : Measure ℝ) p w :=
  ⟨fun _ _ ↦ 1, isMultipleMuckenhouptWeight_const volume hp zero_lt_one ENNReal.one_lt_top⟩

/-- Negative witness on `ℝ`: there exists a tuple of measurable weights satisfying
`0 < w j x < ∞` almost everywhere on `ℝ` that fails $A_{\vec{p}}(\mathrm{volume})$. -/
theorem exists_not_isMultipleMuckenhouptWeight_real [NeZero m] {p : Fin m → ℝ}
    (hp : ∀ j, 1 ≤ p j) :
    ∃ w : Fin m → ℝ → ℝ≥0∞,
      (∀ j, AEMeasurable (w j) (volume : Measure ℝ)) ∧
      (∀ j, ∀ᵐ x ∂(volume : Measure ℝ), 0 < w j x ∧ w j x < ∞) ∧
      ¬ IsMultipleMuckenhouptWeight (volume : Measure ℝ) p w := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  let w : Fin m → ℝ → ℝ≥0∞ := fun _ x ↦ ‖x‖ₑ ^ (-1 : ℝ)
  have hw_meas : ∀ j, AEMeasurable (w j) (volume : Measure ℝ) := fun _ ↦
    (measurable_eNorm.pow_const _).aemeasurable
  have hw_pos : ∀ j, ∀ᵐ x ∂(volume : Measure ℝ), 0 < w j x ∧ w j x < ∞ := fun _ ↦ by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hx0 : 0 < ‖x‖ₑ := pos_iff_ne_zero.mpr (eNorm_ne_zero.mpr hx)
    exact ⟨ENNReal.rpow_pos hx0 eNorm_ne_top,
      lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg' hx0 eNorm_ne_top)⟩
  refine ⟨w, hw_meas, hw_pos, fun hwA ↦ ?_⟩
  have hB0 : (volume : Measure ℝ) (ball (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_ball]; norm_num
  have hBtop : (volume : Measure ℝ) (ball (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  have hbd := (mul_prod_multipleMuckenhouptFactor_le (volume : Measure ℝ) p w 0
    zero_lt_one).trans_lt hwA.2.2
  have hv_int : ∫⁻ y in ball (0 : ℝ) 1, multipleWeightProduct p w y ∂volume = ∞ := by
    have hv_eq : ∀ᵐ y ∂(volume : Measure ℝ).restrict (ball (0 : ℝ) 1),
        multipleWeightProduct p w y = ‖y‖ₑ ^ (-1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with y hy
      have hy0 : 0 < ‖y‖ₑ := pos_iff_ne_zero.mpr (eNorm_ne_zero.mpr hy)
      exact multipleWeightProduct_const hp_pos (ENNReal.rpow_pos hy0 eNorm_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg' hy0 eNorm_ne_top) y
    rw [lintegral_congr_ae hv_eq]
    let Ik : ℕ → Set ℝ := fun k ↦ Ioc ((2 : ℝ) ^ (-(k + 2 : ℝ))) ((2 : ℝ) ^ (-(k + 1 : ℝ)))
    have hdisj_lt : ∀ {i j : ℕ}, i < j → Disjoint (Ik i) (Ik j) := fun {i j} hlt ↦
      Set.disjoint_iff.mpr fun x ⟨hxi, hxj⟩ ↦ by
        have hle : (i + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hpow : (2 : ℝ) ^ (-(j + 1 : ℝ)) ≤ (2 : ℝ) ^ (-(i + 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        linarith [hxi.1, hxj.2]
    have hdisj : Pairwise (Function.onFun Disjoint Ik) := fun i j hij ↦
      (lt_or_gt_of_ne hij).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
    have hsub_union : (⋃ k, Ik k) ⊆ ball (0 : ℝ) 1 := iUnion_subset fun k x hx ↦ by
      rw [Real.ball_eq_Ioo, mem_Ioo]
      have hhi : (2 : ℝ) ^ (-(k + 1 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨by linarith [hx.1, Real.rpow_pos_of_pos zero_lt_two (-(k + 2 : ℝ))],
        by linarith [hx.2]⟩
    have hk_ge : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ ∫⁻ y in Ik k, ‖y‖ₑ ^ (-1 : ℝ) ∂volume :=
      fun k ↦ by
        have hvol_k : (volume : Measure ℝ) (Ik k) = ENNReal.ofReal ((2 : ℝ) ^ (-(k + 2 : ℝ))) := by
          rw [Real.volume_Ioc]; refine congrArg ENNReal.ofReal ?_
          have h1 := (Real.rpow_add zero_lt_two (1 : ℝ) (-(k + 2 : ℝ))).symm
          rw [Real.rpow_one, show (1 : ℝ) + -(k + 2 : ℝ) = -(k + 1 : ℝ) by ring] at h1
          linarith
        have hpt : ∀ y ∈ Ik k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1 : ℝ)) ≤ ‖y‖ₑ ^ (-1 : ℝ) :=
          fun y hy ↦ by
            have hy_pos : 0 < y := lt_trans (by positivity) hy.1
            rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hy_pos, ENNReal.rpow_neg_one,
              ← ENNReal.ofReal_inv_of_pos hy_pos]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (2 : ℝ) ^ (k + 1 : ℝ) = ((2 : ℝ) ^ (-(k + 1 : ℝ)))⁻¹ by
              rw [Real.rpow_neg zero_le_two, inv_inv]]
            exact inv_anti₀ hy_pos hy.2
        calc ENNReal.ofReal (1 / 2)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1 : ℝ)) * (volume : Measure ℝ) (Ik k) := by
              rw [hvol_k, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [← Real.rpow_add zero_lt_two,
                show (k : ℝ) + 1 + -((k : ℝ) + 2) = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
          _ = ∫⁻ _y in Ik k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1 : ℝ)) ∂volume := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ y in Ik k, ‖y‖ₑ ^ (-1 : ℝ) ∂volume := setLIntegral_mono' measurableSet_Ioc hpt
    exact top_le_iff.mp <| calc (∞ : ℝ≥0∞)
      _ = ∑' _k : ℕ, ENNReal.ofReal (1 / 2) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne').symm
      _ ≤ ∑' k : ℕ, ∫⁻ y in Ik k, ‖y‖ₑ ^ (-1 : ℝ) ∂volume := tsum_le_tsum hk_ge
      _ = ∫⁻ y in ⋃ k, Ik k, ‖y‖ₑ ^ (-1 : ℝ) ∂volume :=
          (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj _).symm
      _ ≤ ∫⁻ y in ball (0 : ℝ) 1, ‖y‖ₑ ^ (-1 : ℝ) ∂volume := lintegral_mono_set hsub_union
  have hv_avg_top : ⨍⁻ y in ball (0 : ℝ) 1, multipleWeightProduct p w y ∂volume = ∞ := by
    rw [setLAverage_eq, hv_int, ENNReal.div_eq_inv_mul,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hBtop)]
  have hprod_pos : 0 < ∏ j : Fin m,
      multipleMuckenhouptFactor (volume : Measure ℝ) (multipleWeightExp p) (p j) (w j)
        (ball (0 : ℝ) 1) :=
    ennreal_prod_pos _ fun j _ ↦
      multipleMuckenhouptFactor_pos (multipleWeightExp_pos hp_pos) (hw_meas j) (hw_pos j) hB0 hBtop
  rw [hv_avg_top, ENNReal.top_mul hprod_pos.ne'] at hbd
  exact lt_irrefl ∞ hbd

end Witnesses

end MultipleMuckenhoupt

end MeasureTheory

end
