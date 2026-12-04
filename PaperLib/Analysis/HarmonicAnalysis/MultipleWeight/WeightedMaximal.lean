module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.IndividualWeight

import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted Maximal Inequalities for Multiple Muckenhoupt Weights (LOPTT Forward Theory)

This module proves the forward Lerner–Ombrosi–Pérez–Torres–Trujillo-González (LOPTT) weighted
weak-type and strong-type inequalities for the multi-sublinear Hardy–Littlewood maximal operator
$\mathbf{M}_\mu(\vec{f})$ and its $r$-variant $\mathbf{M}_{r,\mu}(\vec{f})$ on
finite-dimensional real normed spaces $E$ equipped with an additive Haar measure $\mu$ (see
`WeightedMaximalConverse` for the converse implications, full `↔` characterizations, and witnesses):

1. **Forward weak-type $(p_1, \dots, p_m) \to (P, \infty)$** (`1 ≤ p_j < ∞`,
   $\vec{w} \in A_{\vec{p}}(\mu)$): proved via Vitali covering, Hölder's inequality (combining
   both `p_j > 1` and `p_j = 1` `essInf` factors), and Young's inequality ($\sum_j P / p_j = 1$).
2. **Forward strong-type $(p_1, \dots, p_m) \to P$** (`1 < p_j < ∞`,
   $\vec{w} \in A_{\vec{p}}(\mu)$): proved under standard Lean axioms via the mixed-weight reverse
   Hölder
   argument of LOPTT, reducing pointwise to a product of scalar maximal functions over the
   globally doubling measure $\nu = \mu.\mathrm{withDensity}\,v_{\vec{w}}$, together with the
   `r`-maximal corollary for $\mathbf{M}_{r,\mu}(\vec{f})$ (`0 < r`, `∀ j, r < p j`,
   $\vec{w} \in A_{\vec{p}/r}(\mu)$).

## Main declarations

* `MeasureTheory.rpow_mul_withDensity_lt_multilinearMaximalFunction_le`,
  `MeasureTheory.exists_rpow_mul_withDensity_lt_multilinearMaximalFunction_le`: weak-type
  $(p_1, \dots, p_m) \to (P, \infty)$ inequality for `multilinearMaximalFunction`.
* `MeasureTheory.exists_lintegral_rpow_multilinearMaximalFunction_withDensity_le`,
  `MeasureTheory.exists_eLpNorm_multilinearMaximalFunction_withDensity_le`: strong-type
  $(p_1, \dots, p_m) \to P$ inequality for `multilinearMaximalFunction` (`1 < p_j < ∞`,
  $\vec{w} \in A_{\vec{p}}(\mu)$).
* `MeasureTheory.exists_lintegral_rpow_multilinearMaximalFunctionR_withDensity_le`,
  `MeasureTheory.exists_eLpNorm_multilinearMaximalFunctionR_withDensity_le`: strong-type
  weighted $L^P(v_{\vec{w}})$ bound for $\mathbf{M}_{r,\mu}$ (`0 < r`, `∀ j, r < p j`,
  $\vec{w} \in A_{\vec{p}/r}(\mu)$).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Arithmetic, Hölder, and Haar-Doubling Helpers -/

section Helpers

private lemma prod_eLpNorm_withDensity_eq_rpow_prod_lintegral {m : ℕ} [NeZero m] {X F : Type*}
    [MeasurableSpace X] [ENorm F] (μ : Measure X) {p : Fin m → ℝ} (hp : ∀ j, 0 < p j)
    (w : Fin m → X → ℝ≥0∞) (f : Fin m → X → F) (hf : ∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) :
    (∏ j : Fin m, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^
        (multipleWeightExp p / p j)) ^ (1 / multipleWeightExp p) =
      ∏ j : Fin m, eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j)) := by
  have hP_pos : 0 < multipleWeightExp p := multipleWeightExp_pos hp
  rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.rpow_mul,
    show multipleWeightExp p / p j * (1 / multipleWeightExp p) = 1 / p j by
      field_simp [hP_pos.ne', (hp j).ne'],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (hp j)).ne'
      ENNReal.ofReal_ne_top
      ((hf j).mono_ac (withDensity_absolutelyContinuous μ (w j))).aestronglyMeasurable,
    ENNReal.toReal_ofReal (hp j).le]
  simp only [eNorm_eq_self]

private lemma ennreal_prod_rpow_sum {ι : Type*} (s : Finset ι) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (e : ι → ℝ) :
    ∏ i ∈ s, c ^ e i = c ^ (∑ i ∈ s, e i) := by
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

private lemma essInf_lt_top_of_ae_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hB0 : μ s ≠ 0) {w : α → ℝ≥0∞} (hw : ∀ᵐ y ∂μ.restrict s, w y < ∞) :
    essInf w (μ.restrict s) < ∞ := by
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB0)
  exact ((ae_essInf_le (f := w) (μ := μ.restrict s)).and hw).exists.elim fun _ h ↦ h.1.trans_lt h.2

/-- Every additive Haar measure on a finite-dimensional real normed space `E` is globally doubling
with closed-ball doubling constant `2 ^ Module.finrank ℝ E`. -/
theorem isDoublingMeasureWith_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ finrank ℝ E) μ := fun x _ hr ↦ by
  rw [Measure.addHaar_closedBall_mul μ x zero_le_two hr.le,
    Measure.addHaar_closedBall_center μ x, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  exact le_of_eq (by push_cast; rfl)

private lemma prod_rpow_le_sum_mul_ennreal {m : ℕ} {θ : Fin m → ℝ}
    (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∑ j : Fin m, θ j = 1) (a : Fin m → ℝ≥0∞) :
    ∏ j : Fin m, a j ^ θ j ≤ ∑ j : Fin m, ENNReal.ofReal (θ j) * a j := by
  by_cases htop : ∃ j, a j = ∞
  · obtain ⟨j₀, hj₀⟩ := htop
    refine le_top.trans_eq (top_le_iff.mp <|
      (show ∞ = ENNReal.ofReal (θ j₀) * a j₀ by
        rw [hj₀, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hθ0 j₀)).ne']).trans_le
      (Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (θ j) * a j) (fun _ _ ↦ zero_le)
        (Finset.mem_univ j₀))).symm
  push Not at htop
  by_cases hzero : ∃ j, a j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, ENNReal.zero_rpow_of_pos (hθ0 j₀)])]
    exact zero_le
  push Not at hzero
  have hreal := Real.geom_mean_le_arith_mean_weighted Finset.univ θ (fun j ↦ (a j).toReal)
    (fun j _ ↦ (hθ0 j).le) hθ1 (fun j _ ↦ ENNReal.toReal_nonneg)
  rw [show ∏ j : Fin m, a j ^ θ j = ENNReal.ofReal (∏ j : Fin m, (a j).toReal ^ θ j) by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hθ0 j).le,
          ENNReal.ofReal_toReal (htop j)],
    show ∑ j : Fin m, ENNReal.ofReal (θ j) * a j =
        ENNReal.ofReal (∑ j : Fin m, θ j * (a j).toReal) by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hθ0 j).le ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ENNReal.ofReal_mul (hθ0 j).le, ENNReal.ofReal_toReal (htop j)]]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma prod_setLAverage_le_mul_prod_setLIntegral_withDensity {m : ℕ} [NeZero m]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j)
    {w : Fin m → X → ℝ≥0∞} (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_pos : ∀ j, ∀ᵐ y ∂μ, 0 < w j y ∧ w j y < ∞)
    {g : Fin m → X → ℝ≥0∞} (hg_meas : ∀ j, AEMeasurable (g j) μ)
    {s : Set X} (hs : MeasurableSet s) :
    (∏ j : Fin m, ⨍⁻ y in s, g j y ∂μ) ^ multipleWeightExp p ≤
      (∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp p) (p j) (w j) s) *
        ∏ j : Fin m, ((∫⁻ y in s, g j y ^ p j ∂(μ.withDensity (w j))) / μ s) ^
          (multipleWeightExp p / p j) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by
      rw [setLAverage_eq, setLIntegral_measure_zero _ _ hs0, ENNReal.zero_div]),
      ENNReal.zero_rpow_of_pos hP_pos]; exact zero_le
  rcases eq_or_ne (μ s) ∞ with hstop | hstop
  · rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [setLAverage_eq, hstop, ENNReal.div_top]),
      ENNReal.zero_rpow_of_pos hP_pos]; exact zero_le
  rw [← ENNReal.prod_rpow_of_nonneg hP_pos.le, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ ↦ ?_
  by_cases hj : 1 < p j
  · have hpj_pos : 0 < p j := hp_pos j
    have hpj1 : 0 < p j - 1 := sub_pos.mpr hj
    have hpq : Real.HolderConjugate (p j) (p j / (p j - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hj).mpr rfl
    have hpow_le : (⨍⁻ y in s, g j y ∂μ) ^ p j ≤
        ((∫⁻ y in s, g j y ^ p j ∂(μ.withDensity (w j))) / μ s) *
          (⨍⁻ y in s, w j y ^ (-(1 / (p j - 1))) ∂μ) ^ (p j - 1) := by
      let f₁ : X → ℝ≥0∞ := fun y ↦ g j y * w j y ^ (1 / p j)
      let f₂ : X → ℝ≥0∞ := fun y ↦ w j y ^ (-(1 / p j))
      have h1 : ∫⁻ y in s, g j y ∂μ = ∫⁻ y in s, f₁ y * f₂ y ∂μ :=
        lintegral_congr_ae <| ae_restrict_of_ae <| (hw_pos j).mono fun y ⟨hy0, hytop⟩ ↦ by
          dsimp [f₁, f₂]
          rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel,
            ENNReal.rpow_zero, mul_one]
      have hhold : ∫⁻ y in s, g j y ∂μ ≤
          (∫⁻ y in s, f₁ y ^ p j ∂μ) ^ (1 / p j) *
            (∫⁻ y in s, f₂ y ^ (p j / (p j - 1)) ∂μ) ^ (1 / (p j / (p j - 1))) :=
        h1 ▸ ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hpq
          ((hg_meas j).restrict.mul ((hw_meas j).restrict.pow_const _))
          ((hw_meas j).restrict.pow_const _)
      have hf₁_eq : ∫⁻ y in s, f₁ y ^ p j ∂μ = ∫⁻ y in s, g j y ^ p j ∂(μ.withDensity (w j)) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ (hw_meas j).restrict _
          hs (ae_restrict_of_ae ((hw_pos j).mono fun _ h ↦ h.2))]
        exact lintegral_congr_ae (.of_forall fun y ↦ by
          dsimp [f₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hpj_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hpj_pos.ne', ENNReal.rpow_one, mul_comm])
      have hf₂_eq : (fun y ↦ f₂ y ^ (p j / (p j - 1))) = fun y ↦ w j y ^ (-(1 / (p j - 1))) :=
        funext fun y ↦ by
          dsimp [f₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hpj_pos.ne', hpj1.ne']
      have hhold' := ENNReal.rpow_le_rpow hhold hpj_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpj_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hpj_pos.ne', one_div_div, div_mul_cancel₀ _ hpj_pos.ne',
        ENNReal.rpow_one, hf₁_eq, hf₂_eq] at hhold'
      have hμ_pow : μ s * μ s ^ (p j - 1) = μ s ^ p j := by
        have h := (ENNReal.rpow_add (x := μ s) 1 (p j - 1) hs0 hstop).symm
        rwa [ENNReal.rpow_one, add_sub_cancel] at h
      calc (⨍⁻ y in s, g j y ∂μ) ^ p j = (∫⁻ y in s, g j y ∂μ) ^ p j / μ s ^ p j := by
            rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hpj_pos.le]
        _ ≤ ((∫⁻ y in s, g j y ^ p j ∂(μ.withDensity (w j))) *
              (∫⁻ y in s, w j y ^ (-(1 / (p j - 1))) ∂μ) ^ (p j - 1)) / μ s ^ p j :=
            ENNReal.div_le_div_right hhold' _
        _ = ((∫⁻ y in s, g j y ^ p j ∂(μ.withDensity (w j))) / μ s) *
              (⨍⁻ y in s, w j y ^ (-(1 / (p j - 1))) ∂μ) ^ (p j - 1) := by
            rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hpj1.le, ENNReal.div_eq_inv_mul,
              ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← hμ_pow,
              ENNReal.mul_inv (.inl hs0) (.inl hstop)]
            ring
    have hr := ENNReal.rpow_le_rpow hpow_le (show 0 ≤ P / p j by positivity)
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hpj_pos.ne', ENNReal.mul_rpow_of_nonneg _ _
      (by positivity), ← ENNReal.rpow_mul,
      show (p j - 1) * (P / p j) = P * (p j - 1) / p j by ring,
      ← multipleMuckenhouptFactor_of_one_lt μ P hj (w j) s, mul_comm] at hr
    exact hr
  · have hj_eq : p j = 1 := le_antisymm (not_lt.mp hj) (hp j)
    rw [hj_eq, multipleMuckenhouptFactor_one, div_one]
    have hinf_top : essInf (w j) (μ.restrict s) ≠ ∞ := (essInf_lt_top_of_ae_lt_top hs0
      (ae_restrict_of_ae ((hw_pos j).mono fun _ h ↦ h.2))).ne
    have hwd_eq : ∫⁻ y in s, g j y ^ (1 : ℝ) ∂(μ.withDensity (w j)) =
        ∫⁻ y in s, w j y * g j y ∂μ := by
      simp_rw [ENNReal.rpow_one]
      exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ (hw_meas j).restrict _
        hs (ae_restrict_of_ae ((hw_pos j).mono fun _ h ↦ h.2))
    have havg_le : ⨍⁻ y in s, g j y ∂μ ≤
        (essInf (w j) (μ.restrict s))⁻¹ *
          ((∫⁻ y in s, g j y ^ (1 : ℝ) ∂(μ.withDensity (w j))) / μ s) := by
      rcases eq_or_ne (essInf (w j) (μ.restrict s)) 0 with h0 | h0
      · rw [h0, ENNReal.inv_zero]
        by_cases hI0 : (∫⁻ y in s, g j y ^ (1 : ℝ) ∂(μ.withDensity (w j))) / μ s = 0
        · rw [ENNReal.div_eq_zero_iff] at hI0
          have hnum := hI0.resolve_right hstop
          rw [hwd_eq] at hnum
          have h0_ae :=
            (lintegral_eq_zero_iff' ((hw_meas j).restrict.mul (hg_meas j).restrict)).mp hnum
          have hg0 : ∀ᵐ y ∂μ.restrict s, g j y = 0 :=
            (h0_ae.and (ae_restrict_of_ae (hw_pos j))).mono fun y ⟨hprod, hy0, _⟩ ↦
              (mul_eq_zero.mp hprod).resolve_left hy0.ne'
          rw [setLAverage_eq, lintegral_congr_ae hg0, lintegral_zero, ENNReal.zero_div]
          exact zero_le
        · rw [ENNReal.top_mul hI0]; exact le_top
      · have hinf_mul : essInf (w j) (μ.restrict s) * ∫⁻ y in s, g j y ∂μ ≤
            ∫⁻ y in s, g j y ^ (1 : ℝ) ∂(μ.withDensity (w j)) := by
          rw [hwd_eq, ← lintegral_const_mul' _ _ hinf_top]
          exact lintegral_mono_ae ((ae_essInf_le (f := w j) (μ := μ.restrict s)).mono fun y hy ↦
            mul_le_mul_left hy _)
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← one_mul (∫⁻ y in s, g j y ∂μ), ← ENNReal.inv_mul_cancel h0 hinf_top, mul_assoc]
        exact mul_le_mul_right hinf_mul _
    exact (ENNReal.rpow_le_rpow havg_le hP_pos.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hP_pos.le)

end Helpers

/-! ### 2. Forward Weak-Type `(p₁, ..., pₘ) → (P, ∞)` Inequality (`1 ≤ p_j < ∞`) -/

section WeakTypeForward

variable {m : ℕ} {X F : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]

/-- **LOPTT weighted weak-type `(p₁, ..., pₘ) → (P, ∞)` inequality** (quantitative form): on a
separable opens-measurable pseudometric space with `IsDoublingMeasureWith D μ` and positive finite
open-ball measures, if `1 ≤ p_j < ∞`, `P = multipleWeightExp p`, `w ∈ A_{\vec{p}}(μ)`, and
`x ↦ ‖f j x‖ₑ` is `μ`-almost everywhere measurable for each `j`, then for every `t : ℝ≥0∞`,
`t ^ P * (μ.withDensity v_w) {x | t < multilinearMaximalFunction μ f x} ≤
  multipleMuckenhouptConst μ p w * D ^ (5 * (m * P + 1)) *
    ∏ j, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j)`. -/
theorem rpow_mul_withDensity_lt_multilinearMaximalFunction_le [NeZero m]
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) {w : Fin m → X → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ p w) {f : Fin m → X → F}
    (hf : ∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) (t : ℝ≥0∞) :
    t ^ multipleWeightExp p *
        (μ.withDensity (multipleWeightProduct p w)) {x | t < multilinearMaximalFunction μ f x} ≤
      multipleMuckenhouptConst μ p w * (D : ℝ≥0∞) ^ (5 * ((m : ℝ) * multipleWeightExp p + 1)) *
        ∏ j : Fin m, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^
          (multipleWeightExp p / p j) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hθ_pos : ∀ j, 0 < P / p j := fun j ↦ div_pos hP_pos (hp_pos j)
  have hθ_sum : ∑ j : Fin m, P / p j = 1 := sum_multipleWeightExp_div hp_pos
  rcases eq_or_ne t ∞ with rfl | ht_top; · simp
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [ENNReal.zero_rpow_of_pos hP_pos, zero_mul]; exact zero_le
  let I : Fin m → ℝ≥0∞ := fun j ↦ ∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))
  by_cases hI_zero : ∃ j, I j = 0
  · obtain ⟨j₀, hj₀⟩ := hI_zero
    have hwd_zero : ∫⁻ x, w j₀ x * ‖f j₀ x‖ₑ ^ p j₀ ∂μ = 0 := by
      dsimp only [I] at hj₀
      rwa [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ (hw.1 j₀)
        ((hw.2.1 j₀).mono fun _ h ↦ h.2)] at hj₀
    have hf₀_ae : ∀ᵐ x ∂μ, ‖f j₀ x‖ₑ = 0 := by
      have hprod0 := (lintegral_eq_zero_iff' ((hw.1 j₀).mul ((hf j₀).pow_const _))).mp hwd_zero
      filter_upwards [hprod0, hw.2.1 j₀] with x hx ⟨hx0, _⟩
      exact ((ENNReal.rpow_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hx0.ne')).resolve_right
        (fun h ↦ (hp_pos j₀).not_gt h.2)).1
    have hM0 : ∀ x, multilinearMaximalFunction μ f x = 0 := fun x ↦
      le_antisymm (multilinearMaximalFunction_le fun y r _ ↦
        (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          rw [setLAverage_eq, lintegral_congr_ae (ae_restrict_of_ae hf₀_ae), lintegral_zero,
            ENNReal.zero_div])).le) zero_le
    rw [show {x | t < multilinearMaximalFunction μ f x} = ∅ by ext x; simp [hM0 x],
      measure_empty, mul_zero]; exact zero_le
  push Not at hI_zero
  by_cases hI_top : ∃ j, I j = ∞
  · obtain ⟨j₀, hj₀⟩ := hI_top
    have hne : Nonempty X := by
      by_contra h; have : IsEmpty X := not_nonempty_iff.mp h
      exact hI_zero ⟨0, NeZero.pos m⟩ (by simp [I])
    obtain ⟨x₀⟩ := hne
    obtain ⟨hB0, hBtop⟩ := hball x₀ one_pos
    have hC_pos : 0 < multipleMuckenhouptConst μ p w := by
      have hv_pos : 0 < ⨍⁻ y in ball x₀ 1, multipleWeightProduct p w y ∂μ := by
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact ENNReal.div_pos (withDensity_ball_pos (aemeasurable_multipleWeightProduct p hw.1)
          ((ae_pos_lt_top_multipleWeightProduct hp_pos hw.2.1).mono fun _ h ↦ h.1) hB0).ne' hBtop.ne
      have hfac_pos : 0 < ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball x₀ 1) :=
        pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
          (multipleMuckenhouptFactor_pos hP_pos (hw.1 j) (hw.2.1 j) hB0.ne' hBtop.ne).ne')
      exact (ENNReal.mul_pos hv_pos.ne' hfac_pos.ne').trans_le
        (mul_prod_multipleMuckenhouptFactor_le μ p w x₀ one_pos)
    have hD_pos : 0 < D := hD.pos_of_exists_closedBall_pos
      ⟨x₀, 1, one_pos, hB0.trans_le (measure_mono ball_subset_closedBall)⟩
    have hprod_top : ∏ j : Fin m, I j ^ (P / p j) = ∞ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hj₀,
        ENNReal.top_rpow_of_pos (hθ_pos j₀), ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hI_zero j)) (hθ_pos j).le).ne'
    rw [hprod_top, ENNReal.mul_top (ENNReal.mul_pos hC_pos.ne'
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hD_pos) ENNReal.coe_ne_top).ne').ne']
    exact le_top
  push Not at hI_top
  let ν : Measure X := μ.withDensity (multipleWeightProduct p w)
  let K : ℝ≥0∞ := multipleMuckenhouptConst μ p w * (D : ℝ≥0∞) ^ (5 * ((m : ℝ) * P + 1))
  have hK_top : K ≠ ∞ := ENNReal.mul_ne_top hw.2.2.ne
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  let c : Fin m → ℝ≥0∞ := fun j ↦ (I j)⁻¹
  have hctop : ∀ j, c j ≠ ∞ := fun j ↦ ENNReal.inv_ne_top.mpr (hI_zero j)
  let g_sum : X → ℝ≥0∞ := fun y ↦
    K * ∑ j : Fin m, ENNReal.ofReal (P / p j) * (c j * (w j y * ‖f j y‖ₑ ^ p j))
  have hg_int : ∫⁻ y, g_sum y ∂μ = K := by
    dsimp [g_sum]
    have hsum_int : ∫⁻ y, ∑ j : Fin m, ENNReal.ofReal (P / p j) *
        (c j * (w j y * ‖f j y‖ₑ ^ p j)) ∂μ =
          ∑ j : Fin m, ∫⁻ y, ENNReal.ofReal (P / p j) * (c j * (w j y * ‖f j y‖ₑ ^ p j)) ∂μ :=
      lintegral_finsetSum' Finset.univ fun j _ ↦
        aemeasurable_const.mul (aemeasurable_const.mul ((hw.1 j).mul ((hf j).pow_const _)))
    rw [lintegral_const_mul' _ _ hK_top, hsum_int]
    have hterm : ∀ j : Fin m,
        ∫⁻ y, ENNReal.ofReal (P / p j) * (c j * (w j y * ‖f j y‖ₑ ^ p j)) ∂μ =
          ENNReal.ofReal (P / p j) := fun j ↦ by
      have hIj : ∫⁻ a, w j a * ‖f j a‖ₑ ^ p j ∂μ = I j :=
        (lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ (hw.1 j)
          ((hw.2.1 j).mono fun _ h ↦ h.2) (fun y ↦ ‖f j y‖ₑ ^ p j)).symm
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (hctop j),
        hIj, ENNReal.inv_mul_cancel (hI_zero j) (hI_top j), mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hθ_pos j).le, hθ_sum,
      ENNReal.ofReal_one, mul_one]
  let P_norm : ℝ≥0∞ := ∏ j : Fin m, I j ^ (P / p j)
  have hPn0 : P_norm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hI_zero j)) (hI_top j)).ne'
  have hPntop : P_norm ≠ ∞ := (ENNReal.prod_lt_top fun j _ ↦
    ENNReal.rpow_lt_top_of_nonneg (hθ_pos j).le (hI_top j)).ne
  have hPn_inv : P_norm⁻¹ = ∏ j : Fin m, c j ^ (P / p j) := by
    rw [ENNReal.prod_inv_distrib fun _ _ j _ _ ↦
      Or.inr (ENNReal.rpow_ne_top_of_nonneg (hθ_pos j).le (hI_top j))]
    exact Finset.prod_congr rfl fun j _ ↦ (ENNReal.inv_rpow (I j) (P / p j)).symm
  have hmain_norm : (t ^ P * P_norm⁻¹) * ν {x | t < multilinearMaximalFunction μ f x} ≤ K := by
    let S : ℕ → Set X := fun N ↦ {x | ∃ (y : X) (r : ℝ),
      r ∈ Ioc 0 (N : ℝ) ∧ x ∈ ball y r ∧ t < ∏ j : Fin m, ⨍⁻ z in ball y r, ‖f j z‖ₑ ∂μ}
    have hS : {x | t < multilinearMaximalFunction μ f x} = ⋃ N : ℕ, S N := by
      ext x; simp only [S, mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨_, y, r, _, hxy, hlt⟩ ↦
        lt_multilinearMaximalFunction_iff.mpr ⟨y, r, hxy, hlt⟩⟩
      obtain ⟨y, r, hxy, hlt⟩ := lt_multilinearMaximalFunction_iff.mp hx
      obtain ⟨N, hN⟩ := exists_nat_ge r
      exact ⟨N, y, r, ⟨pos_of_mem_ball hxy, hN⟩, hxy, hlt⟩
    have hmono : Monotone S := fun _ _ hle _ ⟨y, r, hr, hxy, hlt⟩ ↦
      ⟨y, r, ⟨hr.1, hr.2.trans (by exact_mod_cast hle)⟩, hxy, hlt⟩
    rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup, ← hg_int]
    refine iSup_le fun N ↦ TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (μ := μ) (ν := ν)
      (g := g_sum) (R := 2 * (N : ℝ)) fun x hx ↦ ?_
    rcases hx with ⟨y, r, hr, hxy, hlt⟩
    have hr0 : 0 < r := hr.1
    refine ⟨2 * r, ⟨by positivity, by linarith [hr.2]⟩, ?_⟩
    have hsub1 : ball y r ⊆ ball x (2 * r) := fun z hz ↦ by
      rw [mem_ball] at hz hxy ⊢; linarith [dist_triangle z y x, dist_comm x y]
    have hsub2 : closedBall x (4 * (2 * r)) ⊆ ball y (10 * r) := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [mem_ball] at hxy ⊢; linarith [dist_triangle z x y, hr0]
    have h10r : 0 < 10 * r := by positivity
    obtain ⟨hB0, hBtop⟩ := hball y hr0
    obtain ⟨hB10_0, hB10_top⟩ := hball y h10r
    have hvol10 : μ (ball y (10 * r)) ≤ (D : ℝ≥0∞) ^ 5 * μ (ball y r) := calc
      μ (ball y (10 * r)) ≤ μ (closedBall y (2 ^ 4 * r)) := by
            rw [show (2 : ℝ) ^ 4 * r = 16 * r by norm_num]
            exact measure_mono (ball_subset_closedBall.trans
              (closedBall_subset_closedBall (by linarith [hr0])))
      _ ≤ (D : ℝ≥0∞) ^ 4 * μ (closedBall y r) := by
            simpa only [ENNReal.coe_pow] using hD.measure_closedBall_two_pow_mul_le 4 y hr0
      _ ≤ (D : ℝ≥0∞) ^ 4 * ((D : ℝ≥0∞) * μ (ball y r)) :=
            mul_le_mul_right (hD.measure_closedBall_le_mul_ball y hr0) _
      _ = (D : ℝ≥0∞) ^ 5 * μ (ball y r) := by ring
    have hdiv10 : μ (ball y (10 * r)) / μ (ball y r) ≤ (D : ℝ≥0∞) ^ 5 :=
      (ENNReal.div_le_iff_le_mul (.inl hB0.ne') (.inl hBtop.ne)).mpr hvol10
    have hfac_sub : ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y r) ≤
        (D : ℝ≥0∞) ^ (5 * (m : ℝ) * P) *
          ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y (10 * r)) := by
      refine (Finset.prod_le_prod fun j _ ↦
        (multipleMuckenhouptFactor_le_of_subset hP_pos (hp j) (w j)
          (ball_subset_ball (by linarith [hr0])) hB10_top.ne).trans
          (mul_le_mul_left ((ENNReal.rpow_le_rpow hdiv10 hP_pos.le).trans_eq (by
            rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul])) _)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 2; ring
    have htP_le := (ENNReal.rpow_le_rpow hlt.le hP_pos.le).trans
      (prod_setLAverage_le_mul_prod_setLIntegral_withDensity hp hw.1 hw.2.1 hf
        measurableSet_ball (s := ball y r))
    have hprod_avg_div :
        (∏ j : Fin m, ((∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) /
            μ (ball y r)) ^ (P / p j)) * P_norm⁻¹ =
          (μ (ball y r))⁻¹ * ∏ j : Fin m,
            (c j * ∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) := by
      rw [hPn_inv, ← Finset.prod_mul_distrib,
        show (μ (ball y r))⁻¹ = ∏ j : Fin m, (μ (ball y r))⁻¹ ^ (P / p j) by
          rw [ennreal_prod_rpow_sum _ (ENNReal.inv_ne_zero.mpr hBtop.ne)
            (ENNReal.inv_ne_top.mpr hB0.ne'), hθ_sum, ENNReal.rpow_one],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (hθ_pos j).le,
          ENNReal.mul_rpow_of_nonneg _ _ (hθ_pos j).le]; ring
    have hAp_ball : (ν (ball y (10 * r)) / μ (ball y (10 * r))) *
        ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y (10 * r)) ≤
          multipleMuckenhouptConst μ p w := by
      rw [withDensity_apply _ measurableSet_ball, ← setLAverage_eq]
      exact mul_prod_multipleMuckenhouptFactor_le μ p w y h10r
    have hμ_inv_mul : (μ (ball y r))⁻¹ * ν (ball y (10 * r)) ≤
        (D : ℝ≥0∞) ^ 5 * (ν (ball y (10 * r)) / μ (ball y (10 * r))) := by
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      calc (μ (ball y r))⁻¹
          = (μ (ball y (10 * r)))⁻¹ * (μ (ball y (10 * r)) * (μ (ball y r))⁻¹) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hB10_0.ne' hB10_top.ne, one_mul]
        _ ≤ (μ (ball y (10 * r)))⁻¹ * (D : ℝ≥0∞) ^ 5 :=
            mul_le_mul_right (by rwa [← div_eq_mul_inv]) _
        _ = (D : ℝ≥0∞) ^ 5 * (μ (ball y (10 * r)))⁻¹ := mul_comm _ _
    have hD_pow : (D : ℝ≥0∞) ^ (5 * (m : ℝ) * P) * (D : ℝ≥0∞) ^ 5 =
        (D : ℝ≥0∞) ^ (5 * ((m : ℝ) * P + 1)) := by
      rw [← ENNReal.rpow_natCast (D : ℝ≥0∞) 5, ← ENNReal.rpow_add_of_nonneg (5 * (m : ℝ) * P)
        ((5 : ℕ) : ℝ) (by positivity) (by positivity)]
      congr 1; push_cast; ring
    have hK_step : (∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y r)) *
        ((μ (ball y r))⁻¹ * ν (ball y (10 * r))) ≤ K := by
      calc (∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y r)) *
            ((μ (ball y r))⁻¹ * ν (ball y (10 * r)))
        _ ≤ ((D : ℝ≥0∞) ^ (5 * (m : ℝ) * P) *
              ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y (10 * r))) *
            ((D : ℝ≥0∞) ^ 5 * (ν (ball y (10 * r)) / μ (ball y (10 * r)))) :=
            mul_le_mul hfac_sub hμ_inv_mul zero_le zero_le
        _ = ((D : ℝ≥0∞) ^ (5 * (m : ℝ) * P) * (D : ℝ≥0∞) ^ 5) *
              ((ν (ball y (10 * r)) / μ (ball y (10 * r))) *
                ∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y (10 * r))) := by ring
        _ ≤ (D : ℝ≥0∞) ^ (5 * ((m : ℝ) * P + 1)) * multipleMuckenhouptConst μ p w := by
            rw [hD_pow]; exact mul_le_mul_right hAp_ball _
        _ = K := mul_comm _ _
    have hyoung := prod_rpow_le_sum_mul_ennreal hθ_pos hθ_sum
      (fun j ↦ c j * ∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j)))
    have hsum_eq : K * ∑ j : Fin m, ENNReal.ofReal (P / p j) *
        (c j * ∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) =
          ∫⁻ z in ball y r, g_sum z ∂μ := by
      dsimp [g_sum]
      have hsum_ball : ∫⁻ z in ball y r, ∑ j : Fin m, ENNReal.ofReal (P / p j) *
          (c j * (w j z * ‖f j z‖ₑ ^ p j)) ∂μ =
            ∑ j : Fin m, ∫⁻ z in ball y r,
              ENNReal.ofReal (P / p j) * (c j * (w j z * ‖f j z‖ₑ ^ p j)) ∂μ :=
        lintegral_finsetSum' Finset.univ fun j _ ↦
          (aemeasurable_const.mul
            (aemeasurable_const.mul ((hw.1 j).mul ((hf j).pow_const _)))).restrict
      rw [lintegral_const_mul' _ _ hK_top, hsum_ball]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (hctop j),
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ (hw.1 j).restrict _
          measurableSet_ball (ae_restrict_of_ae ((hw.2.1 j).mono fun _ h ↦ h.2))]
      rfl
    calc (t ^ P * P_norm⁻¹) * ν (closedBall x (4 * (2 * r)))
      _ ≤ (t ^ P * P_norm⁻¹) * ν (ball y (10 * r)) := mul_le_mul_right (measure_mono hsub2) _
      _ ≤ (((∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y r)) *
            ∏ j : Fin m, ((∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) /
              μ (ball y r)) ^ (P / p j)) * P_norm⁻¹) * ν (ball y (10 * r)) :=
          mul_le_mul_left (mul_le_mul_left htP_le _) _
      _ = ((∏ j : Fin m, multipleMuckenhouptFactor μ P (p j) (w j) (ball y r)) *
            ((μ (ball y r))⁻¹ * ν (ball y (10 * r)))) *
            ∏ j : Fin m, (c j * ∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) ^
              (P / p j) := by rw [mul_assoc _ _ P_norm⁻¹, hprod_avg_div]; ring
      _ ≤ K * ∑ j : Fin m, ENNReal.ofReal (P / p j) *
            (c j * ∫⁻ z in ball y r, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) :=
          mul_le_mul hK_step hyoung zero_le zero_le
      _ = ∫⁻ z in ball y r, g_sum z ∂μ := hsum_eq
      _ ≤ ∫⁻ z in ball x (2 * r), g_sum z ∂μ := lintegral_mono_set hsub1
  calc t ^ P * ν {x | t < multilinearMaximalFunction μ f x}
    _ = P_norm * ((t ^ P * P_norm⁻¹) * ν {x | t < multilinearMaximalFunction μ f x}) := by
        rw [show P_norm * (t ^ P * P_norm⁻¹ * ν {x | t < multilinearMaximalFunction μ f x}) =
          (P_norm * P_norm⁻¹) * (t ^ P * ν {x | t < multilinearMaximalFunction μ f x}) by ring,
          ENNReal.mul_inv_cancel hPn0 hPntop, one_mul]
    _ ≤ P_norm * K := mul_le_mul_right hmain_norm P_norm
    _ = K * P_norm := mul_comm _ _

/-- **LOPTT weighted weak-type `(p₁, ..., pₘ) → (P, ∞)` inequality** (finite-dimensional real
normed space with additive Haar measure, `eLpNorm` form). -/
theorem exists_rpow_mul_withDensity_lt_multilinearMaximalFunction_le [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : Fin m → ℝ} (hp : ∀ j, 1 ≤ p j) {w : Fin m → E → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ p w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : Fin m → E → F),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) → ∀ t : ℝ≥0∞,
        t * (μ.withDensity (multipleWeightProduct p w))
            {x | t < multilinearMaximalFunction μ f x} ^ (1 / multipleWeightExp p) ≤
          (C : ℝ≥0∞) * ∏ j : Fin m,
            eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j)) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans_le (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hD := isDoublingMeasureWith_addHaar μ
  have hball : ∀ (x : E) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞ :=
    fun x _ hr ↦ ⟨measure_ball_pos μ x hr, measure_ball_lt_top⟩
  let K : ℝ≥0∞ := multipleMuckenhouptConst μ p w *
    (((2 : ℝ≥0) ^ finrank ℝ E : ℝ≥0) : ℝ≥0∞) ^ (5 * ((m : ℝ) * P + 1))
  have hK_top : K ≠ ∞ := ENNReal.mul_ne_top hw.2.2.ne
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  let C : ℝ≥0 := (K ^ (1 / P)).toNNReal + 1
  refine ⟨C, add_pos_of_nonneg_of_pos zero_le one_pos, fun f hf t ↦ ?_⟩
  have hrpow := ENNReal.rpow_le_rpow
    (rpow_mul_withDensity_lt_multilinearMaximalFunction_le hD hball hp hw hf t)
    (show 0 ≤ 1 / P by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP_pos.ne', ENNReal.rpow_one,
    prod_eLpNorm_withDensity_eq_rpow_prod_lintegral μ hp_pos w f hf] at hrpow
  refine hrpow.trans (mul_le_mul_left ?_ _)
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_top)]
  exact le_self_add

end WeakTypeForward

/-! ### 3. Forward Strong-Type `(p₁, ..., pₘ) → P` Inequality (`1 < p_j < ∞`) -/

section StrongTypeForward

variable {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

/-- LOPTT auxiliary mixed-weight construction: given `1 < p_j < ∞` and `w ∈ A_{\vec{p}}(μ)` on a
finite-dimensional real normed space with additive Haar measure `μ`, there exist `s > 1` with
`q_j := p_j / s > 1` and auxiliary weights `u_j := w_j^{1/s} * v_w^{1 - 1/s}` such that
`u ∈ A_{\vec{q}}(μ)` and `v_u = v_w` almost everywhere. -/
private lemma exists_mixed_multipleMuckenhouptWeight [NeZero m] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : Fin m → ℝ} (hp : ∀ j, 1 < p j) {w : Fin m → E → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ p w) :
    ∃ s : ℝ, 1 < s ∧ (∀ j, 1 < p j / s) ∧
      IsMultipleMuckenhouptWeight μ (fun j ↦ p j / s)
        (fun j x ↦ w j x ^ (1 / s) * multipleWeightProduct p w x ^ (1 - 1 / s)) ∧
      multipleWeightProduct (fun j ↦ p j / s)
        (fun j x ↦ w j x ^ (1 / s) * multipleWeightProduct p w x ^ (1 - 1 / s)) =ᵐ[μ]
          multipleWeightProduct p w := by
  have hp1 : ∀ j, 1 ≤ p j := fun j ↦ (hp j).le
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans (hp j)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  set P := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hmP_gt : 1 < (m : ℝ) * P := one_lt_natCast_mul_multipleWeightExp hp1
    ⟨⟨0, NeZero.pos m⟩, hp ⟨0, NeZero.pos m⟩⟩
  let v : E → ℝ≥0∞ := multipleWeightProduct p w
  have hv_meas : AEMeasurable v μ := aemeasurable_multipleWeightProduct p hw.1
  have hv_pos : ∀ᵐ x ∂μ, 0 < v x ∧ v x < ∞ := ae_pos_lt_top_multipleWeightProduct hp_pos hw.2.1
  let σ : Fin m → E → ℝ≥0∞ := fun k x ↦ w k x ^ (-(1 / (p k - 1)))
  have hRH_ex : ∀ k : Fin m, ∃ (τ : ℝ) (C : ℝ≥0), 1 < τ ∧ 0 < C ∧
      IsReverseHolderWith μ τ C (σ k) := fun k ↦
    exists_reverseHolder_of_isMuckenhouptWeight
      (by
        have : 1 < p k / (p k - 1) := (one_lt_div (sub_pos.mpr (hp k))).mpr (by linarith)
        nlinarith)
      (hw.dual_isMuckenhouptWeight hp1 (hp k))
  choose τ C_rh hτ_gt hC_pos hRH_τ using hRH_ex
  let τ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  have hτ₀_gt : 1 < τ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hτ_gt k
  have hτ₀_le : ∀ k, τ₀ ≤ τ k := fun k ↦ Finset.inf'_le τ (Finset.mem_univ k)
  let bnd : Fin m → ℝ := fun j ↦ 1 + ((τ₀ - 1) * (p j - 1)) / ((m : ℝ) * P + τ₀)
  have hbnd_gt : ∀ j, 1 < bnd j := fun j ↦ by
    dsimp [bnd]; have : 0 < τ₀ - 1 := sub_pos.mpr hτ₀_gt
    have : 0 < p j - 1 := sub_pos.mpr (hp j); have : 0 < (m : ℝ) * P + τ₀ := by linarith
    linarith [div_pos (mul_pos ‹0 < τ₀ - 1› ‹0 < p j - 1›) ‹0 < (m : ℝ) * P + τ₀›]
  have hbnd_lt : ∀ j, bnd j < p j := fun j ↦ by
    dsimp [bnd]; have hden : 0 < (m : ℝ) * P + τ₀ := by linarith
    have hmul : (τ₀ - 1) * (p j - 1) / ((m : ℝ) * P + τ₀) < p j - 1 := by
      rw [mul_div_right_comm]
      exact (mul_lt_iff_lt_one_left (sub_pos.mpr (hp j))).mpr ((div_lt_one hden).mpr (by linarith))
    linarith
  let s : ℝ := Finset.univ.inf' Finset.univ_nonempty bnd
  have hs_gt : 1 < s := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hbnd_gt j
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hs_le_bnd : ∀ j, s ≤ bnd j := fun j ↦ Finset.inf'_le bnd (Finset.mem_univ j)
  have hs_lt_p : ∀ j, s < p j := fun j ↦ (hs_le_bnd j).trans_lt (hbnd_lt j)
  have hq_gt : ∀ j, 1 < p j / s := fun j ↦ (one_lt_div hs_pos).mpr (hs_lt_p j)
  let q : Fin m → ℝ := fun j ↦ p j / s
  let u : Fin m → E → ℝ≥0∞ := fun j x ↦ w j x ^ (1 / s) * v x ^ (1 - 1 / s)
  have hu_meas : ∀ j, AEMeasurable (u j) μ := fun j ↦
    ((hw.1 j).pow_const _).mul (hv_meas.pow_const _)
  have hu_pos : ∀ j, ∀ᵐ x ∂μ, 0 < u j x ∧ u j x < ∞ := fun j ↦ by
    filter_upwards [hw.2.1 j, hv_pos] with x ⟨hw0, hwt⟩ ⟨hv0, hvt⟩
    have h1s : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_gt.le)
    exact ⟨ENNReal.mul_pos (ENNReal.rpow_pos hw0 hwt.ne).ne' (ENNReal.rpow_pos hv0 hvt.ne).ne',
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hwt.ne)
        (ENNReal.rpow_lt_top_of_nonneg h1s hvt.ne)⟩
  have hQ_eq : multipleWeightExp q = P / s := by
    have hfun : q = fun j ↦ s⁻¹ * p j := funext fun j ↦ by dsimp [q]; ring
    rw [hfun, multipleWeightExp_const_mul, ← hP_def, inv_mul_eq_div]
  have hvu_ae : multipleWeightProduct q u =ᵐ[μ] v := by
    filter_upwards [ae_all_iff.mpr hw.2.1, hv_pos] with x _ ⟨hv0, hvt⟩
    rw [multipleWeightProduct_apply, hQ_eq]
    have hq_ratio : ∀ j, P / s / q j = P / p j := fun j ↦ by
      dsimp [q]; field_simp [hs_pos.ne', (hp_pos j).ne']
    simp_rw [hq_ratio]
    calc ∏ j : Fin m, (w j x ^ (1 / s) * v x ^ (1 - 1 / s)) ^ (P / p j)
      _ = (∏ j : Fin m, (w j x ^ (P / p j)) ^ (1 / s)) *
            (∏ j : Fin m, v x ^ ((1 - 1 / s) * (P / p j))) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hP_pos.le (hp_pos j).le),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (1 / s)]
      _ = v x ^ (1 / s) * v x ^ (1 - 1 / s) := by
          rw [ENNReal.prod_rpow_of_nonneg (one_div_nonneg.mpr hs_pos.le),
            ← multipleWeightProduct_apply, ennreal_prod_rpow_sum _ hv0.ne' hvt.ne,
            ← Finset.mul_sum, sum_multipleWeightExp_div hp_pos, mul_one]
      _ = v x := by rw [← ENNReal.rpow_add _ _ hv0.ne' hvt.ne, add_sub_cancel, ENNReal.rpow_one]
  let S : Fin m → ℝ := fun j ↦ (p j - 1 + (s - 1) * ((m : ℝ) * P - 1)) / (p j - s)
  have hS_gt_one : ∀ j, 1 < S j := fun j ↦ (one_lt_div (sub_pos.mpr (hs_lt_p j))).mpr <| by
    have : 0 < s - 1 := sub_pos.mpr hs_gt; have : 0 < (m : ℝ) * P - 1 := sub_pos.mpr hmP_gt
    nlinarith
  have hS_le_τ : ∀ j k, S j ≤ τ k := fun j k ↦
    le_trans ((div_le_iff₀ (sub_pos.mpr (hs_lt_p j))).mpr <| by
      have hden : 0 < (m : ℝ) * P + τ₀ := by linarith
      have hmul := (le_div_iff₀ hden).mp (show s - 1 ≤ ((τ₀ - 1) * (p j - 1)) / ((m : ℝ) * P + τ₀)
        by have := hs_le_bnd j; dsimp [bnd] at this; linarith)
      nlinarith [hs_gt, hτ₀_gt, hmP_gt]) (hτ₀_le k)
  let β : Fin m → Fin m → ℝ := fun j k ↦
    (if k = j then (p j - 1) / (p j - s) else 0) + (s - 1) * P * (p k - 1) / (p k * (p j - s))
  have hβ_nonneg : ∀ j k, 0 ≤ β j k := fun j k ↦ by
    have : 0 < p j - s := sub_pos.mpr (hs_lt_p j); have : 0 < s - 1 := sub_pos.mpr hs_gt
    have : 0 < p j - 1 := sub_pos.mpr (hp j); have : 0 < p k - 1 := sub_pos.mpr (hp k)
    have : 0 < p k := hp_pos k; dsimp [β]; split_ifs <;> positivity
  have hβ_sum_k : ∀ j, ∑ k : Fin m, β j k = S j := fun j ↦ by
    have hps : p j - s ≠ 0 := (sub_pos.mpr (hs_lt_p j)).ne'
    dsimp [β, S]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h),
      show ∑ k : Fin m, (s - 1) * P * (p k - 1) / (p k * (p j - s)) =
          (s - 1) * ((m : ℝ) * P - 1) / (p j - s) by
        have hterm : ∀ k : Fin m, (s - 1) * P * (p k - 1) / (p k * (p j - s)) =
            ((s - 1) * P / (p j - s)) * (1 - (p k)⁻¹) := fun k ↦ by
          have := (hp_pos k).ne'; field_simp [this, hps]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← inv_multipleWeightExp p,
          ← hP_def]
        field_simp [hP_pos.ne', hps], ← add_div]
  have hdual_ae : ∀ j, (fun x ↦ u j x ^ (-(1 / (q j - 1)))) =ᵐ[μ]
      fun x ↦ ∏ k : Fin m, σ k x ^ β j k := fun j ↦ by
    have hps : p j - s ≠ 0 := (sub_pos.mpr (hs_lt_p j)).ne'
    have hqs1 : q j - 1 ≠ 0 := (sub_pos.mpr (hq_gt j)).ne'
    filter_upwards [ae_all_iff.mpr hw.2.1, hv_pos] with x hwx ⟨_, hvt⟩
    have h1 : u j x ^ (-(1 / (q j - 1))) =
        w j x ^ (-(1 / (p j - s))) * v x ^ (-((s - 1) / (p j - s))) := by
      dsimp [u]
      rw [show -(1 / (q j - 1)) = -s / (p j - s) by dsimp [q]; field_simp [hs_pos.ne', hps, hqs1],
        ENNReal.mul_rpow_of_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hwx j).2.ne)
          (ENNReal.rpow_ne_top_of_nonneg
            (sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_gt.le)) hvt.ne),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> field_simp [hs_pos.ne', hps]
    have h2 : v x ^ (-((s - 1) / (p j - s))) =
        ∏ k : Fin m, σ k x ^ ((s - 1) * P * (p k - 1) / (p k * (p j - s))) := by
      rw [show v x = multipleWeightProduct p w x from rfl, multipleWeightProduct_apply, ← hP_def,
        ← ENNReal.prod_rpow_of_ne_top fun k _ ↦
          ENNReal.rpow_ne_top_of_nonneg (div_nonneg hP_pos.le (hp_pos k).le) (hwx k).2.ne]
      exact Finset.prod_congr rfl fun k _ ↦ by
        dsimp [σ]; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1
        have hpk1 : p k - 1 ≠ 0 := (sub_pos.mpr (hp k)).ne'
        have hpk : p k ≠ 0 := (hp_pos k).ne'; field_simp [hpk1, hpk, hps]
    have h3 : w j x ^ (-(1 / (p j - s))) = σ j x ^ ((p j - 1) / (p j - s)) := by
      dsimp [σ]; rw [← ENNReal.rpow_mul]; congr 1
      have hpj1 : p j - 1 ≠ 0 := (sub_pos.mpr (hp j)).ne'; field_simp [hpj1, hps]
    rw [h1, h2, h3, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ σ k x ^ β j k) (Finset.mem_univ j), ← mul_assoc]
    congr 1
    · dsimp [β]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ENNReal.rpow_add _ _ (ENNReal.rpow_pos (hwx j).1 (hwx j).2.ne).ne'
          (ENNReal.rpow_ne_top_of_nonneg' (hwx j).1 (hwx j).2.ne)]
    · exact Finset.prod_congr rfl fun k hk ↦ by
        dsimp [β]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hk)), zero_add]
  let α : Fin m → ℝ := fun j ↦ (P / s) * (q j - 1) / q j
  have hα_pos : ∀ j, 0 < α j := fun j ↦ by
    have : 0 < q j - 1 := sub_pos.mpr (hq_gt j); have : 0 < q j := zero_lt_one.trans (hq_gt j)
    dsimp [α]; positivity
  have hα_eq : ∀ j, α j = P * (p j - s) / (s * p j) := fun j ↦ by
    dsimp [α, q]; field_simp [hs_pos.ne', (hp_pos j).ne']
  have hβ_sum_j : ∀ k, ∑ j : Fin m, α j * β j k = P * (p k - 1) / p k := fun k ↦ by
    have hterm : ∀ j : Fin m, α j * β j k =
        (if k = j then P * (p j - 1) / (s * p j) else 0) +
          ((s - 1) * P * (p k - 1) / (s * p k)) * (P / p j) := fun j ↦ by
      rw [hα_eq j]; dsimp [β]
      have hps : p j - s ≠ 0 := (sub_pos.mpr (hs_lt_p j)).ne'
      have hpk : p k ≠ 0 := (hp_pos k).ne'; have hpj : p j ≠ 0 := (hp_pos j).ne'
      split_ifs
      · field_simp [hps, hpk, hpj, hs_pos.ne']
      · field_simp [hps, hpk, hpj, hs_pos.ne']; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ k,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ k) h),
      ← Finset.mul_sum, sum_multipleWeightExp_div hp_pos, mul_one]
    have hpk : p k ≠ 0 := (hp_pos k).ne'; field_simp [hpk, hs_pos.ne']; ring
  let K_rh : ℝ≥0∞ := ∏ j : Fin m, ∏ k : Fin m, (C_rh k : ℝ≥0∞) ^ (α j * β j k)
  have hK_lt : K_rh < ∞ := ENNReal.prod_lt_top fun j _ ↦ ENNReal.prod_lt_top fun k _ ↦
    ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (hα_pos j).le (hβ_nonneg j k)) ENNReal.coe_ne_top
  refine ⟨s, hs_gt, hq_gt, ⟨hu_meas, hu_pos, ?_⟩, hvu_ae⟩
  refine (multipleMuckenhouptConst_le_iff.mpr fun x R hR ↦ ?_).trans_lt
    (ENNReal.mul_lt_top hK_lt hw.2.2)
  have hB0 : 0 < μ (ball x R) := measure_ball_pos μ x hR
  have hBtop : μ (ball x R) ≠ ∞ := measure_ball_lt_top.ne
  have hfac_u : ∀ j : Fin m,
      multipleMuckenhouptFactor μ (multipleWeightExp q) (q j) (u j) (ball x R) ≤
        (∏ k : Fin m, (C_rh k : ℝ≥0∞) ^ (α j * β j k)) *
          ∏ k : Fin m, (⨍⁻ y in ball x R, σ k y ∂μ) ^ (α j * β j k) := fun j ↦ by
    rw [multipleMuckenhouptFactor_of_one_lt _ _ (hq_gt j), hQ_eq]
    change (⨍⁻ y in ball x R, u j y ^ (-(1 / (q j - 1))) ∂μ) ^ α j ≤ _
    have hS_pos : 0 < S j := zero_lt_one.trans (hS_gt_one j)
    have hhold_ball : ⨍⁻ y in ball x R, u j y ^ (-(1 / (q j - 1))) ∂μ ≤
        ∏ k : Fin m, (⨍⁻ y in ball x R, σ k y ^ S j ∂μ) ^ (β j k / S j) := by
      rw [show ⨍⁻ y in ball x R, u j y ^ (-(1 / (q j - 1))) ∂μ =
          ⨍⁻ y in ball x R, ∏ k : Fin m, (σ k y ^ S j) ^ (β j k / S j) ∂μ from
        laverage_congr <| (ae_restrict_of_ae (hdual_ae j)).mono fun y hy ↦ by
          change u j y ^ (-(1 / (q j - 1))) = ∏ k : Fin m, σ k y ^ β j k at hy
          change u j y ^ (-(1 / (q j - 1))) = ∏ k : Fin m, (σ k y ^ S j) ^ (β j k / S j)
          rw [hy]
          exact Finset.prod_congr rfl fun k _ ↦ by
            rw [← ENNReal.rpow_mul (σ k y) (S j) (β j k / S j), mul_div_cancel₀ _ hS_pos.ne']]
      exact laverage_prod_norm_pow_le Finset.univ
        (fun k _ ↦ ((hw.1 k).restrict.pow_const _).pow_const _)
        (by rw [← Finset.sum_div, hβ_sum_k j, div_self hS_pos.ne'])
        (fun k _ ↦ div_nonneg (hβ_nonneg j k) hS_pos.le)
    have hprod_le : ⨍⁻ y in ball x R, u j y ^ (-(1 / (q j - 1))) ∂μ ≤
        (∏ k : Fin m, (C_rh k : ℝ≥0∞) ^ β j k) *
          ∏ k : Fin m, (⨍⁻ y in ball x R, σ k y ∂μ) ^ β j k :=
      hhold_ball.trans ((Finset.prod_le_prod fun k _ ↦ by
        rw [show (⨍⁻ y in ball x R, σ k y ^ S j ∂μ) ^ (β j k / S j) =
            ((⨍⁻ y in ball x R, σ k y ^ S j ∂μ) ^ (1 / S j)) ^ β j k by
          rw [← ENNReal.rpow_mul, one_div_mul_eq_div]]
        exact (ENNReal.rpow_le_rpow ((hRH_τ k).anti_exponent hS_pos (hS_le_τ j k) x hR)
          (hβ_nonneg j k)).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ (hβ_nonneg j k))).trans_eq
        Finset.prod_mul_distrib)
    refine (ENNReal.rpow_le_rpow hprod_le (hα_pos j).le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (hα_pos j).le,
      ← ENNReal.prod_rpow_of_nonneg (hα_pos j).le, ← ENNReal.prod_rpow_of_nonneg (hα_pos j).le]
    congr 1 <;> exact Finset.prod_congr rfl fun k _ ↦ by rw [← ENNReal.rpow_mul, mul_comm]
  have hprod_swap :
      ∏ j : Fin m, ∏ k : Fin m, (⨍⁻ y in ball x R, σ k y ∂μ) ^ (α j * β j k) =
        ∏ k : Fin m, multipleMuckenhouptFactor μ P (p k) (w k) (ball x R) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [multipleMuckenhouptFactor_of_one_lt _ _ (hp k)]
    have hexp : 0 < P * (p k - 1) / p k := div_pos (mul_pos hP_pos (sub_pos.mpr (hp k))) (hp_pos k)
    have hσ_pos : 0 < ⨍⁻ y in ball x R, σ k y ∂μ := by
      have h1 := multipleMuckenhouptFactor_pos (q := p k) hP_pos (hw.1 k) (hw.2.1 k) hB0.ne' hBtop
      rw [multipleMuckenhouptFactor_of_one_lt _ _ (hp k)] at h1
      exact pos_iff_ne_zero.mpr fun h0 ↦ h1.ne' (by rw [h0, ENNReal.zero_rpow_of_pos hexp])
    rcases eq_or_ne (⨍⁻ y in ball x R, σ k y ∂μ) ∞ with htop | hfin
    · rw [htop, ENNReal.top_rpow_of_pos hexp]
      have hk_pos : 0 < α k * β k k := mul_pos (hα_pos k) <| by
        dsimp [β]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have : 0 < p k - 1 := sub_pos.mpr (hp k); have : 0 < p k - s := sub_pos.mpr (hs_lt_p k)
        have : 0 < s - 1 := sub_pos.mpr hs_gt; have : 0 < p k := hp_pos k; positivity
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ENNReal.top_rpow_of_pos hk_pos,
        ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rcases (mul_nonneg (hα_pos j).le (hβ_nonneg j k)).eq_or_lt with he | hpos
        · rw [← he, ENNReal.rpow_zero]; exact one_ne_zero
        · rw [ENNReal.top_rpow_of_pos hpos]; exact ENNReal.top_ne_zero
    · rw [ennreal_prod_rpow_sum _ hσ_pos.ne' hfin, hβ_sum_j k]
  calc (⨍⁻ y in ball x R, multipleWeightProduct q u y ∂μ) *
        ∏ j : Fin m, multipleMuckenhouptFactor μ (multipleWeightExp q) (q j) (u j) (ball x R)
    _ = (⨍⁻ y in ball x R, v y ∂μ) *
          ∏ j : Fin m,
            multipleMuckenhouptFactor μ (multipleWeightExp q) (q j) (u j) (ball x R) := by
          rw [laverage_congr (ae_restrict_of_ae hvu_ae)]
    _ ≤ (⨍⁻ y in ball x R, v y ∂μ) *
          ∏ j : Fin m, ((∏ k : Fin m, (C_rh k : ℝ≥0∞) ^ (α j * β j k)) *
            ∏ k : Fin m, (⨍⁻ y in ball x R, σ k y ∂μ) ^ (α j * β j k)) :=
          mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hfac_u j) _
    _ = K_rh * ((⨍⁻ y in ball x R, v y ∂μ) *
          ∏ k : Fin m, multipleMuckenhouptFactor μ P (p k) (w k) (ball x R)) := by
          rw [Finset.prod_mul_distrib, hprod_swap]; dsimp only [K_rh]; ring
    _ ≤ K_rh * multipleMuckenhouptConst μ p w :=
          mul_le_mul_right (mul_prod_multipleMuckenhouptFactor_le μ p w x hR) K_rh

/-- Pointwise LOPTT domination of `multilinearMaximalFunction μ f` by a product of scalar maximal
functions with respect to the weighted measure `ν = μ.withDensity (multipleWeightProduct q u)`. -/
private lemma multilinearMaximalFunction_le_prod_uncenteredMaximalFunction_withDensity [NeZero m]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (hball : ∀ (c : X) {r : ℝ}, 0 < r → 0 < μ (ball c r) ∧ μ (ball c r) < ∞)
    {q : Fin m → ℝ} (hq : ∀ j, 1 < q j) {u : Fin m → X → ℝ≥0∞}
    (hu : IsMultipleMuckenhouptWeight μ q u) {f : Fin m → X → F}
    (hf : ∀ j, AEMeasurable (fun z ↦ ‖f j z‖ₑ) μ) (x : X) :
    multilinearMaximalFunction μ f x ≤
      multipleMuckenhouptConst μ q u ^ (1 / multipleWeightExp q) *
        ∏ j : Fin m, uncenteredMaximalFunction (μ.withDensity (multipleWeightProduct q u))
          (fun z ↦ ‖f j z‖ₑ ^ q j * u j z * (multipleWeightProduct q u z)⁻¹) x ^ (1 / q j) := by
  have hq_pos : ∀ j, 0 < q j := fun j ↦ zero_lt_one.trans (hq j)
  set Q := multipleWeightExp q
  have hQ_pos : 0 < Q := multipleWeightExp_pos hq_pos
  have hθ_sum : ∑ j : Fin m, Q / q j = 1 := sum_multipleWeightExp_div hq_pos
  let v : X → ℝ≥0∞ := multipleWeightProduct q u
  let ν : Measure X := μ.withDensity v
  have hv_meas : AEMeasurable v μ := aemeasurable_multipleWeightProduct q hu.1
  have hv_pos : ∀ᵐ z ∂μ, 0 < v z ∧ v z < ∞ := ae_pos_lt_top_multipleWeightProduct hq_pos hu.2.1
  refine multilinearMaximalFunction_le fun c R hx ↦ ?_
  have hR : 0 < R := pos_of_mem_ball hx
  obtain ⟨hB0, hBtop⟩ := hball c hR
  have hνB0 : 0 < ν (ball c R) :=
    withDensity_ball_pos hv_meas (hv_pos.mono fun _ h ↦ h.1) hB0
  have hνBtop : ν (ball c R) < ∞ := by
    have hAp_ball := (mul_prod_multipleMuckenhouptFactor_le μ q u c hR).trans_lt hu.2.2
    have hfac_pos : 0 < ∏ j : Fin m, multipleMuckenhouptFactor μ Q (q j) (u j) (ball c R) :=
      pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        (multipleMuckenhouptFactor_pos hQ_pos (hu.1 j) (hu.2.1 j) hB0.ne' hBtop.ne).ne')
    have havg_lt : ⨍⁻ y in ball c R, v y ∂μ < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hfac_pos.ne'] at hAp_ball; exact lt_irrefl ∞ hAp_ball
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hBtop.ne]
    exact ENNReal.mul_lt_top hBtop havg_lt
  have hhold := prod_setLAverage_le_mul_prod_setLIntegral_withDensity (fun j ↦ (hq j).le)
    hu.1 hu.2.1 hf measurableSet_ball (s := ball c R)
  have hwd_eq : ∀ j : Fin m,
      ∫⁻ z in ball c R, ‖f j z‖ₑ ^ q j ∂(μ.withDensity (u j)) =
        ∫⁻ z in ball c R, (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) ∂ν := fun j ↦ by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ (hu.1 j).restrict _
        measurableSet_ball (ae_restrict_of_ae ((hu.2.1 j).mono fun _ h ↦ h.2)),
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hv_meas.restrict _
        measurableSet_ball (ae_restrict_of_ae (hv_pos.mono fun _ h ↦ h.2))]
    refine lintegral_congr_ae (ae_restrict_of_ae (hv_pos.mono fun z ⟨hz0, hzt⟩ ↦ ?_))
    change u j z * ‖f j z‖ₑ ^ q j = v z * (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹)
    rw [show v z * (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) =
      (v z * (v z)⁻¹) * (u j z * ‖f j z‖ₑ ^ q j) by ring,
      ENNReal.mul_inv_cancel hz0.ne' hzt.ne, one_mul]
  have hpow_Q : (∏ j : Fin m, ⨍⁻ z in ball c R, ‖f j z‖ₑ ∂μ) ^ Q ≤
      multipleMuckenhouptConst μ q u *
        ∏ j : Fin m, uncenteredMaximalFunction ν
          (fun z ↦ ‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) x ^ (Q / q j) := by
    have hsplit : ∏ j : Fin m, ((∫⁻ z in ball c R, ‖f j z‖ₑ ^ q j ∂(μ.withDensity (u j))) /
        μ (ball c R)) ^ (Q / q j) =
        (ν (ball c R) / μ (ball c R)) *
          ∏ j : Fin m, (⨍⁻ z in ball c R, (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) ∂ν) ^ (Q / q j) := by
      rw [show ν (ball c R) / μ (ball c R) =
            ∏ j : Fin m, (ν (ball c R) / μ (ball c R)) ^ (Q / q j) by
          rw [ennreal_prod_rpow_sum _ (ENNReal.div_pos hνB0.ne' hBtop.ne).ne'
            (ENNReal.div_ne_top hνBtop.ne hB0.ne'), hθ_sum, ENNReal.rpow_one],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hwd_eq j, setLAverage_eq,
        ← ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hQ_pos.le (hq_pos j).le)]
      congr 1
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        show (μ (ball c R))⁻¹ * ν (ball c R) * ((ν (ball c R))⁻¹ *
          ∫⁻ z in ball c R, (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) ∂ν) =
          (μ (ball c R))⁻¹ * ((ν (ball c R) * (ν (ball c R))⁻¹) *
            ∫⁻ z in ball c R, (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) ∂ν) by ring,
        ENNReal.mul_inv_cancel hνB0.ne' hνBtop.ne, one_mul]
    calc (∏ j : Fin m, ⨍⁻ z in ball c R, ‖f j z‖ₑ ∂μ) ^ Q
      _ ≤ (∏ j : Fin m, multipleMuckenhouptFactor μ Q (q j) (u j) (ball c R)) *
            ((ν (ball c R) / μ (ball c R)) *
              ∏ j : Fin m, (⨍⁻ z in ball c R, (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) ∂ν) ^
                (Q / q j)) := hsplit ▸ hhold
      _ = ((⨍⁻ y in ball c R, v y ∂μ) *
            ∏ j : Fin m, multipleMuckenhouptFactor μ Q (q j) (u j) (ball c R)) *
            ∏ j : Fin m, (⨍⁻ z in ball c R, (‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) ∂ν) ^
              (Q / q j) := by rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]; ring
      _ ≤ multipleMuckenhouptConst μ q u *
            ∏ j : Fin m, uncenteredMaximalFunction ν
              (fun z ↦ ‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) x ^ (Q / q j) := by
          refine mul_le_mul (mul_prod_multipleMuckenhouptFactor_le μ q u c hR)
            (Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_
              (div_nonneg hQ_pos.le (hq_pos j).le)) zero_le zero_le
          simpa only [eNorm_eq_self] using setLAverage_le_uncenteredMaximalFunction ν
            (fun z ↦ ‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹) hx
  have hrpow := ENNReal.rpow_le_rpow hpow_Q (show 0 ≤ 1 / Q by positivity)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hQ_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.prod_rpow_of_nonneg (by positivity)] at hrpow
  refine hrpow.trans_eq (congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_))
  rw [← ENNReal.rpow_mul,
    show Q / q j * (1 / Q) = 1 / q j by field_simp [hQ_pos.ne', (hq_pos j).ne']]

/-- **LOPTT weighted strong-type `(p₁, ..., pₘ) → P` inequality** (`lintegral` form): on a
finite-dimensional real normed space with additive Haar measure `μ`, if `1 < p_j < ∞` and
`w ∈ A_{\vec{p}}(μ)`, then there exists a positive constant `C : ℝ≥0` such that for all `f` with
a.e.-measurable norms,
`∫⁻ x, multilinearMaximalFunction μ f x ^ P ∂(μ.withDensity v_w) ≤
  C ^ P * ∏ j, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j)`. -/
theorem exists_lintegral_rpow_multilinearMaximalFunction_withDensity_le [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : Fin m → ℝ} (hp : ∀ j, 1 < p j)
    {w : Fin m → E → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : Fin m → E → F),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
        ∫⁻ x, multilinearMaximalFunction μ f x ^ multipleWeightExp p
            ∂(μ.withDensity (multipleWeightProduct p w)) ≤
          (C : ℝ≥0∞) ^ multipleWeightExp p *
            ∏ j : Fin m, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^
              (multipleWeightExp p / p j) := by
  have hp1 : ∀ j, 1 ≤ p j := fun j ↦ (hp j).le
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans (hp j)
  set P := multipleWeightExp p with hP_def
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  have hmP_gt : 1 < (m : ℝ) * P := one_lt_natCast_mul_multipleWeightExp hp1
    ⟨⟨0, NeZero.pos m⟩, hp ⟨0, NeZero.pos m⟩⟩
  have hD := isDoublingMeasureWith_addHaar μ
  have hball : ∀ (c : E) {r : ℝ}, 0 < r → 0 < μ (ball c r) ∧ μ (ball c r) < ∞ :=
    fun c _ hr ↦ ⟨measure_ball_pos μ c hr, measure_ball_lt_top⟩
  obtain ⟨s, hs_gt, hq_gt, hu, hvu_ae⟩ := exists_mixed_multipleMuckenhouptWeight hp hw
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  let q : Fin m → ℝ := fun j ↦ p j / s
  let v : E → ℝ≥0∞ := multipleWeightProduct p w
  let ν : Measure E := μ.withDensity v
  let u : Fin m → E → ℝ≥0∞ := fun j x ↦ w j x ^ (1 / s) * v x ^ (1 - 1 / s)
  have hv_meas : AEMeasurable v μ := aemeasurable_multipleWeightProduct p hw.1
  have hv_pos : ∀ᵐ x ∂μ, 0 < v x ∧ v x < ∞ := ae_pos_lt_top_multipleWeightProduct hp_pos hw.2.1
  have hQ_eq : multipleWeightExp q = P / s := by
    have hfun : q = fun j ↦ s⁻¹ * p j := funext fun j ↦ by dsimp [q]; ring
    rw [hfun, multipleWeightExp_const_mul, ← hP_def, inv_mul_eq_div]
  have hν_eq : μ.withDensity (multipleWeightProduct q u) = ν := withDensity_congr_ae hvu_ae
  have hv_Ap : IsMuckenhouptWeight μ ((m : ℝ) * P) v :=
    hw.product_isMuckenhouptWeight hp1 ⟨⟨0, NeZero.pos m⟩, hp ⟨0, NeZero.pos m⟩⟩
  have hD_ν := hv_Ap.isDoublingMeasureWith_withDensity hD hball hmP_gt
  set D_ν := (muckenhouptConst μ ((m : ℝ) * P) v).toNNReal *
    ((2 : ℝ≥0) ^ finrank ℝ E) ^ (3 * ((m : ℝ) * P))
  let M_s : ℝ≥0∞ := ENNReal.ofReal (s * (2 : ℝ) ^ s / (s - 1)) * (D_ν : ℝ≥0∞) ^ 6
  have hMs_fin : M_s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  let K_tot : ℝ≥0∞ := multipleMuckenhouptConst μ q u ^ s * M_s
  have hK_fin : K_tot ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs_pos.le hu.2.2.ne) hMs_fin
  let C : ℝ≥0 := (K_tot ^ (1 / P)).toNNReal + 1
  refine ⟨C, add_pos_of_nonneg_of_pos zero_le one_pos, fun f hf ↦ ?_⟩
  let g : Fin m → E → ℝ≥0∞ := fun j z ↦ ‖f j z‖ₑ ^ q j * u j z * (v z)⁻¹
  have hg_meas : ∀ j, AEMeasurable (g j) ν := fun j ↦
    ((((hf j).pow_const _).mul (hu.1 j)).mul hv_meas.inv).mono_ac
      (withDensity_absolutelyContinuous μ v)
  have hpt_P : ∀ x, multilinearMaximalFunction μ f x ^ P ≤
      multipleMuckenhouptConst μ q u ^ s *
        ∏ j : Fin m, (uncenteredMaximalFunction ν (g j) x ^ s) ^ (P / p j) := fun x ↦ by
    have hpt := multilinearMaximalFunction_le_prod_uncenteredMaximalFunction_withDensity
      hball hq_gt hu hf x
    have hrew : ∀ j, uncenteredMaximalFunction (μ.withDensity (multipleWeightProduct q u))
        (fun z ↦ ‖f j z‖ₑ ^ q j * u j z * (multipleWeightProduct q u z)⁻¹) x =
          uncenteredMaximalFunction ν (g j) x := fun j ↦ by
      rw [hν_eq]
      exact le_antisymm
        (uncenteredMaximalFunction_mono_ae <| (withDensity_absolutelyContinuous μ v).ae_le <|
          hvu_ae.mono fun z (hz : multipleWeightProduct q u z = v z) ↦ by
            simp only [eNorm_eq_self, g, hz]; exact le_rfl)
        (uncenteredMaximalFunction_mono_ae <| (withDensity_absolutelyContinuous μ v).ae_le <|
          hvu_ae.mono fun z (hz : multipleWeightProduct q u z = v z) ↦ by
            simp only [eNorm_eq_self, g, hz]; exact le_rfl)
    have hpt' := hpt.trans_eq
      (congrArg _ (Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ (1 / q j)) (hrew j)))
    refine (ENNReal.rpow_le_rpow hpt' hP_pos.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP_pos.le, ← ENNReal.rpow_mul, hQ_eq,
      show 1 / (P / s) * P = s by field_simp [hP_pos.ne', hs_pos.ne'],
      ← ENNReal.prod_rpow_of_nonneg hP_pos.le]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1
      dsimp [q]; field_simp [hs_pos.ne', (hp_pos j).ne']
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := ν) Finset.univ
    (fun j _ ↦ ((measurable_uncenteredMaximalFunction ν (g j)).pow_const s).aemeasurable)
    (sum_multipleWeightExp_div hp_pos) (fun j _ ↦ div_nonneg hP_pos.le (hp_pos j).le)
  have hgs_int : ∀ j : Fin m,
      ∫⁻ z, g j z ^ s ∂ν = ∫⁻ z, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j)) := fun j ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hv_meas
        (hv_pos.mono fun _ h ↦ h.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ (hw.1 j)
        ((hw.2.1 j).mono fun _ h ↦ h.2)]
    refine lintegral_congr_ae ((hw.2.1 j).and hv_pos |>.mono fun z ⟨_, ⟨hv0, hvt⟩⟩ ↦ ?_)
    dsimp [g, u]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      show q j * s = p j by dsimp [q]; exact div_mul_cancel₀ _ hs_pos.ne',
      one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one,
      show v z * (‖f j z‖ₑ ^ p j * (w j z * v z ^ ((1 - 1 / s) * s)) * v z ^ (-s)) =
        (v z * (v z ^ ((1 - 1 / s) * s) * v z ^ (-s))) * (w j z * ‖f j z‖ₑ ^ p j) by ring,
      ← ENNReal.rpow_add _ _ hv0.ne' hvt.ne,
      show (1 - 1 / s) * s + -s = -1 by field_simp [hs_pos.ne']; ring,
      ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hv0.ne' hvt.ne, one_mul]
  have hmax_s : ∀ j : Fin m,
      ∫⁻ x, uncenteredMaximalFunction ν (g j) x ^ s ∂ν ≤
        M_s * ∫⁻ z, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j)) := fun j ↦
    hgs_int j ▸ hD_ν.lintegral_rpow_uncenteredMaximalFunction_ennreal_le (hg_meas j) hs_gt
  have hMs_pos : M_s ≠ 0 := by
    have hD_pos : 0 < D_ν := by
      dsimp [D_ν]
      refine mul_pos (ENNReal.toNNReal_pos ?_ hv_Ap.2.2.ne) (by positivity)
      have hB0 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
      have hBtop : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
      have hpos1 : 0 < ⨍⁻ y in ball (0 : E) 1, v y ∂μ := by
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact ENNReal.div_pos (withDensity_ball_pos hv_meas (hv_pos.mono fun _ h ↦ h.1) hB0).ne'
          hBtop
      have hpos2 : 0 < (⨍⁻ y in ball (0 : E) 1, v y ^ (-(1 / ((m : ℝ) * P - 1))) ∂μ) ^
          ((m : ℝ) * P - 1) := by
        refine ENNReal.rpow_pos_of_nonneg ?_ (sub_pos.mpr hmP_gt).le
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact ENNReal.div_pos (withDensity_ball_pos (hv_meas.pow_const _)
          (hv_pos.mono fun _ ⟨h0, ht⟩ ↦ ENNReal.rpow_pos h0 ht.ne) hB0).ne' hBtop
      exact ((ENNReal.mul_pos hpos1.ne' hpos2.ne').trans_le
        (mul_rpow_setLAverage_le_muckenhouptConst μ ((m : ℝ) * P) v 0 one_pos)).ne'
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (div_pos (mul_pos hs_pos (Real.rpow_pos_of_pos two_pos s)) (sub_pos.mpr hs_gt))).ne'
      (pow_ne_zero 6 (ENNReal.coe_ne_zero.mpr hD_pos.ne'))).ne'
  have hK_le : K_tot ≤ (C : ℝ≥0∞) ^ P := by
    simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hP_pos.ne', ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow (show K_tot ^ (1 / P) ≤ (C : ℝ≥0∞) by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_fin)]; exact le_self_add) hP_pos.le
  calc ∫⁻ x, multilinearMaximalFunction μ f x ^ P ∂ν
    _ ≤ multipleMuckenhouptConst μ q u ^ s *
          ∫⁻ x, ∏ j : Fin m, (uncenteredMaximalFunction ν (g j) x ^ s) ^ (P / p j) ∂ν :=
        (lintegral_mono hpt_P).trans_eq
          (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs_pos.le hu.2.2.ne))
    _ ≤ multipleMuckenhouptConst μ q u ^ s *
          ∏ j : Fin m, (M_s * ∫⁻ z, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) :=
        mul_le_mul_right (hholder.trans (Finset.prod_le_prod fun j _ ↦
          ENNReal.rpow_le_rpow (hmax_s j) (div_nonneg hP_pos.le (hp_pos j).le))) _
    _ = K_tot * ∏ j : Fin m, (∫⁻ z, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) := by
        simp_rw [fun j ↦ ENNReal.mul_rpow_of_nonneg M_s
          (∫⁻ z, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) (div_nonneg hP_pos.le (hp_pos j).le)]
        rw [Finset.prod_mul_distrib, ennreal_prod_rpow_sum _ hMs_pos hMs_fin,
          sum_multipleWeightExp_div hp_pos, ENNReal.rpow_one]; dsimp only [K_tot]; ring
    _ ≤ (C : ℝ≥0∞) ^ P *
          ∏ j : Fin m, (∫⁻ z, ‖f j z‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j) :=
        mul_le_mul_left hK_le _

/-- **LOPTT weighted strong-type `(p₁, ..., pₘ) → P` inequality** (`eLpNorm` form): for `1 < p_j`
and `w ∈ A_{\vec{p}}(μ)` on a finite-dimensional real normed space with additive Haar measure `μ`,
there exists `C : ℝ≥0` (`0 < C`) such that
`eLpNorm (multilinearMaximalFunction μ f) (ofReal P) (μ.withDensity v_w) ≤
  C * ∏ j, eLpNorm (fun x ↦ ‖f j x‖ₑ) (ofReal (p j)) (μ.withDensity (w j))`. -/
theorem exists_eLpNorm_multilinearMaximalFunction_withDensity_le [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : Fin m → ℝ} (hp : ∀ j, 1 < p j)
    {w : Fin m → E → ℝ≥0∞} (hw : IsMultipleMuckenhouptWeight μ p w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : Fin m → E → F),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
        eLpNorm (multilinearMaximalFunction μ f) (ENNReal.ofReal (multipleWeightExp p))
            (μ.withDensity (multipleWeightProduct p w)) ≤
          (C : ℝ≥0∞) * ∏ j : Fin m,
            eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j)) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ zero_lt_one.trans (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_lintegral_rpow_multilinearMaximalFunction_withDensity_le (F := F) hp hw
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hP_pos).ne'
      ENNReal.ofReal_ne_top (measurable_multilinearMaximalFunction μ f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hP_pos.le]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow (hC f hf) (show 0 ≤ 1 / P by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP_pos.ne', ENNReal.rpow_one,
    prod_eLpNorm_withDensity_eq_rpow_prod_lintegral μ hp_pos w f hf]

/-- **Weighted strong-type `(p₁, ..., pₘ) → P` inequality for the `r`-multilinear maximal
operator $\mathbf{M}_r$** (`lintegral` form): for `0 < r`, `∀ j, r < p j`, and
`w ∈ A_{\vec{p}/r}(μ)`,
`∫⁻ x, multilinearMaximalFunctionR μ r f x ^ P ∂(μ.withDensity v_w) ≤
  C ^ P * ∏ j, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^ (P / p j)`. -/
theorem exists_lintegral_rpow_multilinearMaximalFunctionR_withDensity_le [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) {p : Fin m → ℝ}
    (hp : ∀ j, r < p j) {w : Fin m → E → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ (fun j ↦ p j / r) w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : Fin m → E → F),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
        ∫⁻ x, multilinearMaximalFunctionR μ r f x ^ multipleWeightExp p
            ∂(μ.withDensity (multipleWeightProduct p w)) ≤
          (C : ℝ≥0∞) ^ multipleWeightExp p *
            ∏ j : Fin m, (∫⁻ x, ‖f j x‖ₑ ^ p j ∂(μ.withDensity (w j))) ^
              (multipleWeightExp p / p j) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ hr.trans (hp j)
  set P := multipleWeightExp p with hP_def
  have hfun : (fun j ↦ p j / r) = fun j ↦ r⁻¹ * p j := funext fun j ↦ by ring
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_lintegral_rpow_multilinearMaximalFunction_withDensity_le (F := ℝ≥0∞)
      (fun j ↦ (one_lt_div hr).mpr (hp j)) hw
  refine ⟨C₀ ^ r⁻¹, NNReal.rpow_pos hC₀_pos, fun f hf ↦ ?_⟩
  have hbound := hC₀ (fun j x ↦ ‖f j x‖ₑ ^ r)
    (fun j ↦ by simpa only [eNorm_eq_self] using (hf j).pow_const r)
  rw [show multipleWeightExp (fun j ↦ p j / r) = P / r by
      rw [hfun, multipleWeightExp_const_mul, ← hP_def, inv_mul_eq_div],
    show multipleWeightProduct (fun j ↦ p j / r) w = multipleWeightProduct p w by
      rw [hfun, multipleWeightProduct_const_mul_exp (inv_ne_zero hr.ne')]] at hbound
  simp_rw [fun x ↦ show multilinearMaximalFunctionR μ r f x ^ P =
      multilinearMaximalFunction μ (fun j z ↦ ‖f j z‖ₑ ^ r) x ^ (P / r) by
        rw [multilinearMaximalFunctionR_eq_rpow, ← ENNReal.rpow_mul, one_div_mul_eq_div],
    show ((C₀ ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) ^ P = (C₀ : ℝ≥0∞) ^ (P / r) by
      rw [ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.mpr hr.le), ← ENNReal.rpow_mul, inv_mul_eq_div]]
  refine hbound.trans_eq (congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_))
  simp only [eNorm_eq_self]
  rw [div_div_div_cancel_right₀ hr.ne']
  congr 1; exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne']

/-- **Weighted strong-type `(p₁, ..., pₘ) → P` inequality for $\mathbf{M}_r$** (`eLpNorm` form):
for `0 < r`, `∀ j, r < p j`, and `w ∈ A_{\vec{p}/r}(μ)`,
`eLpNorm (multilinearMaximalFunctionR μ r f) (ofReal P) (μ.withDensity v_w) ≤
  C * ∏ j, eLpNorm (fun x ↦ ‖f j x‖ₑ) (ofReal (p j)) (μ.withDensity (w j))`. -/
theorem exists_eLpNorm_multilinearMaximalFunctionR_withDensity_le [NeZero m]
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) {p : Fin m → ℝ}
    (hp : ∀ j, r < p j) {w : Fin m → E → ℝ≥0∞}
    (hw : IsMultipleMuckenhouptWeight μ (fun j ↦ p j / r) w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : Fin m → E → F),
      (∀ j, AEMeasurable (fun x ↦ ‖f j x‖ₑ) μ) →
        eLpNorm (multilinearMaximalFunctionR μ r f) (ENNReal.ofReal (multipleWeightExp p))
            (μ.withDensity (multipleWeightProduct p w)) ≤
          (C : ℝ≥0∞) * ∏ j : Fin m,
            eLpNorm (fun x ↦ ‖f j x‖ₑ) (ENNReal.ofReal (p j)) (μ.withDensity (w j)) := by
  have hp_pos : ∀ j, 0 < p j := fun j ↦ hr.trans (hp j)
  set P := multipleWeightExp p
  have hP_pos : 0 < P := multipleWeightExp_pos hp_pos
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_lintegral_rpow_multilinearMaximalFunctionR_withDensity_le (F := F) hr hp hw
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hP_pos).ne'
      ENNReal.ofReal_ne_top (measurable_multilinearMaximalFunctionR μ r f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hP_pos.le]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow (hC f hf) (show 0 ≤ 1 / P by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP_pos.ne', ENNReal.rpow_one,
    prod_eLpNorm_withDensity_eq_rpow_prod_lintegral μ hp_pos w f hf]

end StrongTypeForward

end MeasureTheory

end
