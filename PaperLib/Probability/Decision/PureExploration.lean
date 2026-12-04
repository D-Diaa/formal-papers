module

public import PaperLib.Probability.Decision.BanditsWithKnapsacks.OnlineDynamics
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping

import PaperLib.Statistics.Sequential.InformationBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fixed-Confidence Pure Exploration: Binary KL Bounds and Causal Policies

This module develops measure-theoretic foundations and binary Kullback–Leibler divergence bounds
for fixed-confidence pure exploration in finite-armed stochastic multi-armed bandits over canonical
Mathlib types (`Fintype ι`, `MeasurableSpace E`, `Measure Ω`, `Filtration`, `IsStoppingTime`,
`WithTop ℕ`, and `InformationTheory.klDiv`):

1. **Binary KL divergence and Kaufmann–Cappé–Garivier bounds**: `ProbabilityTheory.binaryKL` on
   `ℝ × ℝ` with algebraic, monotonicity, and data-processing APIs (`ofReal_binaryKL_le_klDiv`),
   the sharp global inequality `Real.log (1 / (2.4 * δ)) ≤ binaryKL δ (1 - δ)` for all
   `δ ∈ (0, 1)` (`log_div_two_point_four_le_binaryKL`), and the exact small-`δ` asymptotic limit
   `binaryKL δ (1 - δ) / Real.log (1 / δ) → 1` (`tendsto_binaryKL_div_log`).
2. **Probability simplex, alternative sets, pure exploration policies, and `δ`-correctness**:
   nonemptiness, convexity, closedness, and compactness of `ProbabilityTheory.probSimplex`
   (imported from `PaperLib.Probability.Decision.BanditsWithKnapsacks.OnlineDynamics`),
   `pureExplAltSet`, causal measurable `PureExplorationPolicy`, deterministic and
   probabilistic traces (`peTrace`, `peHistory`, `pePullCount`, `peStopTime`, `peRecommend`,
   `peStoppedPullCount`), the natural bandit filtration `peFiltration`, stopping-time
   measurability, and `IsDeltaCorrect` / `IsDeltaSound`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Finset Topology

namespace ProbabilityTheory

/-! ### Section 1: Binary KL Divergence and Kaufmann–Cappé–Garivier Bounds -/

section BinaryKL

/-- Binary Kullback–Leibler divergence
`kl(p, q) = p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))` on `ℝ`, representing the KL
divergence between Bernoulli distributions of means `p ∈ [0, 1]` and `q ∈ (0, 1)` (using
`0 * Real.log 0 = 0` at `p = 0` and `p = 1`). -/
noncomputable def binaryKL (p q : ℝ) : ℝ :=
  InformationTheory.binaryKLDiv p q

/-- Function-level unfolding of `binaryKL`. -/
theorem binaryKL_def :
    binaryKL = fun p q ↦ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  funext p q
  exact InformationTheory.binaryKLDiv_def p q

/-- Pointwise formula for `binaryKL p q`. -/
theorem binaryKL_apply (p q : ℝ) :
    binaryKL p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) :=
  InformationTheory.binaryKLDiv_def p q

/-- Diagonal vanishing `binaryKL q q = 0`. -/
@[simp, grind =]
theorem binaryKL_self (q : ℝ) : binaryKL q q = 0 :=
  InformationTheory.binaryKLDiv_self q

/-- Complement symmetry `binaryKL (1 - p) (1 - q) = binaryKL p q`. -/
theorem binaryKL_symm (p q : ℝ) : binaryKL (1 - p) (1 - q) = binaryKL p q :=
  InformationTheory.binaryKLDiv_one_sub p q

/-- Value of `binaryKL` at `p = 0`. -/
@[simp, grind =]
theorem binaryKL_zero_left (q : ℝ) : binaryKL 0 q = -Real.log (1 - q) :=
  InformationTheory.binaryKLDiv_zero_left q

/-- Value of `binaryKL` at `p = 1`. -/
@[simp, grind =]
theorem binaryKL_one_left (q : ℝ) : binaryKL 1 q = -Real.log q :=
  InformationTheory.binaryKLDiv_one_left q

/-- Nonnegativity of `binaryKL p q` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem binaryKL_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ binaryKL p q :=
  InformationTheory.binaryKLDiv_nonneg hp hq

/-- Zero characterization of `binaryKL p q` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem binaryKL_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    binaryKL p q = 0 ↔ p = q :=
  InformationTheory.binaryKLDiv_eq_zero_iff hp hq

/-- Strict positivity characterization of `binaryKL p q` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem binaryKL_pos_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 < binaryKL p q ↔ p ≠ q :=
  InformationTheory.binaryKLDiv_pos_iff hp hq

/-- Symmetric form `binaryKL δ (1 - δ) = (1 - 2 * δ) * Real.log ((1 - δ) / δ)` for
`δ ∈ (0, 1)`. -/
theorem binaryKL_one_sub_self {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    binaryKL δ (1 - δ) = (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [binaryKL_apply, sub_sub_cancel, Real.log_div hδ0.ne' h1.ne', Real.log_div h1.ne' hδ0.ne']
  ring

private lemma binaryKL_mono_left_Ioo {p₁ p₂ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : q ≤ p₁) (hp : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    binaryKL p₁ q ≤ binaryKL p₂ q := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact le_rfl
  have hderiv : ∀ x ∈ Set.Ioo p₁ p₂,
      HasDerivAt (fun t ↦ binaryKL t q) (Real.log (x / q) - Real.log ((1 - x) / (1 - q))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hq0 (hqp.trans hx.1.le)
    have hx1 : 0 < 1 - x := sub_pos.mpr (hx.2.trans hp₂)
    have hq1' : 0 < 1 - q := sub_pos.mpr hq1
    have h1 : HasDerivAt (fun t ↦ t * Real.log (t / q)) (1 * Real.log (x / q) + x * (x⁻¹)) x := by
      have hlog' : HasDerivAt (fun t ↦ Real.log (t / q)) x⁻¹ x := by
        have hd := (Real.hasDerivAt_log (div_pos hx0 hq0).ne').comp x
          ((hasDerivAt_id x).div_const q)
        change HasDerivAt (fun t ↦ Real.log (t / q)) _ x at hd
        convert hd using 1
        field_simp [hx0.ne', hq0.ne']
      exact (hasDerivAt_id x).mul hlog'
    have h2 : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (1 - q)))
        ((-1) * Real.log ((1 - x) / (1 - q)) + (1 - x) * (-(1 - x)⁻¹)) x := by
      have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      have hlog' : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - q))) (-(1 - x)⁻¹) x := by
        have hd := (Real.hasDerivAt_log (div_pos hx1 hq1').ne').comp x (hsub.div_const (1 - q))
        change HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - q))) _ x at hd
        convert hd using 1
        field_simp [hx1.ne', hq1'.ne']
      exact hsub.mul hlog'
    have hsum := h1.fun_add h2
    have hfun : (fun t ↦ t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q))) =
        fun t ↦ binaryKL t q := funext fun t ↦ (binaryKL_apply t q).symm
    rw [hfun] at hsum
    convert hsum using 1
    field_simp [hx0.ne', hx1.ne']
    ring
  have hcont : ContinuousOn (fun t ↦ binaryKL t q) (Set.Icc p₁ p₂) := by
    have hsub : Set.Icc p₁ p₂ ⊆ Set.univ := Set.subset_univ _
    exact (InformationTheory.continuousOn_binaryKLDiv_prod.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨trivial, hq0, hq1⟩)).mono hsub
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ binaryKL t q) _ hlt hcont hderiv
  have hdiff : 0 ≤ binaryKL p₂ q - binaryKL p₁ q := by
    have hc_pos : 0 < c := lt_of_lt_of_le hq0 (hqp.trans hc.1.le)
    have hc1 : 0 < 1 - c := sub_pos.mpr (hc.2.trans hp₂)
    have hq1' : 0 < 1 - q := sub_pos.mpr hq1
    have hle : (1 - c) / (1 - q) ≤ c / q := by
      rw [div_le_div_iff₀ hq1' hq0]
      have hqc : q ≤ c := hqp.trans hc.1.le
      nlinarith
    have hlog_nn : 0 ≤ Real.log (c / q) - Real.log ((1 - c) / (1 - q)) :=
      sub_nonneg.mpr (Real.log_le_log (div_pos hc1 hq1') hle)
    have hpos : 0 < p₂ - p₁ := sub_pos.mpr hlt
    have := mul_nonneg hlog_nn hpos.le
    rwa [hslope, div_mul_cancel₀ _ hpos.ne'] at this
  linarith

/-- Monotonicity of `p ↦ binaryKL p q` on `[q, 1]` for `q ∈ (0, 1)`. -/
theorem binaryKL_mono_left {p₁ p₂ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : q ≤ p₁) (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    binaryKL p₁ q ≤ binaryKL p₂ q := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂_lt
  · rcases eq_or_lt_of_le hp with rfl | hlt
    · exact le_rfl
    have hcont : ContinuousWithinAt (fun t ↦ binaryKL t q) (Set.Iio 1) 1 :=
      (InformationTheory.continuousOn_binaryKLDiv_prod.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ ↦ ⟨trivial, hq0, hq1⟩)).continuousAt Filter.univ_mem |>.continuousWithinAt
    have hmem : Set.Ioo p₁ 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Ioo_mem_nhdsLT hlt
    exact ge_of_tendsto hcont (Filter.mem_of_superset hmem fun t ht ↦
      binaryKL_mono_left_Ioo hq0 hq1 hqp ht.1.le ht.2)
  · exact binaryKL_mono_left_Ioo hq0 hq1 hqp hp hp₂_lt

/-- Antitonicity of `q ↦ binaryKL p q` on `(0, p] ∩ (0, 1)`. -/
theorem binaryKL_anti_right {p q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂p : q₂ ≤ p) (hq₂ : q₂ < 1) :
    binaryKL p q₂ ≤ binaryKL p q₁ := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact le_rfl
  have hderiv : ∀ x ∈ Set.Ioo q₁ q₂,
      HasDerivAt (fun t ↦ binaryKL p t) ((x - p) / (x * (1 - x))) x := by
    intro x hx
    have hx0 : 0 < x := hq₁.trans hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr (hx.2.trans hq₂)
    have h1 : HasDerivAt (fun t ↦ p * Real.log (p / t)) (-p / x) x := by
      by_cases hp0 : p = 0
      · simp only [hp0, zero_mul, neg_zero, zero_div]
        exact hasDerivAt_const x 0
      · have hinv : HasDerivAt (fun t ↦ p / t) (-p / x ^ 2) x := by
          simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hx0.ne').const_mul p
        have hlog := (Real.hasDerivAt_log (div_ne_zero hp0 hx0.ne')).comp x hinv
        have hmul := hlog.const_mul p
        change HasDerivAt (fun t ↦ p * Real.log (p / t)) _ x at hmul
        convert hmul using 1
        field_simp [hp0, hx0.ne']
    have h2 : HasDerivAt (fun t ↦ (1 - p) * Real.log ((1 - p) / (1 - t)))
        ((1 - p) / (1 - x)) x := by
      by_cases hp1' : 1 - p = 0
      · simp only [hp1', zero_mul, zero_div]
        exact hasDerivAt_const x 0
      · have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
        have hdiv : HasDerivAt (fun t ↦ (1 - p) / (1 - t)) ((1 - p) / (1 - x) ^ 2) x := by
          convert (hasDerivAt_const x (1 - p)).div hsub hx1.ne' using 1
          ring
        have hlog := (Real.hasDerivAt_log (div_ne_zero hp1' hx1.ne')).comp x hdiv
        have hmul := hlog.const_mul (1 - p)
        change HasDerivAt (fun t ↦ (1 - p) * Real.log ((1 - p) / (1 - t))) _ x at hmul
        convert hmul using 1
        field_simp [hp1', hx1.ne']
    have hsum := h1.fun_add h2
    have hfun : (fun t ↦ p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t))) =
        fun t ↦ binaryKL p t := funext fun t ↦ (binaryKL_apply p t).symm
    rw [hfun] at hsum
    convert hsum using 1
    field_simp [hx0.ne', hx1.ne']
    ring
  have hcont : ContinuousOn (fun t ↦ binaryKL p t) (Set.Icc q₁ q₂) :=
    (InformationTheory.continuousOn_binaryKLDiv_right p).mono fun x hx ↦
      ⟨hq₁.trans_le hx.1, hx.2.trans_lt hq₂⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ binaryKL p t) _ hlt hcont hderiv
  have hc0 : 0 < c := hq₁.trans hc.1
  have hc1 : 0 < 1 - c := sub_pos.mpr (hc.2.trans hq₂)
  have hcp : c - p ≤ 0 := sub_nonpos.mpr (hc.2.le.trans hq₂p)
  have hle0 : (c - p) / (c * (1 - c)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcp (mul_pos hc0 hc1).le
  have hpos : 0 < q₂ - q₁ := sub_pos.mpr hlt
  have hprod : binaryKL p q₂ - binaryKL p q₁ ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hle0 hpos.le
    rwa [hslope, div_mul_cancel₀ _ hpos.ne'] at this
  linarith

/-- Comparison of `binaryKL δ (1 - δ)` with `binaryKL p q` when `p ≥ 1 - δ` and `0 < q ≤ δ`
for `δ ∈ (0, 1 / 2)`. -/
theorem binaryKL_le_of_le_of_ge {δ p q : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hp1 : 1 - δ ≤ p) (hp2 : p ≤ 1) (hq0 : 0 < q) (hqδ : q ≤ δ) :
    binaryKL δ (1 - δ) ≤ binaryKL p q := by
  have hδ1 : δ < 1 := by linarith
  calc binaryKL δ (1 - δ)
      = binaryKL (1 - δ) δ := by
        simpa [sub_sub_cancel] using (binaryKL_symm δ (1 - δ)).symm
    _ ≤ binaryKL p δ := binaryKL_mono_left hδ0 hδ1 (by linarith) hp1 hp2
    _ ≤ binaryKL p q := binaryKL_anti_right hq0 hqδ (by linarith) hδ1

private lemma kcg_aux_deriv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HasDerivAt (fun t ↦ (1 - 2 * t) * Real.log (1 - t) + 2 * t * Real.log t + Real.log (12 / 5))
      (2 * Real.log (δ / (1 - δ)) + (1 - δ)⁻¹) δ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1 : HasDerivAt (fun t ↦ (1 - 2 * t) * Real.log (1 - t))
      ((-2) * Real.log (1 - δ) + (1 - 2 * δ) * (-(1 - δ)⁻¹)) δ := by
    have ha : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) δ := by
      simpa using ((hasDerivAt_id δ).const_mul 2).const_sub (1 : ℝ)
    have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) δ := (hasDerivAt_id δ).const_sub (1 : ℝ)
    have hb : HasDerivAt (fun t ↦ Real.log (1 - t)) (-(1 - δ)⁻¹) δ := by
      have hd := (Real.hasDerivAt_log h1δ.ne').comp δ hsub
      change HasDerivAt (fun t ↦ Real.log (1 - t)) _ δ at hd
      convert hd using 1
      ring
    exact ha.mul hb
  have h2 : HasDerivAt (fun t ↦ 2 * t * Real.log t) (2 * Real.log δ + 2 * δ * δ⁻¹) δ := by
    have ha : HasDerivAt (fun t ↦ 2 * t) 2 δ := by
      simpa using (hasDerivAt_id δ).const_mul 2
    exact ha.mul (Real.hasDerivAt_log hδ0.ne')
  have hsum := (h1.fun_add h2).fun_add (hasDerivAt_const δ (Real.log (12 / 5)))
  convert hsum using 1
  rw [Real.log_div hδ0.ne' h1δ.ne']
  field_simp [hδ0.ne', h1δ.ne']
  ring

private lemma kcg_aux_deriv_strictMono :
    StrictMonoOn (fun t : ℝ ↦ 2 * Real.log (t / (1 - t)) + (1 - t)⁻¹) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  have hrat : a / (1 - a) < b / (1 - b) := by
    rw [div_lt_div_iff₀ ha1 hb1]
    nlinarith
  have hlog : Real.log (a / (1 - a)) < Real.log (b / (1 - b)) :=
    Real.log_lt_log (div_pos ha.1 ha1) hrat
  have hinv : (1 - a)⁻¹ < (1 - b)⁻¹ := (inv_lt_inv₀ ha1 hb1).mpr (by linarith)
  linarith

/-- **Kaufmann–Cappé–Garivier binary KL lower bound**: for every `δ ∈ (0, 1)`,
`Real.log (1 / (2.4 * δ)) ≤ binaryKL δ (1 - δ)`. -/
theorem log_div_two_point_four_le_binaryKL {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1 / (2.4 * δ)) ≤ binaryKL δ (1 - δ) := by
  let f : ℝ → ℝ := fun t ↦
    (1 - 2 * t) * Real.log (1 - t) + 2 * t * Real.log t + Real.log (12 / 5)
  let f' : ℝ → ℝ := fun t ↦ 2 * Real.log (t / (1 - t)) + (1 - t)⁻¹
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hdiff_eq : binaryKL δ (1 - δ) - Real.log (1 / (2.4 * δ)) = f δ := by
    rw [binaryKL_one_sub_self hδ0 hδ1, Real.log_div h1δ.ne' hδ0.ne']
    have h24 : (2.4 : ℝ) = 12 / 5 := by norm_num
    rw [h24, one_div, Real.log_inv, Real.log_mul (by norm_num) hδ0.ne']
    dsimp only [f]
    ring
  suffices hf_nn : 0 ≤ f δ by linarith
  have hf_cont : ContinuousOn f (Set.Ioo 0 1) := by
    have hlog1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Set.Ioo 0 1) :=
      ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        fun t ht ↦ (sub_pos.mpr ht.2).ne'
    have hlog2 : ContinuousOn (fun t : ℝ ↦ Real.log t) (Set.Ioo 0 1) :=
      ContinuousOn.log continuousOn_id fun t ht ↦ ht.1.ne'
    exact ((((continuousOn_const (c := (1 : ℝ))).sub
      ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id)).mul hlog1).add
      (((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id).mul hlog2)).add continuousOn_const
  have hf_third : (1 / 128 : ℝ) ≤ f (1 / 3) := by
    have hval : f (1 / 3) = (1 / 3 : ℝ) * Real.log (128 / 125) := by
      dsimp only [f]
      have h1 : (1 - 2 * (1 / 3 : ℝ)) = 1 / 3 := by norm_num
      have h2 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
      rw [h1, h2]
      have hlog : Real.log (128 / 125 : ℝ) =
          Real.log (2 / 3) + 2 * Real.log (1 / 3) + 3 * Real.log (12 / 5) := by
        have heq : (128 / 125 : ℝ) = (2 / 3) * (1 / 3) ^ 2 * (12 / 5) ^ 3 := by norm_num
        rw [heq, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [hlog]
      ring
    rw [hval]
    have hlog_ge : (3 / 128 : ℝ) ≤ Real.log (128 / 125) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
      linarith [show (1 : ℝ) - (128 / 125 : ℝ)⁻¹ = 3 / 128 by norm_num]
    linarith
  have hf_three_tenths : 0 ≤ f (3 / 10) := by
    have hval : 5 * f (3 / 10) = Real.log (329204736 / 312500000) := by
      dsimp only [f]
      have h1 : (1 - 2 * (3 / 10 : ℝ)) = 2 / 5 := by norm_num
      have h2 : (1 - (3 / 10 : ℝ)) = 7 / 10 := by norm_num
      have h3 : (2 * (3 / 10 : ℝ)) = 3 / 5 := by norm_num
      rw [h1, h2, h3]
      have heq : (329204736 / 312500000 : ℝ) = (7 / 10) ^ 2 * (3 / 10) ^ 3 * (12 / 5) ^ 5 := by
        norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hpos : 0 ≤ Real.log (329204736 / 312500000 : ℝ) :=
      Real.log_nonneg (by norm_num)
    linarith
  have hf'_third : f' (1 / 3) = 3 / 2 - 2 * Real.log 2 := by
    dsimp only [f']
    have h1 : (1 / 3 : ℝ) / (1 - 1 / 3) = (2 : ℝ)⁻¹ := by norm_num
    have h2 : (1 - (1 / 3 : ℝ))⁻¹ = 3 / 2 := by norm_num
    rw [h1, h2, Real.log_inv]
    ring
  have hf'_third_pos : 0 < f' (1 / 3) := by
    rw [hf'_third]
    linarith [Real.log_two_lt_d9]
  have hf'_three_tenths_neg : f' (3 / 10) < 0 := by
    dsimp only [f']
    have h1 : (3 / 10 : ℝ) / (1 - 3 / 10) = (7 / 3 : ℝ)⁻¹ := by norm_num
    have h2 : (1 - (3 / 10 : ℝ))⁻¹ = 10 / 7 := by norm_num
    rw [h1, h2, Real.log_inv]
    have hexp_le : Real.exp (5 / 21 : ℝ) ≤ 21 / 16 := by
      have h := Real.add_one_le_exp (-(5 / 21 : ℝ))
      have h16 : -(5 / 21 : ℝ) + 1 = 16 / 21 := by norm_num
      rw [h16, Real.exp_neg] at h
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (5 / 21 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos (5 / 21 : ℝ)).ne'] at hmul
      linarith
    have hexp3 : Real.exp (5 / 7 : ℝ) < 7 / 3 := by
      have h3 : (5 / 7 : ℝ) = (3 : ℕ) * (5 / 21 : ℝ) := by norm_num
      rw [h3, Real.exp_nat_mul]
      calc (Real.exp (5 / 21 : ℝ)) ^ 3
          ≤ (21 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 3
        _ < 7 / 3 := by norm_num
    have hlog : (5 / 7 : ℝ) < Real.log (7 / 3) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact hexp3
    linarith
  by_cases hle1 : δ ≤ 3 / 10
  · rcases eq_or_lt_of_le hle1 with rfl | hlt
    · exact hf_three_tenths
    have hsub : Set.Icc δ (3 / 10) ⊆ Set.Ioo 0 1 := fun x hx ↦
      ⟨hδ0.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hf_cont.mono hsub)
      (fun x hx ↦ kcg_aux_deriv (hδ0.trans hx.1) (hx.2.trans (by norm_num)))
    have hfc_neg : f' c < 0 :=
      (kcg_aux_deriv_strictMono ⟨hδ0.trans hc.1, hc.2.trans (by norm_num)⟩
        ⟨by norm_num, by norm_num⟩ hc.2).trans hf'_three_tenths_neg
    have hpos : 0 < (3 / 10 : ℝ) - δ := sub_pos.mpr hlt
    have hdiff_neg : f (3 / 10) - f δ < 0 := by
      have := mul_neg_of_neg_of_pos hfc_neg hpos
      rwa [hslope, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  · push Not at hle1
    by_cases hle2 : 1 / 3 ≤ δ
    · rcases eq_or_lt_of_le hle2 with rfl | hlt
      · linarith
      have hsub : Set.Icc (1 / 3) δ ⊆ Set.Ioo 0 1 := fun x hx ↦
        ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt hδ1⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hf_cont.mono hsub)
        (fun x hx ↦ kcg_aux_deriv ((by norm_num : (0 : ℝ) < 1 / 3).trans hx.1) (hx.2.trans hδ1))
      have hfc_pos : 0 < f' c :=
        hf'_third_pos.trans (kcg_aux_deriv_strictMono ⟨by norm_num, by norm_num⟩
          ⟨(by norm_num : (0 : ℝ) < 1 / 3).trans hc.1, hc.2.trans hδ1⟩ hc.1)
      have hpos : 0 < δ - 1 / 3 := sub_pos.mpr hlt
      have hdiff_pos : 0 < f δ - f (1 / 3) := by
        have := mul_pos hfc_pos hpos
        rwa [hslope, div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    · push Not at hle2
      have hsub : Set.Icc δ (1 / 3) ⊆ Set.Ioo 0 1 := fun x hx ↦
        ⟨hδ0.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hle2 (hf_cont.mono hsub)
        (fun x hx ↦ kcg_aux_deriv (hδ0.trans hx.1) (hx.2.trans (by norm_num)))
      have hfc_le : f' c ≤ f' (1 / 3) :=
        (kcg_aux_deriv_strictMono ⟨hδ0.trans hc.1, hc.2.trans (by norm_num)⟩
          ⟨by norm_num, by norm_num⟩ hc.2).le
      have hpos : 0 < (1 / 3 : ℝ) - δ := sub_pos.mpr hle2
      have hle30 : (1 / 3 : ℝ) - δ ≤ 1 / 30 := by linarith
      have hdiff_le : f (1 / 3) - f δ ≤ f' (1 / 3) * (1 / 30) := by
        calc f (1 / 3) - f δ
            = f' c * (1 / 3 - δ) := by rw [hslope, div_mul_cancel₀ _ hpos.ne']
          _ ≤ f' (1 / 3) * (1 / 3 - δ) := mul_le_mul_of_nonneg_right hfc_le hpos.le
          _ ≤ f' (1 / 3) * (1 / 30) := mul_le_mul_of_nonneg_left hle30 hf'_third_pos.le
      have hupper : f' (1 / 3) * (1 / 30) < 1 / 128 := by
        rw [hf'_third]
        linarith [Real.log_two_gt_d9]
      linarith

/-- Exact small-`δ` asymptotic limit of `binaryKL δ (1 - δ) / Real.log (1 / δ)` as `δ → 0⁺`. -/
theorem tendsto_binaryKL_div_log :
    Tendsto (fun δ : ℝ ↦ binaryKL δ (1 - δ) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have h1_sub : Tendsto (fun δ : ℝ ↦ 1 - 2 * δ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hid : Tendsto (fun δ : ℝ ↦ δ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)
  have hlog_sub : Tendsto (fun δ : ℝ ↦ Real.log (1 - δ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ Real.log (1 - δ)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        ((continuous_const.sub continuous_id).continuousAt)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_inv : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun δ : ℝ ↦ 1 / δ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have hdiv : Tendsto (fun δ : ℝ ↦ Real.log (1 - δ) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have := hlog_sub.mul (tendsto_inv_atTop_zero.comp hlog_inv)
    simpa [div_eq_mul_inv] using this
  have hprod : Tendsto (fun δ : ℝ ↦ (1 - 2 * δ) * (Real.log (1 - δ) / Real.log (1 / δ) + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa using h1_sub.mul (hdiv.add tendsto_const_nhds)
  refine hprod.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  rw [binaryKL_one_sub_self hδ0 hδ1, Real.log_div h1δ.ne' hδ0.ne',
    one_div, Real.log_inv]
  have hne : Real.log δ ≠ 0 := by
    have hneg : -Real.log δ ≠ 0 := by
      rw [← Real.log_inv, ← one_div]
      exact hlog_pos.ne'
    exact neg_ne_zero.mp hneg
  field_simp [hne]
  ring

/-- **Bernoulli data-processing inequality (`ℝ≥0∞` form)**: for probability measures `P, Q` and a
measurable event `E` with `0 < Q.real E < 1`,
`ENNReal.ofReal (binaryKL (P.real E) (Q.real E)) ≤ InformationTheory.klDiv P Q`. -/
theorem ofReal_binaryKL_le_klDiv {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set Ω}
    (hE : MeasurableSet E) (hQ0 : 0 < Q.real E) (hQ1 : Q.real E < 1) :
    ENNReal.ofReal (binaryKL (P.real E) (Q.real E)) ≤ InformationTheory.klDiv P Q :=
  InformationTheory.ofReal_binaryKLDiv_measureReal_le_klDiv hE ⟨hQ0, hQ1⟩

/-- **Bernoulli data-processing inequality (`ℝ` form)**: for probability measures `P, Q` with
finite KL divergence and a measurable event `E` with `0 < Q.real E < 1`,
`binaryKL (P.real E) (Q.real E) ≤ (InformationTheory.klDiv P Q).toReal`. -/
theorem binaryKL_le_toReal_klDiv {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set Ω}
    (hE : MeasurableSet E) (hQ0 : 0 < Q.real E) (hQ1 : Q.real E < 1)
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    binaryKL (P.real E) (Q.real E) ≤ (InformationTheory.klDiv P Q).toReal :=
  InformationTheory.binaryKLDiv_measureReal_le_toReal_klDiv hE ⟨hQ0, hQ1⟩ hfin

end BinaryKL

/-! ### Section 2: Probability Simplex, Alternative Sets, Pure Exploration Policies & Correctness -/

section SimplexAndAltSet

/-- Nonemptiness of `probSimplex ι` when `ι` is nonempty. -/
theorem nonempty_probSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    (probSimplex ι).Nonempty := by
  refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹,
    mem_probSimplex_iff.2 ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Convexity of `probSimplex ι`. -/
theorem convex_probSimplex (ι : Type*) [Fintype ι] : Convex ℝ (probSimplex ι) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_probSimplex_iff] at hw₁ hw₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one, hab]

/-- Closedness of `probSimplex ι`. -/
theorem isClosed_probSimplex (ι : Type*) [Fintype ι] : IsClosed (probSimplex ι) := by
  rw [probSimplex_def]
  have h1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun i : ι ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {w : ι → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- Compactness of `probSimplex ι`. -/
theorem isCompact_probSimplex (ι : Type*) [Fintype ι] : IsCompact (probSimplex ι) := by
  have hsub : probSimplex ι ⊆ Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    intro w hw i _
    have hw' := mem_probSimplex_iff.1 hw
    refine ⟨hw'.1 i, ?_⟩
    have hle : w i ≤ ∑ j : ι, w j :=
      Finset.single_le_sum (fun j _ ↦ hw'.1 j) (Finset.mem_univ i)
    linarith [hw'.2]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_probSimplex ι) hsub

/-- The alternative parameter set `Alt(a) = {θ' | a ∉ correct θ'}` for a fixed answer `a : A`. -/
def pureExplAltSet {Θ A : Type*} (correct : Θ → Set A) (a : A) : Set Θ :=
  {θ' | a ∉ correct θ'}

/-- Definitional unfolding of `pureExplAltSet`. -/
theorem pureExplAltSet_def {Θ A : Type*} (correct : Θ → Set A) (a : A) :
    pureExplAltSet correct a = {θ' | a ∉ correct θ'} := by rfl

/-- Membership characterization for `pureExplAltSet`. -/
@[simp]
theorem mem_pureExplAltSet_iff {Θ A : Type*} {correct : Θ → Set A} {a : A} {θ' : Θ} :
    θ' ∈ pureExplAltSet correct a ↔ a ∉ correct θ' := by exact Iff.rfl

end SimplexAndAltSet

section PureExplorationPolicies

/-- A causal deterministic fixed-confidence pure exploration policy on arm set `ι`, reward space
`E`, and answer space `A`, consisting of a sampling rule, a Boolean stopping rule, and a
recommendation rule depending at each round `t` on the history of length `t`. -/
structure PureExplorationPolicy (ι E A : Type*) where
  /-- Arm chosen at round `t` given the history of the first `t` `(arm, reward)` observations. -/
  sampleRule : (t : ℕ) → (Fin t → ι × E) → ι
  /-- Stopping indicator at round `t`: `true` signals termination at time `t`. -/
  stopRule : (t : ℕ) → (Fin t → ι × E) → Bool
  /-- Recommended answer at round `t` given the history of length `t`. -/
  recommendRule : (t : ℕ) → (Fin t → ι × E) → A

/-- Measurability of a `PureExplorationPolicy`: its sampling, stopping, and recommendation rules
are measurable at every round `t : ℕ`. -/
@[expose] def PureExplorationPolicy.IsMeasurable {ι E A : Type*} [MeasurableSpace ι]
    [MeasurableSpace E] [MeasurableSpace A] (π : PureExplorationPolicy ι E A) : Prop :=
  (∀ t, Measurable (π.sampleRule t)) ∧
  (∀ t, Measurable (π.stopRule t)) ∧
  (∀ t, Measurable (π.recommendRule t))

/-- Definitional unfolding of `PureExplorationPolicy.IsMeasurable`. -/
theorem PureExplorationPolicy.isMeasurable_def {ι E A : Type*} [MeasurableSpace ι]
    [MeasurableSpace E] [MeasurableSpace A] (π : PureExplorationPolicy ι E A) :
    π.IsMeasurable =
      ((∀ t, Measurable (π.sampleRule t)) ∧
       (∀ t, Measurable (π.stopRule t)) ∧
       (∀ t, Measurable (π.recommendRule t))) := by rfl

/-- Equivalence characterization of `PureExplorationPolicy.IsMeasurable`. -/
theorem PureExplorationPolicy.isMeasurable_iff {ι E A : Type*} [MeasurableSpace ι]
    [MeasurableSpace E] [MeasurableSpace A] {π : PureExplorationPolicy ι E A} :
    π.IsMeasurable ↔
      (∀ t, Measurable (π.sampleRule t)) ∧
      (∀ t, Measurable (π.stopRule t)) ∧
      (∀ t, Measurable (π.recommendRule t)) := by exact Iff.rfl

/-- Number of occurrences of arm `i` in an explicit finite history `h : Fin t → ι × E`. -/
def peHistCount {ι E : Type*} [DecidableEq ι] {t : ℕ} (h : Fin t → ι × E) (i : ι) : ℕ :=
  #{s : Fin t | (h s).1 = i}

/-- Definitional unfolding of `peHistCount`. -/
theorem peHistCount_def {ι E : Type*} [DecidableEq ι] {t : ℕ} (h : Fin t → ι × E) (i : ι) :
    peHistCount h i = #{s : Fin t | (h s).1 = i} := by rfl

/-- Deterministic interaction trace of length `t` generated by a pure exploration policy `π` on a
reward tape `x : ι → ℕ → E`, where `x i k` is the `(k + 1)`-th reward of arm `i`. -/
@[expose] def peTrace {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) : (t : ℕ) → Fin t → ι × E
  | 0 => Fin.elim0
  | t + 1 =>
    let h := peTrace π x t
    let a := π.sampleRule t h
    let c := peHistCount h a
    Fin.snoc h (a, x a c)

/-- Arm selected by `π` on reward tape `x` at step `t`. -/
def peTraceArm {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) : ι :=
  π.sampleRule t (peTrace π x t)

/-- Pull count of arm `i` prior to step `t` along `peTrace π x t`. -/
def peTraceCount {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) (i : ι) : ℕ :=
  peHistCount (peTrace π x t) i

/-- Reward obtained at step `t` along `peTrace π x t`. -/
def peTraceReward {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) : E :=
  x (peTraceArm π x t) (peTraceCount π x t (peTraceArm π x t))

/-- Stopping time of `π` on reward tape `x`, taking values in `ℕ∞` (`⊤` if `stopRule` is never
`true`). -/
noncomputable def peTraceStopTime {ι E A : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (x : ι → ℕ → E) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : π.stopRule t (peTrace π x t) = true), (t : ℕ∞)

/-- Recommended answer of `π` on reward tape `x` at `peTraceStopTime π x` (evaluating at `t = 0`
if `peTraceStopTime π x = ⊤`). -/
noncomputable def peTraceRecommend {ι E A : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (x : ι → ℕ → E) : A :=
  π.recommendRule (peTraceStopTime π x).toNat (peTrace π x (peTraceStopTime π x).toNat)

/-- Definitional unfolding of `peTraceArm`. -/
theorem peTraceArm_def {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) : peTraceArm π x t = π.sampleRule t (peTrace π x t) := by rfl

/-- Definitional unfolding of `peTraceCount`. -/
theorem peTraceCount_def {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) (i : ι) :
    peTraceCount π x t i = #{s : Fin t | (peTrace π x t s).1 = i} := by rfl

/-- Definitional unfolding of `peTraceReward`. -/
theorem peTraceReward_def {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) :
    peTraceReward π x t = x (peTraceArm π x t) (peTraceCount π x t (peTraceArm π x t)) := by rfl

/-- Definitional unfolding of `peTraceStopTime`. -/
theorem peTraceStopTime_def {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) :
    peTraceStopTime π x = ⨅ (t : ℕ) (_ : π.stopRule t (peTrace π x t) = true), (t : ℕ∞) := by rfl

/-- Definitional unfolding of `peTraceRecommend`. -/
theorem peTraceRecommend_def {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) :
    peTraceRecommend π x =
      π.recommendRule (peTraceStopTime π x).toNat (peTrace π x (peTraceStopTime π x).toNat) := by
  rfl

/-- Base case `peTrace π x 0 = Fin.elim0`. -/
@[simp]
theorem peTrace_zero {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) : peTrace π x 0 = Fin.elim0 := by rfl

/-- Recursive step of `peTrace`. -/
theorem peTrace_succ {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) :
    peTrace π x (t + 1) = Fin.snoc (peTrace π x t) (peTraceArm π x t, peTraceReward π x t) := by
  rfl

/-- Prefix preservation along `peTrace`. -/
@[simp]
theorem peTrace_castSucc {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) (s : Fin t) :
    peTrace π x (t + 1) s.castSucc = peTrace π x t s := by
  rw [peTrace_succ, Fin.snoc_castSucc]

/-- Final entry of `peTrace π x (t + 1)`. -/
@[simp]
theorem peTrace_last {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) :
    peTrace π x (t + 1) (Fin.last t) = (peTraceArm π x t, peTraceReward π x t) := by
  rw [peTrace_succ, Fin.snoc_last]

/-- Pull counts vanish at time `0`. -/
@[simp]
theorem peTraceCount_zero {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (i : ι) : peTraceCount π x 0 i = 0 := by
  simp [peTraceCount_def]

/-- One-step pull-count update. -/
theorem peTraceCount_succ {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) (i : ι) :
    peTraceCount π x (t + 1) i =
      peTraceCount π x t i + if peTraceArm π x t = i then 1 else 0 := by
  simp only [peTraceCount_def, Finset.card_filter, Fin.sum_univ_castSucc, peTrace_castSucc,
    peTrace_last]

/-- Total pull counts across all arms equal `t`. -/
theorem sum_peTraceCount {ι E A : Type*} [Fintype ι] [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (x : ι → ℕ → E) (t : ℕ) :
    ∑ i : ι, peTraceCount π x t i = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [peTraceCount_succ]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp

/-- Each arm is pulled at most `t` times before step `t`. -/
theorem peTraceCount_le {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (t : ℕ) (i : ι) : peTraceCount π x t i ≤ t := by
  simpa [peTraceCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun s ↦ (peTrace π x t s).1 = i)

/-- Pull counts are nondecreasing in time `t`. -/
theorem peTraceCount_mono {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (i : ι) : Monotone (fun t ↦ peTraceCount π x t i) :=
  monotone_nat_of_le_succ fun t ↦ by rw [peTraceCount_succ]; exact Nat.le_add_right _ _

/-- Prefix-table invariance: if two reward tapes `x, x'` agree on all entries strictly preceding
the pull counts at time `t`, they produce identical traces up to time `t`. -/
theorem peTrace_eq_of_eq_lt {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    {x x' : ι → ℕ → E} {t : ℕ}
    (h : ∀ m r, r < peTraceCount π x t m → x m r = x' m r) :
    peTrace π x t = peTrace π x' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : peTrace π x t = peTrace π x' t := ih fun m r hr ↦
      h m r (hr.trans_le (peTraceCount_mono π x m (Nat.le_succ t)))
    have harm : peTraceArm π x t = peTraceArm π x' t := by
      simp [peTraceArm_def, ht]
    have hcnt : peTraceCount π x t (peTraceArm π x t) =
        peTraceCount π x' t (peTraceArm π x' t) := by
      simp [peTraceCount_def, ht, harm]
    have hlt : peTraceCount π x t (peTraceArm π x t) <
        peTraceCount π x (t + 1) (peTraceArm π x t) := by
      rw [peTraceCount_succ]
      simp
    have hrew : peTraceReward π x t = peTraceReward π x' t := by
      rw [peTraceReward_def, peTraceReward_def, ← hcnt, ← harm]
      exact h _ _ hlt
    rw [peTrace_succ, peTrace_succ, ht, harm, hrew]

/-- Stopping time characterization `peTraceStopTime π x ≤ n ↔ ∃ t ≤ n, stopRule t = true`. -/
theorem peTraceStopTime_le_iff {ι E A : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (x : ι → ℕ → E) (n : ℕ) :
    peTraceStopTime π x ≤ (n : ℕ∞) ↔ ∃ t ≤ n, π.stopRule t (peTrace π x t) = true := by
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ peTraceStopTime π x := by
      rw [peTraceStopTime_def]
      refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
      have hgt : n < t := by
        by_contra hle'
        push Not at hle'
        exact hnone t hle' ht
      exact Nat.cast_le.mpr hgt
    have : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hge.trans hle
    exact Nat.not_succ_le_self n (Nat.cast_le.mp this)
  · rintro ⟨t, htn, ht⟩
    rw [peTraceStopTime_def]
    exact (iInf₂_le t ht).trans (Nat.cast_le.mpr htn)

/-- Random interaction history of length `t` for policy `π` on random reward table `X`. -/
def peHistory {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) : Fin t → ι × E :=
  peTrace π (fun i k ↦ X i k ω) t

/-- Random arm selected at step `t`. -/
def peArm {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) : ι :=
  peTraceArm π (fun i k ↦ X i k ω) t

/-- Random pull count of arm `i` prior to step `t`. -/
def pePullCount {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (i : ι) (ω : Ω) : ℕ :=
  peTraceCount π (fun i k ↦ X i k ω) t i

/-- Random reward obtained at step `t`. -/
def peReward {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  peTraceReward π (fun i k ↦ X i k ω) t

/-- Random stopping time of `π` on reward table `X`, valued in `ℕ∞`. -/
noncomputable def peStopTime {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (ω : Ω) : ℕ∞ :=
  peTraceStopTime π (fun i k ↦ X i k ω)

/-- Random recommendation of `π` on reward table `X`. -/
noncomputable def peRecommend {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (ω : Ω) : A :=
  peTraceRecommend π (fun i k ↦ X i k ω)

/-- Random total pull count of arm `i` up to the stopping time `peStopTime π X` (taking the
supremum over `t : ℕ` if `peStopTime π X ω = ⊤`). -/
noncomputable def peStoppedPullCount {ι E A Ω : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) (i : ι) (ω : Ω) : ℕ∞ :=
  match peStopTime π X ω with
  | ⊤ => ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)
  | (t : ℕ) => (pePullCount π X t i ω : ℕ∞)

/-- Definitional unfolding of `peHistory`. -/
theorem peHistory_def {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) :
    peHistory π X t = fun ω ↦ peTrace π (fun i k ↦ X i k ω) t := by rfl

/-- Pointwise unfolding of `peHistory`. -/
theorem peHistory_apply {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    peHistory π X t ω = peTrace π (fun i k ↦ X i k ω) t := by rfl

/-- Definitional unfolding of `peArm`. -/
theorem peArm_def {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) :
    peArm π X t = fun ω ↦ peTraceArm π (fun i k ↦ X i k ω) t := by rfl

/-- Pointwise unfolding of `peArm`. -/
theorem peArm_apply {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    peArm π X t ω = peTraceArm π (fun i k ↦ X i k ω) t := by rfl

/-- Definitional unfolding of `pePullCount`. -/
theorem pePullCount_def {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (i : ι) :
    pePullCount π X t i = fun ω ↦ peTraceCount π (fun i k ↦ X i k ω) t i := by rfl

/-- Pointwise unfolding of `pePullCount`. -/
theorem pePullCount_apply {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (i : ι) (ω : Ω) :
    pePullCount π X t i ω = peTraceCount π (fun i k ↦ X i k ω) t i := by rfl

/-- Definitional unfolding of `peReward`. -/
theorem peReward_def {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) :
    peReward π X t = fun ω ↦ peTraceReward π (fun i k ↦ X i k ω) t := by rfl

/-- Pointwise unfolding of `peReward`. -/
theorem peReward_apply {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    peReward π X t ω = peTraceReward π (fun i k ↦ X i k ω) t := by rfl

/-- Definitional unfolding of `peStopTime`. -/
theorem peStopTime_def {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) :
    peStopTime π X = fun ω ↦ peTraceStopTime π (fun i k ↦ X i k ω) := by rfl

/-- Pointwise unfolding of `peStopTime`. -/
theorem peStopTime_apply {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (ω : Ω) :
    peStopTime π X ω = peTraceStopTime π (fun i k ↦ X i k ω) := by rfl

/-- Definitional unfolding of `peRecommend`. -/
theorem peRecommend_def {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) :
    peRecommend π X = fun ω ↦ peTraceRecommend π (fun i k ↦ X i k ω) := by rfl

/-- Pointwise unfolding of `peRecommend`. -/
theorem peRecommend_apply {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (ω : Ω) :
    peRecommend π X ω = peTraceRecommend π (fun i k ↦ X i k ω) := by rfl

/-- Definitional unfolding of `peStoppedPullCount`. -/
theorem peStoppedPullCount_def {ι E A Ω : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) (i : ι) (ω : Ω) :
    peStoppedPullCount π X i ω =
      match peStopTime π X ω with
      | ⊤ => ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)
      | (t : ℕ) => (pePullCount π X t i ω : ℕ∞) := by rfl

/-- Value of `peStoppedPullCount` when `peStopTime π X ω = (t : ℕ∞)`. -/
theorem peStoppedPullCount_of_eq {ι E A Ω : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) (i : ι) {ω : Ω} {t : ℕ}
    (ht : peStopTime π X ω = (t : ℕ∞)) :
    peStoppedPullCount π X i ω = (pePullCount π X t i ω : ℕ∞) := by
  simp [peStoppedPullCount, ht]

/-- Value of `peStoppedPullCount` when `peStopTime π X ω = ⊤`. -/
theorem peStoppedPullCount_of_top {ι E A Ω : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) (i : ι) {ω : Ω}
    (ht : peStopTime π X ω = ⊤) :
    peStoppedPullCount π X i ω = ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞) := by
  rw [peStoppedPullCount_def, ht]
  rfl

/-- Pull counts at time `t` sum to `t`. -/
theorem sum_pePullCount {ι E A Ω : Type*} [Fintype ι] [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ∑ i : ι, pePullCount π X t i ω = t :=
  sum_peTraceCount π (fun i k ↦ X i k ω) t

/-- Each arm's pull count at time `t` is at most `t`. -/
theorem pePullCount_le {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (t : ℕ) (i : ι) (ω : Ω) : pePullCount π X t i ω ≤ t :=
  peTraceCount_le π (fun i k ↦ X i k ω) t i

/-- Each arm's pull count is monotone in `t`. -/
theorem pePullCount_mono {ι E A Ω : Type*} [DecidableEq ι] (π : PureExplorationPolicy ι E A)
    (X : ι → ℕ → Ω → E) (i : ι) (ω : Ω) : Monotone (fun t ↦ pePullCount π X t i ω) :=
  peTraceCount_mono π (fun i k ↦ X i k ω) i

/-- Stopped pull counts sum to `peStopTime π X ω` pointwise. -/
theorem sum_peStoppedPullCount {ι E A Ω : Type*} [Fintype ι] [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) (ω : Ω) :
    ∑ i : ι, peStoppedPullCount π X i ω = peStopTime π X ω := by
  cases h : peStopTime π X ω with
  | top =>
    simp only [peStoppedPullCount, h]
    by_contra hne
    let M : ℕ := (∑ i : ι, ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)).toNat
    have hle : ((M + 1 : ℕ) : ℕ∞) ≤ ∑ i : ι, ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞) := by
      calc ((M + 1 : ℕ) : ℕ∞)
          = ∑ i : ι, (pePullCount π X (M + 1) i ω : ℕ∞) := by
            rw [← Nat.cast_sum, sum_pePullCount]
        _ ≤ ∑ i : ι, ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞) :=
            Finset.sum_le_sum fun i _ ↦ le_iSup (fun t : ℕ ↦ (pePullCount π X t i ω : ℕ∞)) (M + 1)
    have hM : (∑ i : ι, ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)) = (M : ℕ∞) :=
      (ENat.natCast_toNat hne).symm
    rw [hM] at hle
    exact Nat.not_succ_le_self M (Nat.cast_le.mp hle)
  | coe t =>
    simp only [peStoppedPullCount, h]
    rw [← Nat.cast_sum, sum_pePullCount]

/-- Measurability of `peHistCount` on finite histories. -/
theorem measurable_peHistCount {ι E : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [MeasurableSpace E] (t : ℕ) (i : ι) :
    Measurable (fun h : Fin t → ι × E ↦ peHistCount h i) := by
  have heq : (fun h : Fin t → ι × E ↦ peHistCount h i) =
      fun h ↦ ∑ s : Fin t, if (h s).1 = i then 1 else 0 := by
    funext h
    rw [peHistCount_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  have hmeas : Measurable (fun h : Fin t → ι × E ↦ (h s).1) :=
    measurable_fst.comp (measurable_pi_apply s)
  exact Measurable.ite (hmeas (MeasurableSet.singleton i)) measurable_const measurable_const

/-- Measurability of `peHistory π X t` for measurable policy `π` and measurable rewards `X`. -/
theorem measurable_peHistory {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : ∀ t, Measurable (π.sampleRule t)) (hX : ∀ i k, Measurable (X i k)) (t : ℕ) :
    Measurable (peHistory π X t) := by
  have := Fintype.ofFinite ι
  induction t with
  | zero =>
    exact Measurable.of_eval fun s ↦ Fin.elim0 s
  | succ t ih =>
    have harm : Measurable (peArm π X t) := (hπ t).comp ih
    have hcnt : ∀ i : ι, Measurable (pePullCount π X t i) := fun i ↦
      (measurable_peHistCount t i).comp ih
    have hcur : Measurable (fun ω ↦ pePullCount π X t (peArm π X t ω) ω) := by
      have heq : (fun ω ↦ pePullCount π X t (peArm π X t ω) ω) =
          fun ω ↦ ∑ i : ι, if peArm π X t ω = i then pePullCount π X t i ω else 0 := by
        funext ω
        simp
      rw [heq]
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      exact Measurable.ite (harm (MeasurableSet.singleton i)) (hcnt i) measurable_const
    have hrew : Measurable (peReward π X t) := by
      intro B hB
      have hpre : peReward π X t ⁻¹' B =
          ⋃ i : ι, ⋃ r : ℕ, ({ω | peArm π X t ω = i} ∩
            {ω | pePullCount π X t (peArm π X t ω) ω = r} ∩ X i r ⁻¹' B) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hω
          refine ⟨peArm π X t ω, pePullCount π X t (peArm π X t ω) ω, ⟨rfl, rfl⟩, ?_⟩
          simpa [peReward_apply, peTraceReward_def, peArm_apply, pePullCount_apply] using hω
        · rintro ⟨i, r, ⟨hi, hr⟩, hω⟩
          rw [peReward_apply, peTraceReward_def, ← peArm_apply, ← pePullCount_apply, hr, hi]
          exact hω
      rw [hpre]
      refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun r ↦ ?_
      exact ((harm (MeasurableSet.singleton i)).inter
        (hcur (MeasurableSet.singleton r))).inter ((hX i r) hB)
    refine Measurable.of_eval fun s ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) s
    · have heq : (fun ω ↦ peHistory π X (t + 1) ω (Fin.last t)) =
          fun ω ↦ (peArm π X t ω, peReward π X t ω) := funext fun ω ↦ peTrace_last _ _ _
      rw [heq]
      exact harm.prodMk hrew
    · have heq : (fun ω ↦ peHistory π X (t + 1) ω j.castSucc) =
          fun ω ↦ peHistory π X t ω j := funext fun ω ↦ peTrace_castSucc _ _ _ _
      rw [heq]
      exact (measurable_pi_apply j).comp ih

/-- Measurability of `peArm π X t`. -/
theorem measurable_peArm {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : ∀ t, Measurable (π.sampleRule t)) (hX : ∀ i k, Measurable (X i k)) (t : ℕ) :
    Measurable (peArm π X t) :=
  (hπ t).comp (measurable_peHistory π X hπ hX t)

/-- Measurability of `pePullCount π X t i`. -/
theorem measurable_pePullCount {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : ∀ t, Measurable (π.sampleRule t)) (hX : ∀ i k, Measurable (X i k)) (t : ℕ) (i : ι) :
    Measurable (pePullCount π X t i) :=
  (measurable_peHistCount t i).comp (measurable_peHistory π X hπ hX t)

/-- Natural filtration generated by the adaptive interaction histories `peHistory π X t`. -/
def peFiltration {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [mΩ : MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : ∀ t, Measurable (π.sampleRule t)) (hX : ∀ i k, Measurable (X i k)) :
    Filtration ℕ mΩ where
  seq t := MeasurableSpace.comap (peHistory π X t) inferInstance
  mono' := monotone_nat_of_le_succ fun t ↦ by
    have hcomp : peHistory π X t = (fun h s ↦ h s.castSucc) ∘ peHistory π X (t + 1) := by
      funext ω s
      exact (peTrace_castSucc _ _ _ _).symm
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (Measurable.of_eval fun s : Fin t ↦ measurable_pi_apply s.castSucc).comap_le
  le' t := (measurable_peHistory π X hπ hX t).comap_le

/-- Definitional unfolding of `peFiltration`. -/
theorem peFiltration_def {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : ∀ t, Measurable (π.sampleRule t)) (hX : ∀ i k, Measurable (X i k)) :
    (peFiltration π X hπ hX : ℕ → MeasurableSpace Ω) =
      fun t ↦ MeasurableSpace.comap (peHistory π X t) inferInstance := by rfl

/-- Definitional unfolding of `(peFiltration π X hπ hX) t`. -/
theorem peFiltration_apply {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : ∀ t, Measurable (π.sampleRule t)) (hX : ∀ i k, Measurable (X i k)) (t : ℕ) :
    (peFiltration π X hπ hX) t = MeasurableSpace.comap (peHistory π X t) inferInstance := by rfl

/-- `peStopTime π X` is a stopping time with respect to the natural bandit filtration
`peFiltration π X hπ hX`. -/
theorem isStoppingTime_peStopTime {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπs : ∀ t, Measurable (π.sampleRule t)) (hπt : ∀ t, Measurable (π.stopRule t))
    (hX : ∀ i k, Measurable (X i k)) :
    IsStoppingTime (peFiltration π X hπs hX) (peStopTime π X) := by
  intro n
  have hset : {ω | peStopTime π X ω ≤ (n : ℕ∞)} =
      ⋃ t ∈ (Finset.range (n + 1) : Set ℕ), {ω | π.stopRule t (peHistory π X t ω) = true} := by
    ext ω
    simp [peStopTime_apply, peTraceStopTime_le_iff, peHistory_apply]
  change MeasurableSet[(peFiltration π X hπs hX) n] {ω | peStopTime π X ω ≤ (n : ℕ∞)}
  rw [hset]
  refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (n + 1))) fun t ht ↦ ?_
  have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  refine (peFiltration π X hπs hX).mono htn _ ?_
  exact ⟨π.stopRule t ⁻¹' {true}, (hπt t) (MeasurableSet.singleton true), rfl⟩

private lemma peRecommend_of_eq {ι E A Ω : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) {ω : Ω} {k : ℕ}
    (hk : peStopTime π X ω = (k : ℕ∞)) :
    peRecommend π X ω = π.recommendRule k (peHistory π X k ω) := by
  have hnat : (peTraceStopTime π (fun i r ↦ X i r ω)).toNat = k := by
    have hk' : peTraceStopTime π (fun i r ↦ X i r ω) = (k : ℕ∞) := hk
    rw [hk', ENat.toNat_natCast]
  rw [peRecommend_apply, peTraceRecommend_def, peHistory_apply]
  generalize (peTraceStopTime π fun i r ↦ X i r ω).toNat = n at hnat ⊢
  subst hnat
  rfl

private lemma peRecommend_of_top {ι E A Ω : Type*} [DecidableEq ι]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E) {ω : Ω}
    (htop : peStopTime π X ω = ⊤) :
    peRecommend π X ω = π.recommendRule 0 (peHistory π X 0 ω) := by
  have hnat : (peTraceStopTime π (fun i r ↦ X i r ω)).toNat = 0 := by
    have htop' : peTraceStopTime π (fun i r ↦ X i r ω) = ⊤ := htop
    rw [htop']
    rfl
  rw [peRecommend_apply, peTraceRecommend_def, peHistory_apply]
  generalize (peTraceStopTime π fun i r ↦ X i r ω).toNat = n at hnat ⊢
  subst hnat
  rfl

/-- Every measurable event in the recommendation `peRecommend π X` belongs to the stopped
`σ`-algebra `ℱ_τ`. -/
theorem measurableSet_preimage_peRecommend {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace Ω] (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπ : π.IsMeasurable) (hX : ∀ i k, Measurable (X i k)) {B : Set A} (hB : MeasurableSet B) :
    MeasurableSet[(isStoppingTime_peStopTime π X (PureExplorationPolicy.isMeasurable_iff.mp hπ).1
      (PureExplorationPolicy.isMeasurable_iff.mp hπ).2.1 hX).measurableSpace]
      (peRecommend π X ⁻¹' B) := by
  obtain ⟨hπs, hπt, hπr⟩ := PureExplorationPolicy.isMeasurable_iff.mp hπ
  let ℱ := peFiltration π X hπs hX
  let hτ := isStoppingTime_peStopTime π X hπs hπt hX
  rw [hτ.measurableSet]
  refine ⟨?_, fun n ↦ ?_⟩
  · have hset_all : peRecommend π X ⁻¹' B =
        ({ω | peStopTime π X ω = ⊤} ∩ {ω | π.recommendRule 0 (peHistory π X 0 ω) ∈ B}) ∪
        ⋃ k : ℕ, ({ω | peStopTime π X ω = (k : ℕ∞)} ∩
          {ω | π.recommendRule k (peHistory π X k ω) ∈ B}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      cases h : peStopTime π X ω with
      | top =>
        rw [peRecommend_of_top π X h]
        simp
      | coe k =>
        rw [peRecommend_of_eq π X h]
        constructor
        · intro hrec; exact Or.inr ⟨k, rfl, hrec⟩
        · rintro (⟨hbad, _⟩ | ⟨j, hjk, hrec⟩)
          · exact absurd hbad WithTop.coe_ne_top
          · cases Nat.cast_injective hjk
            exact hrec
    rw [hset_all]
    have hτ_eq_sup : ∀ k : ℕ, MeasurableSet[⨆ t, ℱ t] {ω | peStopTime π X ω = (k : ℕ∞)} :=
      fun k ↦ le_iSup ℱ k _ (hτ.measurableSet_eq k)
    have htop : MeasurableSet[⨆ t, ℱ t] {ω | peStopTime π X ω = ⊤} := by
      have hcomp : {ω | peStopTime π X ω = ⊤} =
          (⋃ k : ℕ, {ω | peStopTime π X ω = (k : ℕ∞)})ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
        cases peStopTime π X ω <;> simp
      rw [hcomp]
      exact (MeasurableSet.iUnion hτ_eq_sup).compl
    have hrec_sup : ∀ k : ℕ,
        MeasurableSet[⨆ t, ℱ t] {ω | π.recommendRule k (peHistory π X k ω) ∈ B} :=
      fun k ↦ le_iSup ℱ k _ ⟨π.recommendRule k ⁻¹' B, (hπr k) hB, rfl⟩
    exact (htop.inter (hrec_sup 0)).union
      (MeasurableSet.iUnion fun k ↦ (hτ_eq_sup k).inter (hrec_sup k))
  · have hset : peRecommend π X ⁻¹' B ∩ {ω | peStopTime π X ω ≤ (n : ℕ∞)} =
        ⋃ k ∈ (Finset.range (n + 1) : Set ℕ),
          ({ω | peStopTime π X ω = (k : ℕ∞)} ∩
            {ω | π.recommendRule k (peHistory π X k ω) ∈ B}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hrec, hle⟩
        have hne : peStopTime π X ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        have hkeq : peStopTime π X ω = ((peStopTime π X ω).toNat : ℕ∞) :=
          (ENat.natCast_toNat hne).symm
        refine ⟨(peStopTime π X ω).toNat, ?_, hkeq, ?_⟩
        · exact Nat.cast_le.mp ((ENat.natCast_toNat hne).le.trans hle)
        · rwa [peRecommend_of_eq π X hkeq] at hrec
      · rintro ⟨k, hkn, hk, hrec⟩
        refine ⟨?_, hk.le.trans (Nat.cast_le.mpr hkn)⟩
        rwa [peRecommend_of_eq π X hk]
    change MeasurableSet[ℱ n] (peRecommend π X ⁻¹' B ∩ {ω | peStopTime π X ω ≤ (n : ℕ∞)})
    rw [hset]
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (n + 1))) fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (ℱ.mono hkn _ (hτ.measurableSet_eq k)).inter ?_
    exact ℱ.mono hkn _ ⟨π.recommendRule k ⁻¹' B, (hπr k) hB, rfl⟩

/-- Measurability of `peStoppedPullCount π X i`. -/
theorem measurable_peStoppedPullCount {ι E A Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace Ω]
    (π : PureExplorationPolicy ι E A) (X : ι → ℕ → Ω → E)
    (hπs : ∀ t, Measurable (π.sampleRule t)) (hπt : ∀ t, Measurable (π.stopRule t))
    (hX : ∀ i k, Measurable (X i k)) (i : ι) :
    Measurable (peStoppedPullCount π X i) := by
  let ℱ := peFiltration π X hπs hX
  let hτ := isStoppingTime_peStopTime π X hπs hπt hX
  have hτ_eq : ∀ n : ℕ, MeasurableSet {ω | peStopTime π X ω = (n : ℕ∞)} := fun n ↦
    ℱ.le n _ (hτ.measurableSet_eq n)
  have hτ_top : MeasurableSet {ω | peStopTime π X ω = ⊤} := by
    have hcomp : {ω | peStopTime π X ω = ⊤} =
        (⋃ k : ℕ, {ω | peStopTime π X ω = (k : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
      cases peStopTime π X ω <;> simp
    rw [hcomp]
    exact (MeasurableSet.iUnion hτ_eq).compl
  have hcnt : ∀ t : ℕ, Measurable (pePullCount π X t i) := fun t ↦
    measurable_pePullCount π X hπs hX t i
  have hstopped_top : ∀ ω, peStopTime π X ω = ⊤ →
      peStoppedPullCount π X i ω = ⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞) := fun ω h ↦ by
    unfold peStoppedPullCount
    rw [h]
    rfl
  refine measurable_to_countable' fun y ↦ ?_
  cases y with
  | top =>
    have hpre : peStoppedPullCount π X i ⁻¹' {⊤} =
        {ω | peStopTime π X ω = ⊤} ∩ ⋂ k : ℕ, ⋃ t : ℕ, {ω | k ≤ pePullCount π X t i ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_iUnion]
      cases h : peStopTime π X ω with
      | coe n =>
        simp [peStoppedPullCount_of_eq π X i h]
      | top =>
        rw [hstopped_top ω h]
        simp only [true_and]
        constructor
        · intro hsup k
          by_contra hall
          push Not at hall
          have hle : (⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)) ≤ (k : ℕ∞) :=
            iSup_le fun t ↦ Nat.cast_le.mpr (le_of_lt (hall t))
          rw [hsup] at hle
          exact WithTop.top_ne_coe (top_le_iff.mp hle).symm
        · intro hunb
          by_contra hne
          let M : ℕ := (⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)).toNat
          obtain ⟨t, ht⟩ := hunb (M + 1)
          have h1 : ((M + 1 : ℕ) : ℕ∞) ≤ ⨆ s : ℕ, (pePullCount π X s i ω : ℕ∞) :=
            (Nat.cast_le.mpr ht).trans (le_iSup (fun s : ℕ ↦ (pePullCount π X s i ω : ℕ∞)) t)
          rw [← ENat.natCast_toNat hne] at h1
          exact Nat.not_succ_le_self M (Nat.cast_le.mp h1)
    rw [hpre]
    refine hτ_top.inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun t ↦ ?_)
    exact (hcnt t) (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m}))
  | coe k =>
    have hpre : peStoppedPullCount π X i ⁻¹' {(k : ℕ∞)} =
        (⋃ n : ℕ, ({ω | peStopTime π X ω = (n : ℕ∞)} ∩ {ω | pePullCount π X n i ω = k})) ∪
        ({ω | peStopTime π X ω = ⊤} ∩
          (⋂ t : ℕ, {ω | pePullCount π X t i ω ≤ k}) ∩
          (⋃ t : ℕ, {ω | pePullCount π X t i ω = k})) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      cases h : peStopTime π X ω with
      | coe n =>
        rw [peStoppedPullCount_of_eq π X i h]
        simp only [Nat.cast_inj]
        constructor
        · intro hk; exact Or.inl ⟨n, rfl, hk⟩
        · rintro (⟨m, hm, hk⟩ | ⟨⟨hbad, _⟩, _⟩)
          · cases Nat.cast_injective hm; exact hk
          · exact absurd hbad WithTop.coe_ne_top
      | top =>
        rw [hstopped_top ω h]
        constructor
        · intro hsup
          refine Or.inr ⟨⟨rfl, fun t ↦ ?_⟩, ?_⟩
          · exact Nat.cast_le.mp ((le_iSup (fun s : ℕ ↦ (pePullCount π X s i ω : ℕ∞)) t).trans
              hsup.le)
          · by_contra hall
            push Not at hall
            have hle : ∀ t, pePullCount π X t i ω < k := fun t ↦
              lt_of_le_of_ne
                (Nat.cast_le.mp ((le_iSup (fun s : ℕ ↦ (pePullCount π X s i ω : ℕ∞)) t).trans
                  hsup.le)) (hall t)
            cases k with
            | zero => exact Nat.not_lt_zero _ (hle 0)
            | succ k' =>
              have hle' : (⨆ t : ℕ, (pePullCount π X t i ω : ℕ∞)) ≤ (k' : ℕ∞) :=
                iSup_le fun t ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hle t))
              rw [hsup] at hle'
              exact Nat.not_succ_le_self k' (Nat.cast_le.mp hle')
        · rintro (⟨n, hbad, _⟩ | ⟨⟨_, hle⟩, t, ht⟩)
          · exact absurd hbad WithTop.top_ne_coe
          · refine le_antisymm (iSup_le fun s ↦ Nat.cast_le.mpr (hle s)) ?_
            exact ht ▸ le_iSup (fun s : ℕ ↦ (pePullCount π X s i ω : ℕ∞)) t
    rw [hpre]
    refine (MeasurableSet.iUnion fun n ↦
      (hτ_eq n).inter ((hcnt n) (MeasurableSet.of_discrete (s := {k})))).union ?_
    refine (hτ_top.inter (MeasurableSet.iInter fun t ↦
      (hcnt t) (MeasurableSet.of_discrete (s := {m : ℕ | m ≤ k})))).inter
      (MeasurableSet.iUnion fun t ↦
        (hcnt t) (MeasurableSet.of_discrete (s := {k})))

/-- `δ`-correctness of a stopping time `τ` and recommendation `rec` on a valid instance family
`S : Set Θ` under probability laws `P : Θ → Measure Ω` for correct-answer correspondence
`correct : Θ → Set A`. -/
@[expose] def IsDeltaCorrect {Θ A Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (S : Set Θ) (correct : Θ → Set A) (τ : Ω → ℕ∞) (rec : Ω → A) (δ : ℝ) : Prop :=
  ∀ θ ∈ S, P θ {ω | τ ω = ⊤} = 0 ∧ P θ {ω | rec ω ∉ correct θ} ≤ ENNReal.ofReal δ

/-- `δ`-soundness of a stopping time `τ` and recommendation `rec` on `S : Set Θ`: the probability
of stopping with an incorrect answer is at most `ENNReal.ofReal δ`. -/
@[expose] def IsDeltaSound {Θ A Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (S : Set Θ) (correct : Θ → Set A) (τ : Ω → ℕ∞) (rec : Ω → A) (δ : ℝ) : Prop :=
  ∀ θ ∈ S, P θ {ω | τ ω ≠ ⊤ ∧ rec ω ∉ correct θ} ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `IsDeltaCorrect`. -/
theorem isDeltaCorrect_def {Θ A Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (S : Set Θ) (correct : Θ → Set A) (τ : Ω → ℕ∞) (rec : Ω → A) (δ : ℝ) :
    IsDeltaCorrect P S correct τ rec δ =
      (∀ θ ∈ S, P θ {ω | τ ω = ⊤} = 0 ∧ P θ {ω | rec ω ∉ correct θ} ≤ ENNReal.ofReal δ) := by
  rfl

/-- Equivalence characterization of `IsDeltaCorrect`. -/
theorem isDeltaCorrect_iff {Θ A Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    {S : Set Θ} {correct : Θ → Set A} {τ : Ω → ℕ∞} {rec : Ω → A} {δ : ℝ} :
    IsDeltaCorrect P S correct τ rec δ ↔
      ∀ θ ∈ S, P θ {ω | τ ω = ⊤} = 0 ∧ P θ {ω | rec ω ∉ correct θ} ≤ ENNReal.ofReal δ := by
  exact Iff.rfl

/-- Definitional unfolding of `IsDeltaSound`. -/
theorem isDeltaSound_def {Θ A Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (S : Set Θ) (correct : Θ → Set A) (τ : Ω → ℕ∞) (rec : Ω → A) (δ : ℝ) :
    IsDeltaSound P S correct τ rec δ =
      (∀ θ ∈ S, P θ {ω | τ ω ≠ ⊤ ∧ rec ω ∉ correct θ} ≤ ENNReal.ofReal δ) := by rfl

/-- Equivalence characterization of `IsDeltaSound`. -/
theorem isDeltaSound_iff {Θ A Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    {S : Set Θ} {correct : Θ → Set A} {τ : Ω → ℕ∞} {rec : Ω → A} {δ : ℝ} :
    IsDeltaSound P S correct τ rec δ ↔
      ∀ θ ∈ S, P θ {ω | τ ω ≠ ⊤ ∧ rec ω ∉ correct θ} ≤ ENNReal.ofReal δ := by exact Iff.rfl

/-- Every `δ`-correct algorithm is `δ`-sound. -/
theorem IsDeltaCorrect.isDeltaSound {Θ A Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    {S : Set Θ} {correct : Θ → Set A} {τ : Ω → ℕ∞} {rec : Ω → A} {δ : ℝ}
    (h : IsDeltaCorrect P S correct τ rec δ) :
    IsDeltaSound P S correct τ rec δ := by
  rw [isDeltaCorrect_iff] at h
  rw [isDeltaSound_iff]
  intro θ hθ
  refine (measure_mono ?_).trans (h θ hθ).2
  intro ω hω
  exact hω.2

end PureExplorationPolicies

end ProbabilityTheory
