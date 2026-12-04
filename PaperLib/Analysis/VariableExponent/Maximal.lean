module

public import PaperLib.Analysis.VariableExponent.BallIndicator
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Order.Compact

/-!
# Hardy–Littlewood Maximal Operator Boundedness on Variable Lebesgue Spaces

This module develops the boundedness theory of the centred Hardy–Littlewood maximal operator
`TauCeti.maximalFunction` on variable-exponent Lebesgue spaces $L^{p(\cdot)}(E, \mu)$:

1. **Integrable power decay and Diening's pointwise log-Hölder comparison**: integrability of
   $(e + \lVert x \rVert)^{-\gamma}$ for $\gamma > \dim_{\mathbb{R}} E$
   (`lintegral_exp_one_add_norm_rpow_neg_lt_top`) and Diening's pointwise power-comparison lemma
   for values in $[0, 1]$ under log-Hölder oscillation (`rpow_le_const_mul_rpow_add_decay`).
2. **The maximal-boundedness class $\mathcal{B}(E, \mu)$** (`IsMaximalBoundedVarExp`):
   boundedness of `TauCeti.maximalFunction` on $L^{p(\cdot)}(E, \mu)$ for extended nonnegative
   measurable functions, with universe-polymorphic transfer to arbitrary extended-normed and
   seminormed targets (`IsMaximalBoundedVarExp.enormVarLpNorm_maximalFunction_le`,
   `IsMaximalBoundedVarExp.varLpNorm_maximalFunction_le`,
   `IsMaximalBoundedVarExp.memVarLp_maximalFunction`).
3. **Cruz-Uribe–Fiorenza–Neugebauer / Nekvinda theorem**: every globally log-Hölder variable
   exponent `p` with `1 < varExpMin μ p` on a nontrivial finite-dimensional real normed space
   with an additive Haar measure belongs to $\mathcal{B}(E, \mu)$
   (`IsGlobalLogHolderVarExp.isMaximalBoundedVarExp`), together with conjugate stability
   (`IsGlobalLogHolderVarExp.conjVarExp_isMaximalBoundedVarExp`) and explicit constant and radial
   non-vacuity witnesses (`isMaximalBoundedVarExp_const`,
   `isMaximalBoundedVarExp_radialLogHolderVarExp`).
4. **Izuki's conjugate ball-product bound from $\mathcal{B}(E, \mu)$**: every exponent
   `p ∈ \mathcal{B}(E, \mu)` with `1 < varExpMin μ p` satisfies the uniform ball-product estimate
   $\lVert \mathbf{1}_B \rVert_{L^{p(\cdot)}} \lVert \mathbf{1}_B \rVert_{L^{p'(\cdot)}}
   \le C\,\mu(B)$ for open and closed balls
   (`IsMaximalBoundedVarExp.exists_eVarLpNorm_indicator_ball_mul_conjVarExp_le`,
   `IsMaximalBoundedVarExp.exists_eVarLpNorm_indicator_closedBall_mul_conjVarExp_le`).

## Main declarations

* `MeasureTheory.lintegral_exp_one_add_norm_rpow_neg_lt_top`,
  `MeasureTheory.rpow_le_const_mul_rpow_add_decay`: decay integrability and Diening's pointwise
  comparison lemma.
* `MeasureTheory.IsMaximalBoundedVarExp`, `MeasureTheory.isMaximalBoundedVarExp_iff`,
  `MeasureTheory.IsMaximalBoundedVarExp.isVariableExponent`,
  `MeasureTheory.IsMaximalBoundedVarExp.congr_ae`,
  `MeasureTheory.IsMaximalBoundedVarExp.enormVarLpNorm_maximalFunction_le`,
  `MeasureTheory.IsMaximalBoundedVarExp.varLpNorm_maximalFunction_le`,
  `MeasureTheory.IsMaximalBoundedVarExp.memVarLp_maximalFunction`: the class $\mathcal{B}(E, \mu)$
  and its norm-transfer API.
* `MeasureTheory.IsGlobalLogHolderVarExp.isMaximalBoundedVarExp`,
  `MeasureTheory.IsGlobalLogHolderVarExp.conjVarExp_isMaximalBoundedVarExp`,
  `MeasureTheory.isMaximalBoundedVarExp_const`,
  `MeasureTheory.isMaximalBoundedVarExp_radialLogHolderVarExp`: the Cruz-Uribe–Fiorenza–Neugebauer
  / Nekvinda maximal theorem and witnesses.
* `MeasureTheory.IsMaximalBoundedVarExp.exists_eVarLpNorm_indicator_ball_mul_conjVarExp_le`,
  `MeasureTheory.IsMaximalBoundedVarExp.exists_eVarLpNorm_indicator_closedBall_mul_conjVarExp_le`:
  Izuki's conjugate ball-product bound from $\mathcal{B}(E, \mu)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Decay at Infinity and Diening's Pointwise Log-Hölder Comparison (`lem:varlp-decay`) -/

section DecayAndComparison

private lemma ennreal_rpow_neg_antitone {a b : ℝ≥0∞} {t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    b ^ (-t) ≤ a ^ (-t) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab ht)

/-- Integrability of the radial decay weight `(e + ‖x‖) ^ (-γ)` with respect to an additive Haar
measure on a finite-dimensional real normed space whenever `γ > Module.finrank ℝ E`. -/
theorem lintegral_exp_one_add_norm_rpow_neg_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {γ : ℝ} (hγ : (Module.finrank ℝ E : ℝ) < γ) :
    ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ < ⊤ := by
  set n : ℕ := Module.finrank ℝ E
  have hγ_pos : 0 < γ := (Nat.cast_nonneg n).trans_lt hγ
  have hcover : (Set.univ : Set E) ⊆
      Metric.ball (0 : E) 1 ∪
        ⋃ k : ℕ, Metric.ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E) ((2 : ℝ) ^ k) := by
    intro x _
    by_cases hx : ‖x‖ < 1
    · exact Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    · push Not at hx
      refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hex : ∃ m : ℕ, ‖x‖ < (2 : ℝ) ^ m := by
        obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        exact ⟨m, hm.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)⟩
      classical
      set m : ℕ := Nat.find hex
      have hm_lt : ‖x‖ < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hm_lt
        linarith
      refine ⟨m - 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hm_pos]
        simpa [Metric.mem_ball, dist_zero_right] using hm_lt
      · have hle : (2 : ℝ) ^ (m - 1) ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos) hlt
        simpa [Metric.mem_ball, dist_zero_right] using hle
  have hsplit :
      ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ ≤
        (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ) +
          ∑' k : ℕ, ∫⁻ x in Metric.ball (0 : E) ((2 : ℝ) ^ (k + 1)) \
            Metric.ball (0 : E) ((2 : ℝ) ^ k), (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ := by
    calc
      ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ
        = ∫⁻ x in Set.univ, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ :=
          (setLIntegral_univ _).symm
      _ ≤ ∫⁻ x in Metric.ball (0 : E) 1 ∪
            ⋃ k : ℕ, Metric.ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E) ((2 : ℝ) ^ k),
            (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ := lintegral_mono_set hcover
      _ ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ) +
            ∫⁻ x in ⋃ k : ℕ, Metric.ball (0 : E) ((2 : ℝ) ^ (k + 1)) \
              Metric.ball (0 : E) ((2 : ℝ) ^ k),
              (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ := lintegral_union_le _ _ _
      _ ≤ _ := add_le_add le_rfl (lintegral_iUnion_le _ _)
  refine hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have h1 : ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ ≤
        μ (Metric.ball (0 : E) 1) := by
      refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x _ ↦ ?_).trans
        (by rw [setLIntegral_const, one_mul])
      have he1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1 + ‖x‖) :=
        ENNReal.one_le_ofReal.mpr (by linarith [Real.one_le_exp zero_le_one, norm_nonneg x])
      exact (ENNReal.rpow_le_rpow_of_exponent_le he1 (neg_nonpos.mpr hγ_pos.le)).trans_eq
        ENNReal.rpow_zero
    exact h1.trans_lt measure_ball_lt_top
  · set q : ℝ := (2 : ℝ) ^ ((n : ℝ) - γ)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
    have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hterm : ∀ k : ℕ,
        ∫⁻ x in Metric.ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E) ((2 : ℝ) ^ k),
          (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ ≤
          (ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball (0 : E) 1)) * (ENNReal.ofReal q) ^ k := by
      intro k
      set Ak : Set E :=
        Metric.ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E) ((2 : ℝ) ^ k)
      have hAk_meas : MeasurableSet Ak :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hpt : ∀ x ∈ Ak,
          (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) := by
        intro x hx
        have h2k_le : (2 : ℝ) ^ k ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hbase : ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ENNReal.ofReal (Real.exp 1 + ‖x‖) :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos 1])
        rw [← ENNReal.ofReal_rpow_of_pos h2k_pos]
        exact ennreal_rpow_neg_antitone hbase hγ_pos.le
      have hμAk : μ Ak ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ n) * μ (Metric.ball (0 : E) 1) := by
        refine (measure_mono Set.sdiff_subset).trans ?_
        rw [Measure.addHaar_ball_of_pos μ (0 : E) (by positivity)]
      have hreal_eq : ((2 : ℝ) ^ k) ^ (-γ) * ((2 : ℝ) ^ (k + 1)) ^ n = (2 : ℝ) ^ n * q ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) n, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast q k,
          show q ^ (k : ℝ) = (2 : ℝ) ^ (((n : ℝ) - γ) * k) by
            dsimp only [q]; rw [← Real.rpow_mul zero_le_two],
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc
        ∫⁻ x in Ak, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ
          ≤ ∫⁻ _ in Ak, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) ∂μ := setLIntegral_mono' hAk_meas hpt
        _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) * μ Ak := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) *
              (ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ n) * μ (Metric.ball (0 : E) 1)) := by gcongr
        _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ) * ((2 : ℝ) ^ (k + 1)) ^ n) *
              μ (Metric.ball (0 : E) 1) := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        _ = (ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball (0 : E) 1)) *
              (ENNReal.ofReal q) ^ k := by
            rw [hreal_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_pos.le]; ring
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq_lt1))

/-- **Diening's pointwise log-Hölder power-comparison lemma**: for `0 ≤ C`, `0 < r₀`, and `0 < γ`,
there exists a constant `K ≥ 1` such that whenever `r₀ ≤ r`,
`|r - q| ≤ C / Real.log (Real.exp 1 + ‖x‖)`, and `a ≤ 1`,
`a ^ r ≤ ENNReal.ofReal K * a ^ q + (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)`. -/
theorem rpow_le_const_mul_rpow_add_decay {E : Type*} [SeminormedAddCommGroup E]
    {C r₀ γ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : E) {r q : ℝ}, r₀ ≤ r →
      |r - q| ≤ C / Real.log (Real.exp 1 + ‖x‖) →
      ∀ {a : ℝ≥0∞}, a ≤ 1 →
        a ^ r ≤ ENNReal.ofReal K * a ^ q + (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) := by
  set A : ℝ := γ / r₀
  have hA : 0 < A := div_pos hγ hr₀
  set K : ℝ := Real.exp (A * C)
  refine ⟨K, Real.one_le_exp (mul_nonneg hA.le hC), fun x {r q} hr hdiff {a} ha ↦ ?_⟩
  set ex : ℝ := Real.exp 1 + ‖x‖
  have hex_ge : Real.exp 1 ≤ ex := le_add_of_nonneg_right (norm_nonneg x)
  have hex_pos : 0 < ex := (Real.exp_pos 1).trans_le hex_ge
  have hex1 : 1 ≤ ex := (Real.one_le_exp zero_le_one).trans hex_ge
  have hlog_pos : 0 < Real.log ex :=
    zero_lt_one.trans_le (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hex_ge)
  set b : ℝ≥0∞ := (ENNReal.ofReal ex) ^ (-A)
  have hb_pos : 0 < b := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hex_pos) ENNReal.ofReal_ne_top
  rcases le_or_gt a b with hab | hba
  · refine le_trans ?_ le_add_self
    have h1 : a ^ r ≤ b ^ r := ENNReal.rpow_le_rpow hab (hr₀.trans_le hr).le
    have h2 : b ^ r = (ENNReal.ofReal ex) ^ (-A * r) := by dsimp only [b]; rw [← ENNReal.rpow_mul]
    have hexp : -A * r ≤ -γ := by have : A * r₀ = γ := div_mul_cancel₀ γ hr₀.ne'; nlinarith
    exact h1.trans (h2 ▸ ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hex1) hexp)
  · refine le_trans ?_ le_self_add
    have ha0 : a ≠ 0 := (hb_pos.trans hba).ne'
    have ha_top : a ≠ ⊤ := (ha.trans_lt ENNReal.one_lt_top).ne
    rw [show a ^ r = a ^ (r - q) * a ^ q by rw [← ENNReal.rpow_add _ _ ha0 ha_top, sub_add_cancel]]
    refine mul_le_mul_left ?_ (a ^ q)
    have h1 : a ^ (r - q) ≤ a ^ (-|r - q|) :=
      ENNReal.rpow_le_rpow_of_exponent_ge ha (neg_abs_le (r - q))
    have h2 : a ^ (-|r - q|) ≤ b ^ (-|r - q|) := ennreal_rpow_neg_antitone hba.le (abs_nonneg _)
    have h3 : b ^ (-|r - q|) = ENNReal.ofReal (ex ^ (A * |r - q|)) := by
      dsimp only [b]; rw [← ENNReal.rpow_mul, neg_mul_neg, ENNReal.ofReal_rpow_of_pos hex_pos]
    have h4 : ex ^ (A * |r - q|) ≤ K := by
      rw [Real.rpow_def_of_pos hex_pos]
      refine Real.exp_le_exp.mpr ?_
      calc
        Real.log ex * (A * |r - q|)
          ≤ Real.log ex * (A * (C / Real.log ex)) := by gcongr
        _ = A * C := by field_simp [hlog_pos.ne']
    exact (h1.trans h2).trans (h3 ▸ ENNReal.ofReal_le_ofReal h4)

end DecayAndComparison

/-! ### 2. The Maximal-Boundedness Class $\mathcal{B}(E, \mu)$ (`def:varlp-bclass`) -/

section MaximalBoundedClass

/-- The class $\mathcal{B}(E, \mu)$ of admissible variable exponents for which the centred
Hardy–Littlewood maximal operator is bounded on $L^{p(\cdot)}(E, \mu)$. -/
def IsMaximalBoundedVarExp {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (p : E → ℝ) : Prop :=
  IsVariableExponent μ p ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ≥0∞, AEMeasurable u μ →
      enormVarLpNorm p (TauCeti.maximalFunction μ u) μ ≤
        ENNReal.ofReal C * enormVarLpNorm p u μ

/-- Characterization of `MeasureTheory.IsMaximalBoundedVarExp`. -/
@[simp, grind =] theorem isMaximalBoundedVarExp_iff
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E} {p : E → ℝ} :
    IsMaximalBoundedVarExp μ p ↔
      IsVariableExponent μ p ∧
        ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ≥0∞, AEMeasurable u μ →
          enormVarLpNorm p (TauCeti.maximalFunction μ u) μ ≤
            ENNReal.ofReal C * enormVarLpNorm p u μ :=
  Iff.rfl

/-- Underlying `IsVariableExponent` property of an exponent in $\mathcal{B}(E, \mu)$. -/
theorem IsMaximalBoundedVarExp.isVariableExponent
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E} {p : E → ℝ}
    (hp : IsMaximalBoundedVarExp μ p) : IsVariableExponent μ p := hp.1

/-- Almost-everywhere congruence invariance of `MeasureTheory.IsMaximalBoundedVarExp`. -/
theorem IsMaximalBoundedVarExp.congr_ae
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E} {p₁ p₂ : E → ℝ}
    (hp : IsMaximalBoundedVarExp μ p₁) (h : p₁ =ᵐ[μ] p₂) :
    IsMaximalBoundedVarExp μ p₂ := by
  obtain ⟨hp₁, C, hC, hbd⟩ := hp
  refine ⟨hp₁.congr_ae h, C, hC, fun u hu ↦ ?_⟩
  rw [← enormVarLpNorm_congr_exp_ae h, ← enormVarLpNorm_congr_exp_ae h]
  exact hbd u hu

/-- Boundedness of `TauCeti.maximalFunction` on `enormVarLpNorm` for functions taking values in an
arbitrary extended-normed target space `F`. -/
theorem IsMaximalBoundedVarExp.enormVarLpNorm_maximalFunction_le
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [ENorm F]
    {μ : Measure E} {p : E → ℝ} (hp : IsMaximalBoundedVarExp μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → F, AEMeasurable (fun x ↦ ‖f x‖ₑ) μ →
      enormVarLpNorm p (TauCeti.maximalFunction μ f) μ ≤
        ENNReal.ofReal C * enormVarLpNorm p f μ := by
  obtain ⟨_, C, hC, hbd⟩ := hp
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  rw [← TauCeti.maximalFunction_enorm μ f, ← enormVarLpNorm_enorm p f μ]
  exact hbd (fun x ↦ ‖f x‖ₑ) hf

/-- Under an additive Haar measure, `TauCeti.maximalFunction` is finite `μ`-a.e. and its real-valued
representative lies in `MemVarLp p · μ` whenever `p ∈ \mathcal{B}(E, \mu)`. -/
theorem IsMaximalBoundedVarExp.memVarLp_maximalFunction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ}
    (hp : IsMaximalBoundedVarExp μ p) {f : E → F} (hf : MemVarLp p f μ) :
    MemVarLp p (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ := by
  obtain ⟨C, _, hbd⟩ := hp.enormVarLpNorm_maximalFunction_le (F := F)
  have hfin : enormVarLpNorm p (TauCeti.maximalFunction μ f) μ < ⊤ :=
    (hbd f hf.aestronglyMeasurable.eNorm).trans_lt (by
      rw [enormVarLpNorm_eq_eVarLpNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eVarLpNorm_lt_top)
  exact memVarLp_toReal_of_enormVarLpNorm_lt_top hp.isVariableExponent
    (TauCeti.measurable_maximalFunction μ f).aemeasurable hfin

/-- Boundedness of `TauCeti.maximalFunction` on the real-valued Luxemburg seminorm `varLpNorm`
for functions in $L^{p(\cdot)}(E, \mu; F)$ under an additive Haar measure. -/
theorem IsMaximalBoundedVarExp.varLpNorm_maximalFunction_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ} (hp : IsMaximalBoundedVarExp μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → F, MemVarLp p f μ →
      varLpNorm p (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ ≤
        C * varLpNorm p f μ := by
  obtain ⟨C, hC, hbd⟩ := hp.enormVarLpNorm_maximalFunction_le (F := F)
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have h1 : enormVarLpNorm p (TauCeti.maximalFunction μ f) μ ≤
      ENNReal.ofReal C * eVarLpNorm p f μ := by
    simpa only [enormVarLpNorm_eq_eVarLpNorm] using hbd f hf.aestronglyMeasurable.eNorm
  have htop : ENNReal.ofReal C * eVarLpNorm p f μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eVarLpNorm_lt_top.ne
  have heq := eVarLpNorm_toReal_eq_enormVarLpNorm hp.isVariableExponent
    (TauCeti.measurable_maximalFunction μ f).aemeasurable (h1.trans_lt (lt_top_iff_ne_top.mpr htop))
  have h2 := ENNReal.toReal_mono htop (heq.trans_le h1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h2
  simpa only [varLpNorm_def] using h2

private lemma maximalFunction_const_mul_ennreal
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E}
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (u : E → ℝ≥0∞) (x : E) :
    TauCeti.maximalFunction μ (fun y ↦ c * u y) x = c * TauCeti.maximalFunction μ u x := by
  rw [TauCeti.maximalFunction_def, TauCeti.maximalFunction_def, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  simp only [eNorm_eq_self, laverage_eq', lintegral_const_mul' _ _ hc]

end MaximalBoundedClass

/-! ### 3. Cruz-Uribe–Fiorenza–Neugebauer / Nekvinda Theorem (`thm:varlp-maximal`) -/

section GlobalLogHolderMaximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma add_rpow_le_two_rpow_mul {a b : ℝ≥0∞} {r M : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M) :
    (a + b) ^ r ≤ (2 : ℝ≥0∞) ^ M * (a ^ r + b ^ r) := by
  have hsum : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  have h1 : (a + b) ^ r ≤ (2 : ℝ≥0∞) ^ r * (max a b) ^ r := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0]; exact ENNReal.rpow_le_rpow hsum hr0
  have h2 : (2 : ℝ≥0∞) ^ r ≤ (2 : ℝ≥0∞) ^ M :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hrM
  have h3 : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_self
    · rw [max_eq_left hba]; exact le_self_add
  exact h1.trans (mul_le_mul' h2 h3)

private lemma maximalFunction_high_part_rpow_le {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u₁ : E → ℝ≥0∞, Measurable u₁ →
      (∀ y, u₁ y = 0 ∨ 1 < u₁ y) → ∫⁻ y, (u₁ y) ^ p y ∂μ ≤ 1 →
      ∀ x : E, (TauCeti.maximalFunction μ u₁ x) ^ p x ≤
        ENNReal.ofReal K *
          (TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ (p y / ((1 + varExpMin μ p) / 2))) x) ^
            ((1 + varExpMin μ p) / 2) := by
  set pmin : ℝ := varExpMin μ p
  set s : ℝ := (1 + pmin) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hs_lt : s < pmin := by dsimp only [s]; linarith
  set q : E → ℝ := fun y ↦ p y / s
  obtain ⟨K₀, hK₀1, hK₀⟩ :=
    exists_ball_measure_rpow_neg_sub_div_le hp.isVariableExponent hp.isLocalLogHolder le_rfl
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀1
  set K : ℝ := K₀ ^ s
  have hK1 : 1 ≤ K := Real.one_le_rpow hK₀1 hs_pos.le
  refine ⟨K, hK1, fun u₁ hu₁ hu₁_dich hu₁_mod x ↦ ?_⟩
  have hpx_pos : 0 < p x := zero_lt_one.trans_le (hp.one_le_apply x)
  have hpx_ge_s : s ≤ p x := hs_lt.le.trans (hp.varExpMin_le_apply x)
  have hqy_ge1 : ∀ y, 1 ≤ q y := fun y ↦
    (one_le_div hs_pos).mpr (hs_lt.le.trans (hp.varExpMin_le_apply y))
  have hu₁_le_q : ∀ y, u₁ y ≤ (u₁ y) ^ q y := fun y ↦ by
    rcases hu₁_dich y with h0 | h1
    · simp [h0]
    · exact (ENNReal.rpow_one (u₁ y)).symm.trans_le
        (ENNReal.rpow_le_rpow_of_exponent_le h1.le (hqy_ge1 y))
  have hu₁_q_le_p : ∀ y, (u₁ y) ^ q y ≤ (u₁ y) ^ p y := fun y ↦ by
    have hqp : q y ≤ p y := div_le_self (zero_le_one.trans (hp.one_le_apply y)) hs1.le
    rcases hu₁_dich y with h0 | h1
    · simp [h0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (hqy_ge1 y)),
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (hp.one_le_apply y))]
    · exact ENNReal.rpow_le_rpow_of_exponent_le h1.le hqp
  rw [TauCeti.maximalFunction_def]
  have hrpow_iSup :
      (⨆ r : ℝ, ⨆ (_ : 0 < r), ⨍⁻ y in Metric.ball x r, ‖u₁ y‖ₑ ∂μ) ^ p x =
        ⨆ r : ℝ, ⨆ (_ : 0 < r), (⨍⁻ y in Metric.ball x r, u₁ y ∂μ) ^ p x := by
    simp only [eNorm_eq_self]
    have h1 := OrderIso.map_iSup (ENNReal.orderIsoRpow (p x) hpx_pos)
      (fun r : ℝ ↦ ⨆ (_ : 0 < r), ⨍⁻ y in Metric.ball x r, u₁ y ∂μ)
    simp only [ENNReal.orderIsoRpow_apply] at h1
    rw [h1]
    refine iSup_congr fun r ↦ ?_
    simpa only [ENNReal.orderIsoRpow_apply] using
      OrderIso.map_iSup (ENNReal.orderIsoRpow (p x) hpx_pos)
        (fun (_ : 0 < r) ↦ ⨍⁻ y in Metric.ball x r, u₁ y ∂μ)
  rw [hrpow_iSup]
  refine iSup₂_le fun r hr ↦ ?_
  set B : Set E := Metric.ball x r
  have hB0 : 0 < μ B := Metric.measure_ball_pos μ x hr
  have hB_top : μ B ≠ ⊤ := measure_ball_lt_top.ne
  have hI_le_M : ⨍⁻ y in B, (u₁ y) ^ q y ∂μ ≤
      TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x := by
    simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x hr
  rcases le_or_gt 1 (μ B) with hB1 | hB_lt1
  · have havg_le1 : ⨍⁻ y in B, u₁ y ∂μ ≤ 1 := by
      rw [setLAverage_eq]
      have hint : ∫⁻ y in B, u₁ y ∂μ ≤ 1 :=
        (setLIntegral_mono' Metric.isOpen_ball.measurableSet
          fun y _ ↦ (hu₁_le_q y).trans (hu₁_q_le_p y)).trans
          ((setLIntegral_le_lintegral _ _).trans hu₁_mod)
      exact (ENNReal.div_le_iff_le_mul (Or.inl hB0.ne') (Or.inl hB_top)).mpr
        (hint.trans (by simpa using hB1))
    have havg_mono : ⨍⁻ y in B, u₁ y ∂μ ≤ ⨍⁻ y in B, (u₁ y) ^ q y ∂μ :=
      setLAverage_mono_ae _ (.of_forall hu₁_le_q)
    calc
      (⨍⁻ y in B, u₁ y ∂μ) ^ p x
        ≤ (⨍⁻ y in B, u₁ y ∂μ) ^ s := ENNReal.rpow_le_rpow_of_exponent_ge havg_le1 hpx_ge_s
      _ ≤ (TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x) ^ s :=
          ENNReal.rpow_le_rpow (havg_mono.trans hI_le_M) hs_pos.le
      _ ≤ ENNReal.ofReal K * (TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x) ^ s :=
          le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr hK1)
  · obtain ⟨y₀, hy₀, hmin_y₀⟩ :=
      (isCompact_closedBall x r).exists_isMinOn ⟨x, Metric.mem_closedBall_self hr.le⟩
        hp.continuous.continuousOn
    set pB : ℝ := p y₀
    set qB : ℝ := pB / s
    have hpB_ge : pmin ≤ pB := hp.varExpMin_le_apply y₀
    have hpB_pos : 0 < pB := (zero_lt_one.trans hmin).trans_le hpB_ge
    have hpB_le_x : pB ≤ p x := hmin_y₀ (Metric.mem_closedBall_self hr.le)
    have hqB_gt1 : 1 < qB := (one_lt_div hs_pos).mpr (hs_lt.trans_le hpB_ge)
    have hqB_pos : 0 < qB := zero_lt_one.trans hqB_gt1
    have hconj : qB.HolderConjugate (qB / (qB - 1)) := by
      simpa [conjVarExp_apply] using
        holderConjugate_conjVarExp (p := fun _ : Unit ↦ qB) (x := ()) hqB_gt1
    set ν : Measure E := (μ B)⁻¹ • μ.restrict B
    have hν_eq : ∀ g : E → ℝ≥0∞, ∫⁻ y, g y ∂ν = ⨍⁻ y in B, g y ∂μ := fun g ↦ by
      simp only [ν, laverage_eq', Measure.restrict_apply_univ]
    have hholder : ⨍⁻ y in B, u₁ y ∂μ ≤ (⨍⁻ y in B, (u₁ y) ^ qB ∂μ) ^ (1 / qB) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj (g := fun _ ↦ 1) hu₁.aemeasurable
        aemeasurable_const
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at h
      have hν1 : (∫⁻ _ : E, (1 : ℝ≥0∞) ∂ν) ^ (1 / (qB / (qB - 1))) = 1 := by
        rw [hν_eq, setLAverage_const hB0.ne' hB_top, ENNReal.one_rpow]
      rw [hν1, mul_one, hν_eq, hν_eq] at h
      exact h
    have hqB_le_q : ⨍⁻ y in B, (u₁ y) ^ qB ∂μ ≤ ⨍⁻ y in B, (u₁ y) ^ q y ∂μ := by
      rw [setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (setLIntegral_mono' Metric.isOpen_ball.measurableSet ?_) _
      intro y hy
      have hle : qB ≤ q y :=
        div_le_div_of_nonneg_right (hmin_y₀ (Metric.ball_subset_closedBall hy)) hs_pos.le
      rcases hu₁_dich y with h0 | h1
      · simp [h0, ENNReal.zero_rpow_of_pos hqB_pos,
          ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (hqy_ge1 y))]
      · exact ENNReal.rpow_le_rpow_of_exponent_le h1.le hle
    set I : ℝ≥0∞ := ⨍⁻ y in B, (u₁ y) ^ q y ∂μ
    set δ : ℝ := s * ((p x - pB) / pB)
    have hδ0 : 0 ≤ δ := mul_nonneg hs_pos.le (div_nonneg (sub_nonneg.mpr hpB_le_x) hpB_pos.le)
    have hexp_eq : 1 / qB * p x = s + δ := by
      dsimp only [qB, δ]; field_simp [hs_pos.ne', hpB_pos.ne']; ring
    have hI_le_inv : I ≤ (μ B)⁻¹ := by
      dsimp only [I]
      rw [setLAverage_eq, div_eq_mul_inv]
      refine (mul_le_mul_left ?_ (μ B)⁻¹).trans_eq (one_mul _)
      exact (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y _ ↦ hu₁_q_le_p y).trans
        ((setLIntegral_le_lintegral _ _).trans hu₁_mod)
    have hI_δ : I ^ δ ≤ ENNReal.ofReal K := by
      have h1 : I ^ δ ≤ ((μ B)⁻¹) ^ δ := ENNReal.rpow_le_rpow hI_le_inv hδ0
      have h2 : ((μ B)⁻¹) ^ δ = ((μ B) ^ (-(p x - pB) / pB)) ^ s := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul]; congr 1; dsimp only [δ]; ring
      have h3 : (μ B) ^ (-(p x - pB) / pB) ≤ ENNReal.ofReal K₀ := by
        have hmr_pos : 0 < μ.real B := ENNReal.toReal_pos hB0.ne' hB_top
        rw [← ENNReal.ofReal_toReal hB_top, ← measureReal_def, ENNReal.ofReal_rpow_of_pos hmr_pos]
        exact ENNReal.ofReal_le_ofReal
          (hK₀ x hr (by simpa using hB_lt1.le) x (Metric.mem_closedBall_self hr.le) y₀ hy₀)
      calc
        I ^ δ ≤ ((μ B) ^ (-(p x - pB) / pB)) ^ s := h1.trans_eq h2
        _ ≤ (ENNReal.ofReal K₀) ^ s := ENNReal.rpow_le_rpow h3 hs_pos.le
        _ = ENNReal.ofReal K := ENNReal.ofReal_rpow_of_pos hK₀_pos
    calc
      (⨍⁻ y in B, u₁ y ∂μ) ^ p x
        ≤ (I ^ (1 / qB)) ^ p x :=
          ENNReal.rpow_le_rpow
            (hholder.trans (ENNReal.rpow_le_rpow hqB_le_q (by positivity))) hpx_pos.le
      _ = I ^ (s + δ) := by rw [← ENNReal.rpow_mul, hexp_eq]
      _ = I ^ s * I ^ δ := ENNReal.rpow_add_of_nonneg s δ hs_pos.le hδ0
      _ = I ^ δ * I ^ s := mul_comm _ _
      _ ≤ ENNReal.ofReal K * (TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x) ^ s :=
          mul_le_mul' hI_δ (ENNReal.rpow_le_rpow hI_le_M hs_pos.le)

private lemma exists_low_part_modular_bound {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ B₂ : ℝ≥0∞, B₂ < ⊤ ∧ ∀ u₂ : E → ℝ≥0∞, Measurable u₂ →
      (∀ y, u₂ y ≤ 1) → ∫⁻ y, (u₂ y) ^ p y ∂μ ≤ 1 →
      ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ ≤ B₂ := by
  set pInf : ℝ := varExpInfty p
  have hpInf1 : 1 < pInf := hmin.trans_le hp.varExpMin_le_varExpInfty
  obtain ⟨Cinf, hCinf_pos, hinf_bd⟩ := exists_abs_sub_varExpInfty_le hp.isLogHolderAtInfinity
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + 1
  have hγ_gt : (Module.finrank ℝ E : ℝ) < γ := lt_add_one _
  set Iγ : ℝ≥0∞ := ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ
  have hIγ_top : Iγ < ⊤ := lintegral_exp_one_add_norm_rpow_neg_lt_top hγ_gt
  obtain ⟨K₂, _, hcmp⟩ := rpow_le_const_mul_rpow_add_decay (E := E) hCinf_pos.le zero_lt_one
    ((Nat.cast_nonneg _).trans_lt hγ_gt)
  set C_inf : ℝ≥0∞ :=
    ENNReal.ofReal (2 * pInf * (2 : ℝ) ^ (pInf - 1) / (pInf - 1)) * 4 ^ Module.finrank ℝ E
  set B₂ : ℝ≥0∞ := ENNReal.ofReal K₂ * (C_inf * (ENNReal.ofReal K₂ + Iγ)) + Iγ
  have hB₂_top : B₂ < ⊤ := by
    have hCinf : C_inf < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (by norm_num))
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hCinf (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hIγ_top⟩)),
        hIγ_top⟩
  refine ⟨B₂, hB₂_top, fun u₂ hu₂ hu₂_le1 hu₂_mod ↦ ?_⟩
  have hMu₂_le1 : ∀ x, TauCeti.maximalFunction μ u₂ x ≤ 1 := fun x ↦
    TauCeti.maximalFunction_le fun r hr ↦
      (setLAverage_mono_ae _ (.of_forall fun y ↦ by
        simpa only [eNorm_eq_self] using hu₂_le1 y)).trans_eq
        (setLAverage_const (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne 1)
  have hstep1 : ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ ≤
      ENNReal.ofReal K₂ * ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ pInf ∂μ + Iγ := by
    have hm1 : Measurable (fun x ↦ ENNReal.ofReal K₂ * (TauCeti.maximalFunction μ u₂ x) ^ pInf) :=
      ((TauCeti.measurable_maximalFunction μ u₂).pow_const pInf).const_mul _
    calc
      ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal K₂ * (TauCeti.maximalFunction μ u₂ x) ^ pInf +
            (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)) ∂μ :=
          lintegral_mono fun x ↦ hcmp x (hp.one_le_apply x) (hinf_bd x) (hMu₂_le1 x)
      _ = ENNReal.ofReal K₂ * ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ pInf ∂μ + Iγ := by
          rw [lintegral_add_left hm1 _, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hHL := TauCeti.lintegral_rpow_maximalFunction_le μ (f := u₂)
    (by simpa only [eNorm_eq_self] using hu₂.aemeasurable) hpInf1
  simp only [eNorm_eq_self, TauCeti.maximalFunctionConst_def] at hHL
  have hstep2 : ∫⁻ y, (u₂ y) ^ pInf ∂μ ≤ ENNReal.ofReal K₂ + Iγ := by
    have hm2 : Measurable (fun y ↦ ENNReal.ofReal K₂ * (u₂ y) ^ p y) :=
      (hu₂.pow hp.continuous.measurable).const_mul _
    calc
      ∫⁻ y, (u₂ y) ^ pInf ∂μ
        ≤ ∫⁻ y, (ENNReal.ofReal K₂ * (u₂ y) ^ p y +
            (ENNReal.ofReal (Real.exp 1 + ‖y‖)) ^ (-γ)) ∂μ :=
          lintegral_mono fun y ↦
            hcmp y hpInf1.le (by rw [abs_sub_comm]; exact hinf_bd y) (hu₂_le1 y)
      _ = ENNReal.ofReal K₂ * ∫⁻ y, (u₂ y) ^ p y ∂μ + Iγ := by
          rw [lintegral_add_left hm2 _, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K₂ * 1 + Iγ := by gcongr
      _ = ENNReal.ofReal K₂ + Iγ := by rw [mul_one]
  calc
    ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ
      ≤ ENNReal.ofReal K₂ * ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ pInf ∂μ + Iγ := hstep1
    _ ≤ ENNReal.ofReal K₂ * (C_inf * ∫⁻ y, (u₂ y) ^ pInf ∂μ) + Iγ := by gcongr
    _ ≤ ENNReal.ofReal K₂ * (C_inf * (ENNReal.ofReal K₂ + Iγ)) + Iγ := by gcongr

private lemma exists_lintegral_rpow_maximalFunction_le_of_modular_le_one {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : E → ℝ≥0∞, AEMeasurable u μ →
      ∫⁻ y, (u y) ^ p y ∂μ ≤ 1 →
      ∫⁻ x, (TauCeti.maximalFunction μ u x) ^ p x ∂μ ≤ ENNReal.ofReal M := by
  set pmax : ℝ := varExpMax μ p
  set s : ℝ := (1 + varExpMin μ p) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  obtain ⟨K₁, _, hhigh⟩ := maximalFunction_high_part_rpow_le hp hmin
  obtain ⟨B₂, hB₂_top, hlow⟩ := exists_low_part_modular_bound hp hmin
  set C_s : ℝ≥0∞ :=
    ENNReal.ofReal (2 * s * (2 : ℝ) ^ (s - 1) / (s - 1)) * 4 ^ Module.finrank ℝ E
  set B₁ : ℝ≥0∞ := ENNReal.ofReal K₁ * C_s
  set M_enn : ℝ≥0∞ := (2 : ℝ≥0∞) ^ pmax * (B₁ + B₂)
  have h2pmax_top : (2 : ℝ≥0∞) ^ pmax ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp.isVariableExponent.one_le_varExpMax)
      (by norm_num)).ne
  have hM_top : M_enn < ⊤ :=
    ENNReal.mul_lt_top h2pmax_top.lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (by norm_num))), hB₂_top⟩)
  set M : ℝ := max 1 M_enn.toReal
  refine ⟨M, le_max_left _ _, fun u hu hu_mod ↦ ?_⟩
  refine le_trans (b := M_enn) ?_ (by
    rw [← ENNReal.ofReal_toReal hM_top.ne]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _))
  set u' : E → ℝ≥0∞ := hu.mk u
  have hu'_meas : Measurable u' := hu.measurable_mk
  have hu_eq : u =ᵐ[μ] u' := hu.ae_eq_mk
  rw [show TauCeti.maximalFunction μ u = TauCeti.maximalFunction μ u' from
    funext fun _ ↦ TauCeti.maximalFunction_congr_ae (hu_eq.mono fun _ hy ↦ by simp [hy])]
  have hu'_mod : ∫⁻ y, (u' y) ^ p y ∂μ ≤ 1 :=
    le_of_eq_of_le (lintegral_congr_ae (hu_eq.symm.mono fun _ hy ↦ by dsimp only; rw [hy])) hu_mod
  set u₁ : E → ℝ≥0∞ := fun y ↦ if 1 < u' y then u' y else 0
  set u₂ : E → ℝ≥0∞ := fun y ↦ if u' y ≤ 1 then u' y else 0
  have hu₁_meas : Measurable u₁ :=
    Measurable.ite (measurableSet_lt measurable_const hu'_meas) hu'_meas measurable_const
  have hu₂_meas : Measurable u₂ :=
    Measurable.ite (measurableSet_le hu'_meas measurable_const) hu'_meas measurable_const
  have hu'_split : u' = u₁ + u₂ := by
    funext y; dsimp only [Pi.add_apply, u₁, u₂]
    by_cases h1 : 1 < u' y
    · simp [h1, not_le.mpr h1]
    · simp [h1, not_lt.mp h1]
  have hu₁_mod : ∫⁻ y, (u₁ y) ^ p y ∂μ ≤ 1 :=
    (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (by dsimp only [u₁]; split_ifs <;> simp)
      (zero_le_one.trans (hp.one_le_apply y))).trans hu'_mod
  have hu₂_mod : ∫⁻ y, (u₂ y) ^ p y ∂μ ≤ 1 :=
    (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (by dsimp only [u₂]; split_ifs <;> simp)
      (zero_le_one.trans (hp.one_le_apply y))).trans hu'_mod
  have hpart1 : ∫⁻ x, (TauCeti.maximalFunction μ u₁ x) ^ p x ∂μ ≤ B₁ := by
    set q : E → ℝ := fun y ↦ p y / s
    have hu₁q_meas : Measurable (fun y ↦ (u₁ y) ^ q y) :=
      hu₁_meas.pow (hp.continuous.measurable.div_const s)
    have hHL := TauCeti.lintegral_rpow_maximalFunction_le μ (f := fun y ↦ (u₁ y) ^ q y)
      (by simpa only [eNorm_eq_self] using hu₁q_meas.aemeasurable) hs1
    simp only [eNorm_eq_self, TauCeti.maximalFunctionConst_def] at hHL
    calc
      ∫⁻ x, (TauCeti.maximalFunction μ u₁ x) ^ p x ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal K₁ *
            (TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x) ^ s ∂μ :=
          lintegral_mono (hhigh u₁ hu₁_meas
            (fun y ↦ by dsimp only [u₁]; split_ifs with h <;> simp [h]) hu₁_mod)
      _ = ENNReal.ofReal K₁ *
            ∫⁻ x, (TauCeti.maximalFunction μ (fun y ↦ (u₁ y) ^ q y) x) ^ s ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K₁ * (C_s * ∫⁻ y, ((u₁ y) ^ q y) ^ s ∂μ) := by gcongr
      _ = ENNReal.ofReal K₁ * (C_s * ∫⁻ y, (u₁ y) ^ p y ∂μ) := by
          congr 2
          exact lintegral_congr fun y ↦ by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hs_pos.ne']
      _ ≤ ENNReal.ofReal K₁ * (C_s * 1) := by gcongr
      _ = B₁ := by rw [mul_one]
  have hpart2 : ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ ≤ B₂ :=
    hlow u₂ hu₂_meas (fun y ↦ by dsimp only [u₂]; by_cases h : u' y ≤ 1 <;> simp [h]) hu₂_mod
  have hcombine : ∀ x, (TauCeti.maximalFunction μ u' x) ^ p x ≤
      (2 : ℝ≥0∞) ^ pmax * ((TauCeti.maximalFunction μ u₁ x) ^ p x +
        (TauCeti.maximalFunction μ u₂ x) ^ p x) := fun x ↦ by
    have hadd : TauCeti.maximalFunction μ u' x ≤
        TauCeti.maximalFunction μ u₁ x + TauCeti.maximalFunction μ u₂ x := by
      rw [hu'_split]
      exact TauCeti.maximalFunction_add_le
        (by simpa only [eNorm_eq_self] using hu₁_meas.aemeasurable) x
    exact (ENNReal.rpow_le_rpow hadd (zero_le_one.trans (hp.one_le_apply x))).trans
      (add_rpow_le_two_rpow_mul (zero_le_one.trans (hp.one_le_apply x)) (hp.apply_le_varExpMax x))
  have hm_u₁ : Measurable (fun x ↦ (TauCeti.maximalFunction μ u₁ x) ^ p x) :=
    (TauCeti.measurable_maximalFunction μ u₁).pow hp.continuous.measurable
  calc
    ∫⁻ x, (TauCeti.maximalFunction μ u' x) ^ p x ∂μ
      ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ pmax * ((TauCeti.maximalFunction μ u₁ x) ^ p x +
          (TauCeti.maximalFunction μ u₂ x) ^ p x) ∂μ := lintegral_mono hcombine
    _ = (2 : ℝ≥0∞) ^ pmax * ((∫⁻ x, (TauCeti.maximalFunction μ u₁ x) ^ p x ∂μ) +
          ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ) := by
        rw [lintegral_const_mul' _ _ h2pmax_top, lintegral_add_left hm_u₁]
    _ ≤ (2 : ℝ≥0∞) ^ pmax * (B₁ + B₂) := by gcongr

/-- **Cruz-Uribe–Fiorenza–Neugebauer / Nekvinda maximal theorem**: every globally log-Hölder
continuous variable exponent `p` with `1 < varExpMin μ p` on a nontrivial finite-dimensional real
normed space with an additive Haar measure belongs to $\mathcal{B}(E, \mu)$. -/
theorem IsGlobalLogHolderVarExp.isMaximalBoundedVarExp {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    IsMaximalBoundedVarExp μ p := by
  obtain ⟨M, hM1, hmod_bd⟩ := exists_lintegral_rpow_maximalFunction_le_of_modular_le_one hp hmin
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨hp.isVariableExponent, M, hM_pos, fun u hu ↦ ?_⟩
  set lam : ℝ≥0∞ := enormVarLpNorm p u μ
  rcases eq_or_ne lam 0 with hlam0 | hlam_ne0
  · have hu0 : u =ᵐ[μ] 0 := (enormVarLpNorm_ennreal_eq_zero_iff hp.isVariableExponent hu).mp hlam0
    have hMu0 : TauCeti.maximalFunction μ u = 0 := by
      funext x
      have h := TauCeti.maximalFunction_congr_ae (f := u) (g := (0 : E → ℝ≥0∞))
        (hu0.mono fun y hy ↦ by simp [hy]) (x := x)
      simpa using h
    rw [hMu0, enormVarLpNorm_zero hp.isVariableExponent]
    exact zero_le
  rcases eq_or_ne lam ⊤ with hlam_top | hlam_ne_top
  · rw [hlam_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM_pos).ne']
    exact le_top
  have hlam_pos : 0 < lam := pos_iff_ne_zero.mpr hlam_ne0
  have hlam_lt_top : lam < ⊤ := lt_top_iff_ne_top.mpr hlam_ne_top
  have hinv_top : lam⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hlam_ne0
  set v : E → ℝ≥0∞ := fun y ↦ lam⁻¹ * u y
  have hv_mod : ∫⁻ y, (v y) ^ p y ∂μ ≤ 1 := by
    have h := enormVarLpModular_div_enormVarLpNorm_le_one hp.isVariableExponent hlam_pos hlam_lt_top
    simpa only [v, eNorm_eq_self, div_eq_mul_inv, mul_comm (u _)] using h
  have hMv_mod : ∫⁻ x, ‖TauCeti.maximalFunction μ v x‖ₑ ^ p x ∂μ ≤ ENNReal.ofReal M := by
    simpa only [eNorm_eq_self] using hmod_bd v (hu.const_mul lam⁻¹) hv_mod
  have hMv_norm : enormVarLpNorm p (TauCeti.maximalFunction μ v) μ ≤ ENNReal.ofReal M :=
    enormVarLpNorm_le_of_modular_le hp.isVariableExponent hMv_mod (ENNReal.one_le_ofReal.mpr hM1)
      ENNReal.ofReal_lt_top
  have hMv_eq : TauCeti.maximalFunction μ v = fun x ↦ lam⁻¹ * TauCeti.maximalFunction μ u x :=
    funext fun x ↦ maximalFunction_const_mul_ennreal lam⁻¹ hinv_top u x
  rw [hMv_eq, enormVarLpNorm_const_mul hp.isVariableExponent hinv_top] at hMv_norm
  have hmul := mul_le_mul_right hMv_norm lam
  rw [← mul_assoc, ENNReal.mul_inv_cancel hlam_ne0 hlam_ne_top, one_mul, mul_comm lam] at hmul
  exact hmul

/-- Conjugate stability on $\mathcal{P}^{\log}_+$: if `p` is globally log-Hölder with
`1 < varExpMin μ p`, then `MeasureTheory.conjVarExp p` also belongs to $\mathcal{B}(E, \mu)$. -/
theorem IsGlobalLogHolderVarExp.conjVarExp_isMaximalBoundedVarExp {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    IsMaximalBoundedVarExp μ (MeasureTheory.conjVarExp p) := by
  have hp' := hp.conjVarExp hmin
  have hmin' : 1 < varExpMin μ (MeasureTheory.conjVarExp p) := by
    rw [varExpMin_conjVarExp hp.isVariableExponent hmin]
    have hpmax : 1 < varExpMax μ p := hmin.trans_le hp.isVariableExponent.varExpMin_le_varExpMax
    exact (one_lt_div (sub_pos.mpr hpmax)).mpr (by linarith)
  exact hp'.isMaximalBoundedVarExp hmin'

/-- Every constant exponent `q > 1` belongs to $\mathcal{B}(E, \mu)$. -/
theorem isMaximalBoundedVarExp_const {q : ℝ} (hq : 1 < q) :
    IsMaximalBoundedVarExp μ (fun _ : E ↦ q) :=
  (isGlobalLogHolderVarExp_const μ hq.le).isMaximalBoundedVarExp
    (by rwa [varExpMin_const μ (zero_le_one.trans hq.le)])

/-- Non-constant radial witness in $\mathcal{B}(E, \mu)$: `radialLogHolderVarExp c ε` belongs to
$\mathcal{B}(E, \mu)$ for every `1 < c` and `0 < ε`. -/
theorem isMaximalBoundedVarExp_radialLogHolderVarExp {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    IsMaximalBoundedVarExp μ (radialLogHolderVarExp c ε) :=
  (isGlobalLogHolderVarExp_radialLogHolderVarExp μ hc.le hε).isMaximalBoundedVarExp
    (by rwa [varExpMin_radialLogHolderVarExp μ hc.le hε])

end GlobalLogHolderMaximal

/-! ### 4. Izuki's Conjugate Ball Product from $\mathcal{B}(E, \mu)$ (`thm:varlp-izuki-bclass`) -/

section IzukiFromBClass

private lemma setLIntegral_inv_eVarLpNorm_indicator_eq_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) :
    ∫⁻ y in S, ((eVarLpNorm p (S.indicator (1 : α → ℝ)) μ)⁻¹) ^ p y ∂μ = 1 := by
  set lam : ℝ≥0∞ := eVarLpNorm p (S.indicator (1 : α → ℝ)) μ
  have hlam0 : 0 < lam := eVarLpNorm_indicator_one_pos hp hS hS0 hS_top
  have hlam_top : lam < ⊤ := eVarLpNorm_indicator_one_lt_top hp hS hS0 hS_top
  refine le_antisymm ?_ ?_
  · have h := eVarLpModular_div_eVarLpNorm_le_one hp hlam0 hlam_top
    rwa [lintegral_indicator_one_div_rpow hp hS lam] at h
  · set pmax : ℝ := varExpMax μ p
    have hpmax0 : 0 ≤ pmax := zero_le_one.trans hp.one_le_varExpMax
    have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (ENNReal.ofReal t) ^ pmax ≤ ∫⁻ y in S, (lam⁻¹) ^ p y ∂μ := fun t ⟨ht0, ht1⟩ ↦ by
      set η : ℝ≥0∞ := ENNReal.ofReal t * lam
      have ht_pos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht0
      have ht_lt1 : ENNReal.ofReal t < 1 := ENNReal.ofReal_lt_one.mpr ht1
      have hη0 : 0 < η := ENNReal.mul_pos ht_pos.ne' hlam0.ne'
      have hη_top : η < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlam_top
      have hη_lt : η < lam :=
        calc
          η = lam * ENNReal.ofReal t := mul_comm _ _
          _ < lam * 1 := ENNReal.mul_lt_mul_right hlam0.ne' hlam_top.ne ht_lt1
          _ = lam := mul_one lam
      have hgt1 : 1 < ∫⁻ y in S, (η⁻¹) ^ p y ∂μ := by
        rw [← lintegral_indicator_one_div_rpow hp hS η]
        by_contra! hle
        exact hη_lt.not_ge ((eVarLpNorm_le_iff hp hη0 hη_top).mpr hle)
      have hpt : ∀ᵐ y ∂μ.restrict S,
          (η⁻¹) ^ p y ≤ ((ENNReal.ofReal t)⁻¹) ^ pmax * (lam⁻¹) ^ p y := by
        filter_upwards [ae_restrict_of_ae hp.ae_mem_Icc] with y ⟨hy_lo, hy_hi⟩
        have hpy0 : 0 ≤ p y := (zero_le_one.trans hp.one_le_varExpMin).trans hy_lo
        have hη_inv : η⁻¹ = (ENNReal.ofReal t)⁻¹ * lam⁻¹ :=
          ENNReal.mul_inv (Or.inl ht_pos.ne') (Or.inl ENNReal.ofReal_ne_top)
        rw [hη_inv, ENNReal.mul_rpow_of_nonneg _ _ hpy0]
        exact mul_le_mul_left
          (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_inv.mpr ht_lt1.le) hy_hi) _
      have hstep : 1 ≤ ((ENNReal.ofReal t)⁻¹) ^ pmax * ∫⁻ y in S, (lam⁻¹) ^ p y ∂μ := by
        refine hgt1.le.trans ((lintegral_mono_ae hpt).trans ?_)
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg hpmax0 (ENNReal.inv_ne_top.mpr ht_pos.ne')).ne]
      have hmul := mul_le_mul_right hstep ((ENNReal.ofReal t) ^ pmax)
      rw [mul_one, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hpmax0,
        ENNReal.mul_inv_cancel ht_pos.ne' ENNReal.ofReal_ne_top, ENNReal.one_rpow, one_mul] at hmul
      exact hmul
    have htend : Tendsto (fun t : ℝ ↦ (ENNReal.ofReal t) ^ pmax) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun t : ℝ ↦ (ENNReal.ofReal t) ^ pmax) :=
        ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
      simpa only [ENNReal.ofReal_one, ENNReal.one_rpow] using
        (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hbd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Izuki's conjugate ball-product bound from $\mathcal{B}(E, \mu)$**: if
`p ∈ \mathcal{B}(E, \mu)` satisfies `1 < varExpMin μ p`, then there exists `C > 0` such that
every open ball `B = Metric.ball x₀ r` (`r > 0`) satisfies
`eVarLpNorm p (B.indicator 1) μ * eVarLpNorm (conjVarExp p) (B.indicator 1) μ ≤`
`ENNReal.ofReal C * μ B`. -/
theorem IsMaximalBoundedVarExp.exists_eVarLpNorm_indicator_ball_mul_conjVarExp_le {p : E → ℝ}
    (hp : IsMaximalBoundedVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ *
          eVarLpNorm (conjVarExp p) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r) := by
  obtain ⟨hp_var, C₀, hC₀, hM_bd⟩ := hp
  have hp' : IsVariableExponent μ (conjVarExp p) := hp_var.conjVarExp hmin
  set n : ℕ := Module.finrank ℝ E
  refine ⟨C₀ * (2 : ℝ) ^ n, by positivity, fun x₀ {r} hr ↦ ?_⟩
  set B : Set E := Metric.ball x₀ r
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB0 : 0 < μ B := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := measure_ball_lt_top.ne
  set lam : ℝ≥0∞ := eVarLpNorm (conjVarExp p) (B.indicator (1 : E → ℝ)) μ
  have hlam0 : 0 < lam := eVarLpNorm_indicator_one_pos hp' hB_meas hB0 hB_top
  have hlam_top : lam < ⊤ := eVarLpNorm_indicator_one_lt_top hp' hB_meas hB0 hB_top
  have hmod1 : ∫⁻ y in B, (lam⁻¹) ^ conjVarExp p y ∂μ = 1 :=
    setLIntegral_inv_eVarLpNorm_indicator_eq_one hp' hB_meas hB0 hB_top
  set u : E → ℝ≥0∞ := B.indicator fun y ↦ lam ^ (1 - conjVarExp p y)
  have hu_meas : AEMeasurable u μ := by
    have hcont : Continuous fun t : ℝ ↦ lam ^ t := by
      have hlam_pos : 0 < lam.toReal := ENNReal.toReal_pos hlam0.ne' hlam_top.ne
      have hfun : (fun t : ℝ ↦ lam ^ t) = fun t : ℝ ↦ ENNReal.ofReal (lam.toReal ^ t) := by
        funext t
        rw [← ENNReal.ofReal_rpow_of_pos hlam_pos, ENNReal.ofReal_toReal hlam_top.ne]
      rw [hfun]
      exact ENNReal.continuous_ofReal.comp (Real.continuous_const_rpow hlam_pos.ne')
    exact (hcont.measurable.comp_aemeasurable (aemeasurable_const.sub hp'.aemeasurable)).indicator
      hB_meas
  have hu_norm_le1 : enormVarLpNorm p u μ ≤ 1 := by
    rw [enormVarLpNorm_le_one_iff hp_var, enormVarLpModular_def]
    have hpt : (fun y ↦ ‖u y‖ₑ ^ p y) =ᵐ[μ]
        B.indicator (fun y ↦ (lam⁻¹) ^ conjVarExp p y) := by
      filter_upwards [hp_var.ae_mem_Icc] with y ⟨hy_lo, _⟩
      have hpy1 : 1 < p y := hmin.trans_le hy_lo
      by_cases hyB : y ∈ B
      · simp only [u, eNorm_eq_self, Set.indicator_of_mem hyB, ← ENNReal.rpow_mul,
          ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        congr 1; rw [conjVarExp_apply]
        have hsub : p y - 1 ≠ 0 := (sub_pos.mpr hpy1).ne'
        field_simp [hsub]; ring
      · simp [u, hyB, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hpy1)]
    rw [lintegral_congr_ae hpt, lintegral_indicator hB_meas, hmod1]
  have hu_int : ∫⁻ y in B, u y ∂μ = lam := by
    have hpt : ∀ y ∈ B, u y = lam * (lam⁻¹) ^ conjVarExp p y := fun y hy ↦ by
      simp only [u, Set.indicator_of_mem hy]
      rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hlam0.ne' hlam_top.ne, ENNReal.rpow_one,
        ENNReal.rpow_neg, ENNReal.inv_rpow]
    rw [setLIntegral_congr_fun hB_meas hpt, lintegral_const_mul' _ _ hlam_top.ne, hmod1, mul_one]
  set D : ℝ≥0∞ := (2 : ℝ≥0∞) ^ n * μ B
  have hD0 : D ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hB0.ne'
  have hD_top : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hB_top
  have hpt_M : ∀ x : E, (lam / D) * ‖B.indicator (1 : E → ℝ) x‖ₑ ≤
      TauCeti.maximalFunction μ u x := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, eNorm_one, mul_one]
      have h := TauCeti.setLIntegral_ball_le_two_pow_mul_measure_mul_maximalFunction μ u hx
      simp only [eNorm_eq_self] at h; rw [hu_int] at h
      exact (ENNReal.div_le_iff_le_mul (Or.inl hD0) (Or.inl hD_top)).mpr
        (by simpa only [D, mul_comm] using h)
    · simp [hx]
  have hnorm_le : (lam / D) * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ ≤ ENNReal.ofReal C₀ := by
    calc
      (lam / D) * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ
        = (lam / D) * enormVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by
          rw [enormVarLpNorm_eq_eVarLpNorm]
      _ = enormVarLpNorm p (fun x ↦ (lam / D) * ‖B.indicator (1 : E → ℝ) x‖ₑ) μ := by
          rw [enormVarLpNorm_const_mul hp_var (ENNReal.div_ne_top hlam_top.ne hD0),
            enormVarLpNorm_enorm]
      _ ≤ enormVarLpNorm p (TauCeti.maximalFunction μ u) μ :=
          enormVarLpNorm_mono_ae hp_var.ae_nonneg (.of_forall fun x ↦ by
            simpa only [eNorm_eq_self] using hpt_M x)
      _ ≤ ENNReal.ofReal C₀ * enormVarLpNorm p u μ := hM_bd u hu_meas
      _ ≤ ENNReal.ofReal C₀ * 1 := by gcongr
      _ = ENNReal.ofReal C₀ := mul_one _
  have hmul := mul_le_mul_left hnorm_le D
  have hleft : (lam / D) * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ * D =
      eVarLpNorm p (B.indicator (1 : E → ℝ)) μ * lam := by
    rw [mul_right_comm, ENNReal.div_mul_cancel hD0 hD_top, mul_comm]
  have hright : ENNReal.ofReal C₀ * D = ENNReal.ofReal (C₀ * (2 : ℝ) ^ n) * μ B := by
    dsimp only [D]
    rw [← mul_assoc, ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  rw [hleft, hright] at hmul
  exact hmul

/-- **Izuki's conjugate closed-ball product bound from $\mathcal{B}(E, \mu)$**. -/
theorem IsMaximalBoundedVarExp.exists_eVarLpNorm_indicator_closedBall_mul_conjVarExp_le
    [Nontrivial E] {p : E → ℝ} (hp : IsMaximalBoundedVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ *
          eVarLpNorm (conjVarExp p) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal C * μ (Metric.closedBall x₀ r) := by
  obtain ⟨C, hC, hbd⟩ := hp.exists_eVarLpNorm_indicator_ball_mul_conjVarExp_le hmin
  refine ⟨C, hC, fun x₀ {r} hr ↦ ?_⟩
  rw [eVarLpNorm_indicator_closedBall_eq_ball, eVarLpNorm_indicator_closedBall_eq_ball,
    μ.addHaar_closedBall_eq_addHaar_ball x₀ r]
  exact hbd x₀ hr

end IzukiFromBClass

end MeasureTheory
