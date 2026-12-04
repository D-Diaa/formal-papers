module

public import PaperLib.Analysis.VariableExponent.Maximal
public import TauCeti.MeasureTheory.Integral.RieszPotential

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fractional Integral (Riesz Potential) Boundedness on Variable Lebesgue Spaces

This module proves the Capone–Cruz-Uribe–Fiorenza / Diening–Harjulehto–Hästö–Růžička fractional
integral theorem on variable-exponent Lebesgue spaces $L^{p(\cdot)}(E, \mu)$ under standard Lean
axioms, together with its ball-indicator norm shift corollaries:

1. **Riesz potential boundedness on $\mathcal{P}^{\log}_+(E, \mu)$**: if $E$ is a nontrivial
   finite-dimensional real normed space of dimension $n = \dim_{\mathbb{R}} E$ with an additive
   Haar measure $\mu$, $0 < \theta$, $p_1 \in \mathcal{P}^{\log}(E, \mu)$ satisfies
   $1 < (p_1)_-$ and $(p_1)_+ < n / \theta$, and $1 / p_2(x) = 1 / p_1(x) - \theta / n$
   everywhere, then `TauCeti.rieszPotential μ θ` maps $L^{p_1(\cdot)}(E, \mu)$ boundedly into
   $L^{p_2(\cdot)}(E, \mu)$ (`exists_enormVarLpNorm_rieszPotential_ennreal_le`,
   `exists_enormVarLpNorm_rieszPotential_le`, `exists_varLpNorm_rieszPotential_le`,
   `MemVarLp.rieszPotential`), as does the Bochner-integral Riesz potential operator for
   vector-valued functions (`exists_eVarLpNorm_integral_rieszKernel_le`).
2. **Ball-indicator lower bound and norm shift**: pointwise domination of ball indicators by the
   Riesz potential (`ball_indicator_le_rieszPotential`,
   `closedBall_indicator_le_rieszPotential`) yields the uniform radius shift
   $r^\theta \lVert \mathbf{1}_B \rVert_{L^{p_2(\cdot)}}
   \le C \lVert \mathbf{1}_B \rVert_{L^{p_1(\cdot)}}$
   (`exists_eVarLpNorm_indicator_ball_rpow_le`,
   `exists_eVarLpNorm_indicator_closedBall_rpow_le`) and, via Izuki's conjugate ball-product
   equivalence, the dual conjugate shift
   $\lVert \mathbf{1}_B \rVert_{L^{p_1'(\cdot)}} r^\theta
   \le C \lVert \mathbf{1}_B \rVert_{L^{p_2'(\cdot)}}$ and its reciprocal form
   (`exists_eVarLpNorm_indicator_ball_conjVarExp_mul_rpow_le`,
   `exists_eVarLpNorm_indicator_closedBall_conjVarExp_mul_rpow_le`,
   `exists_inv_eVarLpNorm_indicator_closedBall_conjVarExp_le`).
3. **Non-vacuity witnesses**: explicit constant-exponent and non-constant radial log-Hölder
   instances (`exists_enormVarLpNorm_rieszPotential_const_le`,
   `exists_enormVarLpNorm_rieszPotential_radialLogHolderVarExp_le`).

## Main declarations

* `MeasureTheory.exists_enormVarLpNorm_rieszPotential_ennreal_le`,
  `MeasureTheory.exists_enormVarLpNorm_rieszPotential_le`,
  `MeasureTheory.exists_varLpNorm_rieszPotential_le`,
  `MeasureTheory.MemVarLp.rieszPotential`,
  `MeasureTheory.exists_eVarLpNorm_integral_rieszKernel_le`: Riesz potential boundedness on
  variable Lebesgue spaces.
* `MeasureTheory.ball_indicator_le_rieszPotential`,
  `MeasureTheory.closedBall_indicator_le_rieszPotential`,
  `MeasureTheory.exists_eVarLpNorm_indicator_ball_rpow_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_closedBall_rpow_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_ball_conjVarExp_mul_rpow_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_closedBall_conjVarExp_mul_rpow_le`,
  `MeasureTheory.exists_inv_eVarLpNorm_indicator_closedBall_conjVarExp_le`: ball-indicator
  lower bounds and primal/conjugate radius shifts.
* `MeasureTheory.exists_enormVarLpNorm_rieszPotential_const_le`,
  `MeasureTheory.exists_enormVarLpNorm_rieszPotential_radialLogHolderVarExp_le`: constant and
  radial log-Hölder witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private noncomputable def tailKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (z : E) : ℝ≥0∞ :=
  if 1 ≤ ‖z‖ then ‖z‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) else 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### 1. Auxiliary Elementary, Sobolev-Exponent, and Tail-Kernel Lemmas -/

section Helpers

private lemma ennreal_rpow_neg_antitone' {a b : ℝ≥0∞} {t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    b ^ (-t) ≤ a ^ (-t) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab ht)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rieszKer_le_of_le {x y : E} {ρ θ n : ℝ} (hρ : 0 < ρ) (hθn : θ ≤ n)
    (hxy : ρ ≤ ‖x - y‖) : ‖x - y‖ₑ ^ (θ - n) ≤ ENNReal.ofReal (ρ ^ (θ - n)) := by
  rw [← ENNReal.ofReal_rpow_of_pos hρ, show θ - n = -(n - θ) by ring, ← ofReal_norm]
  exact ennreal_rpow_neg_antitone' (ENNReal.ofReal_le_ofReal hxy) (sub_nonneg.mpr hθn)

private lemma add_add_rpow_le_three_pow (a b c : ℝ≥0∞) {p pmax : ℝ}
    (hp0 : 0 ≤ p) (hpmax : p ≤ pmax) :
    (a + b + c) ^ p ≤ (3 : ℝ≥0∞) ^ pmax * (a ^ p + b ^ p + c ^ p) := by
  set m : ℝ≥0∞ := max a (max b c)
  have hle : a + b + c ≤ 3 * m := by
    have h3 : (3 : ℝ≥0∞) * m = m + m + m := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    rw [h3]
    exact add_le_add (add_le_add (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hm : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
    rcases le_total a (max b c) with h1 | h1
    · rw [show m = max b c from max_eq_right h1]
      rcases le_total b c with h2 | h2
      · rw [max_eq_right h2]; exact le_add_self
      · rw [max_eq_left h2]; exact le_add_self.trans le_self_add
    · rw [show m = a from max_eq_left h1]; exact le_self_add.trans le_self_add
  calc
    (a + b + c) ^ p ≤ (3 * m) ^ p := ENNReal.rpow_le_rpow hle hp0
    _ = (3 : ℝ≥0∞) ^ p * m ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0
    _ ≤ (3 : ℝ≥0∞) ^ pmax * (a ^ p + b ^ p + c ^ p) :=
        mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hpmax) hm

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma rieszPotential_const_mul_ennreal (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (θ : ℝ) (u : E → ℝ≥0∞) (x : E) :
    TauCeti.rieszPotential μ θ (fun y ↦ c * u y) x = c * TauCeti.rieszPotential μ θ u x := by
  rw [TauCeti.rieszPotential_def, TauCeti.rieszPotential_def, ← lintegral_const_mul' _ _ hc]
  congr 1 with y; simp only [eNorm_eq_self]; ring

private lemma lintegral_compl_ball_enorm_rpow_neg_lt_top
    {α : ℝ} (hα : (Module.finrank ℝ E : ℝ) < α) :
    ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-α) ∂μ < ⊤ := by
  have hα0 : 0 < α := (Nat.cast_nonneg _).trans_lt hα
  set c : ℝ := Real.exp 1 + 1
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ z ∈ (Metric.ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-α) ≤
      ENNReal.ofReal (c ^ α) * (ENNReal.ofReal (Real.exp 1 + ‖z‖)) ^ (-α) := fun z hz ↦ by
    have hz1 : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hle' := ennreal_rpow_neg_antitone'
      (ENNReal.ofReal_le_ofReal (show Real.exp 1 + ‖z‖ ≤ c * ‖z‖ by
        dsimp only [c]; nlinarith [Real.exp_pos 1])) hα0.le
    have hmul : (ENNReal.ofReal (c * ‖z‖)) ^ (-α) =
        ENNReal.ofReal (c ^ (-α)) * ‖z‖ₑ ^ (-α) := by
      rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos hc_pos, ofReal_norm]
    have hinv : ENNReal.ofReal (c ^ α) * ENNReal.ofReal (c ^ (-α)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc_pos, add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc
      ‖z‖ₑ ^ (-α) = (ENNReal.ofReal (c ^ α) * ENNReal.ofReal (c ^ (-α))) * ‖z‖ₑ ^ (-α) := by
        rw [hinv, one_mul]
      _ = ENNReal.ofReal (c ^ α) * (ENNReal.ofReal (c * ‖z‖)) ^ (-α) := by rw [hmul, mul_assoc]
      _ ≤ ENNReal.ofReal (c ^ α) * (ENNReal.ofReal (Real.exp 1 + ‖z‖)) ^ (-α) := by gcongr
  have hlt := lintegral_exp_one_add_norm_rpow_neg_lt_top (μ := μ) hα
  exact ((setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl hpt).trans
    (setLIntegral_le_lintegral _ _)).trans_lt (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)

end Helpers

section TailHelpers

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma measurable_tailKernel (θ : ℝ) : Measurable (tailKernel E θ) :=
  Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
    (continuous_eNorm.measurable.pow_const _) measurable_const

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma setLIntegral_compl_ball_eq_tailKernel (θ : ℝ) (u : E → ℝ≥0∞) (x : E) :
    ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u y ∂μ =
      ∫⁻ y, tailKernel E θ (x - y) * u y ∂μ := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet.compl]
  congr 1 with y
  have hmem : y ∈ (Metric.ball x 1)ᶜ ↔ 1 ≤ ‖x - y‖ := by
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  by_cases hy : y ∈ (Metric.ball x 1)ᶜ
  · simp [Set.indicator_of_mem hy, tailKernel, hmem.mp hy]
  · simp [Set.indicator_of_notMem hy, tailKernel, mt hmem.mpr hy]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma lintegral_tailKernel_rpow_eq (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ z : E, (tailKernel E θ z) ^ q ∂μ =
      ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-(((Module.finrank ℝ E : ℝ) - θ) * q)) ∂μ := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet.compl]
  congr 1 with z
  have hmem : z ∈ (Metric.ball (0 : E) 1)ᶜ ↔ 1 ≤ ‖z‖ := by
    simp [Metric.mem_ball, dist_zero_right]
  by_cases hz : z ∈ (Metric.ball (0 : E) 1)ᶜ
  · simp only [Set.indicator_of_mem hz, tailKernel, hmem.mp hz, ↓reduceIte, ← ENNReal.rpow_mul]
    congr 1; ring
  · simp [hz, tailKernel, mt hmem.mpr hz, ENNReal.zero_rpow_of_pos hq]

private lemma sobolev_varExp_props [Nontrivial E] {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    θ < (Module.finrank ℝ E : ℝ) ∧
      (θ / (Module.finrank ℝ E : ℝ)) * varExpMax μ p₁ < 1 ∧
      IsGlobalLogHolderVarExp μ p₂ ∧ 1 < varExpMin μ p₂ := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hθn : θ < (Module.finrank ℝ E : ℝ) := (one_lt_div hθ).mp
    ((hmin₁.trans_le hp₁.isVariableExponent.varExpMin_le_varExpMax).trans hmax₁)
  have hθ_max : (θ / (Module.finrank ℝ E : ℝ)) * varExpMax μ p₁ < 1 := by
    have h1 := (lt_div_iff₀ hθ).mp hmax₁
    rw [div_mul_eq_mul_div, div_lt_one hn_pos]; linarith
  have hp₂ : IsGlobalLogHolderVarExp μ p₂ := hp₁.of_inv_sub_const (by positivity) hθ_max hrel
  have hmin₂ : 1 < varExpMin μ p₂ := by
    refine hmin₁.trans_le ((hp₂.isVariableExponent.le_varExpMin_iff).mpr
      (Filter.Eventually.of_forall fun x ↦ ?_))
    have hp₁x : 0 < p₁ x := zero_lt_one.trans_le (hp₁.one_le_apply x)
    have hp₂x : 0 < p₂ x := zero_lt_one.trans_le (hp₂.one_le_apply x)
    have hinv : 1 / p₂ x ≤ 1 / p₁ x := by rw [hrel x]; linarith [div_pos hθ hn_pos]
    exact (hp₁.varExpMin_le_apply x).trans ((one_div_le_one_div hp₂x hp₁x).mp hinv)
  exact ⟨hθn, hθ_max, hp₂, hmin₂⟩

end TailHelpers

/-! ### 2. Three-Piece Hedberg–Diening Modular Bound (`lem:varlp-frac-local`) -/

section ModularBound

variable [Nontrivial E]

private lemma setLIntegral_ball_rieszKernel_le_maximalFunction
    {θ : ℝ} (hθ : 0 < θ) (hθn : θ < (Module.finrank ℝ E : ℝ)) :
    ∃ C_in : ℝ≥0∞, 0 < C_in ∧ C_in ≠ ⊤ ∧
      ∀ (u : E → ℝ≥0∞) (x : E) {r : ℝ}, 0 < r →
        ∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u y ∂μ ≤
          C_in * ENNReal.ofReal (r ^ θ) * TauCeti.maximalFunction μ u x := by
  set n : ℕ := Module.finrank ℝ E
  set q : ℝ := (2 : ℝ) ^ (-θ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ)
  set C_in : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) - θ)) * μ (Metric.ball (0 : E) 1) *
      (1 - ENNReal.ofReal q)⁻¹
  have hC_pos : 0 < C_in :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (Metric.measure_ball_pos μ (0 : E) one_pos).ne').ne'
      (ENNReal.inv_pos.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).ne'
  have hC_top : C_in ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq_lt1)).ne')
  refine ⟨C_in, hC_pos, hC_top, fun u x {r} hr ↦ ?_⟩
  set S : ℕ → Set E := fun k ↦
    Metric.ball x (2 * r * (2 : ℝ)⁻¹ ^ k) \ Metric.ball x (r * (2 : ℝ)⁻¹ ^ (k + 1))
  have hcover : Metric.ball x r \ {x} ⊆ ⋃ k : ℕ, S k := by
    intro y hy
    have hdy_lt : dist y x < r := by simpa [Metric.mem_ball] using hy.1
    have hdy_pos : 0 < dist y x := dist_pos.mpr (by simpa using hy.2)
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hdy_pos).mpr hdy_lt.le) one_lt_two
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have h1 : dist y x ≤ r * (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact (mul_comm _ _).trans_le ((le_div_iff₀ hdy_pos).mp hk1)
      have hlt : r * (2 : ℝ)⁻¹ ^ k < 2 * r * (2 : ℝ)⁻¹ ^ k := by
        have hpos : 0 < r * (2 : ℝ)⁻¹ ^ k := mul_pos hr (pow_pos (by norm_num) k)
        linarith
      exact Metric.mem_ball.mpr (h1.trans_lt hlt)
    · have h2 : r * (2 : ℝ)⁻¹ ^ (k + 1) < dist y x := by
        rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
        exact ((div_lt_iff₀ hdy_pos).mp hk2).trans_eq (mul_comm _ _)
      exact fun h ↦ absurd (Metric.mem_ball.mp h) (not_lt.mpr h2.le)
  have hterm : ∀ k : ℕ, ∫⁻ y in S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) - θ)) * μ (Metric.ball (0 : E) 1) *
        ENNReal.ofReal (r ^ θ) * TauCeti.maximalFunction μ u x) * (ENNReal.ofReal q) ^ k := by
    intro k
    set rk1 : ℝ := r * (2 : ℝ)⁻¹ ^ (k + 1)
    set rk : ℝ := 2 * r * (2 : ℝ)⁻¹ ^ k
    have hrk_pos : 0 < rk := by positivity
    have hpt : ∀ y ∈ S k,
        ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ≤ ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) * u y :=
      fun y hy ↦ by
        have hnot : ¬ dist y x < rk1 := by simpa [Metric.mem_ball, rk1] using hy.2
        have hle : rk1 ≤ ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev] at hnot; linarith
        exact mul_le_mul_left (rieszKer_le_of_le (by positivity) hθn.le hle) (u y)
    have hreal : rk1 ^ (θ - (n : ℝ)) * rk ^ n = (2 : ℝ) ^ (2 * (n : ℝ) - θ) * r ^ θ * q ^ k := by
      have hrk1_eq : rk1 = (2 : ℝ) ^ (-((k : ℝ) + 1)) * r := by
        dsimp only [rk1]; rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_neg zero_le_two]; push_cast; ring
      have hrk_eq : rk = (2 : ℝ) ^ ((1 : ℝ) - k) * r := by
        dsimp only [rk]; rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two,
          sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]; ring
      rw [hrk1_eq, hrk_eq, Real.mul_rpow (by positivity) hr.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) - k) * r) n,
        Real.mul_rpow (by positivity) hr.le, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast q k,
        show q ^ (k : ℝ) = (2 : ℝ) ^ (-θ * (k : ℝ)) by
          dsimp only [q]; rw [← Real.rpow_mul zero_le_two]]
      calc
        (2 : ℝ) ^ (-((k : ℝ) + 1) * (θ - (n : ℝ))) * r ^ (θ - (n : ℝ)) *
            ((2 : ℝ) ^ (((1 : ℝ) - k) * n) * r ^ (n : ℝ))
          = ((2 : ℝ) ^ (-((k : ℝ) + 1) * (θ - (n : ℝ))) * (2 : ℝ) ^ (((1 : ℝ) - k) * n)) *
              (r ^ (θ - (n : ℝ)) * r ^ (n : ℝ)) := by ring
        _ = (2 : ℝ) ^ ((2 * (n : ℝ) - θ) + -θ * (k : ℝ)) * r ^ θ := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add hr]; congr 2 <;> ring
        _ = (2 : ℝ) ^ (2 * (n : ℝ) - θ) * r ^ θ * (2 : ℝ) ^ (-θ * (k : ℝ)) := by
            rw [Real.rpow_add two_pos]; ring
    calc
      ∫⁻ y in S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ
        ≤ ∫⁻ y in S k, ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) * u y ∂μ :=
          setLIntegral_mono'
            (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hpt
      _ = ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) * ∫⁻ y in S k, u y ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) * ∫⁻ y in Metric.ball x rk, u y ∂μ :=
          mul_le_mul_right (lintegral_mono_set Set.sdiff_subset) _
      _ ≤ ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) *
            (μ (Metric.ball x rk) * TauCeti.maximalFunction μ u x) := by
          gcongr; simpa only [eNorm_eq_self] using
            TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
              (μ := μ) (f := u) (x := x) hrk_pos measure_ball_lt_top.ne
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) - θ)) * μ (Metric.ball (0 : E) 1) *
            ENNReal.ofReal (r ^ θ) * TauCeti.maximalFunction μ u x) *
            (ENNReal.ofReal q) ^ k := by
          rw [Measure.addHaar_ball_of_pos μ x hrk_pos]
          have hm : ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) * ENNReal.ofReal (rk ^ n) =
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) - θ)) * ENNReal.ofReal (r ^ θ) *
                (ENNReal.ofReal q) ^ k := by
            rw [← ENNReal.ofReal_mul (by positivity), hreal, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_pos.le]
          change ENNReal.ofReal (rk1 ^ (θ - (n : ℝ))) *
            (ENNReal.ofReal (rk ^ n) * μ (Metric.ball 0 1) * TauCeti.maximalFunction μ u x) = _
          rw [← mul_assoc, ← mul_assoc, hm]; ring
  calc
    ∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ
      = ∫⁻ y in Metric.ball x r \ {x}, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ :=
        setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton x)).symm
    _ ≤ ∫⁻ y in ⋃ k : ℕ, S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ y in S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) - θ)) * μ (Metric.ball (0 : E) 1) *
          ENNReal.ofReal (r ^ θ) * TauCeti.maximalFunction μ u x) * (ENNReal.ofReal q) ^ k :=
        tsum_le_tsum hterm
    _ = C_in * ENNReal.ofReal (r ^ θ) * TauCeti.maximalFunction μ u x := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; dsimp only [C_in]; ring

private lemma setLIntegral_annulus_rieszKernel_le
    {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C_out : ℝ≥0∞, C_out ≠ ⊤ ∧
      ∀ (u : E → ℝ≥0∞), AEMeasurable u μ → enormVarLpNorm p₁ u μ ≤ 1 →
        ∀ (x : E) {r : ℝ}, 0 < r → r < 1 →
          ∫⁻ y in Metric.ball x 1 \ Metric.ball x r,
              ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u y ∂μ ≤
            C_out * ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ) / p₂ x)) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨hθn, _, _, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  have hpmax₁_pos : 0 < varExpMax μ p₁ :=
    (zero_lt_one.trans hmin₁).trans_le hp₁.isVariableExponent.varExpMin_le_varExpMax
  set δ : ℝ := (n : ℝ) / varExpMax μ p₁ - θ
  have hδ_pos : 0 < δ := by
    have h1 := (lt_div_iff₀ hθ).mp hmax₁
    dsimp only [δ]; rw [sub_pos, lt_div_iff₀ hpmax₁_pos]; linarith
  set σ : ℝ := (2 : ℝ) ^ (-δ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos two_pos _
  have hσ_lt1 : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ_pos)
  set rp₁ : ℝ := 1 + 1 / varExpMin μ p₁ - 1 / varExpMax μ p₁
  set M₀ : ℝ := max 1 ((2 : ℝ) ^ n * μ.real (Metric.ball (0 : E) 1))
  have hp₁' : IsGlobalLogHolderVarExp μ (conjVarExp p₁) := hp₁.conjVarExp hmin₁
  obtain ⟨_, c₂', _, _, _, hsm⟩ := exists_eVarLpNorm_indicator_ball_equiv_of_le
    hp₁'.isVariableExponent hp₁'.isLocalLogHolder (le_max_left 1 _)
  set V₁ : ℝ≥0∞ := max 1 (μ (Metric.ball (0 : E) 1))
  set C_out : ℝ≥0∞ := ENNReal.ofReal rp₁ * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) *
    V₁ * (1 - ENNReal.ofReal σ)⁻¹
  have hC_out_top : C_out ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (max_ne_top ENNReal.one_ne_top measure_ball_lt_top.ne))
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hσ_lt1)).ne')
  refine ⟨C_out, hC_out_top, fun u hu hu1 x {r} hr _ ↦ ?_⟩
  set A : ℕ → Set E := fun k ↦ if (2 : ℝ) ^ k * r < 1 then
    Metric.ball x ((2 : ℝ) ^ (k + 1) * r) \ Metric.ball x ((2 : ℝ) ^ k * r) else ∅
  have hcover : Metric.ball x 1 \ Metric.ball x r ⊆ ⋃ k : ℕ, A k := fun y hy ↦ by
    have hdy_lt1 : dist y x < 1 := by simpa [Metric.mem_ball] using hy.1
    have hr_le : r ≤ dist y x := by
      have : ¬ dist y x < r := by simpa [Metric.mem_ball] using hy.2
      linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hr).mpr hr_le) one_lt_two
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    dsimp only [A]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (((le_div_iff₀ hr).mp hk1).trans_lt hdy_lt1)).elim]
    exact ⟨by simpa [Metric.mem_ball] using (div_lt_iff₀ hr).mp hk2,
      by simpa [Metric.mem_ball] using (le_div_iff₀ hr).mp hk1⟩
  have hp₁x_gt1 : 1 < p₁ x := hmin₁.trans_le (hp₁.varExpMin_le_apply x)
  have hexp_eq : θ - (n : ℝ) / p₁ x = -(n : ℝ) / p₂ x := by
    have := hrel x; field_simp [hn_pos.ne'] at this ⊢; linarith
  have hexp_le : -(n : ℝ) / p₂ x ≤ -δ := by
    rw [← hexp_eq]
    have := div_le_div_of_nonneg_left hn_pos.le (zero_lt_one.trans hp₁x_gt1)
      (hp₁.apply_le_varExpMax x)
    dsimp only [δ]; linarith
  have hterm : ∀ k : ℕ, ∫⁻ y in A k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ ≤
      (ENNReal.ofReal rp₁ * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) * V₁ *
        ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x))) * (ENNReal.ofReal σ) ^ k := by
    intro k
    dsimp only [A]
    split_ifs with hk
    · set rk : ℝ := (2 : ℝ) ^ k * r
      set Rk : ℝ := (2 : ℝ) ^ (k + 1) * r
      have hrk_pos : 0 < rk := by positivity
      have hRk_pos : 0 < Rk := by positivity
      have hRk_lt2 : Rk < 2 := by dsimp only [Rk]; rw [pow_succ, mul_assoc]; linarith
      have hμRk_le : μ (Metric.ball x Rk) ≤ ENNReal.ofReal M₀ := by
        rw [Measure.addHaar_ball_of_pos μ x hRk_pos,
          ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hRk_pos.le hRk_lt2.le n) ENNReal.toReal_nonneg).trans
            (le_max_right _ _))
      have hpt : ∀ y ∈ Metric.ball x Rk \ Metric.ball x rk,
          ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ≤ ENNReal.ofReal (rk ^ (θ - (n : ℝ))) * u y :=
        fun y hy ↦ by
          have hnot : ¬ dist y x < rk := by simpa [Metric.mem_ball, rk] using hy.2
          have hle : rk ≤ ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev] at hnot; linarith
          exact mul_le_mul_left (rieszKer_le_of_le hrk_pos hθn.le hle) (u y)
      have hhold : ∫⁻ y in Metric.ball x Rk, u y ∂μ ≤ ENNReal.ofReal rp₁ *
          eVarLpNorm (conjVarExp p₁) ((Metric.ball x Rk).indicator (1 : E → ℝ)) μ := by
        set ind : E → ℝ≥0∞ := fun y ↦ ‖(Metric.ball x Rk).indicator (1 : E → ℝ) y‖ₑ
        have hrew : ∫⁻ y in Metric.ball x Rk, u y ∂μ = ∫⁻ y, u y * ind y ∂μ := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
          congr 1 with y; by_cases hy : y ∈ Metric.ball x Rk <;> simp [ind, hy]
        rw [hrew]
        have hind_m : AEStronglyMeasurable ((Metric.ball x Rk).indicator (1 : E → ℝ)) μ :=
          (aestronglyMeasurable_const (b := (1 : ℝ))).indicator Metric.isOpen_ball.measurableSet
        have h := lintegral_mul_le_enormVarLpNorm_mul_conjVarExp hp₁.isVariableExponent hmin₁
          hu hind_m.eNorm
        rw [enormVarLpNorm_enorm, enormVarLpNorm_eq_eVarLpNorm] at h
        refine h.trans ?_
        have hmul1 : ENNReal.ofReal rp₁ * enormVarLpNorm p₁ u μ ≤ ENNReal.ofReal rp₁ * 1 :=
          mul_le_mul_right hu1 _
        exact (mul_le_mul_left hmul1 _).trans_eq (by rw [mul_one])
      have hconj_eq : 1 / conjVarExp p₁ x = 1 - 1 / p₁ x := by
        linarith [one_div_add_one_div_conjVarExp hp₁x_gt1]
      have hconj_ge0 : 0 ≤ 1 / conjVarExp p₁ x := by
        rw [hconj_eq, sub_nonneg, div_le_one (zero_lt_one.trans hp₁x_gt1)]; exact hp₁x_gt1.le
      have hconj_le1 : 1 / conjVarExp p₁ x ≤ 1 := by
        rw [hconj_eq]; linarith [div_nonneg zero_le_one (zero_lt_one.trans hp₁x_gt1).le]
      have hvol_bd : (μ (Metric.ball x Rk)) ^ (1 / conjVarExp p₁ x) ≤
          ENNReal.ofReal ((Rk ^ n) ^ (1 / conjVarExp p₁ x)) * V₁ := by
        rw [Measure.addHaar_ball_of_pos μ x hRk_pos, ENNReal.mul_rpow_of_nonneg _ _ hconj_ge0,
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        refine mul_le_mul_right ?_ _
        rcases le_total (μ (Metric.ball (0 : E) 1)) 1 with h1 | h1
        · exact ((ENNReal.rpow_le_rpow h1 hconj_ge0).trans_eq (ENNReal.one_rpow _)).trans
            (le_max_left _ _)
        · exact ((ENNReal.rpow_le_rpow_of_exponent_le h1 hconj_le1).trans_eq
            (ENNReal.rpow_one _)).trans (le_max_right _ _)
      have hreal_bd : rk ^ (θ - (n : ℝ)) * (Rk ^ n) ^ (1 / conjVarExp p₁ x) ≤
          (2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂ x) * σ ^ k := by
        have hRk_eq : Rk = 2 * rk := by dsimp only [Rk, rk]; rw [pow_succ]; ring
        have h1 : (Rk ^ n) ^ (1 / conjVarExp p₁ x) =
            (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁ x)) * rk ^ ((n : ℝ) - (n : ℝ) / p₁ x) := by
          rw [hRk_eq, mul_pow, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast rk n,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hrk_pos.le, hconj_eq]; congr 2; ring
        have h2pow : (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁ x)) ≤ (2 : ℝ) ^ n := by
          rw [← Real.rpow_natCast (2 : ℝ) n]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          nlinarith [hn_pos, div_nonneg zero_le_one (zero_lt_one.trans hp₁x_gt1).le]
        have h3 : rk ^ (θ - (n : ℝ)) * rk ^ ((n : ℝ) - (n : ℝ) / p₁ x) =
            ((2 : ℝ) ^ k) ^ (-(n : ℝ) / p₂ x) * r ^ (-(n : ℝ) / p₂ x) := by
          rw [← Real.rpow_add hrk_pos, show θ - (n : ℝ) + ((n : ℝ) - (n : ℝ) / p₁ x) =
            -(n : ℝ) / p₂ x by linarith [hexp_eq]]
          dsimp only [rk]; rw [Real.mul_rpow (by positivity) hr.le]
        have h4 : ((2 : ℝ) ^ k) ^ (-(n : ℝ) / p₂ x) ≤ σ ^ k :=
          (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hexp_le).trans_eq (by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast σ k, show σ ^ (k : ℝ) = (2 : ℝ) ^ (-δ * (k : ℝ)) by
                dsimp only [σ]; rw [← Real.rpow_mul zero_le_two]]; congr 1; ring)
        rw [h1]
        calc
          rk ^ (θ - (n : ℝ)) * ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁ x)) *
              rk ^ ((n : ℝ) - (n : ℝ) / p₁ x))
            = (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁ x)) *
                (((2 : ℝ) ^ k) ^ (-(n : ℝ) / p₂ x) * r ^ (-(n : ℝ) / p₂ x)) := by
              rw [← h3]; ring
          _ ≤ (2 : ℝ) ^ n * (σ ^ k * r ^ (-(n : ℝ) / p₂ x)) := by gcongr
          _ = (2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂ x) * σ ^ k := by ring
      have hind_bd := (hsm x hRk_pos hμRk_le x (Metric.mem_closedBall_self hRk_pos.le)).2
      calc
        ∫⁻ y in Metric.ball x Rk \ Metric.ball x rk, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ
          ≤ ∫⁻ y in Metric.ball x Rk \ Metric.ball x rk,
              ENNReal.ofReal (rk ^ (θ - (n : ℝ))) * u y ∂μ :=
            setLIntegral_mono'
              (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hpt
        _ = ENNReal.ofReal (rk ^ (θ - (n : ℝ))) *
              ∫⁻ y in Metric.ball x Rk \ Metric.ball x rk, u y ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (rk ^ (θ - (n : ℝ))) * ∫⁻ y in Metric.ball x Rk, u y ∂μ :=
            mul_le_mul_right (lintegral_mono_set Set.sdiff_subset) _
        _ ≤ ENNReal.ofReal (rk ^ (θ - (n : ℝ))) * (ENNReal.ofReal rp₁ * (ENNReal.ofReal c₂' *
              (ENNReal.ofReal ((Rk ^ n) ^ (1 / conjVarExp p₁ x)) * V₁))) := by
            gcongr
            exact hhold.trans (mul_le_mul_right (hind_bd.trans (mul_le_mul_right hvol_bd _)) _)
        _ = ENNReal.ofReal rp₁ * ENNReal.ofReal c₂' *
              ENNReal.ofReal (rk ^ (θ - (n : ℝ)) * (Rk ^ n) ^ (1 / conjVarExp p₁ x)) * V₁ := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ENNReal.ofReal rp₁ * ENNReal.ofReal c₂' *
              ENNReal.ofReal ((2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂ x) * σ ^ k) * V₁ := by gcongr
        _ = (ENNReal.ofReal rp₁ * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) * V₁ *
              ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x))) * (ENNReal.ofReal σ) ^ k := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow hσ_pos.le]; ring
    · simp only [Measure.restrict_empty, lintegral_zero_measure, zero_le]
  calc
    ∫⁻ y in Metric.ball x 1 \ Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ
      ≤ ∫⁻ y in ⋃ k : ℕ, A k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u y ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal rp₁ * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) * V₁ *
          ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x))) * (ENNReal.ofReal σ) ^ k :=
        tsum_le_tsum hterm
    _ = C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; dsimp only [C_out]; ring

private lemma exists_local_piece_bound {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ B₁ : ℝ≥0∞, B₁ ≠ ⊤ ∧ ∀ (u' : E → ℝ≥0∞), Measurable u' → enormVarLpNorm p₁ u' μ ≤ 1 →
      ∃ G₁ : E → ℝ≥0∞, Measurable G₁ ∧ (∫⁻ x, G₁ x ∂μ ≤ B₁) ∧ ∀ x : E,
        (∫⁻ y in Metric.ball x 1,
          ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u' y ∂μ) ^ p₂ x ≤ G₁ x := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨hθn, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C_in, hC_in_pos, hC_in_top, hinner⟩ :=
    setLIntegral_ball_rieszKernel_le_maximalFunction (μ := μ) hθ hθn
  obtain ⟨C_out, hC_out_top, hannulus⟩ :=
    setLIntegral_annulus_rieszKernel_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  set C_loc : ℝ≥0∞ := C_in + C_out
  set C_loc1 : ℝ≥0∞ := max 1 C_loc
  have hC_loc_pos : 0 < C_loc := hC_in_pos.trans_le le_self_add
  have hC_loc1_top : C_loc1 ≠ ⊤ :=
    max_ne_top ENNReal.one_ne_top (ENNReal.add_ne_top.mpr ⟨hC_in_top, hC_out_top⟩)
  obtain ⟨C_M, _, hMax_bd⟩ := (isMaximalBoundedVarExp_iff.mp (hp₁.isMaximalBoundedVarExp hmin₁)).2
  set C_M1 : ℝ := max 1 C_M
  have hC_M1_ge1 : 1 ≤ C_M1 := le_max_left _ _
  have hC_M1_pos : 0 < C_M1 := zero_lt_one.trans_le hC_M1_ge1
  set B₁ : ℝ≥0∞ := C_loc1 ^ varExpMax μ p₂ * (ENNReal.ofReal C_M1) ^ varExpMax μ p₁
  have hC1_p2_top : C_loc1 ^ varExpMax μ p₂ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax)
      hC_loc1_top
  have hCM1_p1_top : (ENNReal.ofReal C_M1) ^ varExpMax μ p₁ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp₁.isVariableExponent.one_le_varExpMax)
      ENNReal.ofReal_ne_top
  refine ⟨B₁, ENNReal.mul_ne_top hC1_p2_top hCM1_p1_top, fun u' hu' hu'_norm ↦ ?_⟩
  refine ⟨fun x ↦ C_loc1 ^ varExpMax μ p₂ * (TauCeti.maximalFunction μ u' x) ^ p₁ x,
    ((TauCeti.measurable_maximalFunction μ u').pow hp₁.continuous.measurable).const_mul _, ?_,
    fun x ↦ ?_⟩
  · have hM_norm : enormVarLpNorm p₁ (TauCeti.maximalFunction μ u') μ ≤ ENNReal.ofReal C_M1 :=
      (hMax_bd u' hu'.aemeasurable).trans
        ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hu'_norm).trans_eq (mul_one _))
    have hM_div : ∫⁻ x, (TauCeti.maximalFunction μ u' x / ENNReal.ofReal C_M1) ^ p₁ x ∂μ ≤ 1 := by
      simpa only [eNorm_eq_self] using (enormVarLpNorm_le_iff hp₁.isVariableExponent
        (ENNReal.ofReal_pos.mpr hC_M1_pos) ENNReal.ofReal_lt_top).mp hM_norm
    have hM_mod : ∫⁻ x, (TauCeti.maximalFunction μ u' x) ^ p₁ x ∂μ ≤
        (ENNReal.ofReal C_M1) ^ varExpMax μ p₁ := by
      have hpt : ∀ x : E, (TauCeti.maximalFunction μ u' x) ^ p₁ x ≤
          (ENNReal.ofReal C_M1) ^ varExpMax μ p₁ *
            (TauCeti.maximalFunction μ u' x / ENNReal.ofReal C_M1) ^ p₁ x := fun x ↦ by
        have hp₁x : 0 < p₁ x := zero_lt_one.trans_le (hp₁.one_le_apply x)
        have hC_ne0 : ENNReal.ofReal C_M1 ≠ 0 := (ENNReal.ofReal_pos.mpr hC_M1_pos).ne'
        have heq : TauCeti.maximalFunction μ u' x =
            ENNReal.ofReal C_M1 * (TauCeti.maximalFunction μ u' x / ENNReal.ofReal C_M1) := by
          rw [mul_comm, ENNReal.div_mul_cancel hC_ne0 ENNReal.ofReal_ne_top]
        conv_lhs => rw [heq]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₁x.le]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le
          (ENNReal.one_le_ofReal.mpr hC_M1_ge1) (hp₁.apply_le_varExpMax x)) _
      calc
        ∫⁻ x, (TauCeti.maximalFunction μ u' x) ^ p₁ x ∂μ
          ≤ (ENNReal.ofReal C_M1) ^ varExpMax μ p₁ *
              ∫⁻ x, (TauCeti.maximalFunction μ u' x / ENNReal.ofReal C_M1) ^ p₁ x ∂μ := by
            rw [← lintegral_const_mul' _ _ hCM1_p1_top]; exact lintegral_mono hpt
        _ ≤ (ENNReal.ofReal C_M1) ^ varExpMax μ p₁ :=
            (mul_le_mul_right hM_div _).trans_eq (mul_one _)
    rw [lintegral_const_mul' _ _ hC1_p2_top]; exact mul_le_mul_right hM_mod _
  · set I_loc : ℝ≥0∞ := ∫⁻ y in Metric.ball x 1, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u' y ∂μ
    set Mx : ℝ≥0∞ := TauCeti.maximalFunction μ u' x
    have hp₁x : 0 < p₁ x := zero_lt_one.trans_le (hp₁.one_le_apply x)
    have hp₂x : 0 < p₂ x := zero_lt_one.trans_le (hp₂.one_le_apply x)
    have hrat_eq : p₁ x / p₂ x = 1 - θ * p₁ x / (n : ℝ) := by
      have h := hrel x; field_simp [hp₁x.ne', hn_pos.ne'] at h ⊢; linarith
    have hrat_pos : 0 < p₁ x / p₂ x := div_pos hp₁x hp₂x
    have hrat_le1 : p₁ x / p₂ x ≤ 1 := by
      rw [hrat_eq]; linarith [div_pos (mul_pos hθ hp₁x) hn_pos]
    have hI_bd : I_loc ≤ C_loc * Mx ^ (p₁ x / p₂ x) := by
      rcases eq_or_ne Mx ⊤ with hMx_top | hMx_ne_top
      · rw [hMx_top, ENNReal.top_rpow_of_pos hrat_pos, ENNReal.mul_top hC_loc_pos.ne']
        exact le_top
      rcases le_or_gt Mx 1 with hMx_le1 | hMx_gt1
      · have h1 := hinner u' x one_pos
        rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h1
        have hpow : Mx ≤ Mx ^ (p₁ x / p₂ x) := by
          simpa only [ENNReal.rpow_one] using
            ENNReal.rpow_le_rpow_of_exponent_ge hMx_le1 hrat_le1
        exact h1.trans (mul_le_mul' le_self_add hpow)
      · have hMx_gt1' : 1 < Mx.toReal := by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hMx_ne_top).mpr hMx_gt1
        have hMx_pos : 0 < Mx.toReal := zero_lt_one.trans hMx_gt1'
        set r : ℝ := Mx.toReal ^ (-p₁ x / (n : ℝ))
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hMx_pos _
        have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hMx_gt1'
          (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp₁x) hn_pos)
        have hsplit : I_loc ≤ (∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u' y ∂μ) +
            ∫⁻ y in Metric.ball x 1 \ Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u' y ∂μ :=
          (lintegral_mono_set fun y hy ↦ by
            by_cases h : y ∈ Metric.ball x r <;> [exact Or.inl h; exact Or.inr ⟨hy, h⟩]).trans
            (lintegral_union_le _ _ _)
        have hterm1 : ENNReal.ofReal (r ^ θ) * Mx = Mx ^ (p₁ x / p₂ x) := by
          have hr_eq : r ^ θ * Mx.toReal = Mx.toReal ^ (p₁ x / p₂ x) := by
            dsimp only [r]
            rw [← Real.rpow_mul hMx_pos.le, ← Real.rpow_add_one hMx_pos.ne', hrat_eq]; congr 1; ring
          rw [← ENNReal.ofReal_toReal hMx_ne_top, ← ENNReal.ofReal_mul (by positivity), hr_eq,
            ← ENNReal.ofReal_rpow_of_pos hMx_pos]
        have hterm2 : ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) = Mx ^ (p₁ x / p₂ x) := by
          have hr_eq : r ^ (-(n : ℝ) / p₂ x) = Mx.toReal ^ (p₁ x / p₂ x) := by
            dsimp only [r]; rw [← Real.rpow_mul hMx_pos.le]
            congr 1; field_simp [hn_pos.ne', hp₂x.ne']
          rw [hr_eq, ← ENNReal.ofReal_rpow_of_pos hMx_pos, ENNReal.ofReal_toReal hMx_ne_top]
        calc
          I_loc ≤ C_in * ENNReal.ofReal (r ^ θ) * Mx +
              C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) :=
            hsplit.trans (add_le_add (hinner u' x hr_pos)
              (hannulus u' hu'.aemeasurable hu'_norm x hr_pos hr_lt1))
          _ = C_loc * Mx ^ (p₁ x / p₂ x) := by rw [mul_assoc C_in, hterm1, hterm2, ← add_mul]
    calc
      I_loc ^ p₂ x ≤ (C_loc * Mx ^ (p₁ x / p₂ x)) ^ p₂ x := ENNReal.rpow_le_rpow hI_bd hp₂x.le
      _ = C_loc ^ p₂ x * Mx ^ p₁ x := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₂x.le, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hp₂x.ne']
      _ ≤ C_loc1 ^ varExpMax μ p₂ * Mx ^ p₁ x := by
          gcongr
          exact (ENNReal.rpow_le_rpow (le_max_right 1 C_loc) hp₂x.le).trans
            (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 C_loc)
              (hp₂.apply_le_varExpMax x))

private lemma exists_high_tail_bound {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ B₂ : ℝ≥0∞, B₂ ≠ ⊤ ∧ ∀ (u₁ : E → ℝ≥0∞), Measurable u₁ → ∫⁻ y, u₁ y ∂μ ≤ 1 →
      ∃ G₂ : E → ℝ≥0∞, Measurable G₂ ∧ (∫⁻ x, G₂ x ∂μ ≤ B₂) ∧ ∀ x : E,
        (∫⁻ y in (Metric.ball x 1)ᶜ,
          ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₁ y ∂μ) ^ p₂ x ≤ G₂ x := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨hθn, hθ_max, hp₂, hmin₂⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  set p_inf : ℝ := varExpInfty p₁
  set q_inf : ℝ := varExpInfty p₂
  have hp_inf_gt1 : 1 < p_inf := hmin₁.trans_le hp₁.varExpMin_le_varExpInfty
  have hq_inf_gt1 : 1 < q_inf := hmin₂.trans_le hp₂.varExpMin_le_varExpInfty
  have hinf_rel : 1 / q_inf = 1 / p_inf - θ / (n : ℝ) :=
    one_div_varExpInfty_of_inv_sub_const hp₁ (by positivity) hθ_max hrel
  set γ : ℝ := (n : ℝ) + 1
  have hγ_gt : (n : ℝ) < γ := by dsimp only [γ]; linarith
  set I_γ : ℝ≥0∞ := ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ
  have hI_γ_top : I_γ ≠ ⊤ := (lintegral_exp_one_add_norm_rpow_neg_lt_top hγ_gt).ne
  obtain ⟨c₂_inf, hc₂_pos, hc₂_inf⟩ := exists_abs_sub_varExpInfty_le hp₂.isLogHolderAtInfinity
  obtain ⟨K₂, _, hDiening₂⟩ :=
    rpow_le_const_mul_rpow_add_decay (E := E) hc₂_pos.le one_pos (hn_pos.trans hγ_gt)
  set α₂ : ℝ := ((n : ℝ) - θ) * q_inf
  have hα₂_gt : (n : ℝ) < α₂ := by
    have h1 : 1 / q_inf < 1 - θ / (n : ℝ) := by
      rw [hinf_rel]; linarith [(div_lt_one (zero_lt_one.trans hp_inf_gt1)).mpr hp_inf_gt1]
    have h2 : (n : ℝ) / q_inf < (n : ℝ) - θ := by
      have := mul_lt_mul_of_pos_left h1 hn_pos
      have hmul : (n : ℝ) * (1 - θ / (n : ℝ)) = (n : ℝ) - θ := by field_simp [hn_pos.ne']
      linarith [show (n : ℝ) * (1 / q_inf) = (n : ℝ) / q_inf by ring]
    exact (div_lt_iff₀ (zero_lt_one.trans hq_inf_gt1)).mp h2
  set J_q : ℝ≥0∞ := ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-α₂) ∂μ
  have hJ_q_top : J_q ≠ ⊤ := (lintegral_compl_ball_enorm_rpow_neg_lt_top hα₂_gt).ne
  set B₂ : ℝ≥0∞ := ENNReal.ofReal K₂ * J_q + I_γ
  refine ⟨B₂, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ_q_top, hI_γ_top⟩,
    fun u₁ hu₁ hu₁_l1 ↦ ?_⟩
  have hK_prod : Measurable (fun p : E × E ↦ (tailKernel E θ (p.1 - p.2)) ^ q_inf * u₁ p.2) :=
    (((measurable_tailKernel θ).comp
      (continuous_fst.sub continuous_snd).measurable).pow_const _).mul
      (hu₁.comp measurable_snd)
  have hG₂_left : Measurable (fun x : E ↦
      ENNReal.ofReal K₂ * ∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ) :=
    hK_prod.lintegral_prod_right'.const_mul _
  have hG₂_right : Measurable (fun x : E ↦ (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.add continuous_norm).measurable).pow_const _
  refine ⟨fun x ↦ ENNReal.ofReal K₂ * (∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ) +
      (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ),
    hG₂_left.add hG₂_right, ?_, fun x ↦ ?_⟩
  · have htonelli : ∫⁻ x, (∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ) ∂μ ≤ J_q := by
      rw [lintegral_lintegral_swap hK_prod.aemeasurable]
      have hinner_eq : ∀ y : E, ∫⁻ x, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ = J_q * u₁ y :=
        fun y ↦ by
          have hmx : Measurable (fun x : E ↦ (tailKernel E θ (x - y)) ^ q_inf) :=
            ((measurable_tailKernel θ).comp
              (continuous_id.sub continuous_const).measurable).pow_const _
          rw [lintegral_mul_const _ hmx,
            lintegral_sub_right_eq_self (fun z ↦ (tailKernel E θ z) ^ q_inf) y,
            lintegral_tailKernel_rpow_eq (μ := μ) θ (zero_lt_one.trans hq_inf_gt1)]
      simp_rw [hinner_eq]
      rw [lintegral_const_mul' _ _ hJ_q_top]
      exact (mul_le_mul_right hu₁_l1 J_q).trans_eq (mul_one _)
    rw [lintegral_add_left hG₂_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add_left (mul_le_mul_right htonelli _) I_γ
  · set T₁ : ℝ≥0∞ := ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u₁ y ∂μ
    have hT₁_le1 : T₁ ≤ 1 := by
      have hpt : ∀ y ∈ (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u₁ y ≤ u₁ y :=
        fun y hy ↦ by
          have hmem : 1 ≤ ‖x - y‖ := by
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
          have hker : ‖x - y‖ₑ ^ (θ - (n : ℝ)) ≤ 1 := by
            simpa only [Real.one_rpow, ENNReal.ofReal_one] using
              rieszKer_le_of_le (x := x) (y := y) one_pos hθn.le hmem
          exact (mul_le_mul_left hker (u₁ y)).trans_eq (one_mul _)
      exact ((setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl hpt).trans
        (setLIntegral_le_lintegral _ _)).trans hu₁_l1
    have hT₁_q : T₁ ^ q_inf ≤ ∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ := by
      set q_inf' : ℝ := q_inf / (q_inf - 1)
      have hq_conj : q_inf.HolderConjugate q_inf' :=
        holderConjugate_conjVarExp (p := id) (x := q_inf) hq_inf_gt1
      have hq_inv : 0 < 1 / q_inf := div_pos one_pos (zero_lt_one.trans hq_inf_gt1)
      have hq'_inv : 0 < 1 / q_inf' := div_pos one_pos (zero_lt_one.trans hq_conj.symm.lt)
      have hfactor : ∀ y : E, tailKernel E θ (x - y) * u₁ y =
          (tailKernel E θ (x - y) * (u₁ y) ^ (1 / q_inf)) * (u₁ y) ^ (1 / q_inf') := fun y ↦ by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q_inf) (1 / q_inf') hq_inv.le hq'_inv.le,
          show 1 / q_inf + 1 / q_inf' = 1 by simpa [one_div] using hq_conj.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      have hf_m : AEMeasurable (fun y ↦ tailKernel E θ (x - y) * (u₁ y) ^ (1 / q_inf)) μ :=
        (((measurable_tailKernel θ).comp (continuous_const.sub continuous_id).measurable).mul
          (hu₁.pow_const _)).aemeasurable
      have hg_m : AEMeasurable (fun y ↦ (u₁ y) ^ (1 / q_inf')) μ :=
        (hu₁.pow_const _).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq_conj hf_m hg_m
      have hsimp_f : ∀ y : E, (tailKernel E θ (x - y) * (u₁ y) ^ (1 / q_inf)) ^ q_inf =
          (tailKernel E θ (x - y)) ^ q_inf * u₁ y := fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hq_inf_gt1.le), ← ENNReal.rpow_mul,
          one_div_mul_cancel (zero_lt_one.trans hq_inf_gt1).ne', ENNReal.rpow_one]
      have hsimp_g : ∀ y : E, ((u₁ y) ^ (1 / q_inf')) ^ q_inf' = u₁ y := fun y ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hq_conj.symm.lt).ne',
          ENNReal.rpow_one]
      have hT₁_le : T₁ ≤ (∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ) ^ (1 / q_inf) := by
        rw [show T₁ = ∫⁻ y, tailKernel E θ (x - y) * u₁ y ∂μ from
          setLIntegral_compl_ball_eq_tailKernel θ u₁ x]
        simp_rw [hfactor]
        refine hhold.trans ?_
        simp_rw [hsimp_f, hsimp_g]
        have hg_le1 : (∫⁻ y, u₁ y ∂μ) ^ (1 / q_inf') ≤ 1 :=
          (ENNReal.rpow_le_rpow hu₁_l1 hq'_inv.le).trans_eq (ENNReal.one_rpow _)
        exact (mul_le_mul_right hg_le1 _).trans_eq (mul_one _)
      calc
        T₁ ^ q_inf ≤ ((∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ) ^ (1 / q_inf)) ^ q_inf :=
          ENNReal.rpow_le_rpow hT₁_le (zero_le_one.trans hq_inf_gt1.le)
        _ = ∫⁻ y, (tailKernel E θ (x - y)) ^ q_inf * u₁ y ∂μ := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hq_inf_gt1).ne',
            ENNReal.rpow_one]
    exact (hDiening₂ x (hp₂.one_le_apply x) (hc₂_inf x) hT₁_le1).trans
      (add_le_add_left (mul_le_mul_right hT₁_q _) _)

private lemma exists_low_tail_bound {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ B₃ : ℝ≥0∞, B₃ ≠ ⊤ ∧ ∀ (u₂ : E → ℝ≥0∞), Measurable u₂ → (∀ y, u₂ y ≤ 1) →
      ∫⁻ y, (u₂ y) ^ p₁ y ∂μ ≤ 1 →
      ∃ G₃ : E → ℝ≥0∞, AEMeasurable G₃ μ ∧ (∫⁻ x, G₃ x ∂μ ≤ B₃) ∧ ∀ x : E,
        (∫⁻ y in (Metric.ball x 1)ᶜ,
          ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₂ y ∂μ) ^ p₂ x ≤ G₃ x := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨_, hθ_max, hp₂, hmin₂⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  set p_inf : ℝ := varExpInfty p₁
  set q_inf : ℝ := varExpInfty p₂
  have hp_inf_gt1 : 1 < p_inf := hmin₁.trans_le hp₁.varExpMin_le_varExpInfty
  have hp_inf_lt : p_inf < (n : ℝ) / θ := hp₁.varExpInfty_le_varExpMax.trans_lt hmax₁
  have hq_inf_gt1 : 1 < q_inf := hmin₂.trans_le hp₂.varExpMin_le_varExpInfty
  have hinf_rel : 1 / q_inf = 1 / p_inf - θ / (n : ℝ) :=
    one_div_varExpInfty_of_inv_sub_const hp₁ (by positivity) hθ_max hrel
  set γ : ℝ := (n : ℝ) + 1
  have hγ_gt : (n : ℝ) < γ := by dsimp only [γ]; linarith
  set I_γ : ℝ≥0∞ := ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ) ∂μ
  have hI_γ_top : I_γ ≠ ⊤ := (lintegral_exp_one_add_norm_rpow_neg_lt_top hγ_gt).ne
  obtain ⟨c₁_inf, hc₁_pos, hc₁_inf⟩ := exists_abs_sub_varExpInfty_le hp₁.isLogHolderAtInfinity
  obtain ⟨c₂_inf, hc₂_pos, hc₂_inf⟩ := exists_abs_sub_varExpInfty_le hp₂.isLogHolderAtInfinity
  obtain ⟨K₁, _, hDiening₁⟩ :=
    rpow_le_const_mul_rpow_add_decay (E := E) hc₁_pos.le one_pos (hn_pos.trans hγ_gt)
  obtain ⟨K₂, _, hDiening₂⟩ :=
    rpow_le_const_mul_rpow_add_decay (E := E) hc₂_pos.le one_pos (hn_pos.trans hγ_gt)
  set p_inf' : ℝ := p_inf / (p_inf - 1)
  have hp_conj : p_inf.HolderConjugate p_inf' :=
    holderConjugate_conjVarExp (p := id) (x := p_inf) hp_inf_gt1
  have hp_inf'_pos : 0 < p_inf' := zero_lt_one.trans hp_conj.symm.lt
  set α₃ : ℝ := ((n : ℝ) - θ) * p_inf'
  have hα₃_gt : (n : ℝ) < α₃ := by
    have hsum : 1 / p_inf + 1 / p_inf' = 1 := by simpa [one_div] using hp_conj.inv_add_inv_eq_one
    have hθp : θ / (n : ℝ) < 1 / p_inf := by
      rw [div_lt_div_iff₀ hn_pos (zero_lt_one.trans hp_inf_gt1), one_mul]
      linarith [(lt_div_iff₀ hθ).mp hp_inf_lt]
    have h1 : 1 / p_inf' < 1 - θ / (n : ℝ) := by linarith
    have h2 : (n : ℝ) / p_inf' < (n : ℝ) - θ := by
      have := mul_lt_mul_of_pos_left h1 hn_pos
      have hmul : (n : ℝ) * (1 - θ / (n : ℝ)) = (n : ℝ) - θ := by field_simp [hn_pos.ne']
      linarith [show (n : ℝ) * (1 / p_inf') = (n : ℝ) / p_inf' by ring]
    exact (div_lt_iff₀ hp_inf'_pos).mp h2
  set J_p' : ℝ≥0∞ := ∫⁻ z in (Metric.ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-α₃) ∂μ
  have hJ_p'_top : J_p' ≠ ⊤ := (lintegral_compl_ball_enorm_rpow_neg_lt_top hα₃_gt).ne
  set A_inf : ℝ≥0∞ := ENNReal.ofReal K₁ + I_γ
  have hA_inf_top : A_inf ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hI_γ_top⟩
  set M₀ : ℝ≥0∞ := max 1 (J_p' ^ (1 / p_inf') * A_inf ^ (1 / p_inf))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_top : M₀ ≠ ⊤ := max_ne_top ENNReal.one_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_p'_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_inf_top))
  have hM₀_p2_top : M₀ ^ varExpMax μ p₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax) hM₀_top
  set p_nn : ℝ≥0 := p_inf.toNNReal
  set q_nn : ℝ≥0 := q_inf.toNNReal
  have hp_nn_coe : (p_nn : ℝ) = p_inf :=
    Real.coe_toNNReal p_inf (zero_le_one.trans hp_inf_gt1.le)
  have hq_nn_coe : (q_nn : ℝ) = q_inf :=
    Real.coe_toNNReal q_inf (zero_le_one.trans hq_inf_gt1.le)
  have hp_nn_gt1 : (1 : ℝ≥0) < p_nn := by exact_mod_cast hp_nn_coe.symm ▸ hp_inf_gt1
  have hpq_nn : (q_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - θ / (Module.finrank ℝ E : ℝ) := by
    rw [hp_nn_coe, hq_nn_coe]; simpa [one_div] using hinf_rel
  obtain ⟨C_HLS, hHLS⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ≥0∞) μ hθ hp_nn_gt1 hpq_nn
  set B₃ : ℝ≥0∞ := M₀ ^ varExpMax μ p₂ *
    (ENNReal.ofReal K₂ * ((C_HLS : ℝ≥0∞) * A_inf ^ (1 / p_inf)) ^ q_inf + I_γ)
  have hB₃_top : B₃ ≠ ⊤ := ENNReal.mul_ne_top hM₀_p2_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq_inf_gt1.le)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_inf_top))), hI_γ_top⟩)
  refine ⟨B₃, hB₃_top, fun u₂ hu₂ hu₂_le1 hu₂_mod ↦ ?_⟩
  have hu₂_pinf : ∫⁻ y, (u₂ y) ^ p_inf ∂μ ≤ A_inf := by
    have hpt : ∀ y : E, (u₂ y) ^ p_inf ≤
        ENNReal.ofReal K₁ * (u₂ y) ^ p₁ y + (ENNReal.ofReal (Real.exp 1 + ‖y‖)) ^ (-γ) :=
      fun y ↦ hDiening₁ y hp_inf_gt1.le (by rw [abs_sub_comm]; exact hc₁_inf y) (hu₂_le1 y)
    have hleft_m : Measurable (fun y : E ↦ ENNReal.ofReal K₁ * (u₂ y) ^ p₁ y) :=
      (hu₂.pow hp₁.continuous.measurable).const_mul _
    calc
      ∫⁻ y, (u₂ y) ^ p_inf ∂μ ≤ ∫⁻ y, (ENNReal.ofReal K₁ * (u₂ y) ^ p₁ y +
          (ENNReal.ofReal (Real.exp 1 + ‖y‖)) ^ (-γ)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal K₁ * (∫⁻ y, (u₂ y) ^ p₁ y ∂μ) + I_γ := by
          rw [lintegral_add_left hleft_m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A_inf := add_le_add_left ((mul_le_mul_right hu₂_mod _).trans_eq (mul_one _)) I_γ
  have hRP_aem : AEMeasurable (fun x ↦ (TauCeti.rieszPotential μ θ u₂ x) ^ q_inf) μ :=
    (TauCeti.aemeasurable_rieszPotential
      (by simpa only [eNorm_eq_self] using hu₂.aemeasurable)).pow_const _
  have hdec_m : Measurable (fun x : E ↦ (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.add continuous_norm).measurable).pow_const _
  refine ⟨fun x ↦ M₀ ^ varExpMax μ p₂ *
      (ENNReal.ofReal K₂ * (TauCeti.rieszPotential μ θ u₂ x) ^ q_inf +
        (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)),
    ((hRP_aem.const_mul _).add hdec_m.aemeasurable).const_mul _, ?_, fun x ↦ ?_⟩
  · have hp_nn_ne0 : (p_nn : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp_nn_gt1).ne'
    have hq_nn_ne0 : (q_nn : ℝ≥0∞) ≠ 0 := by
      have hq : (0 : ℝ≥0) < q_nn := by
        exact_mod_cast hq_nn_coe.symm ▸ (zero_lt_one.trans hq_inf_gt1)
      exact_mod_cast hq.ne'
    have hHLS_u₂ := hHLS u₂
    have hRP_asm : AEStronglyMeasurable (TauCeti.rieszPotential μ θ u₂) μ :=
      (TauCeti.aemeasurable_rieszPotential
        (by simpa only [eNorm_eq_self] using hu₂.aemeasurable)).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' hq_nn_ne0 ENNReal.coe_ne_top hRP_asm,
      eLpNorm_eq_eLpNorm' hp_nn_ne0 ENNReal.coe_ne_top hu₂.aemeasurable.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at hHLS_u₂
    simp only [ENNReal.coe_toReal, hp_nn_coe, hq_nn_coe, eNorm_eq_self] at hHLS_u₂
    have hRP_q : ∫⁻ x, (TauCeti.rieszPotential μ θ u₂ x) ^ q_inf ∂μ ≤
        ((C_HLS : ℝ≥0∞) * A_inf ^ (1 / p_inf)) ^ q_inf := by
      have h1 := hHLS_u₂.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hu₂_pinf (by positivity)) _)
      calc
        ∫⁻ x, (TauCeti.rieszPotential μ θ u₂ x) ^ q_inf ∂μ
          = ((∫⁻ x, (TauCeti.rieszPotential μ θ u₂ x) ^ q_inf ∂μ) ^ (1 / q_inf)) ^ q_inf := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hq_inf_gt1).ne',
              ENNReal.rpow_one]
        _ ≤ ((C_HLS : ℝ≥0∞) * A_inf ^ (1 / p_inf)) ^ q_inf :=
            ENNReal.rpow_le_rpow h1 (zero_le_one.trans hq_inf_gt1.le)
    rw [lintegral_const_mul' _ _ hM₀_p2_top, lintegral_add_left' (hRP_aem.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (add_le_add_left (mul_le_mul_right hRP_q _) I_γ) _
  · set T₂ : ℝ≥0∞ := ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u₂ y ∂μ
    have hT₂_le_M₀ : T₂ ≤ M₀ := by
      have hf_m : AEMeasurable (fun y ↦ tailKernel E θ (x - y)) μ :=
        ((measurable_tailKernel θ).comp
          (continuous_const.sub continuous_id).measurable).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp_conj.symm hf_m hu₂.aemeasurable
      have hK_int : ∫⁻ y, (tailKernel E θ (x - y)) ^ p_inf' ∂μ = J_p' := by
        have hsym : ∀ y : E, tailKernel E θ (x - y) = tailKernel E θ (y - x) := fun y ↦ by
          dsimp only [tailKernel]; rw [norm_sub_rev, eNorm_sub_rev]
        simp_rw [hsym]
        rw [lintegral_sub_right_eq_self (fun z ↦ (tailKernel E θ z) ^ p_inf') x,
          lintegral_tailKernel_rpow_eq (μ := μ) θ hp_inf'_pos]
      rw [show T₂ = ∫⁻ y, tailKernel E θ (x - y) * u₂ y ∂μ from
        setLIntegral_compl_ball_eq_tailKernel θ u₂ x]
      refine hhold.trans ?_; rw [hK_int]
      exact (mul_le_mul_right (ENNReal.rpow_le_rpow hu₂_pinf (by positivity)) _).trans
        (le_max_right _ _)
    have hT₂_le_RP : T₂ ≤ TauCeti.rieszPotential μ θ u₂ x := by
      dsimp only [T₂]; rw [TauCeti.rieszPotential_def]
      simpa only [eNorm_eq_self] using setLIntegral_le_lintegral (Metric.ball x 1)ᶜ
        (fun y ↦ ‖x - y‖ₑ ^ (θ - (n : ℝ)) * u₂ y)
    have hdiv_le1 : T₂ / M₀ ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
    have hdiv_le_RP : T₂ / M₀ ≤ TauCeti.rieszPotential μ θ u₂ x :=
      (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hM₀_ge1)).trans hT₂_le_RP
    have hD' := (hDiening₂ x (hp₂.one_le_apply x) (hc₂_inf x) hdiv_le1).trans
      (add_le_add_left (mul_le_mul_right
        (ENNReal.rpow_le_rpow hdiv_le_RP (zero_le_one.trans hq_inf_gt1.le)) _) _)
    have hM₀_ne0 : M₀ ≠ 0 := (zero_lt_one.trans_le hM₀_ge1).ne'
    have hmul_eq : T₂ = M₀ * (T₂ / M₀) := by rw [mul_comm, ENNReal.div_mul_cancel hM₀_ne0 hM₀_top]
    conv_lhs => rw [hmul_eq]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans (hp₂.one_le_apply x))]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hM₀_ge1 (hp₂.apply_le_varExpMax x)) hD'

private lemma exists_lintegral_rpow_rieszPotential_le_of_modular_le_one
    {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : E → ℝ≥0∞, AEMeasurable u μ →
      ∫⁻ y, (u y) ^ p₁ y ∂μ ≤ 1 →
      ∫⁻ x, (TauCeti.rieszPotential μ θ u x) ^ p₂ x ∂μ ≤ ENNReal.ofReal M := by
  obtain ⟨_, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨B₁, hB₁_top, hP1⟩ := exists_local_piece_bound (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨B₂, hB₂_top, hP2⟩ := exists_high_tail_bound (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨B₃, hB₃_top, hP3⟩ := exists_low_tail_bound (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  have h3_top : (3 : ℝ≥0∞) ^ varExpMax μ p₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax) (by norm_num)
  set B_tot : ℝ≥0∞ := (3 : ℝ≥0∞) ^ varExpMax μ p₂ * (B₁ + B₂ + B₃)
  have hB_tot_top : B_tot ≠ ⊤ := ENNReal.mul_ne_top h3_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hB₁_top, hB₂_top⟩, hB₃_top⟩)
  refine ⟨max 1 B_tot.toReal, le_max_left _ _, fun u hu hu_mod ↦ ?_⟩
  set u' : E → ℝ≥0∞ := hu.mk u
  have hu'_m : Measurable u' := hu.measurable_mk
  have hu_ae : u =ᵐ[μ] u' := hu.ae_eq_mk
  have hRP_eq : ∀ x : E, TauCeti.rieszPotential μ θ u x = TauCeti.rieszPotential μ θ u' x :=
    fun x ↦ TauCeti.rieszPotential_congr_ae (hu_ae.mono fun y hy ↦ by simp [hy])
  simp_rw [hRP_eq]
  have hu'_mod : ∫⁻ y, (u' y) ^ p₁ y ∂μ ≤ 1 :=
    (lintegral_congr_ae (hu_ae.symm.mono fun y hy ↦ congr_arg (· ^ p₁ y) hy)).symm ▸ hu_mod
  have hu'_norm : enormVarLpNorm p₁ u' μ ≤ 1 :=
    (enormVarLpNorm_le_one_iff hp₁.isVariableExponent).mpr
      (by simpa [enormVarLpModular_def, eNorm_eq_self] using hu'_mod)
  set u₁ : E → ℝ≥0∞ := fun y ↦ if 1 < u' y then u' y else 0
  set u₂ : E → ℝ≥0∞ := fun y ↦ if u' y ≤ 1 then u' y else 0
  have hu₁_m : Measurable u₁ :=
    Measurable.ite (measurableSet_lt measurable_const hu'_m) hu'_m measurable_const
  have hu₂_m : Measurable u₂ :=
    Measurable.ite (measurableSet_le hu'_m measurable_const) hu'_m measurable_const
  have hu'_split : ∀ y : E, u' y = u₁ y + u₂ y := fun y ↦ by
    by_cases h : 1 < u' y
    · simp [u₁, u₂, h, not_le.mpr h]
    · simp [u₁, u₂, h, le_of_not_gt h]
  have hu₁_l1 : ∫⁻ y, u₁ y ∂μ ≤ 1 := (lintegral_mono fun y ↦ by
    dsimp only [u₁]; split_ifs with h
    · exact ((ENNReal.rpow_one (u' y)).symm.le).trans
        (ENNReal.rpow_le_rpow_of_exponent_le h.le (hp₁.one_le_apply y))
    · exact zero_le).trans hu'_mod
  have hu₂_le1 : ∀ y : E, u₂ y ≤ 1 := fun y ↦ by dsimp only [u₂]; split_ifs with h <;> simp [h]
  have hu₂_mod : ∫⁻ y, (u₂ y) ^ p₁ y ∂μ ≤ 1 := (lintegral_mono fun y ↦ by
    have hle : u₂ y ≤ u' y := by dsimp only [u₂]; split_ifs <;> simp
    exact ENNReal.rpow_le_rpow hle (zero_le_one.trans (hp₁.one_le_apply y))).trans hu'_mod
  obtain ⟨G₁, hG₁_m, hInt1, hpt1⟩ := hP1 u' hu'_m hu'_norm
  obtain ⟨G₂, hG₂_m, hInt2, hpt2⟩ := hP2 u₁ hu₁_m hu₁_l1
  obtain ⟨G₃, hG₃_m, hInt3, hpt3⟩ := hP3 u₂ hu₂_m hu₂_le1 hu₂_mod
  have hpointwise : ∀ x : E, (TauCeti.rieszPotential μ θ u' x) ^ p₂ x ≤
      (3 : ℝ≥0∞) ^ varExpMax μ p₂ * (G₁ x + G₂ x + G₃ x) := fun x ↦ by
    have hsplit_x : TauCeti.rieszPotential μ θ u' x =
        (∫⁻ y in Metric.ball x 1, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u' y ∂μ) +
        (∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₁ y ∂μ) +
        ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₂ y ∂μ := by
      rw [TauCeti.rieszPotential_def,
        ← lintegral_add_compl _ (Metric.isOpen_ball (x := x) (ε := 1)).measurableSet]
      have hker_m : Measurable (fun y : E ↦ ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₁ y) :=
        ((continuous_eNorm.comp (continuous_const.sub continuous_id)).measurable.pow_const _).mul
          hu₁_m
      have hcompl_eq : ∫⁻ y in (Metric.ball x 1)ᶜ,
          ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * ‖u' y‖ₑ ∂μ =
          (∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₁ y ∂μ) +
          ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (Module.finrank ℝ E : ℝ)) * u₂ y ∂μ := by
        rw [← lintegral_add_left hker_m]
        exact lintegral_congr fun y ↦ by rw [eNorm_eq_self, hu'_split y, mul_add]
      simp only [eNorm_eq_self] at hcompl_eq ⊢; rw [hcompl_eq, add_assoc]
    rw [hsplit_x]
    exact (add_add_rpow_le_three_pow _ _ _ (zero_le_one.trans (hp₂.one_le_apply x))
      (hp₂.apply_le_varExpMax x)).trans
      (mul_le_mul_right (add_le_add (add_le_add (hpt1 x) (hpt2 x)) (hpt3 x)) _)
  calc
    ∫⁻ x, (TauCeti.rieszPotential μ θ u' x) ^ p₂ x ∂μ
      ≤ ∫⁻ x, (3 : ℝ≥0∞) ^ varExpMax μ p₂ * (G₁ x + G₂ x + G₃ x) ∂μ := lintegral_mono hpointwise
    _ = (3 : ℝ≥0∞) ^ varExpMax μ p₂ * ((∫⁻ x, G₁ x ∂μ) + (∫⁻ x, G₂ x ∂μ) + ∫⁻ x, G₃ x ∂μ) := by
        rw [lintegral_const_mul' _ _ h3_top, lintegral_add_right' _ hG₃_m, lintegral_add_left hG₁_m]
    _ ≤ B_tot := by dsimp only [B_tot]; gcongr
    _ = ENNReal.ofReal B_tot.toReal := (ENNReal.ofReal_toReal hB_tot_top).symm
    _ ≤ ENNReal.ofReal (max 1 B_tot.toReal) := ENNReal.ofReal_le_ofReal (le_max_right _ _)

end ModularBound

/-! ### 3. Riesz Potential Boundedness on Variable Lebesgue Spaces (`thm:varlp-frac-bound`) -/

section Boundedness

variable [Nontrivial E]

/-- **Capone–Cruz-Uribe–Fiorenza / Diening–Harjulehto–Hästö–Růžička fractional integral theorem**
(extended-nonnegative form): if `p₁` is globally log-Hölder with `1 < varExpMin μ p₁` and
`varExpMax μ p₁ < Module.finrank ℝ E / θ` for `0 < θ`, and
`1 / p₂ x = 1 / p₁ x - θ / Module.finrank ℝ E` everywhere, then `TauCeti.rieszPotential μ θ`
maps `L^{p₁(·)}(E, μ)` boundedly into `L^{p₂(·)}(E, μ)` on `AEMeasurable` functions
`u : E → ℝ≥0∞`. -/
theorem exists_enormVarLpNorm_rieszPotential_ennreal_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ≥0∞, AEMeasurable u μ →
      enormVarLpNorm p₂ (TauCeti.rieszPotential μ θ u) μ ≤
        ENNReal.ofReal C * enormVarLpNorm p₁ u μ := by
  obtain ⟨_, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨M, hM1, hmod_bd⟩ :=
    exists_lintegral_rpow_rieszPotential_le_of_modular_le_one (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨M, hM_pos, fun u hu ↦ ?_⟩
  set lam : ℝ≥0∞ := enormVarLpNorm p₁ u μ
  rcases eq_or_ne lam 0 with hlam0 | hlam_ne0
  · have hu0 : u =ᵐ[μ] 0 :=
      (enormVarLpNorm_ennreal_eq_zero_iff hp₁.isVariableExponent hu).mp hlam0
    have hRP0 : TauCeti.rieszPotential μ θ u = 0 := funext fun x ↦ by
      simpa using TauCeti.rieszPotential_congr_ae (μ := μ) (α := θ) (f := u) (g := (0 : E → ℝ≥0∞))
        (hu0.mono fun y hy ↦ by simp [hy]) (x := x)
    rw [hRP0, enormVarLpNorm_zero hp₂.isVariableExponent]; exact zero_le
  rcases eq_or_ne lam ⊤ with hlam_top | hlam_ne_top
  · rw [hlam_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM_pos).ne']; exact le_top
  have hlam_pos : 0 < lam := pos_iff_ne_zero.mpr hlam_ne0
  have hlam_lt_top : lam < ⊤ := lt_top_iff_ne_top.mpr hlam_ne_top
  have hinv_top : lam⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hlam_ne0
  set v : E → ℝ≥0∞ := fun y ↦ lam⁻¹ * u y
  have hv_mod : ∫⁻ y, (v y) ^ p₁ y ∂μ ≤ 1 := by
    simpa only [v, eNorm_eq_self, div_eq_mul_inv, mul_comm (u _)] using
      enormVarLpModular_div_enormVarLpNorm_le_one hp₁.isVariableExponent hlam_pos hlam_lt_top
  have hRPv_mod : ∫⁻ x, ‖TauCeti.rieszPotential μ θ v x‖ₑ ^ p₂ x ∂μ ≤ ENNReal.ofReal M := by
    simpa only [eNorm_eq_self] using hmod_bd v (hu.const_mul lam⁻¹) hv_mod
  have hRPv_norm : enormVarLpNorm p₂ (TauCeti.rieszPotential μ θ v) μ ≤ ENNReal.ofReal M :=
    enormVarLpNorm_le_of_modular_le hp₂.isVariableExponent hRPv_mod
      (ENNReal.one_le_ofReal.mpr hM1) ENNReal.ofReal_lt_top
  have hRPv_eq :
      TauCeti.rieszPotential μ θ v = fun x ↦ lam⁻¹ * TauCeti.rieszPotential μ θ u x :=
    funext fun x ↦ rieszPotential_const_mul_ennreal lam⁻¹ hinv_top θ u x
  rw [hRPv_eq, enormVarLpNorm_const_mul hp₂.isVariableExponent hinv_top] at hRPv_norm
  have hmul := mul_le_mul_right hRPv_norm lam
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hlam_ne0 hlam_ne_top, one_mul, mul_comm lam] at hmul

/-- **Capone–Cruz-Uribe–Fiorenza / Diening–Harjulehto–Hästö–Růžička fractional integral theorem**
(general extended-normed target): under the Sobolev exponent relation
`1 / p₂ x = 1 / p₁ x - θ / Module.finrank ℝ E` with `p₁` globally log-Hölder,
`1 < varExpMin μ p₁`, and `varExpMax μ p₁ < Module.finrank ℝ E / θ`, the Riesz potential
`TauCeti.rieszPotential μ θ` is uniformly bounded from `L^{p₁(·)}(E, μ; F)` to
`L^{p₂(·)}(E, μ; ℝ≥0∞)` on `enormVarLpNorm` for every extended-normed space `F`. -/
theorem exists_enormVarLpNorm_rieszPotential_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [ENorm F] (f : E → F),
      AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      enormVarLpNorm p₂ (TauCeti.rieszPotential μ θ f) μ ≤
        ENNReal.ofReal C * enormVarLpNorm p₁ f μ := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_enormVarLpNorm_rieszPotential_ennreal_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  refine ⟨C, hC, fun {F} _ f hf ↦ ?_⟩
  rw [← TauCeti.rieszPotential_enorm, ← enormVarLpNorm_enorm p₁ f μ]
  exact hbd (fun y ↦ ‖f y‖ₑ) hf

/-- Real Luxemburg-norm boundedness of the real-valued representative
`x ↦ (TauCeti.rieszPotential μ θ f x).toReal` of the Riesz potential for functions in
`MemVarLp p₁ f μ`. -/
theorem exists_varLpNorm_rieszPotential_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [SeminormedAddCommGroup F] (f : E → F),
      MemVarLp p₁ f μ →
      varLpNorm p₂ (fun x ↦ (TauCeti.rieszPotential μ θ f x).toReal) μ ≤
        C * varLpNorm p₁ f μ := by
  obtain ⟨_, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C, hC, hbd⟩ :=
    exists_enormVarLpNorm_rieszPotential_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  refine ⟨C, hC, fun {F} _ f hf ↦ ?_⟩
  have h1 : enormVarLpNorm p₂ (TauCeti.rieszPotential μ θ f) μ ≤
      ENNReal.ofReal C * eVarLpNorm p₁ f μ := by
    simpa only [enormVarLpNorm_eq_eVarLpNorm] using hbd f hf.aestronglyMeasurable.eNorm
  have htop : ENNReal.ofReal C * eVarLpNorm p₁ f μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eVarLpNorm_lt_top.ne
  have heq := eVarLpNorm_toReal_eq_enormVarLpNorm hp₂.isVariableExponent
    (TauCeti.aemeasurable_rieszPotential hf.aestronglyMeasurable.eNorm)
    (h1.trans_lt (lt_top_iff_ne_top.mpr htop))
  have h2 := ENNReal.toReal_mono htop (heq.trans_le h1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h2
  simpa only [varLpNorm_def] using h2

/-- Membership preservation under the Riesz potential: if `f ∈ L^{p₁(·)}(E, μ; F)`, then
`TauCeti.rieszPotential μ θ f` is finite `μ`-a.e. and its real-valued representative lies in
`MemVarLp p₂ · μ`. -/
theorem MemVarLp.rieszPotential {F : Type*} [SeminormedAddCommGroup F]
    {p₁ p₂ : E → ℝ} {θ : ℝ} {f : E → F} (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁) (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ))
    (hf : MemVarLp p₁ f μ) :
    MemVarLp p₂ (fun x ↦ (TauCeti.rieszPotential μ θ f x).toReal) μ := by
  obtain ⟨_, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C, _, hbd⟩ :=
    exists_enormVarLpNorm_rieszPotential_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  have hfin : enormVarLpNorm p₂ (TauCeti.rieszPotential μ θ f) μ < ⊤ :=
    (hbd f hf.aestronglyMeasurable.eNorm).trans_lt (by
      rw [enormVarLpNorm_eq_eVarLpNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eVarLpNorm_lt_top)
  exact memVarLp_toReal_of_enormVarLpNorm_lt_top hp₂.isVariableExponent
    (TauCeti.aemeasurable_rieszPotential hf.aestronglyMeasurable.eNorm) hfin

/-- **Bochner-integral Riesz potential boundedness on variable Lebesgue spaces**: under the
hypotheses of `exists_enormVarLpNorm_rieszPotential_le`, the vector-valued fractional integral
`x ↦ ∫ y, ‖x - y‖ ^ (θ - Module.finrank ℝ E) • f y ∂μ` satisfies a uniform
`L^{p₁(·)} → L^{p₂(·)}` extended Luxemburg-norm bound for every real normed target space `G`. -/
theorem exists_eVarLpNorm_integral_rieszKernel_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G),
      AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eVarLpNorm p₂
          (fun x ↦ ∫ y, ‖x - y‖ ^ (θ - (Module.finrank ℝ E : ℝ)) • f y ∂μ) μ ≤
        ENNReal.ofReal C * eVarLpNorm p₁ f μ := by
  obtain ⟨_, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C, hC, hbd⟩ :=
    exists_enormVarLpNorm_rieszPotential_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  refine ⟨C, hC, fun {G} _ _ f hf ↦ ?_⟩
  rw [← enormVarLpNorm_eq_eVarLpNorm, ← enormVarLpNorm_eq_eVarLpNorm]
  exact (enormVarLpNorm_mono_ae hp₂.isVariableExponent.ae_nonneg
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using
        TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ θ f x)).trans (hbd f hf)

end Boundedness

/-! ### 4. Ball-Indicator Lower Bound and Radius-Shift (`prop:varlp-frac-ball-shift`) -/

section BallShift

private lemma indicator_ball_le_rieszPotential_of_subset {θ : ℝ}
    (hθn : θ ≤ (Module.finrank ℝ E : ℝ)) {x₀ : E} {r : ℝ} (hr : 0 < r)
    {S : Set E} (hlo : Metric.ball x₀ r ⊆ S) (hhi : S ⊆ Metric.closedBall x₀ r) (x : E) :
    ENNReal.ofReal ((2 : ℝ) ^ (θ - (Module.finrank ℝ E : ℝ)) * r ^ θ) *
        μ (Metric.ball (0 : E) 1) * ‖S.indicator (1 : E → ℝ) x‖ₑ ≤
      TauCeti.rieszPotential μ θ (S.indicator (1 : E → ℝ)) x := by
  set n : ℕ := Module.finrank ℝ E
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Pi.one_apply, eNorm_one, mul_one, TauCeti.rieszPotential_def]
    have hpt : ∀ y ∈ Metric.ball x₀ r,
        ENNReal.ofReal ((2 * r) ^ (θ - (n : ℝ))) ≤
          ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖S.indicator (1 : E → ℝ) y‖ₑ := fun y hy ↦ by
      rw [Set.indicator_of_mem (hlo hy), Pi.one_apply, eNorm_one, mul_one]
      have hdist : ‖x - y‖ ≤ 2 * r := by
        calc
          ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
          _ ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
          _ ≤ r + r := by
            rw [dist_comm x₀ y]
            exact add_le_add (Metric.mem_closedBall.mp (hhi hx)) (Metric.mem_ball.mp hy).le
          _ = 2 * r := by ring
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity),
        show θ - (n : ℝ) = -((n : ℝ) - θ) by ring, ← ofReal_norm]
      exact ennreal_rpow_neg_antitone' (ENNReal.ofReal_le_ofReal hdist) (sub_nonneg.mpr hθn)
    have hreal : (2 * r) ^ (θ - (n : ℝ)) * r ^ n = (2 : ℝ) ^ (θ - (n : ℝ)) * r ^ θ := by
      rw [Real.mul_rpow zero_le_two hr.le, ← Real.rpow_natCast r n, mul_assoc,
        ← Real.rpow_add hr, sub_add_cancel]
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (θ - (n : ℝ)) * r ^ θ) * μ (Metric.ball (0 : E) 1)
        = ENNReal.ofReal ((2 * r) ^ (θ - (n : ℝ))) * μ (Metric.ball x₀ r) := by
          rw [Measure.addHaar_ball_of_pos μ x₀ hr, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), hreal]
      _ = ∫⁻ _ in Metric.ball x₀ r, ENNReal.ofReal ((2 * r) ^ (θ - (n : ℝ))) ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Metric.ball x₀ r,
            ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖S.indicator (1 : E → ℝ) y‖ₑ ∂μ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
      _ ≤ ∫⁻ y, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖S.indicator (1 : E → ℝ) y‖ₑ ∂μ :=
          setLIntegral_le_lintegral _ _
  · rw [Set.indicator_of_notMem hx, eNorm_zero, mul_zero]; exact zero_le

/-- Pointwise lower bound of the Riesz potential on an open ball indicator: for `0 < θ`,
`θ ≤ Module.finrank ℝ E`, `x₀ : E`, `r > 0`, and every `x : E`,
`2 ^ (θ - n) * r ^ θ * μ (ball 0 1) * ‖1_{ball x₀ r}(x)‖ₑ ≤ I_θ (1_{ball x₀ r})(x)`. -/
theorem ball_indicator_le_rieszPotential {θ : ℝ}
    (_hθ : 0 < θ) (hθn : θ ≤ (Module.finrank ℝ E : ℝ))
    (x₀ : E) {r : ℝ} (hr : 0 < r) (x : E) :
    ENNReal.ofReal ((2 : ℝ) ^ (θ - (Module.finrank ℝ E : ℝ)) * r ^ θ) *
        μ (Metric.ball (0 : E) 1) *
        ‖(Metric.ball x₀ r).indicator (1 : E → ℝ) x‖ₑ ≤
      TauCeti.rieszPotential μ θ ((Metric.ball x₀ r).indicator (1 : E → ℝ)) x :=
  indicator_ball_le_rieszPotential_of_subset hθn hr subset_rfl Metric.ball_subset_closedBall x

/-- Pointwise lower bound of the Riesz potential on a closed ball indicator: for `0 < θ`,
`θ ≤ Module.finrank ℝ E`, `x₀ : E`, `r > 0`, and every `x : E`,
`2 ^ (θ - n) * r ^ θ * μ (ball 0 1) * ‖1_{closedBall x₀ r}(x)‖ₑ ≤
I_θ (1_{closedBall x₀ r})(x)`. -/
theorem closedBall_indicator_le_rieszPotential {θ : ℝ}
    (_hθ : 0 < θ) (hθn : θ ≤ (Module.finrank ℝ E : ℝ))
    (x₀ : E) {r : ℝ} (hr : 0 < r) (x : E) :
    ENNReal.ofReal ((2 : ℝ) ^ (θ - (Module.finrank ℝ E : ℝ)) * r ^ θ) *
        μ (Metric.ball (0 : E) 1) *
        ‖(Metric.closedBall x₀ r).indicator (1 : E → ℝ) x‖ₑ ≤
      TauCeti.rieszPotential μ θ ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) x :=
  indicator_ball_le_rieszPotential_of_subset hθn hr Metric.ball_subset_closedBall subset_rfl x

variable [Nontrivial E]

/-- **Open-ball indicator norm shift**: under the Sobolev relation
`1 / p₂ x = 1 / p₁ x - θ / Module.finrank ℝ E` with `p₁` globally log-Hölder,
`1 < varExpMin μ p₁`, and `varExpMax μ p₁ < Module.finrank ℝ E / θ`, there exists `C > 0`
such that `r ^ θ * ‖1_{ball x₀ r}‖_{p₂(·)} ≤ C * ‖1_{ball x₀ r}‖_{p₁(·)}` uniformly over all
centers `x₀ : E` and radii `r > 0`. -/
theorem exists_eVarLpNorm_indicator_ball_rpow_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁)
    (hmin₁ : 1 < varExpMin μ p₁) (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ENNReal.ofReal (r ^ θ) * eVarLpNorm p₂ ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal C * eVarLpNorm p₁ ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨hθn, _, hp₂, _⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C_R, hC_R_pos, hbd⟩ :=
    exists_enormVarLpNorm_rieszPotential_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  set c₀ : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ (θ - (Module.finrank ℝ E : ℝ))) * μ (Metric.ball (0 : E) 1)
  have hc₀_pos : 0 < c₀ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (Metric.measure_ball_pos μ (0 : E) one_pos).ne'
  have hc₀_top : c₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hc₀_real_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_pos.ne' hc₀_top
  refine ⟨C_R / c₀.toReal, div_pos hC_R_pos hc₀_real_pos, fun x₀ {r} hr ↦ ?_⟩
  set f : E → ℝ := (Metric.ball x₀ r).indicator (1 : E → ℝ)
  have hf_m : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ :=
    (aestronglyMeasurable_const.indicator Metric.isOpen_ball.measurableSet).eNorm
  have hpt : ∀ x : E, (c₀ * ENNReal.ofReal (r ^ θ)) * ‖f x‖ₑ ≤
      TauCeti.rieszPotential μ θ f x := fun x ↦ by
    have h := ball_indicator_le_rieszPotential (μ := μ) hθ hθn.le x₀ hr x
    rw [ENNReal.ofReal_mul (by positivity)] at h
    calc
      c₀ * ENNReal.ofReal (r ^ θ) * ‖f x‖ₑ
        = ENNReal.ofReal ((2 : ℝ) ^ (θ - (Module.finrank ℝ E : ℝ))) * ENNReal.ofReal (r ^ θ) *
            μ (Metric.ball (0 : E) 1) * ‖f x‖ₑ := by dsimp only [c₀]; ring
      _ ≤ TauCeti.rieszPotential μ θ f x := h
  have hnorm_le : c₀ * ENNReal.ofReal (r ^ θ) * eVarLpNorm p₂ f μ ≤
      ENNReal.ofReal C_R * eVarLpNorm p₁ f μ := by
    rw [← enormVarLpNorm_eq_eVarLpNorm, ← enormVarLpNorm_eq_eVarLpNorm]
    calc
      c₀ * ENNReal.ofReal (r ^ θ) * enormVarLpNorm p₂ f μ
        = enormVarLpNorm p₂ (fun x ↦ (c₀ * ENNReal.ofReal (r ^ θ)) * ‖f x‖ₑ) μ := by
          rw [enormVarLpNorm_const_mul hp₂.isVariableExponent
            (ENNReal.mul_ne_top hc₀_top ENNReal.ofReal_ne_top), enormVarLpNorm_enorm]
      _ ≤ enormVarLpNorm p₂ (TauCeti.rieszPotential μ θ f) μ :=
          enormVarLpNorm_mono_ae hp₂.isVariableExponent.ae_nonneg
            (Filter.Eventually.of_forall fun x ↦ by simpa only [eNorm_eq_self] using hpt x)
      _ ≤ ENNReal.ofReal C_R * enormVarLpNorm p₁ f μ := hbd f hf_m
  have hc₀_inv : c₀⁻¹ = ENNReal.ofReal c₀.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc₀_real_pos, ENNReal.ofReal_toReal hc₀_top]
  have hmul := mul_le_mul_right hnorm_le c₀⁻¹
  rw [← mul_assoc c₀⁻¹, ← mul_assoc c₀⁻¹, ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_top, one_mul]
    at hmul
  refine hmul.trans_eq ?_
  rw [hc₀_inv, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀_real_pos.le), inv_mul_eq_div]

/-- **Closed-ball indicator norm shift**: under the Sobolev relation
`1 / p₂ x = 1 / p₁ x - θ / Module.finrank ℝ E` with `p₁` globally log-Hölder,
`1 < varExpMin μ p₁`, and `varExpMax μ p₁ < Module.finrank ℝ E / θ`, there exists `C > 0`
such that `r ^ θ * ‖1_{closedBall x₀ r}‖_{p₂(·)} ≤ C * ‖1_{closedBall x₀ r}‖_{p₁(·)}` uniformly
over all centers `x₀ : E` and radii `r > 0`. -/
theorem exists_eVarLpNorm_indicator_closedBall_rpow_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ENNReal.ofReal (r ^ θ) *
          eVarLpNorm p₂ ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal C *
          eVarLpNorm p₁ ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_eVarLpNorm_indicator_ball_rpow_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  refine ⟨C, hC, fun x₀ {r} hr ↦ ?_⟩
  rw [eVarLpNorm_indicator_closedBall_eq_ball, eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr

/-- **Conjugate open-ball indicator norm shift**: combining the primal ball-indicator norm
shift with Izuki's conjugate ball-product equivalence yields a uniform `C > 0` such that
`‖1_{ball x₀ r}‖_{p₁'(·)} * r ^ θ ≤ C * ‖1_{ball x₀ r}‖_{p₂'(·)}` for all `x₀ : E` and
`r > 0`. -/
theorem exists_eVarLpNorm_indicator_ball_conjVarExp_mul_rpow_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      eVarLpNorm (conjVarExp p₁) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ *
          ENNReal.ofReal (r ^ θ) ≤
        ENNReal.ofReal C *
          eVarLpNorm (conjVarExp p₂) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨_, _, hp₂, hmin₂⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C₁, hC₁_pos, hshift⟩ :=
    exists_eVarLpNorm_indicator_ball_rpow_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨K₁, hK₁_ge1, hIz₁⟩ :=
    exists_eVarLpNorm_indicator_ball_mul_conjVarExp_equiv (μ := μ) hp₁ hmin₁
  obtain ⟨_, _, hIz₂⟩ :=
    exists_eVarLpNorm_indicator_ball_mul_conjVarExp_equiv (μ := μ) hp₂ hmin₂
  set rp₂ : ℝ := 1 + 1 / varExpMin μ p₂ - 1 / varExpMax μ p₂
  have hrp₂_pos : 0 < rp₂ := by
    have := one_div_le_one_div_of_le (zero_lt_one.trans hmin₂)
      hp₂.isVariableExponent.varExpMin_le_varExpMax
    dsimp only [rp₂]; linarith
  refine ⟨C₁ * K₁ * rp₂, by positivity, fun x₀ {r} hr ↦ ?_⟩
  set B : Set E := Metric.ball x₀ r
  have hB0 : 0 < μ B := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := measure_ball_lt_top.ne
  set N₂ : ℝ≥0∞ := eVarLpNorm p₂ (B.indicator (1 : E → ℝ)) μ
  have hN₂_pos : 0 < N₂ := eVarLpNorm_indicator_one_pos
    hp₂.isVariableExponent Metric.isOpen_ball.measurableSet hB0 hB_top
  have hN₂_top : N₂ ≠ ⊤ := (eVarLpNorm_indicator_one_lt_top
    hp₂.isVariableExponent Metric.isOpen_ball.measurableSet hB0 hB_top).ne
  have hμ_le : μ B ≤ ENNReal.ofReal rp₂ *
      (N₂ * eVarLpNorm (conjVarExp p₂) (B.indicator (1 : E → ℝ)) μ) := by
    have h := mul_le_mul_right (hIz₂ x₀ hr).1 (ENNReal.ofReal rp₂)
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hrp₂_pos).ne'
      ENNReal.ofReal_ne_top, one_mul] at h
  have hprod :
      N₂ * (eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) μ * ENNReal.ofReal (r ^ θ)) ≤
        N₂ * (ENNReal.ofReal (C₁ * K₁ * rp₂) *
          eVarLpNorm (conjVarExp p₂) (B.indicator (1 : E → ℝ)) μ) := by
    calc
      N₂ * (eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) μ * ENNReal.ofReal (r ^ θ))
        = (ENNReal.ofReal (r ^ θ) * N₂) *
            eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) μ := by ring
      _ ≤ (ENNReal.ofReal C₁ * eVarLpNorm p₁ (B.indicator (1 : E → ℝ)) μ) *
            eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) μ :=
          mul_le_mul_left (hshift x₀ hr) _
      _ = ENNReal.ofReal C₁ * (eVarLpNorm p₁ (B.indicator (1 : E → ℝ)) μ *
            eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) μ) := by ring
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K₁ * μ B) := mul_le_mul_right (hIz₁ x₀ hr).2 _
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K₁ * (ENNReal.ofReal rp₂ *
            (N₂ * eVarLpNorm (conjVarExp p₂) (B.indicator (1 : E → ℝ)) μ))) :=
          mul_le_mul_right (mul_le_mul_right hμ_le _) _
      _ = N₂ * (ENNReal.ofReal (C₁ * K₁ * rp₂) *
            eVarLpNorm (conjVarExp p₂) (B.indicator (1 : E → ℝ)) μ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₁_pos.le]; ring
  have hcancel := mul_le_mul_right hprod N₂⁻¹
  rwa [← mul_assoc N₂⁻¹, ← mul_assoc N₂⁻¹, ENNReal.inv_mul_cancel hN₂_pos.ne' hN₂_top,
    one_mul, one_mul] at hcancel

/-- **Conjugate closed-ball indicator norm shift**: under the Sobolev relation
`1 / p₂ x = 1 / p₁ x - θ / Module.finrank ℝ E` with `p₁` globally log-Hölder,
`1 < varExpMin μ p₁`, and `varExpMax μ p₁ < Module.finrank ℝ E / θ`, there exists `C > 0`
such that `‖1_{closedBall x₀ r}‖_{p₁'(·)} * r ^ θ ≤ C * ‖1_{closedBall x₀ r}‖_{p₂'(·)}`
uniformly over all centers `x₀ : E` and radii `r > 0`. -/
theorem exists_eVarLpNorm_indicator_closedBall_conjVarExp_mul_rpow_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      eVarLpNorm (conjVarExp p₁) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ *
          ENNReal.ofReal (r ^ θ) ≤
        ENNReal.ofReal C *
          eVarLpNorm (conjVarExp p₂) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_eVarLpNorm_indicator_ball_conjVarExp_mul_rpow_le (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  refine ⟨C, hC, fun x₀ {r} hr ↦ ?_⟩
  rw [eVarLpNorm_indicator_closedBall_eq_ball, eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr

/-- **Reciprocal conjugate closed-ball indicator shift**: equivalent inverse formulation
`‖1_{closedBall x₀ r}‖_{p₂'(·)}⁻¹ ≤ C * r ^ (-θ) * ‖1_{closedBall x₀ r}‖_{p₁'(·)}⁻¹`
for all `x₀ : E` and `r > 0`. -/
theorem exists_inv_eVarLpNorm_indicator_closedBall_conjVarExp_le {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hmin₁ : 1 < varExpMin μ p₁)
    (hmax₁ : varExpMax μ p₁ < (Module.finrank ℝ E : ℝ) / θ)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      (eVarLpNorm (conjVarExp p₂) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ)⁻¹ ≤
        ENNReal.ofReal C * ENNReal.ofReal (r ^ (-θ)) *
          (eVarLpNorm (conjVarExp p₁) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ)⁻¹ := by
  obtain ⟨_, _, hp₂, hmin₂⟩ := sobolev_varExp_props (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  obtain ⟨C, hC, hbd⟩ :=
    exists_eVarLpNorm_indicator_closedBall_conjVarExp_mul_rpow_le
      (μ := μ) hθ hp₁ hmin₁ hmax₁ hrel
  refine ⟨C, hC, fun x₀ {r} hr ↦ ?_⟩
  set B : Set E := Metric.closedBall x₀ r
  have hB0 : 0 < μ B := by
    rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r]; exact Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := by
    rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r]; exact measure_ball_lt_top.ne
  set A : ℝ≥0∞ := eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) μ
  set Bnorm : ℝ≥0∞ := eVarLpNorm (conjVarExp p₂) (B.indicator (1 : E → ℝ)) μ
  have hA_pos : 0 < A := eVarLpNorm_indicator_one_pos (hp₁.isVariableExponent.conjVarExp hmin₁)
    Metric.isClosed_closedBall.measurableSet hB0 hB_top
  have hA_top : A ≠ ⊤ := (eVarLpNorm_indicator_one_lt_top
    (hp₁.isVariableExponent.conjVarExp hmin₁) Metric.isClosed_closedBall.measurableSet
    hB0 hB_top).ne
  have hBn_pos : 0 < Bnorm := eVarLpNorm_indicator_one_pos
    (hp₂.isVariableExponent.conjVarExp hmin₂) Metric.isClosed_closedBall.measurableSet hB0 hB_top
  have hBn_top : Bnorm ≠ ⊤ := (eVarLpNorm_indicator_one_lt_top
    (hp₂.isVariableExponent.conjVarExp hmin₂) Metric.isClosed_closedBall.measurableSet
    hB0 hB_top).ne
  have hr_pos : 0 < r ^ θ := Real.rpow_pos_of_pos hr θ
  have h1 := mul_le_mul_right (hbd x₀ hr) (Bnorm⁻¹ * (ENNReal.ofReal (r ^ θ))⁻¹ * A⁻¹)
  have hlhs : (Bnorm⁻¹ * (ENNReal.ofReal (r ^ θ))⁻¹ * A⁻¹) * (A * ENNReal.ofReal (r ^ θ)) =
      Bnorm⁻¹ := by
    calc
      (Bnorm⁻¹ * (ENNReal.ofReal (r ^ θ))⁻¹ * A⁻¹) * (A * ENNReal.ofReal (r ^ θ))
        = Bnorm⁻¹ * ((A⁻¹ * A) *
            ((ENNReal.ofReal (r ^ θ))⁻¹ * ENNReal.ofReal (r ^ θ))) := by ring
      _ = Bnorm⁻¹ := by
          rw [ENNReal.inv_mul_cancel hA_pos.ne' hA_top,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
            mul_one, mul_one]
  have hrhs : (Bnorm⁻¹ * (ENNReal.ofReal (r ^ θ))⁻¹ * A⁻¹) * (ENNReal.ofReal C * Bnorm) =
      ENNReal.ofReal C * ENNReal.ofReal (r ^ (-θ)) * A⁻¹ := by
    calc
      (Bnorm⁻¹ * (ENNReal.ofReal (r ^ θ))⁻¹ * A⁻¹) * (ENNReal.ofReal C * Bnorm)
        = ENNReal.ofReal C * (ENNReal.ofReal (r ^ θ))⁻¹ * A⁻¹ * (Bnorm⁻¹ * Bnorm) := by ring
      _ = ENNReal.ofReal C * ENNReal.ofReal (r ^ (-θ)) * A⁻¹ := by
          rw [ENNReal.inv_mul_cancel hBn_pos.ne' hBn_top, mul_one,
            ← ENNReal.ofReal_inv_of_pos hr_pos, ← Real.rpow_neg hr.le]
  rwa [hlhs, hrhs] at h1

end BallShift

/-! ### 5. Constant and Radial Log-Hölder Non-Vacuity Witnesses (`cor:varlp-frac-witnesses`) -/

section Witnesses

variable [Nontrivial E]

/-- Constant-exponent specialization of the variable-exponent Riesz potential bound, verifying
joint satisfiability for any `0 < θ`, `1 < q₁`, and `q₁ < Module.finrank ℝ E / θ`. -/
theorem exists_enormVarLpNorm_rieszPotential_const_le {θ q₁ : ℝ}
    (hθ : 0 < θ) (hq₁ : 1 < q₁) (hq₁_max : q₁ < (Module.finrank ℝ E : ℝ) / θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [ENorm F] (f : E → F),
      AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      enormVarLpNorm (fun _ : E ↦ (1 / q₁ - θ / (Module.finrank ℝ E : ℝ))⁻¹)
          (TauCeti.rieszPotential μ θ f) μ ≤
        ENNReal.ofReal C * enormVarLpNorm (fun _ : E ↦ q₁) f μ :=
  exists_enormVarLpNorm_rieszPotential_le (μ := μ) hθ
    (isGlobalLogHolderVarExp_const μ hq₁.le)
    (by rwa [varExpMin_const μ (zero_le_one.trans hq₁.le)])
    (by rwa [varExpMax_const μ (zero_le_one.trans hq₁.le)])
    (fun _ ↦ by simp)

/-- Non-constant radial log-Hölder witness: for any `0 < θ`, `1 < c`, `0 < ε` with
`c + ε < Module.finrank ℝ E / θ`, the Sobolev pair with `p₁ = radialLogHolderVarExp c ε`
satisfies the Riesz potential boundedness inequality. -/
theorem exists_enormVarLpNorm_rieszPotential_radialLogHolderVarExp_le {θ c ε : ℝ}
    (hθ : 0 < θ) (hc : 1 < c) (hε : 0 < ε) (hmax : c + ε < (Module.finrank ℝ E : ℝ) / θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [ENorm F] (f : E → F),
      AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      enormVarLpNorm
          (fun x : E ↦ (1 / radialLogHolderVarExp c ε x - θ / (Module.finrank ℝ E : ℝ))⁻¹)
          (TauCeti.rieszPotential μ θ f) μ ≤
        ENNReal.ofReal C * enormVarLpNorm (radialLogHolderVarExp c ε) f μ :=
  exists_enormVarLpNorm_rieszPotential_le (μ := μ) hθ
    (isGlobalLogHolderVarExp_radialLogHolderVarExp μ hc.le hε)
    (by rwa [varExpMin_radialLogHolderVarExp μ hc.le hε])
    (by rwa [varExpMax_radialLogHolderVarExp μ hc.le hε])
    (fun _ ↦ by simp)

end Witnesses

end MeasureTheory
