/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated Residual Compression Operators

Multi-round deterministic and stochastic repeated residual compression (error-refinement boosting)
on additive groups, real normed spaces, and finite-dimensional Euclidean spaces:

- **Deterministic (`Optimization.repeatedDetCompressor`, `Optimization.repeatedDetDelta`)**:
  telescoping sum $\sum_{q=0}^{R-1} \Delta_q(u) = c_R(u)$, Borel measurability, geometric
  contraction $\|c_R(u) - u\|^2 \le (1 - \alpha)^R \|u\|^2$, and linear rate sandwich
  $1 - R\alpha \le (1 - \alpha)^R \le 1 - \frac{1}{2} R\alpha$ ($0 \le \alpha \le 1$,
  $R\alpha \le 1$).
- **Stochastic (`Optimization.repeatedCompressor`, `Optimization.repeatedDelta`)**: telescoping sum
  over $\omega : \mathrm{Fin}\,R \to \Xi$, pointwise and joint strong measurability, and
  $\mu^{\otimes R}$-contraction $\int \|c_R(\omega, u) - u\|^2\,d\mu^{\otimes R} \le
  (1 - \alpha)^R \|u\|^2$.
- **Top-$K$ exact recovery & Bernoulli witnesses**: sparsity $\le R K$, exact recovery $c_R(u) = u$
  for $\mathrm{card}(\iota) \le R K$, all-ones sharpness for $R K < \mathrm{card}(\iota)$, and
  exact $2^{-R}\|u\|^2$ fair-coin Bernoulli error and sharpness.

## Main declarations

`Optimization.repeatedDetCompressor`, `Optimization.repeatedDetDelta`,
`Optimization.repeatedDetCompressor_eq_sum_delta`,
`Optimization.IsDetContractiveCompressor.repeatedDetCompressor`,
`Optimization.one_sub_pow_sandwich_of_mul_le_half`, `Optimization.repeatedCompressor`,
`Optimization.repeatedDelta`, `Optimization.repeatedCompressor_eq_sum_delta`,
`Optimization.stronglyMeasurable_uncurry_repeatedCompressor`,
`Optimization.IsContractiveCompressor.repeatedCompressor`,
`Optimization.IsContractiveCompressor.integral_repeatedCompressor_sub_sq_le`,
`Optimization.repeatedDetCompressor_topKApply_eq_self`,
`Optimization.integral_norm_repeatedCompressor_bernoulliSparsifier_sub_sq`.
-/

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory

namespace Optimization

section DeterministicAlgebra
variable {H : Type*} [AddCommGroup H]

/-- Deterministic $R$-round repeated residual compression of $C : H \to H$, initialized at
$c_0(u) = 0$ and updated recursively by $c_{q+1}(u) = c_q(u) + C(u - c_q(u))$. -/
@[expose] public def repeatedDetCompressor (C : H → H) : ℕ → H → H
  | 0 => fun _ ↦ 0
  | q + 1 => fun u ↦ let c := repeatedDetCompressor C q u; c + C (u - c)

/-- Definitional recursion characterization of `Optimization.repeatedDetCompressor`. -/
public theorem repeatedDetCompressor_def (C : H → H) (R : ℕ) (u : H) :
    repeatedDetCompressor C R u = match R with
      | 0 => 0
      | q + 1 => let c := repeatedDetCompressor C q u; c + C (u - c) := by cases R <;> rfl

/-- Zero rounds of deterministic repeated compression return $0$. -/
@[simp, grind =]
public theorem repeatedDetCompressor_zero (C : H → H) (u : H) :
    repeatedDetCompressor C 0 u = 0 := rfl

/-- Successor recursion step for `Optimization.repeatedDetCompressor`. -/
@[simp, grind =]
public theorem repeatedDetCompressor_succ (C : H → H) (q : ℕ) (u : H) :
    repeatedDetCompressor C (q + 1) u =
      repeatedDetCompressor C q u + C (u - repeatedDetCompressor C q u) := rfl

/-- If $C(0) = 0$, deterministic repeated residual compression fixes $0$ for every round $R$. -/
public theorem repeatedDetCompressor_apply_zero {C : H → H} (h0 : C 0 = 0) (R : ℕ) :
    repeatedDetCompressor C R 0 = 0 := by
  induction R with | zero => simp | succ _ ih => simp [ih, h0]

/-- Round-$q$ compressed residual message $\Delta_q(u) = C(u - c_q(u))$. -/
@[expose] public def repeatedDetDelta (C : H → H) (q : ℕ) (u : H) : H :=
  C (u - repeatedDetCompressor C q u)

/-- Definitional unfolding of `Optimization.repeatedDetDelta`. -/
public theorem repeatedDetDelta_def (C : H → H) (q : ℕ) (u : H) :
    repeatedDetDelta C q u = C (u - repeatedDetCompressor C q u) := rfl

/-- Telescoping sum reconstruction: $\sum_{q=0}^{R-1} \Delta_q(u) = c_R(u)$. -/
public theorem repeatedDetCompressor_eq_sum_delta (C : H → H) (R : ℕ) (u : H) :
    ∑ q ∈ Finset.range R, repeatedDetDelta C q u = repeatedDetCompressor C R u := by
  induction R with | zero => simp | succ q ih =>
    rw [Finset.sum_range_succ, ih, repeatedDetCompressor_succ, repeatedDetDelta_def]

/-- Residual update identity: $u - c_{q+1}(u) = (u - c_q(u)) - C(u - c_q(u))$. -/
public theorem sub_repeatedDetCompressor_succ (C : H → H) (q : ℕ) (u : H) :
    u - repeatedDetCompressor C (q + 1) u =
      (u - repeatedDetCompressor C q u) - C (u - repeatedDetCompressor C q u) := by
  rw [repeatedDetCompressor_succ]; abel

private lemma repeatedDetCompressor_succ_sub (C : H → H) (q : ℕ) (u : H) :
    repeatedDetCompressor C (q + 1) u - u =
      C (u - repeatedDetCompressor C q u) - (u - repeatedDetCompressor C q u) := by
  rw [repeatedDetCompressor_succ]; abel
end DeterministicAlgebra

section DeterministicNormed
variable {H : Type*} [NormedAddCommGroup H]

/-- On a second-countable Borel normed group, Borel measurability of $C$ lifts to $c_R$. -/
public theorem measurable_repeatedDetCompressor [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {C : H → H} (hC : Measurable C) (R : ℕ) :
    Measurable (repeatedDetCompressor C R) := by
  induction R with | zero => exact measurable_const | succ _ ih =>
    exact ih.add (hC.comp (measurable_id.sub ih))

/-- Geometric squared-residual contraction: $\|c_R(u) - u\|^2 \le (1 - \alpha)^R \|u\|^2$. -/
public theorem IsDetContractiveCompressor.norm_repeatedDetCompressor_sub_sq_le
    {C : H → H} {α : ℝ} (hC : IsDetContractiveCompressor C α) (hα : α ≤ 1) (R : ℕ) (u : H) :
    ‖repeatedDetCompressor C R u - u‖ ^ 2 ≤ (1 - α) ^ R * ‖u‖ ^ 2 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  induction R with | zero => simp | succ q ih =>
    rw [repeatedDetCompressor_succ_sub]
    exact (hC.apply _).trans (by rw [norm_sub_rev]; exact
      (mul_le_mul_of_nonneg_left ih h1α).trans_eq (by ring))

/-- Deterministic $R$-round repeated compression boosts an $\alpha$-contractive compressor
($\alpha \le 1$) to a $(1 - (1 - \alpha)^R)$-contractive compressor. -/
public theorem IsDetContractiveCompressor.repeatedDetCompressor
    {C : H → H} {α : ℝ} (hC : IsDetContractiveCompressor C α) (hα : α ≤ 1) (R : ℕ) :
    IsDetContractiveCompressor (Optimization.repeatedDetCompressor C R) (1 - (1 - α) ^ R) :=
  fun u ↦ by simpa only [sub_sub_cancel] using hC.norm_repeatedDetCompressor_sub_sq_le hα R u
end DeterministicNormed

section RateSandwich
/-- Bernoulli lower bound: for $\alpha \le 1$, $1 - R\alpha \le (1 - \alpha)^R$. -/
public theorem one_sub_mul_le_one_sub_pow {α : ℝ} (hα1 : α ≤ 1) (R : ℕ) :
    1 - (R : ℝ) * α ≤ (1 - α) ^ R := by
  induction R with | zero => simp | succ q ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hα1)
    have hexp : 1 - ((q : ℕ) + 1 : ℝ) * α ≤ (1 - (q : ℝ) * α) * (1 - α) := by
      linarith [(by positivity : 0 ≤ (q : ℝ) * α ^ 2)]
    push_cast; exact hexp.trans (hmul.trans_eq (pow_succ (1 - α) q).symm)

/-- Second-order binomial upper bound: for $0 \le \alpha \le 1$,
$(1 - \alpha)^R \le 1 - R\alpha + \frac{R(R - 1)}{2}\alpha^2$. -/
public theorem one_sub_pow_le_quadratic {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (R : ℕ) :
    (1 - α) ^ R ≤ 1 - (R : ℝ) * α + (R : ℝ) * ((R : ℝ) - 1) / 2 * α ^ 2 := by
  induction R with | zero => simp | succ q ih =>
    have hmul : (1 - α) ^ (q + 1) ≤
        (1 - (q : ℝ) * α + (q : ℝ) * ((q : ℝ) - 1) / 2 * α ^ 2) * (1 - α) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hα1)
    have hqq1 : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := by
      rcases eq_or_ne q 0 with rfl | hq; · simp
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hq1)
    have hcub : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 * α ^ 3 :=
      mul_nonneg (div_nonneg hqq1 (by positivity)) (pow_nonneg hα0 3)
    push_cast; linarith

/-- Linear upper bound: when $0 \le \alpha \le 1$ and $R\alpha \le 1$,
$(1 - \alpha)^R \le 1 - \frac{1}{2} R\alpha$. -/
public theorem one_sub_pow_le_one_sub_half_mul {α : ℝ} {R : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hRα : (R : ℝ) * α ≤ 1) :
    (1 - α) ^ R ≤ 1 - (R : ℝ) * α / 2 := by
  have hquad := one_sub_pow_le_quadratic hα0 hα1 R
  have hdiff : ((R : ℝ) * α) ^ 2 / 2 - (R : ℝ) * ((R : ℝ) - 1) / 2 * α ^ 2 =
      (R : ℝ) * α ^ 2 / 2 := by ring
  have hRα_nonneg : 0 ≤ (R : ℝ) * α := mul_nonneg (Nat.cast_nonneg R) hα0
  nlinarith [(by positivity : 0 ≤ (R : ℝ) * α ^ 2 / 2)]

/-- Two-sided linear contraction sandwich when $0 \le \alpha \le 1$ and $R\alpha \le 1 / 2$:
$1 / 2 \le 1 - R\alpha \le (1 - \alpha)^R \le 1 - \frac{1}{2} R\alpha$. -/
public theorem one_sub_pow_sandwich_of_mul_le_half {α : ℝ} {R : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hRα : (R : ℝ) * α ≤ 1 / 2) :
    1 / 2 ≤ 1 - (R : ℝ) * α ∧
      1 - (R : ℝ) * α ≤ (1 - α) ^ R ∧ (1 - α) ^ R ≤ 1 - (R : ℝ) * α / 2 :=
  ⟨by linarith, one_sub_mul_le_one_sub_pow hα1 R,
    one_sub_pow_le_one_sub_half_mul hα0 hα1 (by linarith)⟩

/-- When $0 \le \alpha \le 1$ and $R\alpha \le 1$, deterministic $R$-round repeated compression of
an $\alpha$-contractive compressor is $(R\alpha / 2)$-contractive. -/
public theorem IsDetContractiveCompressor.repeatedDetCompressor_half_mul
    {H : Type*} [NormedAddCommGroup H] {C : H → H} {α : ℝ} {R : ℕ}
    (hC : IsDetContractiveCompressor C α) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hRα : (R : ℝ) * α ≤ 1) :
    IsDetContractiveCompressor (Optimization.repeatedDetCompressor C R) ((R : ℝ) * α / 2) :=
  (hC.repeatedDetCompressor hα1 R).mono (by linarith [one_sub_pow_le_one_sub_half_mul hα0 hα1 hRα])
end RateSandwich

section StochasticAlgebra
variable {Ξ H : Type*} [AddCommGroup H]

/-- Stochastic $R$-round repeated residual compression of $C : \Xi \to H \to H$ along
$\omega : \mathrm{Fin}\,R \to \Xi$, updated via $c_{q+1}(\omega, u) = c_q(\mathrm{init}\,\omega, u)
+ C(\omega(\mathrm{last}\,q), u - c_q(\mathrm{init}\,\omega, u))$. -/
def repeatedCompressor (C : Ξ → H → H) : ∀ R : ℕ, (Fin R → Ξ) → H → H
  | 0 => fun _ _ ↦ 0
  | q + 1 => fun ω u ↦
      let c := repeatedCompressor C q (Fin.init ω) u; c + C (ω (Fin.last q)) (u - c)

/-- Definitional recursion characterization of `Optimization.repeatedCompressor`. -/
theorem repeatedCompressor_def (C : Ξ → H → H) (R : ℕ) (ω : Fin R → Ξ) (u : H) :
    repeatedCompressor C R ω u = match R, ω with
      | 0, _ => 0
      | q + 1, ω =>
          let c := repeatedCompressor C q (Fin.init ω) u; c + C (ω (Fin.last q)) (u - c) := by
  cases R <;> rfl

/-- Zero rounds of stochastic repeated compression return $0$. -/
@[simp, grind =]
theorem repeatedCompressor_zero (C : Ξ → H → H) (ω : Fin 0 → Ξ) (u : H) :
    repeatedCompressor C 0 ω u = 0 := rfl

/-- Successor recursion step for `Optimization.repeatedCompressor`. -/
@[simp, grind =]
theorem repeatedCompressor_succ (C : Ξ → H → H) (q : ℕ) (ω : Fin (q + 1) → Ξ) (u : H) :
    repeatedCompressor C (q + 1) ω u = repeatedCompressor C q (Fin.init ω) u +
      C (ω (Fin.last q)) (u - repeatedCompressor C q (Fin.init ω) u) := rfl

/-- Residual update identity for stochastic repeated compression. -/
theorem sub_repeatedCompressor_succ (C : Ξ → H → H) (q : ℕ) (ω : Fin (q + 1) → Ξ) (u : H) :
    u - repeatedCompressor C (q + 1) ω u = (u - repeatedCompressor C q (Fin.init ω) u) -
        C (ω (Fin.last q)) (u - repeatedCompressor C q (Fin.init ω) u) := by
  rw [repeatedCompressor_succ]; abel

private lemma repeatedCompressor_succ_sub (C : Ξ → H → H) (q : ℕ) (ω : Fin (q + 1) → Ξ) (u : H) :
    repeatedCompressor C (q + 1) ω u - u =
      C (ω (Fin.last q)) (u - repeatedCompressor C q (Fin.init ω) u) -
        (u - repeatedCompressor C q (Fin.init ω) u) := by
  rw [repeatedCompressor_succ]; abel

/-- Seed-independent operators reduce `repeatedCompressor` to `repeatedDetCompressor`. -/
theorem repeatedCompressor_const (C₀ : H → H) (R : ℕ) (ω : Fin R → Ξ) (u : H) :
    repeatedCompressor (fun _ : Ξ ↦ C₀) R ω u = repeatedDetCompressor C₀ R u := by
  induction R with | zero => simp | succ _ ih => simp [ih (Fin.init ω)]

/-- Round-$q$ compressed residual message (`q : Fin R`) along $\omega : \mathrm{Fin}\,R \to \Xi$. -/
def repeatedDelta (C : Ξ → H → H) {R : ℕ} (q : Fin R) (ω : Fin R → Ξ) (u : H) : H :=
  C (ω q) (u - repeatedCompressor C q.val (fun i : Fin q.val ↦ ω (Fin.castLE q.isLt.le i)) u)

/-- Definitional unfolding of `Optimization.repeatedDelta`. -/
theorem repeatedDelta_def (C : Ξ → H → H) {R : ℕ} (q : Fin R) (ω : Fin R → Ξ) (u : H) :
    repeatedDelta C q ω u =
      C (ω q) (u - repeatedCompressor C q.val (fun i : Fin q.val ↦ ω (Fin.castLE q.isLt.le i)) u) :=
  rfl

/-- Telescoping sum reconstruction: $\sum_{q \in \mathrm{Fin}\,R} \Delta_q(\omega, u) =
c_R(\omega, u)$. -/
theorem repeatedCompressor_eq_sum_delta (C : Ξ → H → H) (R : ℕ) (ω : Fin R → Ξ) (u : H) :
    ∑ q : Fin R, repeatedDelta C q ω u = repeatedCompressor C R ω u := by
  induction R with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc, repeatedCompressor_succ]
    have hinit : (∑ i : Fin m, repeatedDelta C i.castSucc ω u) =
        ∑ i : Fin m, repeatedDelta C i (Fin.init ω) u := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hinit, ih (Fin.init ω)]; rfl
end StochasticAlgebra

private lemma measurable_fin_init {Ξ : Type*} [MeasurableSpace Ξ] (q : ℕ) :
    Measurable (Fin.init : (Fin (q + 1) → Ξ) → Fin q → Ξ) :=
  Measurable.of_eval fun i : Fin q ↦ measurable_pi_apply i.castSucc

private lemma measurePreserving_init_last {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [SigmaFinite μ] (q : ℕ) :
    MeasurePreserving (fun ω : Fin (q + 1) → Ξ ↦ (Fin.init ω, ω (Fin.last q)))
      (Measure.pi fun _ : Fin (q + 1) ↦ μ) ((Measure.pi fun _ : Fin q ↦ μ).prod μ) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ μ) (Fin.last q)
  have h2 : MeasurePreserving Prod.swap
      (μ.prod (Measure.pi fun _ : Fin q ↦ μ)) ((Measure.pi fun _ : Fin q ↦ μ).prod μ) :=
    Measure.measurePreserving_swap
  have heq : Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ Ξ) (Fin.last q) =
      fun ω : Fin (q + 1) → Ξ ↦ (Fin.init ω, ω (Fin.last q)) := by
    ext ω : 1; refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.init]
  simpa only [heq] using h2.comp h1

private lemma integral_comp_measurePreserving_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢; exact (integral_map hf.aemeasurable hg).symm

section StochasticContraction
variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]

/-- Pointwise strong measurability of $\omega \mapsto c_R(\omega, u)$ when `Function.uncurry C` is
strongly measurable. -/
theorem stronglyMeasurable_repeatedCompressor {C : Ξ → H → H}
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (R : ℕ) (u : H) :
    StronglyMeasurable (fun ω : Fin R → Ξ ↦ repeatedCompressor C R ω u) := by
  induction R with | zero => exact stronglyMeasurable_const | succ q ih =>
    have hc := ih.comp_measurable (measurable_fin_init q)
    exact hc.add (hC_meas.comp_measurable ((measurable_pi_apply (Fin.last q)).prodMk
      ((stronglyMeasurable_const (b := u)).sub hc).measurable))

/-- Joint strong measurability of `Function.uncurry (repeatedCompressor C R)` on a second-countable
Borel normed space $H$. -/
theorem stronglyMeasurable_uncurry_repeatedCompressor [SecondCountableTopology H] {C : Ξ → H → H}
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (R : ℕ) :
    StronglyMeasurable (Function.uncurry (repeatedCompressor C R)) := by
  induction R with | zero => exact stronglyMeasurable_const | succ q ih =>
    have hc := ih.comp_measurable (((measurable_fin_init q).comp measurable_fst).prodMk
      measurable_snd)
    exact hc.add (hC_meas.comp_measurable (((measurable_pi_apply (Fin.last q)).comp
      measurable_fst).prodMk (measurable_snd.stronglyMeasurable.sub hc).measurable))

/-- Main stochastic repeated contraction theorem: if $C$ is a jointly strongly measurable
$\alpha$-contractive compressor ($\alpha \le 1$) under $\mu$, then `repeatedCompressor C R` is
$(1 - (1 - \alpha)^R)$-contractive under $\mu^{\otimes R}$. -/
theorem IsContractiveCompressor.repeatedCompressor {C : Ξ → H → H} {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {α : ℝ} (hC : IsContractiveCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (hα : α ≤ 1) (R : ℕ) :
    IsContractiveCompressor (Optimization.repeatedCompressor C R)
      (Measure.pi fun _ : Fin R ↦ μ) (1 - (1 - α) ^ R) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  induction R with
  | zero => refine ⟨fun _ ↦ memLp_const 0, fun u ↦ ?_⟩; simp [integral_const]
  | succ q ih =>
      let Pq : Measure (Fin q → Ξ) := Measure.pi fun _ : Fin q ↦ μ
      have hmp := measurePreserving_init_last μ q
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · have hv : MemLp (fun ω₀ ↦ u - Optimization.repeatedCompressor C q ω₀ u) 2 Pq :=
          (memLp_const u).sub (ih.memLp_apply u)
        exact (((ih.memLp_apply u).comp_fst μ).add
          (hC.memLp_prod_comp hC_meas hv)).comp_measurePreserving hmp
      · let v : (Fin q → Ξ) → H := fun ω₀ ↦ u - Optimization.repeatedCompressor C q ω₀ u
        have hv : MemLp v 2 Pq := (memLp_const u).sub (ih.memLp_apply u)
        have htrans : ∫ ω, ‖Optimization.repeatedCompressor C (q + 1) ω u - u‖ ^ 2
              ∂(Measure.pi fun _ : Fin (q + 1) ↦ μ) =
            ∫ p : (Fin q → Ξ) × Ξ, ‖C p.2 (v p.1) - v p.1‖ ^ 2 ∂(Pq.prod μ) := by
          simp_rw [repeatedCompressor_succ_sub]
          exact integral_comp_measurePreserving_real hmp
            ((hC.memLp_prod_comp_sub hC_meas hv).aestronglyMeasurable.norm.pow 2)
        have hv_norm : (fun ω₀ ↦ ‖v ω₀‖ ^ 2) =
            fun ω₀ ↦ ‖Optimization.repeatedCompressor C q ω₀ u - u‖ ^ 2 :=
          funext fun _ ↦ congr_arg (· ^ 2) (norm_sub_rev _ _)
        rw [htrans]
        exact (hC.integral_prod_norm_comp_sub_sq_le hC_meas hv).trans (by
          rw [hv_norm]; exact (mul_le_mul_of_nonneg_left (ih.integral_norm_sub_sq_le u)
            h1α).trans_eq (by ring))

/-- Expected squared-residual geometric decay:
$\int \|c_R(\omega, u) - u\|^2\,d\mu^{\otimes R}(\omega) \le (1 - \alpha)^R \|u\|^2$. -/
theorem IsContractiveCompressor.integral_repeatedCompressor_sub_sq_le
    {C : Ξ → H → H} {μ : Measure Ξ} [IsProbabilityMeasure μ] {α : ℝ}
    (hC : IsContractiveCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hα : α ≤ 1) (R : ℕ) (u : H) :
    ∫ ω, ‖Optimization.repeatedCompressor C R ω u - u‖ ^ 2 ∂(Measure.pi fun _ : Fin R ↦ μ) ≤
      (1 - α) ^ R * ‖u‖ ^ 2 := by
  simpa only [sub_sub_cancel] using (hC.repeatedCompressor hC_meas hα R).integral_norm_sub_sq_le u

/-- When $0 \le \alpha \le 1$ and $R\alpha \le 1$, stochastic $R$-round repeated compression is
$(R\alpha / 2)$-contractive under $\mu^{\otimes R}$. -/
theorem IsContractiveCompressor.repeatedCompressor_half_mul
    {C : Ξ → H → H} {μ : Measure Ξ} [IsProbabilityMeasure μ] {α : ℝ} {R : ℕ}
    (hC : IsContractiveCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hRα : (R : ℝ) * α ≤ 1) :
    IsContractiveCompressor (Optimization.repeatedCompressor C R)
      (Measure.pi fun _ : Fin R ↦ μ) ((R : ℝ) * α / 2) :=
  (hC.repeatedCompressor hC_meas hα1 R).mono
    (by linarith [one_sub_pow_le_one_sub_half_mul hα0 hα1 hRα])
end StochasticContraction

section TopKRepeated
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma card_support_topKApply_le (K : ℕ) (v : EuclideanSpace ℝ ι) :
    (Finset.univ.filter fun j : ι ↦ topKApply ι K v j ≠ 0).card ≤ K := by
  have hsub : (Finset.univ.filter fun j : ι ↦ topKApply ι K v j ≠ 0) ⊆ topKSupport ι K v := by
    intro j hj; rw [Finset.mem_filter] at hj; by_contra hnot; exact hj.2 (by simp [hnot])
  exact (Finset.card_le_card hsub).trans ((card_topKSupport ι K v).trans_le (Nat.min_le_left _ _))

/-- Sparsity upper bound for $R$-round Top-$K$ repeated compression: at most $R \cdot K$ nonzero
coordinates. -/
theorem card_support_repeatedDetCompressor_topKApply_le (K R : ℕ) (u : EuclideanSpace ℝ ι) :
    (Finset.univ.filter fun j : ι ↦
      repeatedDetCompressor (topKApply ι K) R u j ≠ 0).card ≤ R * K := by
  induction R with | zero => simp | succ q ih =>
    let cq := repeatedDetCompressor (topKApply ι K) q u
    let dq := topKApply ι K (u - cq)
    have hsub : (Finset.univ.filter fun j : ι ↦
          repeatedDetCompressor (topKApply ι K) (q + 1) u j ≠ 0) ⊆
        (Finset.univ.filter fun j : ι ↦ cq j ≠ 0) ∪ (Finset.univ.filter fun j : ι ↦ dq j ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      by_contra! hboth; exact hj (by change cq j + dq j = 0; rw [hboth.1, hboth.2, add_zero])
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add ih (card_support_topKApply_le K (u - cq))).trans_eq (by ring)))

private lemma card_support_sub_topKApply_le (K : ℕ) (v : EuclideanSpace ℝ ι) :
    (Finset.univ.filter fun j : ι ↦ (v - topKApply ι K v) j ≠ 0).card ≤
      (Finset.univ.filter fun j : ι ↦ v j ≠ 0).card - K := by
  let S := Finset.univ.filter fun j : ι ↦ v j ≠ 0
  let T := topKSupport ι K v
  have heq : (Finset.univ.filter fun j : ι ↦ (v - topKApply ι K v) j ≠ 0) = S \ T := by
    ext j; simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      PiLp.sub_apply, topKApply_apply]; by_cases hj : j ∈ topKSupport ι K v <;> simp [hj]
  rw [heq]
  by_cases hsub : S ⊆ T
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨j₀, hj₀S, hj₀T⟩ := Finset.not_subset.mp hsub
    have hvj₀ : 0 < |v j₀| := abs_pos.mpr (Finset.mem_filter.mp hj₀S).2
    have hTS : T ⊆ S := fun j hjT ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, abs_pos.mp (hvj₀.trans_le (abs_le_abs_of_mem_topKSupport hjT hj₀T))⟩
    have hK_le : K ≤ Fintype.card ι := by
      by_contra! hlt; exact hj₀T (by rw [mem_topKSupport]; exact (topKRankFin_lt _ _).trans hlt)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, card_topKSupport_of_le hK_le v]

/-- Each round of Top-$K$ repeated residual compression shrinks residual support by at least $K$. -/
theorem card_support_sub_repeatedDetCompressor_topKApply_le (K R : ℕ) (u : EuclideanSpace ℝ ι) :
    (Finset.univ.filter fun j : ι ↦
      (u - repeatedDetCompressor (topKApply ι K) R u) j ≠ 0).card ≤
        (Finset.univ.filter fun j : ι ↦ u j ≠ 0).card - R * K := by
  induction R with | zero => simp | succ q ih =>
    rw [sub_repeatedDetCompressor_succ]
    exact (card_support_sub_topKApply_le K _).trans
      ((Nat.sub_le_sub_right ih K).trans_eq (by rw [Nat.sub_sub, Nat.succ_mul]))

/-- Exact finite-round reconstruction for Top-$K$: whenever $\mathrm{card}(\iota) \le R \cdot K$,
$R$ rounds recover every $u \in \mathbb{R}^\iota$. -/
theorem repeatedDetCompressor_topKApply_eq_self {K R : ℕ} (hRK : Fintype.card ι ≤ R * K)
    (u : EuclideanSpace ℝ ι) : repeatedDetCompressor (topKApply ι K) R u = u := by
  have hcard_u : (Finset.univ.filter fun j : ι ↦ u j ≠ 0).card ≤ R * K :=
    (Finset.card_filter_le _ _).trans (by simpa using hRK)
  have hzero : (Finset.univ.filter fun j : ι ↦
      (u - repeatedDetCompressor (topKApply ι K) R u) j ≠ 0).card = 0 := by
    have hle := card_support_sub_repeatedDetCompressor_topKApply_le K R u; omega
  rw [Finset.card_eq_zero] at hzero; ext j; by_contra hne
  exact Finset.notMem_empty j (hzero ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, sub_ne_zero.mpr (Ne.symm hne)⟩)

/-- Ceiling-round exact reconstruction for Top-$K$: for $K \ge 1$,
$R = \lfloor (\mathrm{card}(\iota) + K - 1) / K \rfloor$ rounds recover every $u$ exactly. -/
theorem repeatedDetCompressor_topKApply_ceil_eq_self {K : ℕ} (hK : 1 ≤ K)
    (u : EuclideanSpace ℝ ι) :
    repeatedDetCompressor (topKApply ι K) ((Fintype.card ι + K - 1) / K) u = u := by
  refine repeatedDetCompressor_topKApply_eq_self ?_ u
  have hmod : (Fintype.card ι + K - 1) % K < K := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod (Fintype.card ι + K - 1) K; rw [mul_comm] at hdiv; omega

/-- Sharpness of $\mathrm{card}(\iota) \le R \cdot K$: whenever $R \cdot K < \mathrm{card}(\iota)$,
$R$-round repeated Top-$K$ fails to reconstruct the all-ones vector. -/
theorem repeatedDetCompressor_topKApply_allOnes_ne_self_of_lt {K R : ℕ}
    (hRK : R * K < Fintype.card ι) :
    repeatedDetCompressor (topKApply ι K) R (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ)) ≠
      WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ)
  intro heq; have hsupp := card_support_repeatedDetCompressor_topKApply_le K R u
  have hfull : (Finset.univ.filter fun j : ι ↦ u j ≠ 0) = Finset.univ := by ext j; simp [u]
  rw [heq, hfull, Finset.card_univ] at hsupp; omega
end TopKRepeated

section BernoulliWitnesses
/-- Closed-form evaluation of $R$-round repeated `Optimization.bernoulliSparsifier`. -/
theorem repeatedCompressor_bernoulliSparsifier_eq {H : Type*} [AddCommGroup H]
    (R : ℕ) (ω : Fin R → Bool) (u : H) :
    repeatedCompressor bernoulliSparsifier R ω u =
      if (∃ q : Fin R, ω q = true) then u else 0 := by
  induction R with | zero => simp | succ q ih =>
    rw [repeatedCompressor_succ, ih (Fin.init ω)]
    have hexists : (∃ k : Fin (q + 1), ω k = true) ↔
        (∃ i : Fin q, Fin.init ω i = true) ∨ ω (Fin.last q) = true := by
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
        · exact Or.inl ⟨i, hk⟩
        · exact Or.inr hk
      · rcases h with ⟨i, hi⟩ | hl
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last q, hl⟩
    simp only [hexists]
    by_cases hinit : ∃ i : Fin q, Fin.init ω i = true <;>
      cases ω (Fin.last q) <;> simp [hinit]

/-- Exact expected squared error of $R$-round `Optimization.bernoulliSparsifier` under
$\mu_{\mathrm{coin}}^{\otimes R}$:
$\int \|c_R(\omega, u) - u\|^2\,d\mu_{\mathrm{coin}}^{\otimes R}(\omega) = 2^{-R}\|u\|^2$. -/
theorem integral_norm_repeatedCompressor_bernoulliSparsifier_sub_sq
    {H : Type*} [NormedAddCommGroup H] (R : ℕ) (u : H) :
    ∫ ω, ‖repeatedCompressor bernoulliSparsifier R ω u - u‖ ^ 2
      ∂(Measure.pi fun _ : Fin R ↦ fairCoinMeasure) = (2⁻¹ : ℝ) ^ R * ‖u‖ ^ 2 := by
  induction R with | zero => simp [integral_const] | succ q ih =>
    let Pq : Measure (Fin q → Bool) := Measure.pi fun _ : Fin q ↦ fairCoinMeasure
    let v : (Fin q → Bool) → H := fun ω₀ ↦ u - repeatedCompressor bernoulliSparsifier q ω₀ u
    let g : (Fin q → Bool) × Bool → ℝ := fun p ↦ ‖bernoulliSparsifier p.2 (v p.1) - v p.1‖ ^ 2
    have hg_int : Integrable g (Pq.prod fairCoinMeasure) := Integrable.of_finite
    have htrans : ∫ ω, ‖repeatedCompressor bernoulliSparsifier (q + 1) ω u - u‖ ^ 2
          ∂(Measure.pi fun _ : Fin (q + 1) ↦ fairCoinMeasure) =
        ∫ p, g p ∂(Pq.prod fairCoinMeasure) := by
      simp_rw [repeatedCompressor_succ_sub]
      exact integral_comp_measurePreserving_real (measurePreserving_init_last fairCoinMeasure q)
        hg_int.aestronglyMeasurable
    have hinner : (fun ω₀ : Fin q → Bool ↦ ∫ b, g (ω₀, b) ∂fairCoinMeasure) =
        fun ω₀ ↦ (2⁻¹ : ℝ) * ‖repeatedCompressor bernoulliSparsifier q ω₀ u - u‖ ^ 2 := by
      ext ω₀; dsimp only [g]; rw [integral_norm_bernoulliSparsifier_sub_sq, norm_sub_rev]
    rw [htrans, integral_prod _ hg_int, hinner, integral_const_mul, ih]; ring

/-- $R$-round repeated `Optimization.bernoulliSparsifier` is $(1 - 2^{-R})$-contractive under
$\mu_{\mathrm{coin}}^{\otimes R}$. -/
theorem isContractiveCompressor_repeated_bernoulliSparsifier
    {H : Type*} [NormedAddCommGroup H] (R : ℕ) :
    IsContractiveCompressor (repeatedCompressor (bernoulliSparsifier (H := H)) R)
      (Measure.pi fun _ : Fin R ↦ fairCoinMeasure) (1 - (2⁻¹ : ℝ) ^ R) := by
  refine ⟨fun u ↦ MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖u‖
    (ae_of_all _ fun ω ↦ ?_), fun u ↦ ?_⟩
  · rw [repeatedCompressor_bernoulliSparsifier_eq]; split_ifs <;> simp [norm_nonneg]
  · rw [integral_norm_repeatedCompressor_bernoulliSparsifier_sub_sq]; linarith

/-- Sharpness of $\alpha_R = 1 - 2^{-R}$: on any nontrivial real normed space, $R$-round repeated
`Optimization.bernoulliSparsifier` fails contractivity for every $\beta > 1 - 2^{-R}$. -/
theorem not_isContractiveCompressor_repeated_bernoulliSparsifier_of_gt
    {H : Type*} [NormedAddCommGroup H] [Nontrivial H] (R : ℕ) {β : ℝ}
    (hβ : 1 - (2⁻¹ : ℝ) ^ R < β) :
    ¬ IsContractiveCompressor (repeatedCompressor (bernoulliSparsifier (H := H)) R)
      (Measure.pi fun _ : Fin R ↦ fairCoinMeasure) β := by
  intro hC; obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hle := hC.integral_norm_sub_sq_le u
  rw [integral_norm_repeatedCompressor_bernoulliSparsifier_sub_sq] at hle
  linarith [mul_lt_mul_of_pos_right (by linarith : 1 - β < (2⁻¹ : ℝ) ^ R)
    (sq_pos_of_pos (norm_pos_iff.mpr hu))]

/-- Nontrivial multi-round witness on `EuclideanSpace ℝ (Fin 2)`: $2$-round repeated Bernoulli
sparsification is jointly strongly measurable, $(3 / 4)$-contractive under
$\mu_{\mathrm{coin}}^{\otimes 2}$, strictly improves upon single-round $(1 / 2)$-contraction, and
attains exact error $(1 / 4)\|u\|^2$ on a nonzero vector. -/
theorem exists_nontrivial_repeatedCompressor_witness :
    ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      StronglyMeasurable (Function.uncurry
        (repeatedCompressor (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2))) 2)) ∧
      IsContractiveCompressor
        (repeatedCompressor (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2))) 2)
        (Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) (3 / 4 : ℝ) ∧
      (∫ ω, ‖repeatedCompressor bernoulliSparsifier 2 ω u - u‖ ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) = (1 / 4 : ℝ) * ‖u‖ ^ 2) ∧
      ¬ IsContractiveCompressor
        (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2))) fairCoinMeasure (3 / 4 : ℝ) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hnorm : (1 : ℝ) = 0 := by simpa [u] using congr_arg Norm.norm h0
    norm_num at hnorm
  have hcontr : IsContractiveCompressor
      (repeatedCompressor (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2))) 2)
      (Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) (3 / 4 : ℝ) := by
    convert (isContractiveCompressor_bernoulliSparsifier
      (H := EuclideanSpace ℝ (Fin 2))).repeatedCompressor
      stronglyMeasurable_uncurry_bernoulliSparsifier (by norm_num) 2 using 1; norm_num
  have herr : ∫ ω, ‖repeatedCompressor bernoulliSparsifier 2 ω u - u‖ ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
    rw [integral_norm_repeatedCompressor_bernoulliSparsifier_sub_sq]; norm_num
  exact ⟨u, hu_ne, stronglyMeasurable_uncurry_repeatedCompressor
    stronglyMeasurable_uncurry_bernoulliSparsifier 2, hcontr, herr,
    not_isContractiveCompressor_of_gt (by norm_num)⟩
end BernoulliWitnesses

end Optimization
