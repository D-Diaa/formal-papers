module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Basic

/-!
# Martingale Inner-Product Supremum Inequality

This module establishes the deterministic auxiliary mirror-descent telescoping bound and the
stochastic martingale-difference inner-product supremum inequality in real Hilbert spaces:

$$\mathbb{E}\Bigl[\sup_{x \in C} \sum_{k=0}^{K-1} \langle r_k, x \rangle\Bigr]
  \le \frac{\beta}{2} R^2 + \frac{1}{2\beta} \sum_{k=0}^{K-1} \mathbb{E}[\|r_k\|^2]$$

for an $L^2(\mu)$ martingale-difference sequence $\{r_k\}_{k \ge 0}$ adapted to a filtration
$\mathcal{F}$ on a probability space $(\Omega, \mu)$, any anchor $x_0 \in E$, any nonempty
bounded/compact subset $C \subseteq E$, and any scale $\beta > 0$.

## Main definitions

* `PaperLib.MeasureTheory.auxMirrorSeq`: auxiliary unconstrained mirror-descent sequence
  $w_0 = x_0$, $w_{k+1} = w_k + \beta^{-1} r_k$.

## Main results

* `PaperLib.MeasureTheory.inner_sub_auxMirrorSeq_eq`: one-step algebraic mirror identity.
* `PaperLib.MeasureTheory.sum_inner_le_of_auxMirrorSeq`: deterministic telescoping bound for
  $\sum_{k=0}^{K-1} \langle r_k, x \rangle$.
* `PaperLib.MeasureTheory.stronglyMeasurable_auxMirrorSeq`,
  `PaperLib.MeasureTheory.memLp_auxMirrorSeq`: filtration measurability and $L^2$ closure of
  `auxMirrorSeq`.
* `PaperLib.MeasureTheory.integral_sSup_sum_inner_le_scaled`: scaled martingale inner-product
  supremum inequality on arbitrary nonempty bounded sets $C$ under integrability of the supremum.
* `PaperLib.MeasureTheory.integral_sSup_sum_inner_le`: unit-scale ($\beta = 1$) martingale
  inner-product supremum inequality on nonempty compact sets $C$.

## References

* Ahmet Alacaoglu and Yura Malitsky, "Stochastic variance reduction for variational inequality
  methods", *Conference on Learning Theory (COLT)*, PMLR 178, 2022, Section 8.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
-/

public section

open Filter Set Topology Finset
open _root_.MeasureTheory
open scoped InnerProductSpace BigOperators

namespace PaperLib.MeasureTheory

section MirrorSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary unconstrained mirror-descent sequence $w_0 = x_0$,
$w_{k+1} = w_k + \beta^{-1} r_k$ decoupling a random maximizer $x \in C$ from the martingale sum
$\sum_{k=0}^{K-1} \langle r_k, x \rangle$. -/
@[expose] noncomputable def auxMirrorSeq (x₀ : E) (β : ℝ) (r : ℕ → E) : ℕ → E
  | 0 => x₀
  | k + 1 => auxMirrorSeq x₀ β r k + β⁻¹ • r k

/-- Evaluation of `auxMirrorSeq` at index `0`. -/
@[simp] theorem auxMirrorSeq_zero (x₀ : E) (β : ℝ) (r : ℕ → E) :
    auxMirrorSeq x₀ β r 0 = x₀ := rfl

/-- Recurrence step of `auxMirrorSeq` at index `k + 1`. -/
@[simp] theorem auxMirrorSeq_succ (x₀ : E) (β : ℝ) (r : ℕ → E) (k : ℕ) :
    auxMirrorSeq x₀ β r (k + 1) = auxMirrorSeq x₀ β r k + β⁻¹ • r k := rfl

/-- One-step algebraic mirror identity for `auxMirrorSeq`:
$$\langle r_k, x - w_k \rangle = \frac{\beta}{2}\|w_k - x\|^2 - \frac{\beta}{2}\|w_{k+1} - x\|^2
  + \frac{1}{2\beta}\|r_k\|^2.$$ -/
theorem inner_sub_auxMirrorSeq_eq (x₀ x : E) {β : ℝ} (hβ : β ≠ 0) (r : ℕ → E) (k : ℕ) :
    inner ℝ (r k) (x - auxMirrorSeq x₀ β r k) =
      (β / 2) * ‖auxMirrorSeq x₀ β r k - x‖ ^ 2 -
      (β / 2) * ‖auxMirrorSeq x₀ β r (k + 1) - x‖ ^ 2 +
      (2 * β)⁻¹ * ‖r k‖ ^ 2 := by
  set w := auxMirrorSeq x₀ β r k
  have hsucc : auxMirrorSeq x₀ β r (k + 1) - x = (w - x) + β⁻¹ • r k := by
    rw [auxMirrorSeq_succ]
    abel
  have hnorm : ‖auxMirrorSeq x₀ β r (k + 1) - x‖ ^ 2 =
      ‖w - x‖ ^ 2 + 2 * β⁻¹ * inner ℝ (w - x) (r k) + (β⁻¹) ^ 2 * ‖r k‖ ^ 2 := by
    rw [hsucc, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hinner_sym : inner ℝ (w - x) (r k) = -inner ℝ (r k) (x - w) := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [hnorm, hinner_sym]
  have h1 : (β / 2) * (2 * β⁻¹) = 1 := by field_simp [hβ]
  have h2 : (β / 2) * (β⁻¹) ^ 2 = (2 * β)⁻¹ := by field_simp [hβ]
  calc inner ℝ (r k) (x - w)
      = ((β / 2) * (2 * β⁻¹)) * inner ℝ (r k) (x - w) := by rw [h1, one_mul]
    _ = (β / 2) * ‖w - x‖ ^ 2 -
          (β / 2) * (‖w - x‖ ^ 2 + 2 * β⁻¹ * (-inner ℝ (r k) (x - w)) + (β⁻¹) ^ 2 * ‖r k‖ ^ 2) +
          ((β / 2) * (β⁻¹) ^ 2) * ‖r k‖ ^ 2 := by ring
    _ = (β / 2) * ‖w - x‖ ^ 2 -
          (β / 2) * (‖w - x‖ ^ 2 + 2 * β⁻¹ * (-inner ℝ (r k) (x - w)) + (β⁻¹) ^ 2 * ‖r k‖ ^ 2) +
          (2 * β)⁻¹ * ‖r k‖ ^ 2 := by rw [h2]

/-- Deterministic telescoping bound for any sequence `r : ℕ → E`, anchor `x₀ : E`, weight `β > 0`,
horizon `K : ℕ`, and target `x : E`:
$$\sum_{k=0}^{K-1} \langle r_k, x \rangle \le \frac{\beta}{2}\|x_0 - x\|^2 +
  \frac{1}{2\beta}\sum_{k=0}^{K-1}\|r_k\|^2 + \sum_{k=0}^{K-1}\langle r_k, w_k \rangle.$$ -/
theorem sum_inner_le_of_auxMirrorSeq (x₀ x : E) {β : ℝ} (hβ : 0 < β) (r : ℕ → E) (K : ℕ) :
    ∑ k ∈ Finset.range K, inner ℝ (r k) x ≤
      (β / 2) * ‖x₀ - x‖ ^ 2 +
      (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k‖ ^ 2 +
      ∑ k ∈ Finset.range K, inner ℝ (r k) (auxMirrorSeq x₀ β r k) := by
  have hstep : ∀ k : ℕ,
      inner ℝ (r k) (x - auxMirrorSeq x₀ β r k) =
        ((β / 2) * ‖auxMirrorSeq x₀ β r k - x‖ ^ 2 -
          (β / 2) * ‖auxMirrorSeq x₀ β r (k + 1) - x‖ ^ 2) +
        (2 * β)⁻¹ * ‖r k‖ ^ 2 :=
    fun k ↦ inner_sub_auxMirrorSeq_eq x₀ x hβ.ne' r k
  have htel : ∑ k ∈ Finset.range K,
      ((β / 2) * ‖auxMirrorSeq x₀ β r k - x‖ ^ 2 -
        (β / 2) * ‖auxMirrorSeq x₀ β r (k + 1) - x‖ ^ 2) =
      (β / 2) * ‖auxMirrorSeq x₀ β r 0 - x‖ ^ 2 -
      (β / 2) * ‖auxMirrorSeq x₀ β r K - x‖ ^ 2 :=
    Finset.sum_range_sub' (fun k ↦ (β / 2) * ‖auxMirrorSeq x₀ β r k - x‖ ^ 2) K
  have hsum : ∑ k ∈ Finset.range K, inner ℝ (r k) (x - auxMirrorSeq x₀ β r k) =
      (β / 2) * ‖auxMirrorSeq x₀ β r 0 - x‖ ^ 2 -
      (β / 2) * ‖auxMirrorSeq x₀ β r K - x‖ ^ 2 +
      (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k‖ ^ 2 := by
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, htel]
  have hlhs : ∑ k ∈ Finset.range K, inner ℝ (r k) (x - auxMirrorSeq x₀ β r k) =
      ∑ k ∈ Finset.range K, inner ℝ (r k) x -
      ∑ k ∈ Finset.range K, inner ℝ (r k) (auxMirrorSeq x₀ β r k) := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ (β / 2) * ‖auxMirrorSeq x₀ β r K - x‖ ^ 2 := by positivity
  rw [hlhs, auxMirrorSeq_zero] at hsum
  linarith

end MirrorSequence

section MeasurabilityAndLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Measurability of `auxMirrorSeq` with respect to a filtration `ℱ`: if `r k` is strongly
`ℱ (k + 1)`-measurable for all `k`, then `auxMirrorSeq x₀ β (fun k ↦ r k ω) k` is strongly
`ℱ k`-measurable for all `k`. -/
theorem stronglyMeasurable_auxMirrorSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (x₀ : E) (β : ℝ) {r : ℕ → Ω → E}
    (hr : ∀ k, StronglyMeasurable[ℱ (k + 1)] (r k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ auxMirrorSeq x₀ β (fun j ↦ r j ω) k) := by
  induction k with
  | zero =>
    simp only [auxMirrorSeq_zero]
    exact stronglyMeasurable_const
  | succ k ih =>
    simp only [auxMirrorSeq_succ]
    exact (ih.mono (ℱ.mono k.le_succ)).add ((hr k).const_smul β⁻¹)

/-- Square-integrability (`MemLp · 2`) of `auxMirrorSeq` when each increment `r k` is in `L²`. -/
theorem memLp_auxMirrorSeq {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (x₀ : E) (β : ℝ) {r : ℕ → Ω → E}
    (hr : ∀ k, MemLp (r k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ auxMirrorSeq x₀ β (fun j ↦ r j ω) k) 2 μ := by
  induction k with
  | zero =>
    simp only [auxMirrorSeq_zero]
    exact memLp_const x₀
  | succ k ih =>
    simp only [auxMirrorSeq_succ]
    exact ih.add ((hr k).const_smul β⁻¹)

end MeasurabilityAndLp

section MartingaleSupremum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrable_range_sum {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup F] (f : ℕ → Ω → F) (hf : ∀ k, Integrable (f k) μ) (K : ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range K, f k ω) μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf K)

private lemma continuous_range_sum {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ)
    (hf : ∀ k, Continuous (f k)) (K : ℕ) :
    Continuous (fun x ↦ ∑ k ∈ Finset.range K, f k x) := by
  induction K with
  | zero => simpa using continuous_const
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf K)

private lemma integral_range_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Integrable (f k) μ) (K : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range K, f k ω ∂μ = ∑ k ∈ Finset.range K, ∫ ω, f k ω ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum f hf K) (hf K), ih]

/-- **Scaled Martingale Inner-Product Supremum Inequality**:
for a Hilbert-space martingale-difference sequence `r : ℕ → Ω → E` in $L^2(\mu)$ with respect to a
filtration `ℱ` on a probability space `(Ω, μ)`, any anchor `x₀ : E`, any nonempty subset `C ⊆ E`
with squared radius bound `∀ x ∈ C, ‖x₀ - x‖ ^ 2 ≤ Rsq`, and any scale `β > 0`,
$$\mathbb{E}\Bigl[\sup_{x \in C} \sum_{k=0}^{K-1} \langle r_k, x \rangle\Bigr]
  \le \frac{\beta}{2} R^2 + \frac{1}{2\beta} \sum_{k=0}^{K-1} \mathbb{E}[\|r_k\|^2].$$ -/
theorem integral_sSup_sum_inner_le_scaled [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {r : ℕ → Ω → E}
    (hmd : IsMartingaleDifference r ℱ μ)
    (hr2 : ∀ k, MemLp (r k) 2 μ)
    (x₀ : E) {C : Set E} (hC_ne : C.Nonempty) {Rsq : ℝ}
    (hRsq : ∀ x ∈ C, ‖x₀ - x‖ ^ 2 ≤ Rsq)
    {β : ℝ} (hβ : 0 < β) (K : ℕ)
    (hint : Integrable
      (fun ω ↦ sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C)) μ) :
    ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C) ∂μ ≤
      (β / 2) * Rsq + (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖r k ω‖ ^ 2 ∂μ := by
  let w : ℕ → Ω → E := fun k ω ↦ auxMirrorSeq x₀ β (fun j ↦ r j ω) k
  have hpt : ∀ ω : Ω,
      sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C) ≤
        (β / 2) * Rsq +
        (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2 +
        ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω) := by
    intro ω
    refine csSup_le (Set.Nonempty.image _ hC_ne) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := sum_inner_le_of_auxMirrorSeq x₀ x hβ (fun j ↦ r j ω) K
    have h2 : (β / 2) * ‖x₀ - x‖ ^ 2 ≤ (β / 2) * Rsq :=
      mul_le_mul_of_nonneg_left (hRsq x hx) (by positivity)
    linarith
  have hnorm_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) μ := fun k ↦
    (memLp_two_iff_integrable_sq (hr2 k).norm.aestronglyMeasurable).mp (hr2 k).norm
  have hcross_int : ∀ k : ℕ, Integrable (fun ω ↦ inner ℝ (r k ω) (w k ω)) μ := fun k ↦
    hmd.integrable_inner_right (hr2 k) (memLp_auxMirrorSeq x₀ β hr2 k)
  have hcross_zero : ∀ k : ℕ, ∫ ω, inner ℝ (r k ω) (w k ω) ∂μ = 0 := fun k ↦
    hmd.integral_inner_right_eq_zero
      (stronglyMeasurable_auxMirrorSeq x₀ β hmd.stronglyMeasurable_succ k)
      (hr2 k) (memLp_auxMirrorSeq x₀ β hr2 k)
  have hsum_norm_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2) μ :=
    integrable_range_sum _ hnorm_int K
  have hsum_cross_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω)) μ :=
    integrable_range_sum _ hcross_int K
  have hrhs_int : Integrable (fun ω ↦ (β / 2) * Rsq +
      (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2 +
      ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω)) μ :=
    ((integrable_const ((β / 2) * Rsq)).add (hsum_norm_int.const_mul (2 * β)⁻¹)).add
      hsum_cross_int
  have hmono : ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C) ∂μ ≤
      ∫ ω, ((β / 2) * Rsq +
        (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2 +
        ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω)) ∂μ :=
    integral_mono hint hrhs_int hpt
  have hμ_real_univ : μ.real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have hrhs_eq : ∫ ω, ((β / 2) * Rsq +
        (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2 +
        ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω)) ∂μ =
      (β / 2) * Rsq + (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖r k ω‖ ^ 2 ∂μ := by
    have h1 : ∫ ω, ((β / 2) * Rsq + (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2 +
          ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω)) ∂μ =
        ∫ ω, ((β / 2) * Rsq + (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2) ∂μ +
        ∫ ω, ∑ k ∈ Finset.range K, inner ℝ (r k ω) (w k ω) ∂μ :=
      integral_add ((integrable_const _).add (hsum_norm_int.const_mul _)) hsum_cross_int
    have h2 : ∫ ω, ((β / 2) * Rsq + (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2) ∂μ =
        ∫ _ω, (β / 2) * Rsq ∂μ +
        ∫ ω, (2 * β)⁻¹ * ∑ k ∈ Finset.range K, ‖r k ω‖ ^ 2 ∂μ :=
      integral_add (integrable_const _) (hsum_norm_int.const_mul _)
    rw [h1, h2, integral_const, smul_eq_mul, hμ_real_univ, one_mul,
      integral_const_mul, integral_range_sum _ hnorm_int K,
      integral_range_sum _ hcross_int K]
    simp_rw [hcross_zero, Finset.sum_const_zero, add_zero]
  exact hmono.trans_eq hrhs_eq

/-- Unit-scale martingale inner-product supremum inequality on any nonempty compact set `C`:
$$\mathbb{E}\Bigl[\sup_{x \in C} \sum_{k=0}^{K-1} \langle r_k, x \rangle\Bigr]
  \le \sup_{x \in C} \frac{1}{2}\|x_0 - x\|^2
    + \frac{1}{2}\sum_{k=0}^{K-1} \mathbb{E}[\|r_k\|^2].$$ -/
theorem integral_sSup_sum_inner_le [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {r : ℕ → Ω → E}
    (hmd : IsMartingaleDifference r ℱ μ)
    (hr2 : ∀ k, MemLp (r k) 2 μ)
    (x₀ : E) {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (K : ℕ) :
    ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x) '' C) ∂μ ≤
      sSup ((fun x ↦ (1 / 2 : ℝ) * ‖x₀ - x‖ ^ 2) '' C) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, ∫ ω, ‖r k ω‖ ^ 2 ∂μ := by
  let g : Ω → E → ℝ := fun ω x ↦ ∑ k ∈ Finset.range K, inner ℝ (r k ω) x
  have hg_cont : ∀ ω, Continuous (g ω) := fun ω ↦
    continuous_range_sum (fun k x ↦ inner ℝ (r k ω) x)
      (fun k ↦ continuous_const.inner continuous_id) K
  obtain ⟨R₀, hR₀⟩ := hC_comp.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hnormC : ∀ x ∈ C, ‖x‖ ≤ R := fun x hx ↦ by
    have hx' : dist x 0 ≤ R₀ := hR₀ hx
    rw [dist_zero_right] at hx'
    exact hx'.trans (le_max_left R₀ 0)
  have hg_bound : ∀ ω, ∀ x ∈ C, |g ω x| ≤ R * ∑ k ∈ Finset.range K, ‖r k ω‖ := by
    intro ω x hx
    calc |∑ k ∈ Finset.range K, inner ℝ (r k ω) x|
        ≤ ∑ k ∈ Finset.range K, |inner ℝ (r k ω) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, ‖r k ω‖ * ‖x‖ :=
          Finset.sum_le_sum fun k _ ↦ abs_real_inner_le_norm (r k ω) x
      _ ≤ ∑ k ∈ Finset.range K, ‖r k ω‖ * R :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hnormC x hx) (norm_nonneg _)
      _ = R * ∑ k ∈ Finset.range K, ‖r k ω‖ := by rw [← Finset.sum_mul, mul_comm]
  have hg_bddAbove : ∀ ω, BddAbove (g ω '' C) := fun ω ↦
    ⟨R * ∑ k ∈ Finset.range K, ‖r k ω‖, by
      rintro _ ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans (hg_bound ω x hx)⟩
  have ⟨x_wit, hx_wit⟩ := hC_ne
  have hsSup_norm : ∀ ω, ‖sSup (g ω '' C)‖ ≤ R * ∑ k ∈ Finset.range K, ‖r k ω‖ := by
    intro ω
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, csSup_le (Set.Nonempty.image _ hC_ne) ?_⟩
    · have h1 : -(R * ∑ k ∈ Finset.range K, ‖r k ω‖) ≤ g ω x_wit :=
        (abs_le.mp (hg_bound ω x_wit hx_wit)).1
      exact h1.trans (le_csSup (hg_bddAbove ω) ⟨x_wit, hx_wit, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans (hg_bound ω x hx)
  obtain ⟨S, hSC, hS_count, hC_sub_clos⟩ := hC_comp.isSeparable.exists_countable_dense_subset
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    rw [hS_empty, closure_empty] at hC_sub_clos
    exact Set.Nonempty.ne_empty hC_ne (Set.subset_empty_iff.mp hC_sub_clos)
  have hS_nat : ∃ s : ℕ → E, Set.range s = S := by
    have : Countable S := hS_count.to_subtype
    have : Nonempty S := hS_ne.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    refine ⟨fun n ↦ (f n).1, ?_⟩
    ext x
    constructor
    · rintro ⟨n, rfl⟩; exact (f n).2
    · intro hx; obtain ⟨n, hn⟩ := hf ⟨x, hx⟩; exact ⟨n, congrArg Subtype.val hn⟩
  obtain ⟨s, hs_range⟩ := hS_nat
  have hs_mem : ∀ n : ℕ, s n ∈ C := fun n ↦ hSC (hs_range ▸ Set.mem_range_self n)
  have hsSup_eq : ∀ ω, sSup (g ω '' C) = ⨆ n : ℕ, g ω (s n) := by
    intro ω
    have hrange_bdd : BddAbove (Set.range (fun n ↦ g ω (s n))) :=
      ⟨R * ∑ k ∈ Finset.range K, ‖r k ω‖, by
        rintro _ ⟨n, rfl⟩
        exact (le_abs_self _).trans (hg_bound ω (s n) (hs_mem n))⟩
    refine le_antisymm (csSup_le (Set.Nonempty.image _ hC_ne) ?_) (ciSup_le fun n ↦ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      have hx_clos : g ω x ∈ closure (g ω '' S) :=
        image_closure_subset_closure_image (hg_cont ω) ⟨x, hC_sub_clos hx, rfl⟩
      have hsub_iic : g ω '' S ⊆ Set.Iic (⨆ n : ℕ, g ω (s n)) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [← hs_range] at hy
        obtain ⟨n, rfl⟩ := hy
        exact le_ciSup hrange_bdd n
      exact closure_minimal hsub_iic isClosed_Iic hx_clos
    · exact le_csSup (hg_bddAbove ω) ⟨s n, hs_mem n, rfl⟩
  have hsm_range : ∀ (m : ℕ) (x : E),
      StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range m, inner ℝ (r k ω) x) := fun m x ↦ by
    induction m with
    | zero => simpa using stronglyMeasurable_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have hrk : StronglyMeasurable (r m) := (hmd.stronglyMeasurable_succ m).mono (ℱ.le (m + 1))
      have hterm : StronglyMeasurable (fun ω ↦ inner ℝ (r m ω) x) := by
        have hcomp : StronglyMeasurable (fun ω ↦ inner ℝ x (r m ω)) :=
          (innerSL ℝ x).continuous.comp_stronglyMeasurable hrk
        simpa only [real_inner_comm] using hcomp
      exact ih.add hterm
  have hmeas_pt : ∀ x : E, Measurable (fun ω ↦ g ω x) := fun x ↦ (hsm_range K x).measurable
  let M : ℕ → Ω → ℝ := Nat.rec (fun ω ↦ g ω (s 0)) (fun N prev ω ↦ max (prev ω) (g ω (s (N + 1))))
  have hM_meas : ∀ N, Measurable (M N) := fun N ↦ by
    induction N with
    | zero => exact hmeas_pt (s 0)
    | succ N ih => exact ih.max (hmeas_pt (s (N + 1)))
  have hM_le_self : ∀ ω N n, n ≤ N → g ω (s n) ≤ M N ω := by
    intro ω N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.le_zero.mp hn
      subst hn0; exact le_rfl
    | succ N ih =>
      intro n hn
      rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · exact (ih n (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hM_bound : ∀ ω N, M N ω ≤ R * ∑ k ∈ Finset.range K, ‖r k ω‖ := by
    intro ω N
    induction N with
    | zero => exact (le_abs_self _).trans (hg_bound ω (s 0) (hs_mem 0))
    | succ N ih =>
      exact max_le ih ((le_abs_self _).trans (hg_bound ω (s (N + 1)) (hs_mem (N + 1))))
  have hM_tendsto : ∀ ω, Tendsto (fun N ↦ M N ω) atTop (𝓝 (sSup (g ω '' C))) := by
    intro ω
    have hrange_bdd : BddAbove (Set.range (fun n ↦ g ω (s n))) :=
      ⟨R * ∑ k ∈ Finset.range K, ‖r k ω‖, by
        rintro _ ⟨n, rfl⟩
        exact (le_abs_self _).trans (hg_bound ω (s n) (hs_mem n))⟩
    have hM_bdd : BddAbove (Set.range (fun N ↦ M N ω)) :=
      ⟨R * ∑ k ∈ Finset.range K, ‖r k ω‖, by rintro _ ⟨N, rfl⟩; exact hM_bound ω N⟩
    have hsup_eq : sSup (g ω '' C) = ⨆ N : ℕ, M N ω := by
      rw [hsSup_eq]
      refine le_antisymm (ciSup_le fun n ↦ (hM_le_self ω n n le_rfl).trans (le_ciSup hM_bdd n))
        (ciSup_le fun N ↦ ?_)
      induction N with
      | zero => exact le_ciSup hrange_bdd 0
      | succ N ih => exact max_le ih (le_ciSup hrange_bdd (N + 1))
    rw [hsup_eq]
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun N ↦ le_max_left _ _) hM_bdd
  have hmeas_sup : Measurable (fun ω ↦ sSup (g ω '' C)) :=
    measurable_of_tendsto_metrizable hM_meas (tendsto_pi_nhds.mpr hM_tendsto)
  have hint_dom : Integrable (fun ω ↦ R * ∑ k ∈ Finset.range K, ‖r k ω‖) μ :=
    (integrable_range_sum (fun k ω ↦ ‖r k ω‖) (fun k ↦ (hmd.integrable k).norm) K).const_mul R
  have hint : Integrable (fun ω ↦ sSup (g ω '' C)) μ :=
    hint_dom.mono' hmeas_sup.aestronglyMeasurable (ae_of_all μ hsSup_norm)
  set Rsq : ℝ := sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' C)
  have hRsq_bdd : BddAbove ((fun x ↦ ‖x₀ - x‖ ^ 2) '' C) :=
    (hC_comp.image ((continuous_const.sub continuous_id).norm.pow 2)).bddAbove
  have hRsq : ∀ x ∈ C, ‖x₀ - x‖ ^ 2 ≤ Rsq := fun x hx ↦
    le_csSup hRsq_bdd ⟨x, hx, rfl⟩
  have hscaled := integral_sSup_sum_inner_le_scaled hmd hr2 x₀ hC_ne hRsq one_pos K hint
  have hhalf_eq : (1 / 2 : ℝ) * Rsq = sSup ((fun x ↦ (1 / 2 : ℝ) * ‖x₀ - x‖ ^ 2) '' C) := by
    have hhalf_bdd : BddAbove ((fun x ↦ (1 / 2 : ℝ) * ‖x₀ - x‖ ^ 2) '' C) :=
      (hC_comp.image
        (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))).bddAbove
    refine le_antisymm ?_ ?_
    · have hRsq_le : Rsq ≤ 2 * sSup ((fun x ↦ (1 / 2 : ℝ) * ‖x₀ - x‖ ^ 2) '' C) := by
        refine csSup_le (Set.Nonempty.image _ hC_ne) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hle := le_csSup hhalf_bdd ⟨x, hx, rfl⟩
        linarith
      linarith
    · refine csSup_le (Set.Nonempty.image _ hC_ne) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hle := hRsq x hx
      linarith
  have hhalf_const : ((1 : ℝ) / 2) = (2 * (1 : ℝ))⁻¹ := by norm_num
  rw [hhalf_eq] at hscaled
  simpa only [hhalf_const] using hscaled

end MartingaleSupremum

section Witnesses

open _root_.MeasureTheory
open scoped ENNReal

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairBoolMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def boolStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private def boolRadDiff : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private lemma isMartingaleDifference_boolRadDiff :
    IsMartingaleDifference boolRadDiff boolStepFiltration fairBoolMeasure := by
  let : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  rw [isMartingaleDifference_iff]
  refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
    fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  cases n with
  | zero =>
    change fairBoolMeasure[boolRadDiff 0 | ⊥] =ᵐ[fairBoolMeasure] 0
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by
      rw [integral_fairBoolMeasure]; simp only [boolRadDiff, Pi.zero_apply]; norm_num
  | succ k => rw [show boolRadDiff (k + 1) = 0 by ext; rfl, condExp_zero]

-- Non-vacuity and tightness witness: fair coin on `Bool` attains equality `1 = 1/2 + 1/2`.
example :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (r : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsMartingaleDifference r ℱ μ ∧
      (∀ k, MemLp (r k) 2 μ) ∧
      ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range 1, inner ℝ (r k ω) x) '' Set.Icc (-1 : ℝ) 1) ∂μ =
        sSup ((fun x ↦ (1 / 2 : ℝ) * ‖(0 : ℝ) - x‖ ^ 2) '' Set.Icc (-1 : ℝ) 1) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 1, ∫ ω, ‖r k ω‖ ^ 2 ∂μ := by
  let : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  refine ⟨fairBoolMeasure, boolStepFiltration, boolRadDiff,
    isProbabilityMeasure_fairBoolMeasure, isMartingaleDifference_boolRadDiff, ?_, ?_⟩
  · intro k
    refine MemLp.of_bound
      (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable.aestronglyMeasurable
      1 (ae_of_all _ fun b ↦ ?_)
    cases k with
    | zero => cases b <;> norm_num [boolRadDiff]
    | succ _ => norm_num [boolRadDiff]
  · have hleft : ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range 1, inner ℝ
        (boolRadDiff k ω) x) '' Set.Icc (-1 : ℝ) 1) ∂fairBoolMeasure = 1 := by
      have hpt : ∀ b : Bool,
          sSup ((fun x ↦ ∑ k ∈ Finset.range 1, inner ℝ (boolRadDiff k b) x) ''
            Set.Icc (-1 : ℝ) 1) = (1 : ℝ) := by
        intro b
        cases b <;> refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_)
          (le_csSup ⟨1, ?_⟩ ?_)
        · rintro _ ⟨x, hx, rfl⟩
          simp only [Finset.range_one, Finset.sum_singleton, boolRadDiff, RCLike.inner_apply,
            conj_trivial]
          linarith [hx.1]
        · rintro _ ⟨x, hx, rfl⟩
          simp only [Finset.range_one, Finset.sum_singleton, boolRadDiff, RCLike.inner_apply,
            conj_trivial]
          linarith [hx.1]
        · exact ⟨-1, by norm_num, by simp [boolRadDiff]⟩
        · rintro _ ⟨x, hx, rfl⟩
          simp only [Finset.range_one, Finset.sum_singleton, boolRadDiff, RCLike.inner_apply,
            conj_trivial]
          linarith [hx.2]
        · rintro _ ⟨x, hx, rfl⟩
          simp only [Finset.range_one, Finset.sum_singleton, boolRadDiff, RCLike.inner_apply,
            conj_trivial]
          linarith [hx.2]
        · exact ⟨1, by norm_num, by simp [boolRadDiff]⟩
      simp_rw [hpt]
      rw [integral_fairBoolMeasure]
      norm_num
    have hright1 : sSup ((fun x ↦ (1 / 2 : ℝ) * ‖(0 : ℝ) - x‖ ^ 2) '' Set.Icc (-1 : ℝ) 1) =
        1 / 2 := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_)
        (le_csSup ⟨1 / 2, ?_⟩ ⟨1, by norm_num, by norm_num⟩)
      · rintro _ ⟨x, hx, rfl⟩
        dsimp only; rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1, hx.2]
      · rintro _ ⟨x, hx, rfl⟩
        dsimp only; rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
        nlinarith [hx.1, hx.2]
    have hright2 : ∫ ω, ‖boolRadDiff 0 ω‖ ^ 2 ∂fairBoolMeasure = 1 := by
      rw [integral_fairBoolMeasure]
      norm_num [boolRadDiff]
    rw [hleft, hright1, Finset.range_one, Finset.sum_singleton, hright2]
    norm_num

-- Sharpness witness: dropping the martingale-difference condition violates the inequality.
example :
    ∃ (μ : Measure Bool) (r : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      sSup ((fun x ↦ (1 / 2 : ℝ) * ‖(0 : ℝ) - x‖ ^ 2) '' Set.Icc (-2 : ℝ) 2) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 2, ∫ ω, ‖r k ω‖ ^ 2 ∂μ <
      ∫ ω, sSup ((fun x ↦ ∑ k ∈ Finset.range 2, inner ℝ (r k ω) x) '' Set.Icc (-2 : ℝ) 2) ∂μ := by
  let : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  refine ⟨fairBoolMeasure, (fun _ _ ↦ 1), isProbabilityMeasure_fairBoolMeasure, ?_⟩
  have h1 : sSup ((fun x ↦ (1 / 2 : ℝ) * ‖(0 : ℝ) - x‖ ^ 2) '' Set.Icc (-2 : ℝ) 2) = 2 := by
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_)
      (le_csSup ⟨2, ?_⟩ ⟨2, by norm_num, by norm_num⟩)
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only; rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2]
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only; rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2]
  have h2 : ∑ k ∈ Finset.range 2, ∫ _ω, ‖(1 : ℝ)‖ ^ 2 ∂fairBoolMeasure = 2 := by
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    rw [integral_fairBoolMeasure]
    norm_num
  have h3 : ∫ _ω, sSup ((fun x ↦ ∑ k ∈ Finset.range 2, inner ℝ (1 : ℝ) x) ''
      Set.Icc (-2 : ℝ) 2) ∂fairBoolMeasure = 4 := by
    have hs : sSup ((fun x ↦ ∑ _k ∈ Finset.range 2, inner ℝ (1 : ℝ) x) ''
        Set.Icc (-2 : ℝ) 2) = 4 := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_)
        (le_csSup ⟨4, ?_⟩ ⟨2, by norm_num, by norm_num⟩)
      · rintro _ ⟨x, hx, rfl⟩
        simp only [RCLike.inner_apply, conj_trivial, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_ofNat]
        linarith [hx.2]
      · rintro _ ⟨x, hx, rfl⟩
        simp only [RCLike.inner_apply, conj_trivial, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_ofNat]
        linarith [hx.2]
    rw [hs, integral_fairBoolMeasure]
    norm_num
  rw [h1, h2, h3]
  norm_num

end Witnesses

end PaperLib.MeasureTheory
