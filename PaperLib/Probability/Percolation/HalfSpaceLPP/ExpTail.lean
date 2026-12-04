/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Exponential Rate Scaling, Chernoff Bounds, and Doob Exponential Maximal Inequalities

Under standard Lean axioms, concentration and maximal inequalities for independent exponential
random variables and
independent-increment partial sums on top of `TauCeti.Probability.Distributions.Exponential.Basic`.

## Main declarations

- `PaperLib.ProbabilityTheory.hasLaw_expMeasure_of_map_eq`: pushforward equality
  `μ.map X = expMeasure ρ` (`0 < ρ`) upgrades automatically to `HasLaw X (expMeasure ρ) μ`.
- `PaperLib.ProbabilityTheory.map_div_mul_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_div_mul_le_of_map_expMeasure`: rate scaling `(α / β) * X ~ Exp(β)`
  and pointwise almost-sure monotone coupling `(α / β) * X ≤ X` for `0 < α ≤ β`.
- `PaperLib.ProbabilityTheory.integral_exp_mul_sum_expMeasure`: exact MGF `(ρ / (ρ - t)) ^ n` for
  the sum of `n` independent `Exp(ρ)` variables on `t < ρ`.
- `PaperLib.ProbabilityTheory.expSum_upper_tail_chernoff`,
  `PaperLib.ProbabilityTheory.expSum_upper_tail_le`,
  `PaperLib.ProbabilityTheory.expSum_lower_tail_chernoff`,
  `PaperLib.ProbabilityTheory.expSum_lower_tail_le`: parametric and closed-form upper (sub-gamma)
  and lower (sub-Gaussian) Chernoff tail bounds for sums of independent `Exp(ρ)` variables.
- `PaperLib.ProbabilityTheory.iIndepFun_max_partialSum_tail_le`: discrete-time Doob exponential
  maximal inequality for partial sums of independent random variables with constant drift.
- `PaperLib.ProbabilityTheory.expNegSum_max_tail_le`: maximal sub-Gaussian upper-tail bound for
  `∑ i < k, (1 / ρ - Z i)`.
- `PaperLib.ProbabilityTheory.expDiffSum_max_tail_chernoff`,
  `PaperLib.ProbabilityTheory.expDiffSum_centered_max_tail_le`,
  `PaperLib.ProbabilityTheory.expDiffSum_max_tail_le`,
  `PaperLib.ProbabilityTheory.expDiffSum_max_tail_le_of_lt`: parametric, centered sub-exponential,
  nonpositive-drift sub-exponential, and horizon-free strict-drift maximal bounds for sums of
  differences of independent exponentials.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

public section

/-! ### Elementary logarithmic bounds -/

private lemma log_le_sub_inv_div_two {a : ℝ} (ha : 1 ≤ a) :
    Real.log a ≤ (a - a⁻¹) / 2 := by
  set s := Real.log a; set q := 1 + s + s ^ 2 / 2
  have hq : 0 < q := by have := Real.log_nonneg ha; positivity
  have hle : q ≤ Real.exp s := Real.quadratic_le_exp_of_nonneg (Real.log_nonneg ha)
  have hinv : (Real.exp s)⁻¹ ≤ q⁻¹ := inv_anti₀ hq hle
  have hqa : 2 * s ≤ q - q⁻¹ := by
    have hdiff : q * q - 1 - 2 * s * q = s ^ 4 / 4 := by simp only [q]; ring
    have hmul : (q - q⁻¹) * q = q * q - 1 := by rw [sub_mul, inv_mul_cancel₀ hq.ne']
    nlinarith [show 0 ≤ s ^ 4 / 4 by positivity]
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one ha)] at hle hinv
  linarith

private lemma sub_sq_div_two_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hy)
  rw [le_div_iff₀ (by linarith : 0 < y + 2)]
  nlinarith [sq_nonneg y]

private lemma neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u + u ^ 2)
  have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
    have hfac : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
        (u ^ 2 / 2) * (1 - u - u ^ 2 - u ^ 3) := by ring
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith
    linarith [mul_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)
      (show 0 ≤ 1 - u - u ^ 2 - u ^ 3 by linarith)]
  have hinv : (1 - u)⁻¹ ≤ Real.exp (u + u ^ 2) := by
    rw [inv_eq_one_div, div_le_iff₀ h1u]
    simpa [mul_comm] using hpoly.trans (mul_le_mul_of_nonneg_left hquad h1u.le)
  rw [← Real.log_inv]
  exact (Real.log_le_iff_le_exp (inv_pos.mpr h1u)).2 hinv

/-! ### Exponential rate scaling and monotone coupling -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `μ.map X = expMeasure ρ` with `0 < ρ`, then `X` is almost everywhere measurable and
therefore satisfies `HasLaw X (expMeasure ρ) μ`. -/
theorem hasLaw_expMeasure_of_map_eq {X : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hX : μ.map X = expMeasure ρ) : HasLaw X (expMeasure ρ) μ := by
  have _ : IsProbabilityMeasure (expMeasure ρ) := isProbabilityMeasure_expMeasure hρ
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, Measure.map_zero] at hX
    have huniv : (expMeasure ρ) univ = 1 := measure_univ
    rw [← hX] at huniv; simp at huniv
  refine ⟨?_, hX⟩
  by_contra hnot
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ0
  rw [hX] at hdirac
  have h1 := congrArg (fun ν : Measure ℝ ↦ ν {Classical.ofNonempty}) hdirac
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem,
    Set.mem_singleton, Pi.one_apply, measure_singleton] at h1
  exact zero_ne_one h1

/-- Scaling an `Exp(α)` random variable by `α / β` (`0 < α`, `0 < β`) yields an `Exp(β)` random
variable. -/
theorem map_div_mul_expMeasure {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : μ.map X = expMeasure α) :
    μ.map (fun ω ↦ (α / β) * X ω) = expMeasure β := by
  have hmeas := (hasLaw_expMeasure_of_map_eq hα hX).aemeasurable
  have hcomp : μ.map (fun ω ↦ (α / β) * X ω) = (μ.map X).map (fun x ↦ (α / β) * x) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (α / β)).aemeasurable hmeas).symm
  rw [hcomp, hX, TauCeti.Probability.expMeasure_map_const_mul (div_pos hα hβ),
    div_div_cancel₀ hα.ne']

/-- Monotone coupling of exponential laws: if `X` has law `Exp(α)` and `0 < α ≤ β`, then
`(α / β) * X ≤ X` almost everywhere. -/
theorem ae_div_mul_le_of_map_expMeasure {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hX : μ.map X = expMeasure α) :
    ∀ᵐ ω ∂μ, (α / β) * X ω ≤ X ω := by
  have hpos := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_expMeasure_of_map_eq hα hX)
  have hdiv : α / β ≤ 1 := (div_le_one (hα.trans_le hαβ)).2 hαβ
  filter_upwards [hpos] with ω hω
  exact (mul_le_mul_of_nonneg_right hdiv hω.le).trans_eq (one_mul _)

/-! ### Exact MGF and Chernoff bounds for sums of i.i.d. exponentials -/

private lemma integrable_exp_mul_of_map_expMeasure {X : Ω → ℝ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hX : μ.map X = expMeasure ρ) (ht : t < ρ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  have hlaw := hasLaw_expMeasure_of_map_eq hρ hX
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map X) := by
    rw [hX]; exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hρ).2 ht
  exact (integrable_map_measure hint.aestronglyMeasurable hlaw.aemeasurable).1 hint

private lemma mgf_of_map_expMeasure {X : Ω → ℝ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hX : μ.map X = expMeasure ρ) (ht : t < ρ) :
    mgf X μ t = ρ / (ρ - t) := by
  have hlaw := hasLaw_expMeasure_of_map_eq hρ hX
  rw [← mgf_id_map hlaw.aemeasurable, hX, TauCeti.Probability.mgf_id_expMeasure hρ ht]

private lemma integrable_exp_mul_sum₀ {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    {t : ℝ} {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ) :
    Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i) ω)) μ := by
  classical
  have _ : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Pi.zero_apply, mul_zero, Real.exp_zero]
    exact integrable_const _
  | insert i s hi hrec =>
    rw [Finset.sum_insert hi]
    exact IndepFun.integrable_exp_mul_add (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm
      (h_int i (Finset.mem_insert_self i s)) (hrec fun j hj ↦ h_int j (Finset.mem_insert_of_mem hj))

/-- Exact moment-generating function of the sum of `n` independent `Exp(ρ)` random variables
on its full convergence domain `t < ρ`. -/
theorem integral_exp_mul_sum_expMeasure {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    {ρ t : ℝ} (hρ : 0 < ρ) (hlaw : ∀ i, μ.map (X i) = expMeasure ρ) (ht : t < ρ) (n : ℕ) :
    ∫ ω, Real.exp (t * ∑ i ∈ Finset.range n, X i ω) ∂μ = (ρ / (ρ - t)) ^ n := by
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦
    (hasLaw_expMeasure_of_map_eq hρ (hlaw i)).aemeasurable
  have hsum : ∫ ω, Real.exp (t * ∑ i ∈ Finset.range n, X i ω) ∂μ =
      mgf (∑ i ∈ Finset.range n, X i) μ t := by simp only [mgf, Finset.sum_apply]
  rw [hsum, hX.mgf_sum₀ hmeas (Finset.range n),
    Finset.prod_congr rfl fun i _ ↦ mgf_of_map_expMeasure hρ (hlaw i) ht,
    Finset.prod_const, Finset.card_range]

/-- Parametric upper-tail Chernoff bound for a sum of `n` independent `Exp(ρ)` random variables,
valid for any `0 < t < ρ`. -/
theorem expSum_upper_tail_chernoff {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    {ρ t : ℝ} (hρ : 0 < ρ) (hlaw : ∀ i, μ.map (X i) = expMeasure ρ)
    (ht0 : 0 < t) (ht1 : t < ρ) (n : ℕ) (a : ℝ) :
    μ.real {ω | a ≤ ∑ i ∈ Finset.range n, X i ω} ≤
      Real.exp (-t * a) * (ρ / (ρ - t)) ^ n := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦
    (hasLaw_expMeasure_of_map_eq hρ (hlaw i)).aemeasurable
  have hint := integrable_exp_mul_sum₀ hX hmeas fun i (_ : i ∈ Finset.range n) ↦
    integrable_exp_mul_of_map_expMeasure hρ (hlaw i) ht1
  have hmgf : mgf (∑ i ∈ Finset.range n, X i) μ t = (ρ / (ρ - t)) ^ n := by
    simpa only [mgf, Finset.sum_apply] using integral_exp_mul_sum_expMeasure hX hρ hlaw ht1 n
  simpa only [Finset.sum_apply, hmgf] using
    measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ Finset.range n, X i) a ht0.le hint

/-- Sub-gamma upper-tail bound for a sum of `n ≥ 1` independent `Exp(ρ)` random variables above
its mean `n / ρ`. -/
theorem expSum_upper_tail_le {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hlaw : ∀ i, μ.map (X i) = expMeasure ρ)
    {n : ℕ} (hn : 1 ≤ n) (hδ : 0 ≤ δ) :
    μ.real {ω | (n : ℝ) / ρ + δ ≤ ∑ i ∈ Finset.range n, X i ω} ≤
      Real.exp (-(ρ * δ) ^ 2 / (2 * ((n : ℝ) + ρ * δ))) := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rcases hδ.eq_or_lt with rfl | hδpos
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  set x := ρ * δ; have hx : 0 < x := mul_pos hρ hδpos
  have hden : 0 < (n : ℝ) + x := by positivity
  set t := ρ * (x / ((n : ℝ) + x))
  have ht1 : t < ρ := by nlinarith [(div_lt_one hden).2 (by linarith : x < (n : ℝ) + x)]
  refine (expSum_upper_tail_chernoff hX hρ hlaw (mul_pos hρ (div_pos hx hden)) ht1 n
    ((n : ℝ) / ρ + δ)).trans ?_
  have hrat : ρ / (ρ - t) = ((n : ℝ) + x) / n := by
    simp only [t]; field_simp [hρ.ne', hnR.ne', hden.ne']; ring
  rw [hrat, show -t * ((n : ℝ) / ρ + δ) = -x by simp only [t, x]; field_simp [hρ.ne', hden.ne'],
    ← Real.exp_log (div_pos hden hnR), ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hlog := log_le_sub_inv_div_two ((one_le_div hnR).2 (by linarith : (n : ℝ) ≤ (n : ℝ) + x))
  have halg : -x + (n : ℝ) * ((((n : ℝ) + x) / n - (((n : ℝ) + x) / n)⁻¹) / 2) =
      -x ^ 2 / (2 * ((n : ℝ) + x)) := by field_simp [hnR.ne', hden.ne']; ring
  nlinarith

/-- Parametric lower-tail Chernoff bound for a sum of `n` independent `Exp(ρ)` random variables,
valid for any `0 < t`. -/
theorem expSum_lower_tail_chernoff {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    {ρ t : ℝ} (hρ : 0 < ρ) (hlaw : ∀ i, μ.map (X i) = expMeasure ρ)
    (ht : 0 < t) (n : ℕ) (a : ℝ) :
    μ.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ a} ≤
      Real.exp (t * a) * (ρ / (ρ + t)) ^ n := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦
    (hasLaw_expMeasure_of_map_eq hρ (hlaw i)).aemeasurable
  have hneg : -t < ρ := by linarith
  have hint := integrable_exp_mul_sum₀ hX hmeas fun i (_ : i ∈ Finset.range n) ↦
    integrable_exp_mul_of_map_expMeasure hρ (hlaw i) hneg
  have hmgf : mgf (∑ i ∈ Finset.range n, X i) μ (-t) = (ρ / (ρ + t)) ^ n := by
    have h := integral_exp_mul_sum_expMeasure hX hρ hlaw hneg n
    rw [sub_neg_eq_add] at h; simpa only [mgf, Finset.sum_apply] using h
  simpa only [Finset.sum_apply, neg_neg, hmgf] using
    measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ Finset.range n, X i) a
      (neg_nonpos.mpr ht.le) hint

/-- Sub-Gaussian lower-tail bound for a sum of `n ≥ 1` independent `Exp(ρ)` random variables below
its mean `n / ρ`. Holds unconditionally for every `0 ≤ δ`. -/
theorem expSum_lower_tail_le {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hlaw : ∀ i, μ.map (X i) = expMeasure ρ)
    {n : ℕ} (hn : 1 ≤ n) (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) / ρ - δ} ≤
      Real.exp (-(ρ * δ) ^ 2 / (2 * (n : ℝ))) := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rcases hδ.eq_or_lt with rfl | hδpos
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  set y := ρ * δ / n; have hy : 0 < y := div_pos (mul_pos hρ hδpos) hnR
  set t := ρ * y; have h1y : 0 < 1 + y := by linarith
  refine (expSum_lower_tail_chernoff hX hρ hlaw (mul_pos hρ hy) n ((n : ℝ) / ρ - δ)).trans ?_
  have hta : t * ((n : ℝ) / ρ - δ) = (n : ℝ) * y * (1 - y) := by
    simp only [t, y]; field_simp [hρ.ne', hnR.ne']
  rw [show ρ / (ρ + t) = (1 + y)⁻¹ by simp only [t]; field_simp [hρ.ne', h1y.ne'], hta,
    ← Real.exp_log (inv_pos.mpr h1y), Real.log_inv, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hlog := sub_sq_div_two_le_log_one_add hy.le
  have halg : (n : ℝ) * y * (1 - y) + (n : ℝ) * -(y - y ^ 2 / 2) =
      -(ρ * δ) ^ 2 / (2 * (n : ℝ)) := by simp only [y]; field_simp [hnR.ne']; ring
  nlinarith

/-! ### Doob exponential maximal inequalities -/

private def prefixFinset (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ i.1 < k

private lemma mem_prefixFinset {m k : ℕ} {i : Fin m} : i ∈ prefixFinset m k ↔ i.1 < k := by
  simp [prefixFinset]

private lemma prefixFinset_succ {m k : ℕ} (hk : k < m) :
    prefixFinset m (k + 1) = insert ⟨k, hk⟩ (prefixFinset m k) := by
  ext i
  simp only [mem_prefixFinset, Finset.mem_insert, Fin.ext_iff, Nat.lt_succ_iff, le_iff_eq_or_lt]

private lemma sum_prefixFinset_eq_range {m : ℕ} (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ m) :
    ∑ i ∈ prefixFinset m k, f i.1 = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [prefixFinset]
  | succ k ih =>
    have hkm : k < m := hk
    rw [prefixFinset_succ hkm, Finset.sum_insert (by simp [mem_prefixFinset]),
      Finset.sum_range_succ, ih (Nat.le_of_lt hkm), add_comm]

private lemma measurableSet_forall_le_lt {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ j, Measurable (f j)) (k : ℕ) (a : ℝ) :
    MeasurableSet {x : α | ∀ j ≤ k, f j x < a} := by
  have heq : {x : α | ∀ j ≤ k, f j x < a} = ⋂ j ∈ Finset.range (k + 1), {x | f j x < a} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hf j) measurable_const

private lemma exp_mul_sub (t d x : ℝ) :
    Real.exp (t * (x - d)) = Real.exp (-t * d) * Real.exp (t * x) := by
  rw [← Real.exp_add]; congr 1; ring

/-- One-step supermartingale inequality for the normalized exponential process `W` on `Fin m`. -/
private lemma doob_exp_supermartingale_step {m : ℕ} {Y : Fin m → Ω → ℝ}
    (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    {t φ d a : ℝ} (hmgf : ∀ i : Fin m, ∫ ω, Real.exp (t * Y i ω) ∂μ = φ)
    {k : ℕ} (hk : k < m) :
    let M : ℝ := max 1 (Real.exp (-t * d) * φ)
    let S : ℕ → Ω → ℝ := fun r ω ↦ ∑ i ∈ prefixFinset m r, (Y i ω - d)
    let W : ℕ → Ω → ℝ := fun r ω ↦ Real.exp (t * S r ω) / M ^ r
    let B : ℕ → Set Ω := fun r ↦ {ω | ∀ j ≤ r, S j ω < a}
    ∫ ω in B k, W (k + 1) ω ∂μ ≤ ∫ ω in B k, W k ω ∂μ := by
  intro M S W B
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcM : Real.exp (-t * d) * φ / M ≤ 1 := (div_le_one hMpos).2 (le_max_right _ _)
  have hS_meas : ∀ r, Measurable (S r) := fun r ↦
    Finset.measurable_sum _ fun i _ ↦ (hmeas i).sub measurable_const
  have hW_meas : ∀ r, Measurable (W r) := fun r ↦
    (measurable_const.mul (hS_meas r)).exp.div_const _
  have hB_meas : MeasurableSet (B k) := measurableSet_forall_le_lt hS_meas k a
  let idx : Fin m := ⟨k, hk⟩
  have hnotmem : idx ∉ prefixFinset m k := by simp [idx, mem_prefixFinset]
  have hindep_prod : IndepFun ((B k).indicator (W k))
      (fun ω ↦ Real.exp (t * (Y idx ω - d)) / M) μ := by
    let sAux : ℕ → (prefixFinset m k → ℝ) → ℝ := fun j x ↦
      ∑ i ∈ prefixFinset m j, if h : i ∈ prefixFinset m k then x ⟨i, h⟩ - d else 0
    have hsAux_meas : ∀ j, Measurable (sAux j) := fun j ↦
      Finset.measurable_sum _ fun i _ ↦ by
        by_cases h : i ∈ prefixFinset m k
        · simp only [dite_eq_left h]
          exact (measurable_pi_apply (⟨i, h⟩ : prefixFinset m k)).sub measurable_const
        · simp only [dite_eq_right h]; exact measurable_const
    let g : (prefixFinset m k → ℝ) → ℝ := fun x ↦
      if ∀ j ≤ k, sAux j x < a then Real.exp (t * sAux k x) / M ^ k else 0
    let h : (({idx} : Finset (Fin m)) → ℝ) → ℝ := fun v ↦
      Real.exp (t * (v ⟨idx, Finset.mem_singleton_self idx⟩ - d)) / M
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_forall_le_lt hsAux_meas k a)
        ((measurable_const.mul (hsAux_meas k)).exp.div_const _) measurable_const
    have hh_meas : Measurable h :=
      ((measurable_const.mul ((measurable_pi_apply
        (⟨idx, Finset.mem_singleton_self idx⟩ : ({idx} : Finset (Fin m)))).sub
          measurable_const)).exp).div_const _
    have hraw := (hY.indepFun_finset (prefixFinset m k) {idx}
      (Finset.disjoint_singleton_right.2 hnotmem) hmeas).comp hg_meas hh_meas
    have hg_eq : (g ∘ fun ω (i : prefixFinset m k) ↦ Y i ω) = (B k).indicator (W k) := by
      funext ω
      have hsAux_eq : ∀ j ≤ k, sAux j (fun i : prefixFinset m k ↦ Y i ω) = S j ω := fun j hj ↦
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [dite_eq_left (mem_prefixFinset.2 (lt_of_lt_of_le (mem_prefixFinset.1 hi) hj))]
      have hiff : (∀ j ≤ k, sAux j (fun i : prefixFinset m k ↦ Y i ω) < a) ↔
          ∀ j ≤ k, S j ω < a := forall₂_congr fun j hj ↦ by rw [hsAux_eq j hj]
      simp only [Function.comp_apply, g, Set.indicator, B, W, Set.mem_ofPred_eq, hiff,
        hsAux_eq k le_rfl]
    have hh_eq : (h ∘ fun ω (i : ({idx} : Finset (Fin m))) ↦ Y i ω) =
        fun ω ↦ Real.exp (t * (Y idx ω - d)) / M := rfl
    simpa only [hg_eq, hh_eq] using hraw
  have hprod_eq : (B k).indicator (W (k + 1)) =
      (B k).indicator (W k) * fun ω ↦ Real.exp (t * (Y idx ω - d)) / M := by
    funext ω; by_cases hω : ω ∈ B k
    · simp only [Pi.mul_apply, Set.indicator_of_mem hω, W, S, prefixFinset_succ hk,
        Finset.sum_insert hnotmem, mul_add, Real.exp_add, pow_succ, div_mul_div_comm, idx]; ring
    · simp only [Pi.mul_apply, Set.indicator_of_notMem hω, zero_mul]
  have hZ_mgf : ∫ ω, Real.exp (t * (Y idx ω - d)) / M ∂μ = Real.exp (-t * d) * φ / M := by
    simp_rw [integral_div, exp_mul_sub, integral_const_mul, hmgf idx]
  rw [← integral_indicator hB_meas, hprod_eq,
    hindep_prod.integral_mul_eq_mul_integral ((hW_meas k).indicator hB_meas).aestronglyMeasurable
      ((measurable_const.mul
        ((hmeas idx).sub measurable_const)).exp.div_const _).aestronglyMeasurable,
    integral_indicator hB_meas, hZ_mgf]
  exact mul_le_of_le_one_right
    (setIntegral_nonneg hB_meas fun ω _ ↦ div_nonneg (Real.exp_nonneg _) (pow_nonneg hMpos.le k))
    hcM

/-- Core stopping-time supermartingale bound for measurable independent increments on `Fin m`. -/
private lemma iIndepFun_max_partialSum_tail_le_fin {m : ℕ}
    {Y : Fin m → Ω → ℝ} (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    {t φ : ℝ} (ht : 0 < t)
    (hint : ∀ i : Fin m, Integrable (fun ω ↦ Real.exp (t * Y i ω)) μ)
    (hmgf : ∀ i : Fin m, ∫ ω, Real.exp (t * Y i ω) ∂μ = φ) (d a : ℝ) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ prefixFinset m k, (Y i ω - d)} ≤
      Real.exp (-t * a) * (max 1 (Real.exp (-t * d) * φ)) ^ m := by
  have _ : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  set M : ℝ := max 1 (Real.exp (-t * d) * φ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ prefixFinset m k, (Y i ω - d)
  let W : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (t * S k ω) / M ^ k
  let B : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, S j ω < a}
  let A : ℕ → Set Ω := fun k ↦ {ω | a ≤ S k ω ∧ ∀ j < k, S j ω < a}
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦
    Finset.measurable_sum _ fun i _ ↦ (hmeas i).sub measurable_const
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ measurableSet_forall_le_lt hS_meas k a
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    have heq : A k = {ω | a ≤ S k ω} ∩ ⋂ j ∈ Finset.range k, {ω | S j ω < a} := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    rw [heq]
    exact (measurableSet_le measurable_const (hS_meas k)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hS_meas j) measurable_const)
  have hW_int : ∀ k, Integrable (W k) μ := fun k ↦ by
    have hZ_indep := hY.comp (fun _ x ↦ x - d) (fun _ ↦ measurable_id.sub measurable_const)
    have hZ_int : ∀ i : Fin m, Integrable (fun ω ↦ Real.exp (t * (Y i ω - d))) μ := fun i ↦ by
      simp_rw [exp_mul_sub]; exact (hint i).const_mul _
    have hsum := hZ_indep.integrable_exp_mul_sum (fun i ↦ (hmeas i).sub measurable_const)
      (s := prefixFinset m k) (fun i _ ↦ hZ_int i)
    simpa only [W, S, Finset.sum_apply, Function.comp_apply, div_eq_mul_inv] using
      hsum.mul_const (M ^ k)⁻¹
  have hdisj : ∀ r, Disjoint (A r) (B r) := fun r ↦
    Set.disjoint_left.2 fun _ hA hB ↦ not_lt_of_ge hA.1 (hB r le_rfl)
  have hind : ∀ r ≤ m,
      (∑ k ∈ Finset.range (r + 1), ∫ ω in A k, W k ω ∂μ) + ∫ ω in B r, W r ω ∂μ ≤ 1 := by
    intro r; induction r with
    | zero =>
      intro _; rw [Finset.range_one, Finset.sum_singleton]
      have hunion : A 0 ∪ B 0 = univ := by
        ext ω; simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
          Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, Nat.le_zero, forall_eq]
        exact le_or_gt a (S 0 ω)
      rw [← setIntegral_union (hdisj 0) (hB_meas 0) (hW_int 0).integrableOn (hW_int 0).integrableOn,
        hunion, setIntegral_univ]
      have hW0 : W 0 = fun _ ↦ (1 : ℝ) := by funext ω; simp [W, S, prefixFinset]
      rw [hW0, integral_const, probReal_univ, smul_eq_mul, mul_one]
    | succ r ih =>
      intro hr
      have hunion : A (r + 1) ∪ B (r + 1) = B r := by
        ext ω; simp only [Set.mem_union, A, B, Set.mem_ofPred_eq]
        refine ⟨fun h j hj ↦ h.elim (fun h' ↦ h'.2 j (Nat.lt_succ_of_le hj))
          (fun h' ↦ h' j (Nat.le_succ_of_le hj)), fun hlt ↦ ?_⟩
        rcases le_or_gt a (S (r + 1) ω) with hge | hlt'
        · exact Or.inl ⟨hge, fun j hj ↦ hlt j (Nat.lt_succ_iff.1 hj)⟩
        · exact Or.inr fun j hj ↦ (Nat.eq_or_lt_of_le hj).elim (fun h ↦ h ▸ hlt')
            (fun h ↦ hlt j (Nat.lt_succ_iff.1 h))
      rw [Finset.sum_range_succ, add_assoc, ← setIntegral_union (hdisj (r + 1)) (hB_meas (r + 1))
        (hW_int (r + 1)).integrableOn (hW_int (r + 1)).integrableOn, hunion]
      exact (add_le_add_right
        (doob_exp_supermartingale_step hY hmeas hmgf (d := d) (a := a) hr) _).trans
        (ih (Nat.le_of_lt hr))
  have hsum_le : ∑ k ∈ Finset.range (m + 1), ∫ ω in A k, W k ω ∂μ ≤ 1 := by
    have hBm : 0 ≤ ∫ ω in B m, W m ω ∂μ := setIntegral_nonneg (hB_meas m) fun ω _ ↦
      div_nonneg (Real.exp_nonneg _) (pow_nonneg hMpos.le m)
    linarith [hind m le_rfl]
  have hterm_ge : ∀ k ∈ Finset.range (m + 1),
      (Real.exp (t * a) / M ^ m) * μ.real (A k) ≤ ∫ ω in A k, W k ω ∂μ := fun k hk ↦ by
    calc (Real.exp (t * a) / M ^ m) * μ.real (A k)
        = ∫ _ in A k, (Real.exp (t * a) / M ^ m) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A k, W k ω ∂μ := setIntegral_mono_on
          (integrableOn_const (measure_ne_top μ (A k))) (hW_int k).integrableOn (hA_meas k)
          fun ω hω ↦ div_le_div₀ (Real.exp_nonneg _)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.1 ht.le))
            (pow_pos hMpos k) (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have hA_disj : PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) A := fun k₁ _ k₂ _ hne ↦
    Set.disjoint_left.2 fun ω h1 h2 ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ not_lt_of_ge h1.1 (h2.2 k₁ hlt)) (fun hgt ↦ not_lt_of_ge h2.1 (h1.2 k₂ hgt))
  have hA_union : (⋃ k ∈ Finset.range (m + 1), A k) = {ω | ∃ k ≤ m, a ≤ S k ω} := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, A, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hkm, hge, _⟩ ↦ ⟨k, hkm, hge⟩, fun ⟨k, hkm, hge⟩ ↦ ?_⟩
    classical
    have hex' : ∃ j : ℕ, a ≤ S j ω := ⟨k, hge⟩
    exact ⟨Nat.find hex', le_trans (Nat.find_min' hex' hge) hkm, Nat.find_spec hex',
      fun j hj ↦ not_le.1 (Nat.find_min hex' hj)⟩
  have hprod_le : (Real.exp (t * a) / M ^ m) * μ.real {ω | ∃ k ≤ m, a ≤ S k ω} ≤ 1 := by
    rw [← hA_union, measureReal_biUnion_finset hA_disj fun k _ ↦ hA_meas k, Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_ge).trans hsum_le
  exact ((le_div_iff₀' (div_pos (Real.exp_pos _) (pow_pos hMpos m))).2 hprod_le).trans_eq
    (by rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm])

/-- Discrete-time Doob exponential maximal inequality for partial sums of independent random
variables with constant drift `d`. No explicit measurability hypothesis on `Y` is needed because
integrability of `exp (t * Y i)` with `0 < t` yields almost-everywhere measurability. -/
theorem iIndepFun_max_partialSum_tail_le {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y μ)
    {t φ : ℝ} (ht : 0 < t) {m : ℕ}
    (hint : ∀ i < m, Integrable (fun ω ↦ Real.exp (t * Y i ω)) μ)
    (hmgf : ∀ i < m, ∫ ω, Real.exp (t * Y i ω) ∂μ = φ) (d a : ℝ) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Y i ω - d)} ≤
      Real.exp (-t * a) * (max 1 (Real.exp (-t * d) * φ)) ^ m := by
  have hae_meas : ∀ i : Fin m, AEMeasurable (Y i.1) μ := fun i ↦ by
    have hcomp : Y i.1 = (fun x : ℝ ↦ t⁻¹ * Real.log x) ∘ (fun ω ↦ Real.exp (t * Y i.1 ω)) := by
      funext ω; simp only [Function.comp_apply, Real.log_exp, inv_mul_cancel_left₀ ht.ne']
    rw [hcomp]
    exact ((measurable_const_mul t⁻¹).comp Real.measurable_log).comp_aemeasurable
      (hint i.1 i.2).aestronglyMeasurable.aemeasurable
  let Y' : Fin m → Ω → ℝ := fun i ↦ (hae_meas i).mk (Y i.1)
  have hY'_indep : iIndepFun Y' μ :=
    (hY.precomp Fin.val_injective).congr fun i ↦ (hae_meas i).ae_eq_mk
  have hY'_int : ∀ i : Fin m, Integrable (fun ω ↦ Real.exp (t * Y' i ω)) μ := fun i ↦
    (hint i.1 i.2).congr ((hae_meas i).ae_eq_mk.mono fun ω hω ↦ by simp only [Y', hω])
  have hY'_mgf : ∀ i : Fin m, ∫ ω, Real.exp (t * Y' i ω) ∂μ = φ := fun i ↦ by
    rw [← hmgf i.1 i.2]
    exact integral_congr_ae ((hae_meas i).ae_eq_mk.symm.mono fun ω hω ↦ by simp only [Y', hω])
  have hset_ae : {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Y i ω - d)} =ᵐ[μ]
      {ω | ∃ k ≤ m, a ≤ ∑ i ∈ prefixFinset m k, (Y' i ω - d)} := by
    filter_upwards [ae_all_iff.2 fun i : Fin m ↦ (hae_meas i).ae_eq_mk] with ω hω
    refine exists_congr fun k ↦ and_congr_right fun hkm ↦ ?_
    rw [← sum_prefixFinset_eq_range (fun i ↦ Y i ω - d) hkm,
      Finset.sum_congr rfl fun i _ ↦ by rw [hω i]]
  rw [measureReal_congr hset_ae]
  exact iIndepFun_max_partialSum_tail_le_fin hY'_indep (fun i ↦ (hae_meas i).measurable_mk)
    ht hY'_int hY'_mgf d a

/-- Sub-Gaussian Doob maximal upper-tail bound for partial sums `∑ i < k, (1 / ρ - Z i)` of
negated independent `Exp(ρ)` random variables. -/
theorem expNegSum_max_tail_le {Z : ℕ → Ω → ℝ} (hZ : iIndepFun Z μ)
    {ρ : ℝ} (hρ : 0 < ρ) (hlaw : ∀ i, μ.map (Z i) = expMeasure ρ)
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (1 / ρ - Z i ω)} ≤
      Real.exp (-(ρ * a) ^ 2 / (2 * (m : ℝ))) := by
  have _ : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  set y := ρ * a / m; have hy : 0 < y := div_pos (mul_pos hρ hapos) hmR
  set t := ρ * y; have hneg_lt : -t < ρ := by have := mul_pos hρ hy; linarith
  have hY : iIndepFun (fun i ω ↦ -Z i ω) μ := hZ.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hint : ∀ i < m, Integrable (fun ω ↦ Real.exp (t * -Z i ω)) μ := fun i _ ↦ by
    simpa only [mul_neg, ← neg_mul] using integrable_exp_mul_of_map_expMeasure hρ (hlaw i) hneg_lt
  have hmgf : ∀ i < m, ∫ ω, Real.exp (t * -Z i ω) ∂μ = ρ / (ρ + t) := fun i _ ↦ by
    have h := mgf_of_map_expMeasure hρ (hlaw i) hneg_lt
    rw [sub_neg_eq_add] at h; simpa only [mgf, mul_neg, ← neg_mul] using h
  have hset : {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (1 / ρ - Z i ω)} =
      {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (-Z i ω - -(1 / ρ))} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [show ∑ i ∈ Finset.range k, (1 / ρ - Z i ω) =
        ∑ i ∈ Finset.range k, (-Z i ω - -(1 / ρ)) from Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [hset]
  refine (iIndepFun_max_partialSum_tail_le hY (mul_pos hρ hy) hint hmgf (-(1 / ρ)) a).trans ?_
  have h1y : 0 < 1 + y := by linarith
  have hratio : ρ / (ρ + t) = (1 + y)⁻¹ := by simp only [t]; field_simp [hρ.ne', h1y.ne']
  have htd : -t * -(1 / ρ) = y := by simp only [t]; field_simp [hρ.ne']
  have hge1 : 1 ≤ Real.exp y * (1 + y)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div h1y]; linarith [Real.add_one_le_exp y]
  rw [htd, hratio, max_eq_right hge1, ← Real.exp_log (inv_pos.mpr h1y), Real.log_inv,
    ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hta : -t * a = -(m : ℝ) * y ^ 2 := by simp only [t, y]; field_simp [hmR.ne']
  have hlog := sub_sq_div_two_le_log_one_add hy.le
  have halg : -(m : ℝ) * y ^ 2 + (m : ℝ) * (y + -(y - y ^ 2 / 2)) =
      -(ρ * a) ^ 2 / (2 * (m : ℝ)) := by simp only [y]; field_simp [hmR.ne']; ring
  rw [hta]; nlinarith

/-- Parametric Doob exponential maximal inequality for partial sums of differences of independent
exponential random variables `Z i ~ Exp(ρ₁)` and `Z' i ~ Exp(ρ₂)` with drift `d`. -/
theorem expDiffSum_max_tail_chernoff {Z Z' : ℕ → Ω → ℝ}
    (hdiff : iIndepFun (fun i ω ↦ Z i ω - Z' i ω) μ)
    (hindep : ∀ i, IndepFun (Z i) (Z' i) μ)
    {ρ₁ ρ₂ t : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hlaw₁ : ∀ i, μ.map (Z i) = expMeasure ρ₁)
    (hlaw₂ : ∀ i, μ.map (Z' i) = expMeasure ρ₂)
    (ht0 : 0 < t) (ht1 : t < ρ₁) (m : ℕ) (d a : ℝ) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Z i ω - Z' i ω - d)} ≤
      Real.exp (-t * a) *
        (max 1 (Real.exp (-t * d) * (ρ₁ / (ρ₁ - t)) * (ρ₂ / (ρ₂ + t)))) ^ m := by
  have hint2 : ∀ i, Integrable (fun ω ↦ Real.exp (t * (-Z' i) ω)) μ := fun i ↦ by
    simpa only [Pi.neg_apply, mul_neg, ← neg_mul] using
      integrable_exp_mul_of_map_expMeasure hρ₂ (hlaw₂ i) (by linarith : -t < ρ₂)
  have hint : ∀ i < m, Integrable (fun ω ↦ Real.exp (t * (Z i ω - Z' i ω))) μ := fun i _ ↦ by
    simpa only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg] using
      (hindep i).neg_right.integrable_exp_mul_add
        (integrable_exp_mul_of_map_expMeasure hρ₁ (hlaw₁ i) ht1) (hint2 i)
  have hmgf : ∀ i < m, ∫ ω, Real.exp (t * (Z i ω - Z' i ω)) ∂μ =
      (ρ₁ / (ρ₁ - t)) * (ρ₂ / (ρ₂ + t)) := fun i _ ↦ by
    have hadd := (hindep i).neg_right.mgf_add
      (integrable_exp_mul_of_map_expMeasure hρ₁ (hlaw₁ i) ht1).aestronglyMeasurable
      (hint2 i).aestronglyMeasurable
    have hmgf2 : mgf (-Z' i) μ t = ρ₂ / (ρ₂ + t) := by
      rw [mgf_neg]; have h := mgf_of_map_expMeasure hρ₂ (hlaw₂ i) (by linarith : -t < ρ₂)
      rwa [sub_neg_eq_add] at h
    rw [mgf_of_map_expMeasure hρ₁ (hlaw₁ i) ht1, hmgf2] at hadd
    simpa only [mgf, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg] using hadd
  simpa only [mul_assoc] using iIndepFun_max_partialSum_tail_le hdiff ht0 hint hmgf d a

/-- Sub-exponential Doob maximal upper-tail bound for centered partial sums of differences of
independent exponential random variables `Z i ~ Exp(ρ₁)` and `Z' i ~ Exp(ρ₂)`. -/
theorem expDiffSum_centered_max_tail_le {Z Z' : ℕ → Ω → ℝ}
    (hdiff : iIndepFun (fun i ω ↦ Z i ω - Z' i ω) μ)
    (hindep : ∀ i, IndepFun (Z i) (Z' i) μ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hlaw₁ : ∀ i, μ.map (Z i) = expMeasure ρ₁)
    (hlaw₂ : ∀ i, μ.map (Z' i) = expMeasure ρ₂)
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Z i ω - Z' i ω - (1 / ρ₁ - 1 / ρ₂))} ≤
      Real.exp (-min (ρ₁ * a / 4) (a ^ 2 / (4 * (m : ℝ) * (1 / ρ₁ ^ 2 + 1 / (2 * ρ₂ ^ 2))))) := by
  have _ : IsProbabilityMeasure μ := hdiff.isProbabilityMeasure
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  set v : ℝ := 1 / ρ₁ ^ 2 + 1 / (2 * ρ₂ ^ 2); have hv : 0 < v := by positivity
  set t : ℝ := min (ρ₁ / 2) (a / (2 * (m : ℝ) * v))
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht_half : t ≤ ρ₁ / 2 := min_le_left _ _
  refine (expDiffSum_max_tail_chernoff hdiff hindep hρ₁ hρ₂ hlaw₁ hlaw₂
    ht0 (lt_of_le_of_lt ht_half (by linarith)) m (1 / ρ₁ - 1 / ρ₂) a).trans ?_
  set u₁ : ℝ := t / ρ₁; set u₂ : ℝ := t / ρ₂
  have hu₁_half : u₁ ≤ 1 / 2 := (div_le_iff₀ hρ₁).2 (by linarith)
  have h1u₁ : 0 < 1 - u₁ := by linarith
  have h1u₂ : 0 < 1 + u₂ := by have := div_pos ht0 hρ₂; linarith
  have hmgf_le : Real.exp (-t * (1 / ρ₁ - 1 / ρ₂)) * (ρ₁ / (ρ₁ - t)) * (ρ₂ / (ρ₂ + t)) ≤
      Real.exp (v * t ^ 2) := by
    rw [show ρ₁ / (ρ₁ - t) = (1 - u₁)⁻¹ by simp only [u₁]; field_simp [hρ₁.ne', h1u₁.ne'],
      show ρ₂ / (ρ₂ + t) = (1 + u₂)⁻¹ by simp only [u₂]; field_simp [hρ₂.ne', h1u₂.ne'],
      ← Real.exp_log (inv_pos.mpr h1u₁), ← Real.exp_log (inv_pos.mpr h1u₂),
      Real.log_inv, Real.log_inv, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hlog1 := neg_log_one_sub_le (div_pos ht0 hρ₁).le hu₁_half
    have hlog2 := sub_sq_div_two_le_log_one_add (div_pos ht0 hρ₂).le
    have hlin : -t * (1 / ρ₁ - 1 / ρ₂) = -u₁ + u₂ := by simp only [u₁, u₂]; ring
    have hquad : u₁ ^ 2 + u₂ ^ 2 / 2 = v * t ^ 2 := by
      simp only [u₁, u₂, v]; field_simp [hρ₁.ne', hρ₂.ne']
    linarith
  have hpow_le :
      (max 1 (Real.exp (-t * (1 / ρ₁ - 1 / ρ₂)) * (ρ₁ / (ρ₁ - t)) * (ρ₂ / (ρ₂ + t)))) ^ m ≤
        Real.exp ((m : ℝ) * (v * t ^ 2)) :=
    (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
      (max_le (Real.one_le_exp (by positivity)) hmgf_le) m).trans_eq (Real.exp_nat_mul _ m).symm
  refine ((mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)).trans_eq
    (Real.exp_add _ _).symm).trans (Real.exp_le_exp.2 ?_)
  have hmt : (m : ℝ) * v * t ≤ a / 2 := by
    have ht_opt : t ≤ a / (2 * (m : ℝ) * v) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) * v)).1 ht_opt]
  have hmin_eq : t * a / 2 = min (ρ₁ * a / 4) (a ^ 2 / (4 * (m : ℝ) * v)) := by
    simp only [t]; rw [div_eq_mul_inv, mul_assoc, min_mul_of_nonneg _ _ (by positivity)]
    congr 1; · ring
    · field_simp [hmR.ne', hv.ne']; ring
  nlinarith [show (m : ℝ) * (v * t ^ 2) = ((m : ℝ) * v * t) * t by ring]

/-- Sub-exponential Doob maximal upper-tail bound for partial sums of differences
`Z i - Z' i` of independent exponentials with `0 < ρ₂ ≤ ρ₁` (nonpositive drift). -/
theorem expDiffSum_max_tail_le {Z Z' : ℕ → Ω → ℝ}
    (hdiff : iIndepFun (fun i ω ↦ Z i ω - Z' i ω) μ)
    (hindep : ∀ i, IndepFun (Z i) (Z' i) μ)
    {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ : ρ₂ ≤ ρ₁)
    (hlaw₁ : ∀ i, μ.map (Z i) = expMeasure ρ₁)
    (hlaw₂ : ∀ i, μ.map (Z' i) = expMeasure ρ₂)
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Z i ω - Z' i ω)} ≤
      Real.exp (-min (ρ₁ * a / 4) (ρ₂ ^ 2 * a ^ 2 / (8 * (m : ℝ)))) := by
  have _ : IsProbabilityMeasure μ := hdiff.isProbabilityMeasure
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hρ₂ hρ
  have hdrift : 1 / ρ₁ - 1 / ρ₂ ≤ 0 := sub_nonpos.2 (one_div_le_one_div_of_le hρ₂ hρ)
  have hsub : {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Z i ω - Z' i ω)} ⊆
      {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Z i ω - Z' i ω - (1 / ρ₁ - 1 / ρ₂))} :=
    fun _ ⟨k, hkm, hge⟩ ↦ ⟨k, hkm, hge.trans (Finset.sum_le_sum fun _ _ ↦ by linarith)⟩
  refine (measureReal_mono hsub).trans
    ((expDiffSum_centered_max_tail_le hdiff hindep hρ₁ hρ₂ hlaw₁ hlaw₂ hm ha).trans ?_)
  apply Real.exp_le_exp.2; apply neg_le_neg; apply min_le_min_left
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hv_le : 1 / ρ₁ ^ 2 + 1 / (2 * ρ₂ ^ 2) ≤ 2 / ρ₂ ^ 2 := by
    have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hρ₂) (sq_le_sq' (by linarith) hρ)
    have h2 : 1 / (2 * ρ₂ ^ 2) ≤ 1 / ρ₂ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hρ₂)]; linarith [sq_pos_of_pos hρ₂]
    linarith [show (2 : ℝ) / ρ₂ ^ 2 = 1 / ρ₂ ^ 2 + 1 / ρ₂ ^ 2 by ring]
  have hden_le : 4 * (m : ℝ) * (1 / ρ₁ ^ 2 + 1 / (2 * ρ₂ ^ 2)) ≤ 8 * (m : ℝ) / ρ₂ ^ 2 :=
    (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans_eq (by ring)
  exact (show ρ₂ ^ 2 * a ^ 2 / (8 * (m : ℝ)) = a ^ 2 / (8 * (m : ℝ) / ρ₂ ^ 2) by
    field_simp [hmR.ne', hρ₂.ne']).trans_le
    (div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hden_le)

/-- Horizon-independent Doob exponential maximal bound for strictly negative-drift differences
`Z i - Z' i` of independent exponentials with `0 < ρ₂ < ρ₁`. -/
theorem expDiffSum_max_tail_le_of_lt {Z Z' : ℕ → Ω → ℝ}
    (hdiff : iIndepFun (fun i ω ↦ Z i ω - Z' i ω) μ)
    (hindep : ∀ i, IndepFun (Z i) (Z' i) μ)
    {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ₁)
    (hlaw₁ : ∀ i, μ.map (Z i) = expMeasure ρ₁)
    (hlaw₂ : ∀ i, μ.map (Z' i) = expMeasure ρ₂)
    (m : ℕ) (a : ℝ) :
    μ.real {ω | ∃ k ≤ m, a ≤ ∑ i ∈ Finset.range k, (Z i ω - Z' i ω)} ≤
      Real.exp (-(ρ₁ - ρ₂) * a) := by
  have hρ₁ : 0 < ρ₁ := hρ₂.trans hρ
  have hphi : ρ₁ / (ρ₁ - (ρ₁ - ρ₂)) * (ρ₂ / (ρ₂ + (ρ₁ - ρ₂))) = 1 := by
    field_simp [hρ₁.ne', hρ₂.ne']; ring
  simpa only [sub_zero, mul_zero, Real.exp_zero, one_mul, hphi, max_self, one_pow, mul_one] using
    expDiffSum_max_tail_chernoff hdiff hindep hρ₁ hρ₂ hlaw₁ hlaw₂
      (sub_pos.2 hρ) (sub_lt_self ρ₁ hρ₂) m 0 a

end

end PaperLib.ProbabilityTheory
