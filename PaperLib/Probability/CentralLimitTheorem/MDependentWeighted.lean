module

public import PaperLib.Probability.CentralLimitTheorem.BillingsleyConvergence
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weighted Stationary $m$-Dependent Central Limit Theorem

This module proves the weighted central limit theorem for strictly stationary, centered,
square-integrable $m$-dependent sequences $\{Y_t\}_{t \in \mathbb{Z}}$ under triangular-array
weights $\{w_{n,t}\}$, generalizing Brockwell and Davis (1991, Theorem 6.4.2). Here $m \ge 1$ is
the block-separation threshold: finite index blocks $A, B \subseteq \mathbb{Z}$ with
$|a - b| \ge m$ for all $a \in A, b \in B$ are mutually independent ($m = 1$ corresponds to
mutual independence, and $m = 2$ corresponds to $1$-dependence). All results are proved under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.mDependentLongRunVar`, `ProbabilityTheory.mDependentLongRunVar_def`,
  `ProbabilityTheory.mDependentLongRunVar_one`,
  `ProbabilityTheory.mDependentLongRunVar_eq_add_sum_Icc`: long-run variance
  $\sigma^2 = \mathbb{E}[Y_0^2] + 2 \sum_{k=1}^{m-1} \mathbb{E}[Y_0 Y_k]$ and its equivalent
  inclusive-sum form.
* `ProbabilityTheory.integral_sq_sum_Icc_mDependent`,
  `ProbabilityTheory.tendsto_inv_mul_integral_sq_sum_Icc_mDependent`,
  `ProbabilityTheory.mDependentLongRunVar_nonneg`: exact block-sum variance identity, asymptotic
  block-variance convergence $M^{-1} \mathbb{E}[(\sum_{j=1}^M Y_j)^2] \to \sigma^2$, and
  nonnegativity $\sigma^2 \ge 0$.
* `ProbabilityTheory.integral_sq_weighted_sum_mDependent_le`: $L^2$ variance bound
  $\mathbb{E}[(\sum_{t \in s} w_t Y_t)^2] \le (2m - 1) \mathbb{E}[Y_0^2] \sum_{t \in s} w_t^2$.
* `ProbabilityTheory.tendstoInDistribution_weighted_sum_mDependent`: weighted triangular-array CLT
  via big-block/small-block decomposition, `LindebergFeller`, and
  `MeasureTheory.tendstoInDistribution_of_double_limit_l2`.
* `ProbabilityTheory.tendstoInDistribution_unweighted_sum_mDependent`,
  `ProbabilityTheory.tendstoInDistribution_unweighted_sum_range_mDependent`: unweighted
  Brockwell–Davis Theorem 6.4.2 specializations.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stationarity and $m$-Dependence Extraction Helpers -/

section Helpers

private lemma identDistrib_shift_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (t : ℤ) : IdentDistrib (Y t) (Y 0) P P where
  aemeasurable_fst := hmeas t
  aemeasurable_snd := hmeas 0
  map_eq := by
    have hpi₁ : AEMeasurable (fun ω (s : ℤ) ↦ Y (s + t) ω) P :=
      aemeasurable_pi_iff.mpr fun s ↦ hmeas (s + t)
    have hpi₂ : AEMeasurable (fun ω (s : ℤ) ↦ Y s ω) P := aemeasurable_pi_iff.mpr hmeas
    have hm : Measurable (fun f : ℤ → ℝ ↦ f 0) := measurable_pi_apply 0
    have heq₁ : ((fun f : ℤ → ℝ ↦ f 0) ∘ fun ω (s : ℤ) ↦ Y (s + t) ω) = Y t := by
      ext ω; simp
    have heq₂ : ((fun f : ℤ → ℝ ↦ f 0) ∘ fun ω (s : ℤ) ↦ Y s ω) = Y 0 := rfl
    rw [← heq₁, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hpi₁, hstat t,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hpi₂, heq₂]

private lemma identDistrib_pair_shift_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (t₁ t₂ k : ℤ) :
    IdentDistrib (fun ω ↦ (Y (t₁ + k) ω, Y (t₂ + k) ω))
      (fun ω ↦ (Y t₁ ω, Y t₂ ω)) P P where
  aemeasurable_fst := (hmeas (t₁ + k)).prodMk (hmeas (t₂ + k))
  aemeasurable_snd := (hmeas t₁).prodMk (hmeas t₂)
  map_eq := by
    have hpi₁ : AEMeasurable (fun ω (s : ℤ) ↦ Y (s + k) ω) P :=
      aemeasurable_pi_iff.mpr fun s ↦ hmeas (s + k)
    have hpi₂ : AEMeasurable (fun ω (s : ℤ) ↦ Y s ω) P := aemeasurable_pi_iff.mpr hmeas
    let proj : (ℤ → ℝ) → ℝ × ℝ := fun f ↦ (f t₁, f t₂)
    have hm : Measurable proj := (measurable_pi_apply t₁).prodMk (measurable_pi_apply t₂)
    change P.map (proj ∘ fun ω s ↦ Y (s + k) ω) = P.map (proj ∘ fun ω s ↦ Y s ω)
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hpi₁, hstat k,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hpi₂]

private lemma memLp_two_of_stat_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmem : MemLp (Y 0) 2 P) (t : ℤ) : MemLp (Y t) 2 P :=
  (identDistrib_shift_int hmeas hstat t).symm.memLp_snd hmem

private lemma integral_eq_zero_of_stat_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (t : ℤ) : ∫ ω, Y t ω ∂P = 0 :=
  (identDistrib_shift_int hmeas hstat t).integral_eq.trans hmean

private lemma integral_sq_eq_of_stat_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (t : ℤ) : ∫ ω, Y t ω ^ 2 ∂P = ∫ ω, Y 0 ω ^ 2 ∂P :=
  ((identDistrib_shift_int hmeas hstat t).comp (u := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).measurable).integral_eq

private lemma integral_mul_eq_natAbs_of_stat_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (t₁ t₂ : ℤ) :
    ∫ ω, Y t₁ ω * Y t₂ ω ∂P = ∫ ω, Y 0 ω * Y ((t₁ - t₂).natAbs : ℤ) ω ∂P := by
  rcases le_total t₁ t₂ with hle | hle
  · have hnat : ((t₁ - t₂).natAbs : ℤ) = t₂ - t₁ := by omega
    have hid := (identDistrib_pair_shift_int hmeas hstat 0 (t₂ - t₁) t₁).comp
      (u := fun p : ℝ × ℝ ↦ p.1 * p.2) (continuous_fst.mul continuous_snd).measurable
    simpa only [Function.comp_def, zero_add, sub_add_cancel, hnat] using hid.integral_eq
  · have hnat : ((t₁ - t₂).natAbs : ℤ) = t₁ - t₂ := by omega
    have hid := (identDistrib_pair_shift_int hmeas hstat 0 (t₁ - t₂) t₂).comp
      (u := fun p : ℝ × ℝ ↦ p.1 * p.2) (continuous_fst.mul continuous_snd).measurable
    have hcomm : ∫ ω, Y t₁ ω * Y t₂ ω ∂P = ∫ ω, Y t₂ ω * Y t₁ ω ∂P := by
      simp_rw [mul_comm]
    rw [hcomm]
    simpa only [Function.comp_def, zero_add, sub_add_cancel, hnat] using hid.integral_eq

private lemma integral_mul_eq_zero_of_mDependent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} {m : ℕ}
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0)
    {t₁ t₂ : ℤ} (hdist : m ≤ (t₁ - t₂).natAbs) :
    ∫ ω, Y t₁ ω * Y t₂ ω ∂P = 0 := by
  have hsep : ∀ a ∈ ({t₁} : Finset ℤ), ∀ b ∈ ({t₂} : Finset ℤ), m ≤ (a - b).natAbs := by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha hb
    exact hdist
  have hind : IndepFun (Y t₁) (Y t₂) P :=
    (hmdep {t₁} {t₂} hsep).comp
      (measurable_pi_apply (⟨t₁, Finset.mem_singleton_self t₁⟩ : ({t₁} : Finset ℤ)))
      (measurable_pi_apply (⟨t₂, Finset.mem_singleton_self t₂⟩ : ({t₂} : Finset ℤ)))
  rw [hind.integral_fun_mul_eq_mul_integral
    (memLp_two_of_stat_int hmeas hstat hmem t₁).aestronglyMeasurable
    (memLp_two_of_stat_int hmeas hstat hmem t₂).aestronglyMeasurable,
    integral_eq_zero_of_stat_int hmeas hstat hmean t₁,
    integral_eq_zero_of_stat_int hmeas hstat hmean t₂, mul_zero]

private lemma abs_integral_mul_le_integral_sq_of_stat_int {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmem : MemLp (Y 0) 2 P) (t₁ t₂ : ℤ) :
    |∫ ω, Y t₁ ω * Y t₂ ω ∂P| ≤ ∫ ω, Y 0 ω ^ 2 ∂P := by
  have hm₁ := memLp_two_of_stat_int hmeas hstat hmem t₁
  have hm₂ := memLp_two_of_stat_int hmeas hstat hmem t₂
  have hint_prod : Integrable (fun ω ↦ Y t₁ ω * Y t₂ ω) P := hm₁.integrable_mul hm₂
  have hint_avg : Integrable (fun ω ↦ (Y t₁ ω ^ 2 + Y t₂ ω ^ 2) / 2) P :=
    (hm₁.integrable_sq.add hm₂.integrable_sq).div_const 2
  have h1 : |∫ ω, Y t₁ ω * Y t₂ ω ∂P| ≤ ∫ ω, |Y t₁ ω * Y t₂ ω| ∂P := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ Y t₁ ω * Y t₂ ω)
  have h2 : ∫ ω, |Y t₁ ω * Y t₂ ω| ∂P ≤ ∫ ω, (Y t₁ ω ^ 2 + Y t₂ ω ^ 2) / 2 ∂P := by
    refine integral_mono hint_prod.norm hint_avg fun ω ↦ ?_
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Y t₁ ω + Y t₂ ω)],
      by nlinarith [sq_nonneg (Y t₁ ω - Y t₂ ω)]⟩
  have h3 : ∫ ω, (Y t₁ ω ^ 2 + Y t₂ ω ^ 2) / 2 ∂P = ∫ ω, Y 0 ω ^ 2 ∂P := by
    rw [integral_div, integral_add hm₁.integrable_sq hm₂.integrable_sq,
      integral_sq_eq_of_stat_int hmeas hstat t₁,
      integral_sq_eq_of_stat_int hmeas hstat t₂]
    ring
  exact (h1.trans h2).trans_eq h3

private lemma memLp_two_finset_sum_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmem : MemLp (Y 0) 2 P) (w : ℤ → ℝ) (s : Finset ℤ) :
    MemLp (fun ω ↦ ∑ t ∈ s, w t * Y t ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have heq : (fun ω ↦ ∑ t ∈ insert a u, w t * Y t ω) =
        fun ω ↦ w a * Y a ω + ∑ t ∈ u, w t * Y t ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact ((memLp_two_of_stat_int hmeas hstat hmem a).const_mul (w a)).add ih

private lemma integral_sq_weighted_sum_expand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmem : MemLp (Y 0) 2 P) (w : ℤ → ℝ) (s : Finset ℤ) :
    ∫ ω, (∑ t ∈ s, w t * Y t ω) ^ 2 ∂P =
      ∑ t₁ ∈ s, ∑ t₂ ∈ s, (w t₁ * w t₂) * ∫ ω, Y t₁ ω * Y t₂ ω ∂P := by
  have hint (t₁ t₂ : ℤ) : Integrable (fun ω ↦ (w t₁ * w t₂) * (Y t₁ ω * Y t₂ ω)) P :=
    ((memLp_two_of_stat_int hmeas hstat hmem t₁).integrable_mul
      (memLp_two_of_stat_int hmeas hstat hmem t₂)).const_mul _
  have hsq : (fun ω ↦ (∑ t ∈ s, w t * Y t ω) ^ 2) =
      fun ω ↦ ∑ t₁ ∈ s, ∑ t₂ ∈ s, (w t₁ * w t₂) * (Y t₁ ω * Y t₂ ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    ring
  have hint₁ (t₁ : ℤ) : Integrable (fun ω ↦ ∑ t₂ ∈ s, (w t₁ * w t₂) * (Y t₁ ω * Y t₂ ω)) P :=
    integrable_finsetSum s fun t₂ _ ↦ hint t₁ t₂
  rw [hsq, integral_finsetSum s fun t₁ _ ↦ hint₁ t₁]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [integral_finsetSum s fun t₂ _ ↦ hint t₁ t₂]
  exact Finset.sum_congr rfl fun t₂ _ ↦ integral_const_mul _ _

private lemma tendsto_finset_sum_real {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    {f : κ → ι → ℝ} {a : κ → ℝ} (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (a k))) :
    Tendsto (fun i ↦ ∑ k ∈ s, f k i) l (𝓝 (∑ k ∈ s, a k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ### 2. Long-Run Variance, Block-Sum Asymptotics, and Variance Bounds -/

section LongRunVarAndBounds

/-- The long-run variance of a stationary $m$-dependent real sequence `Y : ℤ → Ω → ℝ` with
block-separation threshold `m : ℕ`:
`mDependentLongRunVar P Y m =`
`(∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ k ∈ Finset.Ico 1 m, ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P`. -/
@[expose] noncomputable def mDependentLongRunVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℤ → Ω → ℝ) (m : ℕ) : ℝ :=
  (∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ k ∈ Finset.Ico 1 m, ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P

/-- Definitional unfolding of `ProbabilityTheory.mDependentLongRunVar`. -/
theorem mDependentLongRunVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ)
    (m : ℕ) :
    mDependentLongRunVar P Y m =
      (∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ k ∈ Finset.Ico 1 m, ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P := rfl

/-- For `m = 1` (mutually independent sequence), `mDependentLongRunVar P Y 1` reduces to the
marginal second moment `∫ ω, Y 0 ω ^ 2 ∂P`. -/
@[simp]
theorem mDependentLongRunVar_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℤ → Ω → ℝ) :
    mDependentLongRunVar P Y 1 = ∫ ω, Y 0 ω ^ 2 ∂P := by
  simp [mDependentLongRunVar]

/-- For `1 ≤ m`, `mDependentLongRunVar P Y m` equals the inclusive-lag sum
`∫ ω, Y 0 ω ^ 2 ∂P + 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P`, since
`∫ ω, Y 0 ω * Y (m : ℤ) ω ∂P = 0` by $m$-dependence. -/
theorem mDependentLongRunVar_eq_add_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) :
    mDependentLongRunVar P Y m =
      (∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P := by
  have hlag_m : ∫ ω, Y 0 ω * Y (m : ℤ) ω ∂P = 0 :=
    integral_mul_eq_zero_of_mDependent hmeas hstat hmdep hmem hmean
      (by simp)
  rw [mDependentLongRunVar_def, ← Finset.insert_right_Ico hm,
    Finset.sum_insert Finset.right_notMem_Ico, hlag_m, zero_add]

private lemma sum_range_upper_tri (M : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, if a < b then f (b - a) else 0) =
      ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM0 : (∑ b ∈ Finset.range (M + 1), if M < b then f (b - M) else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
    rw [hM0, add_zero]
    have hsplit :
        (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M + 1), if a < b then f (b - a) else 0) =
          (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, if a < b then f (b - a) else 0) +
            ∑ a ∈ Finset.range M, f (M - a) := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ha) h
    have hlast : ∑ a ∈ Finset.range M, f (M - a) = ∑ k ∈ Finset.Ico 1 (M + 1), f k := by
      refine Finset.sum_bij (fun a _ ↦ M - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at ha; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_range] at ha₁ ha₂; omega
      · rw [Finset.mem_Ico] at hk; exact ⟨M - k, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hsplit, ih, hlast]
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hMpos),
        Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hMpos)]
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
      rw [← add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hcast : ((M + 1 - k : ℕ) : ℝ) = ((M - k : ℕ) : ℝ) + 1 := by
        rw [show M + 1 - k = (M - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hcast, add_mul, one_mul]

/-- **Exact finite-block variance identity** for a stationary $m$-dependent centered sequence:
for every `M : ℕ`,
`∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) M, Y t ω) ^ 2 ∂P =`
`(M : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ k ∈ Finset.Ico 1 m, ((M - k : ℕ) : ℝ) *`
`∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P`. -/
theorem integral_sq_sum_Icc_mDependent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} {m : ℕ}
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) (M : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), Y t ω) ^ 2 ∂P =
      (M : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂P) +
        2 * ∑ k ∈ Finset.Ico 1 m, ((M - k : ℕ) : ℝ) * ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P := by
  let γ : ℕ → ℝ := fun k ↦ ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P
  have hγ0 : γ 0 = ∫ ω, Y 0 ω ^ 2 ∂P := by simp [γ, sq]
  have hγ_zero : ∀ k, m ≤ k → γ k = 0 := fun k hk ↦
    integral_mul_eq_zero_of_mDependent hmeas hstat hmdep hmem hmean (by simpa using hk)
  have hexp := integral_sq_weighted_sum_expand hmeas hstat hmem (fun _ ↦ 1)
    (Finset.Icc (1 : ℤ) (M : ℤ))
  simp only [one_mul] at hexp
  rw [hexp]
  have hbij : (∑ t₁ ∈ Finset.Icc (1 : ℤ) (M : ℤ), ∑ t₂ ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        ∫ ω, Y t₁ ω * Y t₂ ω ∂P) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, γ ((a : ℤ) - (b : ℤ)).natAbs := by
    refine Finset.sum_bij (fun t _ ↦ (t - 1).toNat) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
      (fun a ha ↦ ?_) (fun t₁ ht₁ ↦ ?_)
    · rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · rw [Finset.mem_range] at ha
      exact ⟨(a : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · refine Finset.sum_bij (fun t _ ↦ (t - 1).toNat) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
        (fun b hb ↦ ?_) (fun t₂ ht₂ ↦ ?_)
      · rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · rw [Finset.mem_range] at hb
        exact ⟨(b : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [integral_mul_eq_natAbs_of_stat_int hmeas hstat]
        rw [Finset.mem_Icc] at ht₁ ht₂
        have heq : (t₁ - t₂).natAbs = (((t₁ - 1).toNat : ℤ) - ((t₂ - 1).toNat : ℤ)).natAbs := by
          omega
        simp only [γ, heq]
  rw [hbij]
  have hsplit_inner : ∀ a ∈ Finset.range M,
      (∑ b ∈ Finset.range M, γ ((a : ℤ) - (b : ℤ)).natAbs) =
        γ 0 + (∑ b ∈ Finset.range M, if a < b then γ (b - a) else 0) +
          ∑ b ∈ Finset.range M, if b < a then γ (a - b) else 0 := by
    intro a ha
    have hdecom : ∀ b ∈ Finset.range M,
        γ ((a : ℤ) - (b : ℤ)).natAbs = (if b = a then γ 0 else 0) +
          (if a < b then γ (b - a) else 0) + (if b < a then γ (a - b) else 0) := by
      intro b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hne : b ≠ a := hlt.ne'
        have hnl : ¬ b < a := not_lt.mpr hlt.le
        have hdist : ((a : ℤ) - (b : ℤ)).natAbs = b - a := by omega
        simp [hlt, hne, hnl, hdist]
      · simp
      · have hne : b ≠ a := hgt.ne
        have hnl : ¬ a < b := not_lt.mpr hgt.le
        have hdist : ((a : ℤ) - (b : ℤ)).natAbs = a - b := by omega
        simp [hgt, hne, hnl, hdist]
    rw [Finset.sum_congr rfl hdecom, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range M) a (fun _ ↦ γ 0),
      ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hγ0]
  have hlow : (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, if b < a then γ (a - b) else 0) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, if a < b then γ (b - a) else 0 :=
    Finset.sum_comm
  rw [hlow, sum_range_upper_tri M γ]
  have hcut : ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * γ k =
      ∑ k ∈ Finset.Ico 1 m, ((M - k : ℕ) : ℝ) * γ k := by
    have hs₁ : Finset.Ico 1 M ⊆ Finset.Ico 1 (max m M) :=
      Finset.Ico_subset_Ico_right (le_max_right m M)
    have hs₂ : Finset.Ico 1 m ⊆ Finset.Ico 1 (max m M) :=
      Finset.Ico_subset_Ico_right (le_max_left m M)
    rw [Finset.sum_subset hs₁ (fun k hk hnk ↦ by
        rw [Finset.mem_Ico] at hk hnk
        have hmk : M ≤ k := by omega
        simp [Nat.sub_eq_zero_of_le hmk]),
      Finset.sum_subset hs₂ (fun k hk hnk ↦ by
        rw [Finset.mem_Ico] at hk hnk
        have hmk : m ≤ k := by omega
        simp [hγ_zero k hmk])]
  rw [hcut]; ring

/-- **Asymptotic normalized block variance**: as the block length `M → ∞`,
`M⁻¹ * ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) M, Y t ω) ^ 2 ∂P → mDependentLongRunVar P Y m`. -/
theorem tendsto_inv_mul_integral_sq_sum_Icc_mDependent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) :
    Tendsto (fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), Y t ω) ^ 2 ∂P)
      atTop (𝓝 (mDependentLongRunVar P Y m)) := by
  have hlim : Tendsto (fun M : ℕ ↦ (∫ ω, Y 0 ω ^ 2 ∂P) +
      2 * ∑ k ∈ Finset.Ico 1 m, (1 - (k : ℝ) / (M : ℝ)) * ∫ ω, Y 0 ω * Y (k : ℤ) ω ∂P)
      atTop (𝓝 (mDependentLongRunVar P Y m)) := by
    rw [mDependentLongRunVar_def]
    refine tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_finset_sum_real (Finset.Ico 1 m) fun k _ ↦ ?_))
    have hdiv : Tendsto (fun M : ℕ ↦ (1 - (k : ℝ) / (M : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using hdiv.mul tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop m] with M hMm
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (hm.trans hMm)
  rw [integral_sq_sum_Icc_mDependent hmeas hstat hmdep hmem hmean M, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hMpos.ne', one_mul, mul_left_comm,
    Finset.mul_sum (s := Finset.Ico 1 m) (a := (M : ℝ)⁻¹)]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hkM : k ≤ M := hk.2.le.trans hMm
  rw [← mul_assoc, Nat.cast_sub hkM]
  field_simp [hMpos.ne']

/-- **Nonnegativity of the $m$-dependent long-run variance**: for any stationary centered
$L^2$ $m$-dependent sequence (`1 ≤ m`), `0 ≤ mDependentLongRunVar P Y m`. -/
theorem mDependentLongRunVar_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) :
    0 ≤ mDependentLongRunVar P Y m :=
  ge_of_tendsto (tendsto_inv_mul_integral_sq_sum_Icc_mDependent hm hmeas hstat hmdep hmem hmean)
    (Eventually.of_forall fun _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **$L^2$ variance bound for weighted finite sums of a stationary $m$-dependent sequence**:
for any weights `w : ℤ → ℝ` and finite index set `s : Finset ℤ`,
`∫ ω, (∑ t ∈ s, w t * Y t ω) ^ 2 ∂P ≤ (2 * (m : ℝ) - 1) * (∫ ω, Y 0 ω ^ 2 ∂P) * ∑ t ∈ s, w t ^ 2`.
-/
theorem integral_sq_weighted_sum_mDependent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) (w : ℤ → ℝ) (s : Finset ℤ) :
    ∫ ω, (∑ t ∈ s, w t * Y t ω) ^ 2 ∂P ≤
      (2 * (m : ℝ) - 1) * (∫ ω, Y 0 ω ^ 2 ∂P) * ∑ t ∈ s, w t ^ 2 := by
  classical
  let C : ℝ := ∫ ω, Y 0 ω ^ 2 ∂P
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  let ind : ℤ → ℤ → ℝ := fun t₁ t₂ ↦ if (t₁ - t₂).natAbs < m then 1 else 0
  have hterm (t₁ t₂ : ℤ) :
      (w t₁ * w t₂) * ∫ ω, Y t₁ ω * Y t₂ ω ∂P ≤
        ind t₁ t₂ * (((w t₁ ^ 2 + w t₂ ^ 2) / 2) * C) := by
    by_cases hlt : (t₁ - t₂).natAbs < m
    · simp only [ind, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), one_mul]
      have hw : |w t₁ * w t₂| ≤ (w t₁ ^ 2 + w t₂ ^ 2) / 2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (w t₁ + w t₂)],
          by nlinarith [sq_nonneg (w t₁ - w t₂)]⟩
      have hcov : |∫ ω, Y t₁ ω * Y t₂ ω ∂P| ≤ C :=
        abs_integral_mul_le_integral_sq_of_stat_int hmeas hstat hmem t₁ t₂
      calc (w t₁ * w t₂) * ∫ ω, Y t₁ ω * Y t₂ ω ∂P
          ≤ |w t₁ * w t₂| * |∫ ω, Y t₁ ω * Y t₂ ω ∂P| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ ((w t₁ ^ 2 + w t₂ ^ 2) / 2) * C :=
            mul_le_mul hw hcov (abs_nonneg _) (by positivity)
    · have hge : m ≤ (t₁ - t₂).natAbs := not_lt.mp hlt
      simp only [ind, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), zero_mul]
      rw [integral_mul_eq_zero_of_mDependent hmeas hstat hmdep hmem hmean hge, mul_zero]
  have hdeg (t₀ : ℤ) : ∑ t ∈ s, ind t₀ t ≤ 2 * (m : ℝ) - 1 := by
    let F : Finset ℤ := s.filter fun t ↦ (t₀ - t).natAbs < m
    have hsum_F : ∑ t ∈ s, ind t₀ t = (F.card : ℝ) := by
      simp [ind, F, Finset.sum_boole]
    have hF_sub : F ⊆ Finset.Icc (t₀ - ((m : ℤ) - 1)) (t₀ + ((m : ℤ) - 1)) := fun t ht ↦ by
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_Icc]
      omega
    have hcard_Icc :
        (Finset.Icc (t₀ - ((m : ℤ) - 1)) (t₀ + ((m : ℤ) - 1))).card = 2 * m - 1 := by
      rw [Int.card_Icc]
      omega
    have hcard_le : F.card ≤ 2 * m - 1 := (Finset.card_le_card hF_sub).trans_eq hcard_Icc
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hsum_F, ← hcast]
    exact_mod_cast hcard_le
  have hind_symm (t₁ t₂ : ℤ) : ind t₁ t₂ = ind t₂ t₁ := by
    simp only [ind]
    rw [show (t₁ - t₂).natAbs = (t₂ - t₁).natAbs by rw [← Int.natAbs_neg, neg_sub]]
  rw [integral_sq_weighted_sum_expand hmeas hstat hmem w s]
  calc ∑ t₁ ∈ s, ∑ t₂ ∈ s, (w t₁ * w t₂) * ∫ ω, Y t₁ ω * Y t₂ ω ∂P
      ≤ ∑ t₁ ∈ s, ∑ t₂ ∈ s, ind t₁ t₂ * (((w t₁ ^ 2 + w t₂ ^ 2) / 2) * C) :=
        Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦ hterm t₁ t₂
    _ = (C / 2) * ((∑ t₁ ∈ s, w t₁ ^ 2 * ∑ t₂ ∈ s, ind t₁ t₂) +
          (∑ t₂ ∈ s, w t₂ ^ 2 * ∑ t₁ ∈ s, ind t₁ t₂)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := s) (t := s) (f := fun t₂ t₁ ↦ (C / 2) * (w t₂ ^ 2 * ind t₁ t₂)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t₂ _ ↦ by ring
    _ ≤ (C / 2) * ((2 * (m : ℝ) - 1) * (∑ t₁ ∈ s, w t₁ ^ 2) +
          (2 * (m : ℝ) - 1) * (∑ t₂ ∈ s, w t₂ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg hC (by norm_num))
        · rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun t₁ _ ↦ by
            rw [mul_comm (w t₁ ^ 2)]
            exact mul_le_mul_of_nonneg_right (hdeg t₁) (sq_nonneg _)
        · rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun t₂ _ ↦ by
            rw [mul_comm (w t₂ ^ 2)]
            exact mul_le_mul_of_nonneg_right (by simpa only [hind_symm] using hdeg t₂)
              (sq_nonneg _)
    _ = (2 * (m : ℝ) - 1) * C * ∑ t ∈ s, w t ^ 2 := by ring

end LongRunVarAndBounds

/-! ### 3. Weighted and Unweighted Stationary $m$-Dependent Central Limit Theorems -/

section WeightedMDependentCLT

private lemma iIndepFun_blockSum_mDependent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} {m : ℕ}
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (M : ℕ) :
    let L : ℕ := M + m
    let Z_block : ℕ → Ω → ℝ :=
      fun r ω ↦ ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ), Y ((r : ℤ) * (L : ℤ) + j) ω
    iIndepFun Z_block P ∧ ∀ r : ℕ, IdentDistrib (Z_block r) (Z_block 0) P P := by
  intro L Z_block
  let Y' : ℤ → Ω → ℝ := fun t ↦ (hmeas t).mk (Y t)
  have hY'_meas : ∀ t : ℤ, Measurable (Y' t) := fun t ↦ (hmeas t).measurable_mk
  have hall : ∀ᵐ ω ∂P, ∀ t : ℤ, Y t ω = Y' t ω :=
    ae_all_iff.mpr fun t ↦ (hmeas t).ae_eq_mk
  let Z' : ℕ → Ω → ℝ :=
    fun r ω ↦ ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ), Y' ((r : ℤ) * (L : ℤ) + j) ω
  have hZ'_meas : ∀ r : ℕ, Measurable (Z' r) := fun r ↦
    Finset.measurable_fun_sum _ fun j _ ↦ hY'_meas _
  have hZ_ae : ∀ r : ℕ, Z' r =ᵐ[P] Z_block r := fun r ↦
    hall.mono fun ω hω ↦ Finset.sum_congr rfl fun j _ ↦ (hω _).symm
  have hmdep' : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y' a.1 ω) (fun ω (b : B) ↦ Y' b.1 ω) P := fun A B hsep ↦
    (hmdep A B hsep).congr
      (hall.mono fun ω hω ↦ funext fun a ↦ hω a.1)
      (hall.mono fun ω hω ↦ funext fun b ↦ hω b.1)
  have hindZ' : iIndepFun Z' P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert r₀ T hr₀ ih =>
      let I_M : Finset ℤ := Finset.Icc (1 : ℤ) (M : ℤ)
      let A : Finset ℤ := I_M.image (fun j ↦ (r₀ : ℤ) * (L : ℤ) + j)
      let B : Finset ℤ := T.biUnion fun r ↦ I_M.image (fun j ↦ (r : ℤ) * (L : ℤ) + j)
      have hsep : ∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_biUnion.mp hb with ⟨r, hrT, hb'⟩
        rcases Finset.mem_image.mp hb' with ⟨j₂, hj₂, rfl⟩
        rw [Finset.mem_Icc] at hj₁ hj₂
        have hne : r ≠ r₀ := fun h ↦ hr₀ (h ▸ hrT)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (r : ℤ) * (L : ℤ) + (L : ℤ) ≤ (r₀ : ℤ) * (L : ℤ) := by
            have hr1 : (r : ℤ) + 1 ≤ (r₀ : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            have hL0 : (0 : ℤ) ≤ (L : ℤ) := by exact_mod_cast Nat.zero_le L
            nlinarith
          have hLdef : (L : ℤ) = (M : ℤ) + (m : ℤ) := by exact_mod_cast rfl
          omega
        · have hle : (r₀ : ℤ) * (L : ℤ) + (L : ℤ) ≤ (r : ℤ) * (L : ℤ) := by
            have hr1 : (r₀ : ℤ) + 1 ≤ (r : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            have hL0 : (0 : ℤ) ≤ (L : ℤ) := by exact_mod_cast Nat.zero_le L
            nlinarith
          have hLdef : (L : ℤ) = (M : ℤ) + (m : ℤ) := by exact_mod_cast rfl
          omega
      let φA : (A → ℝ) → ℝ := fun z ↦
        ∑ j : I_M, z ⟨(r₀ : ℤ) * (L : ℤ) + j.1, Finset.mem_image_of_mem _ j.2⟩
      let φB : (B → ℝ) → (T → ℝ) := fun z t ↦
        ∑ j : I_M, z ⟨(t.1 : ℤ) * (L : ℤ) + j.1,
          Finset.mem_biUnion.mpr ⟨t.1, t.2, Finset.mem_image_of_mem _ j.2⟩⟩
      have hφA : Measurable φA :=
        Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply _
      have hφB : Measurable φB :=
        measurable_pi_iff.mpr fun t ↦ Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply _
      have hind_pair : IndepFun (Z' r₀) (fun ω (t : T) ↦ Z' t.1 ω) P := by
        refine ((hmdep' A B hsep).comp hφA hφB).congr
          (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
        · simp only [Function.comp_apply, φA, Z']
          exact Finset.sum_attach I_M (fun j ↦ Y' ((r₀ : ℤ) * (L : ℤ) + j) ω)
        · ext t
          simp only [Function.comp_apply, φB, Z']
          exact Finset.sum_attach I_M (fun j ↦ Y' ((t.1 : ℤ) * (L : ℤ) + j) ω)
      have hpre : (fun ω (t : T) ↦ Z' t.1 ω) ⁻¹' (Set.univ.pi fun t : T ↦ sets t.1) =
          ⋂ r ∈ T, Z' r ⁻¹' sets r := by ext ω; simp
      have hinter : (⋂ r ∈ insert r₀ T, Z' r ⁻¹' sets r) =
          Z' r₀ ⁻¹' sets r₀ ∩ ⋂ r ∈ T, Z' r ⁻¹' sets r := by ext ω; simp
      rw [hinter, Finset.prod_insert hr₀, ← hpre,
        hind_pair.measure_inter_preimage_eq_mul _ _ (hsets r₀ (Finset.mem_insert_self r₀ T))
          (MeasurableSet.univ_pi fun t ↦ hsets t.1 (Finset.mem_insert_of_mem t.2)),
        hpre, ih fun r hr ↦ hsets r (Finset.mem_insert_of_mem hr)]
  refine ⟨hindZ'.congr hZ_ae, fun r ↦ ?_⟩
  have hZ_meas : ∀ s : ℕ, AEMeasurable (Z_block s) P := fun s ↦
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hmeas _
  refine ⟨hZ_meas r, hZ_meas 0, ?_⟩
  let Φ : (ℤ → ℝ) → ℝ := fun f ↦ ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ), f j
  have hΦ : Measurable Φ := Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j
  have hpi₁ : AEMeasurable (fun ω (t : ℤ) ↦ Y (t + (r : ℤ) * (L : ℤ)) ω) P :=
    aemeasurable_pi_iff.mpr fun t ↦ hmeas _
  have hpi₂ : AEMeasurable (fun ω (t : ℤ) ↦ Y t ω) P := aemeasurable_pi_iff.mpr hmeas
  have heq₁ : (Φ ∘ fun ω (t : ℤ) ↦ Y (t + (r : ℤ) * (L : ℤ)) ω) = Z_block r := by
    ext ω; simp only [Function.comp_apply, Φ, Z_block, add_comm]
  have heq₂ : (Φ ∘ fun ω (t : ℤ) ↦ Y t ω) = Z_block 0 := by
    ext ω; simp [Φ, Z_block]
  rw [← heq₁, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hpi₁,
    hstat ((r : ℤ) * (L : ℤ)), AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hpi₂, heq₂]

private lemma sum_Ico_add_one_sub (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ s ∈ Finset.Ico a b, (g (s + 1) - g s) = g b - g a := by
  have hbij : ∑ s ∈ Finset.Ico a b, (g (s + 1) - g s) =
      ∑ j ∈ Finset.range (b - a).toNat, (g (a + ((j + 1 : ℕ) : ℤ)) - g (a + (j : ℤ))) := by
    refine Finset.sum_bij (fun s _ ↦ (s - a).toNat) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hs₁ hs₂; omega
    · rw [Finset.mem_range] at hj
      exact ⟨a + (j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hs
      congr 2 <;> omega
  rw [hbij, Finset.sum_range_sub (fun j ↦ g (a + (j : ℤ))) (b - a).toNat]
  congr 1
  · congr 1; omega
  · simp

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma two_mul_le_inv_mul_sq_add_mul_sq {η a b : ℝ} (hη : 0 < η) :
    2 * a * b ≤ η⁻¹ * a ^ 2 + η * b ^ 2 := by
  have h : η * (2 * a * b) ≤ a ^ 2 + η ^ 2 * b ^ 2 := by nlinarith [sq_nonneg (a - η * b)]
  refine le_of_mul_le_mul_left ?_ hη
  calc η * (2 * a * b) ≤ a ^ 2 + η ^ 2 * b ^ 2 := h
    _ = η * (η⁻¹ * a ^ 2 + η * b ^ 2) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]; ring

private lemma pairwise_disjoint_cycle_Icc (L K : ℕ) :
    Set.Pairwise (Finset.range K : Set ℕ) fun r₁ r₂ ↦
      Disjoint (Finset.Icc ((r₁ : ℤ) * L + 1) (((r₁ : ℤ) + 1) * L))
        (Finset.Icc ((r₂ : ℤ) * L + 1) (((r₂ : ℤ) + 1) * L)) := by
  intro r₁ _ r₂ _ hne
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [Finset.mem_Icc] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((r₁ : ℤ) + 1) * (L : ℤ) ≤ (r₂ : ℤ) * (L : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by omega)
    omega
  · have hle : ((r₂ : ℤ) + 1) * (L : ℤ) ≤ (r₁ : ℤ) * (L : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by omega)
    omega

private lemma pairwise_disjoint_cycle_Ico (L K : ℕ) :
    Set.Pairwise (Finset.range K : Set ℕ) fun r₁ r₂ ↦
      Disjoint (Finset.Ico ((r₁ : ℤ) * L + 1) (((r₁ : ℤ) + 1) * L))
        (Finset.Ico ((r₂ : ℤ) * L + 1) (((r₂ : ℤ) + 1) * L)) := by
  intro _ hr₁ _ hr₂ hne
  exact (pairwise_disjoint_cycle_Icc L K hr₁ hr₂ hne).mono
    Finset.Ico_subset_Icc_self Finset.Ico_subset_Icc_self

private lemma biUnion_cycle_Ico_subset {L K N : ℕ} (hKL : K * L ≤ N) :
    (Finset.range K).biUnion (fun r ↦ Finset.Ico ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L)) ⊆
      Finset.Ico (1 : ℤ) (N : ℤ) := by
  intro t ht
  rcases Finset.mem_biUnion.mp ht with ⟨r, hr, htr⟩
  rw [Finset.mem_range] at hr; rw [Finset.mem_Ico] at htr ⊢
  have h1 : (0 : ℤ) ≤ (r : ℤ) * (L : ℤ) := by positivity
  have h2 : ((r : ℤ) + 1) * (L : ℤ) ≤ (N : ℤ) :=
    by exact_mod_cast (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr)).trans hKL
  omega

private lemma abs_sub_anchor_le_sum_diff (w : ℤ → ℝ) (a : ℤ) (L : ℕ) {t : ℤ}
    (ht : t ∈ Finset.Icc (a + 1) (a + L)) :
    |w t - w (a + 1)| ≤ ∑ s ∈ Finset.Ico (a + 1) (a + L), |w (s + 1) - w s| := by
  rw [Finset.mem_Icc] at ht
  rw [← sum_Ico_add_one_sub w ht.1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs ↦ ?_) fun _ _ _ ↦ abs_nonneg _)
  rw [Finset.mem_Ico] at hs; exact Finset.mem_Ico.mpr ⟨hs.1, hs.2.trans_le ht.2⟩

private lemma sq_sub_anchor_le_mul_sum_diff_sq (w : ℤ → ℝ) (a : ℤ) (L : ℕ) {t : ℤ}
    (ht : t ∈ Finset.Icc (a + 1) (a + L)) :
    (w t - w (a + 1)) ^ 2 ≤
      (L : ℝ) * ∑ s ∈ Finset.Ico (a + 1) (a + L), (w (s + 1) - w s) ^ 2 := by
  have hsq1 : (w t - w (a + 1)) ^ 2 ≤
      (∑ s ∈ Finset.Ico (a + 1) (a + L), |w (s + 1) - w s|) ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_sub_anchor_le_sum_diff w a L ht) 2
  have hsq2 := sq_sum_le_card_mul_sum_sq_real
    (Finset.Ico (a + 1) (a + L)) (fun s ↦ |w (s + 1) - w s|)
  simp_rw [sq_abs] at hsq2
  have hcard : ((Finset.Ico (a + 1) (a + L)).card : ℝ) ≤ L := by
    rw [Int.card_Ico]; exact_mod_cast (by omega : (a + L - (a + 1)).toNat ≤ L)
  exact hsq1.trans (hsq2.trans (mul_le_mul_of_nonneg_right hcard
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

private lemma abs_sum_sub_card_mul_anchor_le (w : ℤ → ℝ) {L K N d : ℕ} (hL : 1 ≤ L)
    (hKL : K * L ≤ N) (I : ℕ → Finset ℤ)
    (hI : ∀ r < K, I r ⊆ Finset.Icc ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L) ∧ (I r).card = d)
    {η : ℝ} (hη : 0 < η) :
    |∑ r ∈ Finset.range K, ∑ t ∈ I r, w t ^ 2 -
        (d : ℝ) * ∑ r ∈ Finset.range K, w ((r : ℤ) * L + 1) ^ 2| ≤
      η * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), w t ^ 2 +
        (L : ℝ) ^ 2 * (η⁻¹ + 1) * ∑ s ∈ Finset.Ico (1 : ℤ) (N : ℤ), (w (s + 1) - w s) ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let C : ℕ → Finset ℤ := fun r ↦ Finset.Icc ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L)
  let J : ℕ → Finset ℤ := fun r ↦ Finset.Ico ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L)
  let Δ : ℕ → ℝ := fun r ↦ ∑ s ∈ J r, |w (s + 1) - w s|
  have hC_card (r : ℕ) : (C r).card = L := by
    dsimp only [C]; rw [Int.card_Icc]
    have : ((r : ℤ) + 1) * (L : ℤ) = (r : ℤ) * (L : ℤ) + (L : ℤ) := by ring
    omega
  have hJ_card (r : ℕ) : (J r).card ≤ L := by
    dsimp only [J]; rw [Int.card_Ico]
    have : ((r : ℤ) + 1) * (L : ℤ) = (r : ℤ) * (L : ℤ) + (L : ℤ) := by ring
    omega
  have hdL : d ≤ L := ((hI 0 hK).2 ▸ Finset.card_le_card (hI 0 hK).1).trans_eq (hC_card 0)
  have hΔ_sq (r : ℕ) : Δ r ^ 2 ≤ (L : ℝ) * ∑ s ∈ J r, (w (s + 1) - w s) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq_real (J r) (fun s ↦ |w (s + 1) - w s|)
    simp_rw [sq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_card r)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hterm (r : ℕ) (hr : r < K) :
      |∑ t ∈ I r, w t ^ 2 - (d : ℝ) * w ((r : ℤ) * L + 1) ^ 2| ≤
        η * ∑ t ∈ C r, w t ^ 2 + (L : ℝ) * (η⁻¹ + 1) * Δ r ^ 2 := by
    have hIsub : I r ⊆ C r := (hI r hr).1
    have hIcard : (I r).card = d := (hI r hr).2
    have hsub_eq : ∑ t ∈ I r, w t ^ 2 - (d : ℝ) * w ((r : ℤ) * L + 1) ^ 2 =
        ∑ t ∈ I r, (w t ^ 2 - w ((r : ℤ) * L + 1) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hIcard, nsmul_eq_mul]
    have hpt (t : ℤ) (ht : t ∈ I r) :
        |w t ^ 2 - w ((r : ℤ) * L + 1) ^ 2| ≤ η * w t ^ 2 + (η⁻¹ + 1) * Δ r ^ 2 := by
      have htC' : t ∈ Finset.Icc ((r : ℤ) * L + 1) ((r : ℤ) * L + (L : ℤ)) := by
        have htC := Finset.mem_Icc.mp (hIsub ht)
        rw [show ((r : ℤ) + 1) * (L : ℤ) = (r : ℤ) * (L : ℤ) + (L : ℤ) by ring] at htC
        exact Finset.mem_Icc.mpr htC
      have hdiff_le : |w t - w ((r : ℤ) * L + 1)| ≤ Δ r := by
        have h := abs_sub_anchor_le_sum_diff w ((r : ℤ) * L) L htC'
        rwa [show ((r : ℤ) * L + (L : ℤ)) = ((r : ℤ) + 1) * L by ring] at h
      have hsum_le : |w t + w ((r : ℤ) * L + 1)| ≤ 2 * |w t| + Δ r := by
        rw [show w t + w ((r : ℤ) * L + 1) = 2 * w t - (w t - w ((r : ℤ) * L + 1)) by ring]
        calc |2 * w t - (w t - w ((r : ℤ) * L + 1))|
            ≤ |2 * w t| + |w t - w ((r : ℤ) * L + 1)| := abs_sub _ _
          _ ≤ 2 * |w t| + Δ r := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      have hΔ0 : 0 ≤ Δ r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hprod : |w t ^ 2 - w ((r : ℤ) * L + 1) ^ 2| ≤ Δ r * (2 * |w t| + Δ r) := by
        rw [show w t ^ 2 - w ((r : ℤ) * L + 1) ^ 2 =
            (w t - w ((r : ℤ) * L + 1)) * (w t + w ((r : ℤ) * L + 1)) by ring, abs_mul]
        exact mul_le_mul hdiff_le hsum_le (abs_nonneg _) hΔ0
      have h2 := two_mul_le_inv_mul_sq_add_mul_sq hη (a := Δ r) (b := |w t|)
      rw [sq_abs] at h2; linarith
    rw [hsub_eq]
    calc |∑ t ∈ I r, (w t ^ 2 - w ((r : ℤ) * L + 1) ^ 2)|
        ≤ ∑ t ∈ I r, |w t ^ 2 - w ((r : ℤ) * L + 1) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ I r, (η * w t ^ 2 + (η⁻¹ + 1) * Δ r ^ 2) := Finset.sum_le_sum hpt
      _ = η * ∑ t ∈ I r, w t ^ 2 + (d : ℝ) * ((η⁻¹ + 1) * Δ r ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hIcard, nsmul_eq_mul]
      _ ≤ η * ∑ t ∈ C r, w t ^ 2 + (L : ℝ) * (η⁻¹ + 1) * Δ r ^ 2 := by
          have hη1 : 0 ≤ η⁻¹ + 1 := add_nonneg (inv_nonneg.mpr hη.le) zero_le_one
          rw [← mul_assoc]; gcongr
  have hC_sub : (Finset.range K).biUnion C ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨r, hr, htr⟩
    rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at htr ⊢
    have h1 : (0 : ℤ) ≤ (r : ℤ) * (L : ℤ) := by positivity
    have h2 : ((r : ℤ) + 1) * (L : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr)).trans hKL
    omega
  have hsum_C : ∑ r ∈ Finset.range K, ∑ t ∈ C r, w t ^ 2 ≤
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), w t ^ 2 := by
    rw [← Finset.sum_biUnion (pairwise_disjoint_cycle_Icc L K)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hC_sub fun _ _ _ ↦ sq_nonneg _
  have hsum_J : ∑ r ∈ Finset.range K, Δ r ^ 2 ≤
      (L : ℝ) * ∑ s ∈ Finset.Ico (1 : ℤ) (N : ℤ), (w (s + 1) - w s) ^ 2 := by
    calc ∑ r ∈ Finset.range K, Δ r ^ 2
        ≤ (L : ℝ) * ∑ s ∈ (Finset.range K).biUnion J, (w (s + 1) - w s) ^ 2 := by
          rw [Finset.sum_biUnion (pairwise_disjoint_cycle_Ico L K), Finset.mul_sum]
          exact Finset.sum_le_sum fun r _ ↦ hΔ_sq r
      _ ≤ (L : ℝ) * ∑ s ∈ Finset.Ico (1 : ℤ) (N : ℤ), (w (s + 1) - w s) ^ 2 := by
          gcongr; exact biUnion_cycle_Ico_subset hKL
  have hrew : ∑ r ∈ Finset.range K, ∑ t ∈ I r, w t ^ 2 -
        (d : ℝ) * ∑ r ∈ Finset.range K, w ((r : ℤ) * L + 1) ^ 2 =
      ∑ r ∈ Finset.range K, (∑ t ∈ I r, w t ^ 2 - (d : ℝ) * w ((r : ℤ) * L + 1) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hrew]
  calc |∑ r ∈ Finset.range K, (∑ t ∈ I r, w t ^ 2 - (d : ℝ) * w ((r : ℤ) * L + 1) ^ 2)|
      ≤ ∑ r ∈ Finset.range K, |∑ t ∈ I r, w t ^ 2 - (d : ℝ) * w ((r : ℤ) * L + 1) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ η * (∑ r ∈ Finset.range K, ∑ t ∈ C r, w t ^ 2) +
          (L : ℝ) * (η⁻¹ + 1) * (∑ r ∈ Finset.range K, Δ r ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun r hr ↦ hterm r (Finset.mem_range.mp hr)
    _ ≤ η * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), w t ^ 2 +
          (L : ℝ) ^ 2 * (η⁻¹ + 1) * ∑ s ∈ Finset.Ico (1 : ℤ) (N : ℤ), (w (s + 1) - w s) ^ 2 := by
        have hη1 : 0 ≤ η⁻¹ + 1 := add_nonneg (inv_nonneg.mpr hη.le) zero_le_one
        calc η * (∑ r ∈ Finset.range K, ∑ t ∈ C r, w t ^ 2) +
              (L : ℝ) * (η⁻¹ + 1) * (∑ r ∈ Finset.range K, Δ r ^ 2)
            ≤ η * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), w t ^ 2 +
                (L : ℝ) * (η⁻¹ + 1) * ((L : ℝ) * ∑ s ∈ Finset.Ico (1 : ℤ) (N : ℤ),
                  (w (s + 1) - w s) ^ 2) := by gcongr
          _ = η * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), w t ^ 2 +
                (L : ℝ) ^ 2 * (η⁻¹ + 1) * ∑ s ∈ Finset.Ico (1 : ℤ) (N : ℤ),
                  (w (s + 1) - w s) ^ 2 := by ring

private lemma tendsto_sub_anchor_sq_zero {w : ℕ → ℤ → ℝ} {N : ℕ → ℕ} {κ : ℝ}
    (hw_sq : Tendsto (fun n ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t ^ 2) atTop (𝓝 κ))
    (hw_diff : Tendsto (fun n ↦ ∑ s ∈ Finset.Ico (1 : ℤ) (N n : ℤ), (w n (s + 1) - w n s) ^ 2)
      atTop (𝓝 0))
    {L d : ℕ} (hL : 1 ≤ L) (I : ℕ → Finset ℤ)
    (hI : ∀ r, I r ⊆ Finset.Icc ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L) ∧ (I r).card = d) :
    Tendsto (fun n ↦ ∑ r ∈ Finset.range (N n / L), ∑ t ∈ I r, w n t ^ 2 -
        (d : ℝ) * ∑ r ∈ Finset.range (N n / L), w n ((r : ℤ) * L + 1) ^ 2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hκ0 : 0 ≤ κ := ge_of_tendsto' hw_sq fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let η : ℝ := δ / (2 * (κ + 1))
  have hη : 0 < η := by positivity
  have hterm₁ : ∀ᶠ n in atTop,
      η * ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t ^ 2 < δ / 2 := by
    filter_upwards [(tendsto_order.mp hw_sq).2 (κ + 1) (by linarith)] with n hn
    have h1 : η * ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t ^ 2 < η * (κ + 1) :=
      mul_lt_mul_of_pos_left hn hη
    have h2 : η * (κ + 1) = δ / 2 := by dsimp [η]; field_simp [show κ + 1 ≠ 0 by linarith]
    linarith
  have hdiff_mul : Tendsto (fun n ↦
      (L : ℝ) ^ 2 * (η⁻¹ + 1) * ∑ s ∈ Finset.Ico (1 : ℤ) (N n : ℤ), (w n (s + 1) - w n s) ^ 2)
      atTop (𝓝 0) := by
    simpa using hw_diff.const_mul ((L : ℝ) ^ 2 * (η⁻¹ + 1))
  filter_upwards [hterm₁, (tendsto_order.mp hdiff_mul).2 (δ / 2) (by positivity)] with n hn₁ hn₂
  rw [Real.dist_eq, sub_zero]
  have hbd := abs_sum_sub_card_mul_anchor_le (w n) hL (Nat.div_mul_le_self (N n) L) I
    (fun r _ ↦ hI r) hη
  linarith

private lemma tendsto_tail_Icc_sq_zero {w : ℕ → ℤ → ℝ} {N : ℕ → ℕ}
    (hw_max : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), |w n t| ≤ ε)
    {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun n ↦ ∑ t ∈ Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ), w n t ^ 2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hε : 0 < √(δ / (2 * (L : ℝ))) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [hw_max _ hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hcard : (Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ)).card ≤ L := by
    rw [Int.card_Icc]
    have hlt : N n < (N n / L + 1) * L := by rw [mul_comm]; exact Nat.lt_mul_div_succ (N n) hL
    have hlt_z : (N n : ℤ) < ((N n / L : ℕ) : ℤ) * (L : ℤ) + (L : ℤ) := by
      have h1 : (N n : ℤ) < (((N n / L : ℕ) : ℤ) + 1) * (L : ℤ) := by exact_mod_cast hlt
      linarith
    omega
  have hsub : Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ) ⊆
      Finset.Icc (1 : ℤ) (N n : ℤ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    have h0 : (0 : ℤ) ≤ (N n / L : ℕ) * (L : ℤ) := by positivity
    omega
  have hsum_le :
      ∑ t ∈ Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ), w n t ^ 2 ≤
        (L : ℝ) * (δ / (2 * (L : ℝ))) := by
    calc ∑ t ∈ Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ), w n t ^ 2
        ≤ ∑ _ ∈ Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ), (δ / (2 * (L : ℝ))) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [← sq_abs, ← Real.sq_sqrt (by positivity : 0 ≤ δ / (2 * (L : ℝ)))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hn t (hsub ht)) 2
      _ = ((Finset.Icc ((N n / L : ℕ) * (L : ℤ) + 1) (N n : ℤ)).card : ℝ) *
            (δ / (2 * (L : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (δ / (2 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hhalf : (L : ℝ) * (δ / (2 * (L : ℝ))) = δ / 2 := by field_simp [hLpos.ne']
  linarith

private lemma sum_Icc_split_cycles (f : ℤ → ℝ) (N L : ℕ) (hL : 1 ≤ L) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), f t =
      (∑ r ∈ Finset.range (N / L),
          ∑ t ∈ Finset.Icc ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L), f t) +
        ∑ t ∈ Finset.Icc ((N / L : ℕ) * (L : ℤ) + 1) (N : ℤ), f t := by
  let C : ℕ → Finset ℤ := fun r ↦ Finset.Icc ((r : ℤ) * L + 1) (((r : ℤ) + 1) * L)
  let R : Finset ℤ := Finset.Icc ((N / L : ℕ) * (L : ℤ) + 1) (N : ℤ)
  have hpart : Finset.Icc (1 : ℤ) (N : ℤ) = (Finset.range (N / L)).biUnion C ∪ R := by
    ext t
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, C, R]
    constructor
    · rintro ⟨ht1, htN⟩
      by_cases ht_le : t ≤ ((N / L : ℕ) : ℤ) * L
      · refine Or.inl ⟨(t - 1).toNat / L, ?_, ?_, ?_⟩
        · have hlt : (t - 1).toNat < (N / L) * L := by omega
          exact (Nat.div_lt_iff_lt_mul hL).mpr hlt
        · have h1 : (((t - 1).toNat / L : ℕ) : ℤ) * L ≤ (t - 1).toNat := by
            exact_mod_cast Nat.div_mul_le_self (t - 1).toNat L
          omega
        · have hlt : (t - 1).toNat < ((t - 1).toNat / L + 1) * L := by
            rw [mul_comm]; exact Nat.lt_mul_div_succ (t - 1).toNat hL
          have h1 : ((t - 1).toNat : ℤ) < (((t - 1).toNat / L : ℕ) : ℤ) * (L : ℤ) + (L : ℤ) := by
            have h' : ((t - 1).toNat : ℤ) < ((((t - 1).toNat / L : ℕ) : ℤ) + 1) * (L : ℤ) := by
              exact_mod_cast hlt
            linarith
          have h2 : ((((t - 1).toNat / L : ℕ) : ℤ) + 1) * (L : ℤ) =
              (((t - 1).toNat / L : ℕ) : ℤ) * (L : ℤ) + (L : ℤ) := by ring
          omega
      · exact Or.inr ⟨by omega, htN⟩
    · rintro (⟨r, hr, ht1, ht2⟩ | ⟨ht1, htN⟩)
      · have h0 : (0 : ℤ) ≤ (r : ℤ) * L := by positivity
        have hKL : ((r : ℤ) + 1) * L ≤ (N : ℤ) := by
          exact_mod_cast (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr)).trans
            (Nat.div_mul_le_self N L)
        omega
      · have h0 : (0 : ℤ) ≤ ((N / L : ℕ) : ℤ) * L := by positivity
        omega
  have hdisj : Disjoint ((Finset.range (N / L)).biUnion C) R := by
    rw [Finset.disjoint_left]
    intro t htU htR
    rcases Finset.mem_biUnion.mp htU with ⟨r, hr, htr⟩
    rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at htr htR
    have h1 : ((r : ℤ) + 1) * L ≤ ((N / L : ℕ) : ℤ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hr) (by omega)
    omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_biUnion (pairwise_disjoint_cycle_Icc L (N / L))]

private lemma tendsto_gaussianReal_zero_of_tendsto {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {v : ℕ → ℝ≥0} {v₀ : ℝ≥0}
    (hv : Tendsto (fun M ↦ (v M : ℝ)) atTop (𝓝 (v₀ : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v₀) P') :
    TendstoInDistribution (fun _ ↦ (id : ℝ → ℝ)) atTop Z
      (fun M ↦ gaussianReal 0 (v M)) P' := by
  refine TendstoInDistribution.of_tendsto_charFun (fun _ ↦ measurable_id.aemeasurable)
    hZ.aemeasurable fun t ↦ ?_
  simp_rw [Measure.map_id, hZ.map_eq, charFun_gaussianReal]
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp (↑t * ↑(0 : ℝ) * Complex.I - (x : ℂ) * ↑t ^ 2 / 2)) := by fun_prop
  exact (hcont.tendsto (v₀ : ℝ)).comp hv

/-- **Weighted stationary $m$-dependent central limit theorem**:
let `Y : ℤ → Ω → ℝ` be a strictly stationary, centered (`∫ ω, Y 0 ω ∂P = 0`), square-integrable
(`MemLp (Y 0) 2 P`) $m$-dependent sequence (`1 ≤ m`) on a probability space `(Ω, P)`, with
long-run variance `σ² = mDependentLongRunVar P Y m`. Suppose triangular-array weights
`w : ℕ → ℤ → ℝ` and row lengths `N : ℕ → ℕ` satisfy for `κ ≥ 0`:
1. uniform negligibility: `∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Finset.Icc (1 : ℤ) (N n), |w n t| ≤ ε`;
2. quadratic norm limit: `∑ t ∈ Finset.Icc (1 : ℤ) (N n), w n t ^ 2 → κ`;
3. vanishing first-difference energy:
   `∑ t ∈ Finset.Ico (1 : ℤ) (N n), (w n (t + 1) - w n t) ^ 2 → 0`.

Then `∑ t ∈ Finset.Icc (1 : ℤ) (N n), w n t * Y t ω` converges in distribution to any
random variable `Z` with law `gaussianReal 0 ⟨κ * mDependentLongRunVar P Y m, ...⟩`. -/
theorem tendstoInDistribution_weighted_sum_mDependent {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0)
    {w : ℕ → ℤ → ℝ} {N : ℕ → ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hw_max : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), |w n t| ≤ ε)
    (hw_sq : Tendsto (fun n ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t ^ 2) atTop (𝓝 κ))
    (hw_diff : Tendsto (fun n ↦ ∑ t ∈ Finset.Ico (1 : ℤ) (N n : ℤ), (w n (t + 1) - w n t) ^ 2)
      atTop (𝓝 0))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨κ * mDependentLongRunVar P Y m,
      mul_nonneg hκ (mDependentLongRunVar_nonneg hm hmeas hstat hmdep hmem hmean)⟩) P') :
    TendstoInDistribution (fun n ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t * Y t ω)
      atTop Z (fun _ ↦ P) P' := by
  let M' : ℕ → ℕ := fun M ↦ M + 1
  let L : ℕ → ℕ := fun M ↦ M' M + m
  let K : ℕ → ℕ → ℕ := fun M n ↦ N n / L M
  let B : ℕ → ℕ → Finset ℤ := fun M r ↦ Finset.Icc ((r : ℤ) * L M + 1) ((r : ℤ) * L M + M' M)
  let S : ℕ → ℕ → Finset ℤ := fun M r ↦
    Finset.Icc ((r : ℤ) * L M + M' M + 1) (((r : ℤ) + 1) * L M)
  let C : ℕ → ℕ → Finset ℤ := fun M r ↦ Finset.Icc ((r : ℤ) * L M + 1) (((r : ℤ) + 1) * L M)
  let Z_blk : ℕ → ℕ → Ω → ℝ := fun M r ω ↦
    ∑ j ∈ Finset.Icc (1 : ℤ) (M' M : ℤ), Y ((r : ℤ) * (L M : ℤ) + j) ω
  let X_approx : ℕ → ℕ → Ω → ℝ := fun M n ω ↦
    ∑ r ∈ Finset.range (K M n), w n ((r : ℤ) * (L M : ℤ) + 1) * Z_blk M r ω
  let W_sum : ℕ → Ω → ℝ := fun n ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t * Y t ω
  let σsq : ℕ → ℝ := fun M ↦ ∫ ω, Z_blk M 0 ω ^ 2 ∂P
  let v_M : ℕ → ℝ≥0 := fun M ↦
    ⟨κ / (L M : ℝ) * σsq M, mul_nonneg (div_nonneg hκ (Nat.cast_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _)⟩
  have hM'_pos (M : ℕ) : 1 ≤ M' M := Nat.le_add_left 1 M
  have hL_pos (M : ℕ) : 1 ≤ L M := (hM'_pos M).trans (Nat.le_add_right _ _)
  have hL_real_pos (M : ℕ) : (0 : ℝ) < L M := by exact_mod_cast hL_pos M
  have hZ_blk_eq (M r : ℕ) (ω : Ω) : Z_blk M r ω = ∑ t ∈ B M r, Y t ω := by
    dsimp only [Z_blk, B]
    refine Finset.sum_bij (fun j _ ↦ (r : ℤ) * (L M : ℤ) + j)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [Finset.mem_Icc] at ht
      exact ⟨t - (r : ℤ) * (L M : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hZ_blk_mem (M r : ℕ) : MemLp (Z_blk M r) 2 P := by
    have hrw : Z_blk M r = fun ω ↦ ∑ t ∈ B M r, (1 : ℝ) * Y t ω := by
      ext ω; rw [hZ_blk_eq M r ω]; simp
    rw [hrw]
    exact memLp_two_finset_sum_weighted hmeas hstat hmem (fun _ ↦ 1) (B M r)
  have hZ_blk_mean (M r : ℕ) : ∫ ω, Z_blk M r ω ∂P = 0 := by
    have hrw : Z_blk M r = fun ω ↦ ∑ t ∈ B M r, Y t ω := funext (hZ_blk_eq M r)
    rw [hrw, integral_finsetSum (B M r) fun t _ ↦
      (memLp_two_of_stat_int hmeas hstat hmem t).integrable one_le_two]
    exact Finset.sum_eq_zero fun t _ ↦ integral_eq_zero_of_stat_int hmeas hstat hmean t
  have h_anchor_sq (M : ℕ) :
      Tendsto (fun n ↦ ∑ r ∈ Finset.range (K M n), w n ((r : ℤ) * (L M : ℤ) + 1) ^ 2)
        atTop (𝓝 (κ / (L M : ℝ))) := by
    have hdiff_C := tendsto_sub_anchor_sq_zero hw_sq hw_diff (hL_pos M) (d := L M) (C M) fun r ↦
      ⟨Finset.Subset.rfl, by
        dsimp only [C]; rw [Int.card_Icc]
        have : ((r : ℤ) + 1) * (L M : ℤ) = (r : ℤ) * (L M : ℤ) + (L M : ℤ) := by ring
        omega⟩
    have hsum_C : Tendsto (fun n ↦ ∑ r ∈ Finset.range (K M n), ∑ t ∈ C M r, w n t ^ 2)
        atTop (𝓝 κ) := by
      have hsub := hw_sq.sub (tendsto_tail_Icc_sq_zero hw_max (hL_pos M))
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      rw [sum_Icc_split_cycles (fun t ↦ w n t ^ 2) (N n) (L M) (hL_pos M)]
      dsimp only [C, K]; ring
    have hLmul : Tendsto (fun n ↦
        (L M : ℝ) * ∑ r ∈ Finset.range (K M n), w n ((r : ℤ) * (L M : ℤ) + 1) ^ 2)
        atTop (𝓝 κ) := by
      have hsub := hsum_C.sub hdiff_C
      rw [sub_zero] at hsub
      exact hsub.congr fun n ↦ by ring
    simpa [div_eq_inv_mul, (hL_real_pos M).ne'] using hLmul.const_mul (L M : ℝ)⁻¹
  have h_small_sq (M : ℕ) :
      Tendsto (fun n ↦ ∑ r ∈ Finset.range (K M n), ∑ t ∈ S M r, w n t ^ 2)
        atTop (𝓝 ((m : ℝ) / (L M : ℝ) * κ)) := by
    have hdiff_S := tendsto_sub_anchor_sq_zero hw_sq hw_diff (hL_pos M) (d := m) (S M) fun r ↦
      ⟨fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; exact ⟨by omega, ht.2⟩, by
        dsimp only [S]; rw [Int.card_Icc]
        have : ((r : ℤ) + 1) * (L M : ℤ) = (r : ℤ) * (L M : ℤ) + (M' M : ℤ) + (m : ℤ) := by
          dsimp only [L]; push_cast; ring
        omega⟩
    have hm_mul : Tendsto (fun n ↦ (m : ℝ) * ∑ r ∈ Finset.range (K M n),
        w n ((r : ℤ) * (L M : ℤ) + 1) ^ 2) atTop (𝓝 ((m : ℝ) / (L M : ℝ) * κ)) := by
      have h := (h_anchor_sq M).const_mul (m : ℝ)
      rwa [show (m : ℝ) * (κ / (L M : ℝ)) = (m : ℝ) / (L M : ℝ) * κ by ring] at h
    have hadd := hdiff_S.add hm_mul
    rw [zero_add] at hadd
    exact hadd.congr fun n ↦ by ring
  have hXZ_M : ∀ M : ℕ, TendstoInDistribution (X_approx M) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (v_M M)) := by
    intro M
    obtain ⟨hind, hident⟩ := iIndepFun_blockSum_mDependent hmeas hstat hmdep (M' M)
    change iIndepFun (Z_blk M) P at hind
    change ∀ r, IdentDistrib (Z_blk M r) (Z_blk M 0) P P at hident
    have hσ_nn : 0 ≤ σsq M := integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hσ_nn with hσ0 | hσpos
    · have hv0 : v_M M = 0 := Subtype.ext (by simp [v_M, ← hσ0])
      have hZ_ae_zero (r : ℕ) : Z_blk M r =ᵐ[P] 0 := by
        have hsq_eq : ∫ ω, Z_blk M r ω ^ 2 ∂P = 0 := by
          have hid2 := (hident r).comp (u := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable
          simpa only [Function.comp_def] using hid2.integral_eq.trans hσ0.symm
        exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          (hZ_blk_mem M r).integrable_sq).mp hsq_eq).mono fun _ hω ↦ sq_eq_zero_iff.mp hω
      have hX_ae_zero (n : ℕ) : X_approx M n =ᵐ[P] (0 : Ω → ℝ) :=
        (ae_all_iff.mpr hZ_ae_zero).mono fun _ hω ↦
          Finset.sum_eq_zero fun r _ ↦ by simp [hω r]
      have hmap_eq (n : ℕ) : P.map (X_approx M n) = gaussianReal 0 (v_M M) := by
        rw [Measure.map_congr (hX_ae_zero n), hv0, gaussianReal_zero_var]
        change P.map (fun _ ↦ (0 : ℝ)) = Measure.dirac (0 : ℝ)
        rw [Measure.map_const P (0 : ℝ), measure_univ, one_smul]
      refine TendstoInDistribution.of_tendsto_charFun
        (fun n ↦ Finset.aemeasurable_fun_sum _ fun r _ ↦
          (hZ_blk_mem M r).aemeasurable.const_mul _)
        measurable_id.aemeasurable fun t ↦ ?_
      simp_rw [hmap_eq, Measure.map_id]; exact tendsto_const_nhds
    · let s : ℝ := √(σsq M)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hσpos
      have hs_sq : s ^ 2 = σsq M := Real.sq_sqrt hσ_nn
      let Xn : ℕ → Ω → ℝ := fun r ω ↦ s⁻¹ * Z_blk M r ω
      let cn : ℕ → ℕ → ℝ := fun n r ↦ s * w n ((r : ℤ) * (L M : ℤ) + 1)
      have hX0_mean : ∫ ω, Xn 0 ω ∂P = 0 := by
        dsimp only [Xn]; rw [integral_const_mul, hZ_blk_mean M 0, mul_zero]
      have hX0_sq : ∫ ω, Xn 0 ω ^ 2 ∂P = 1 := by
        have hrw : (fun ω ↦ Xn 0 ω ^ 2) = fun ω ↦ (s ^ 2)⁻¹ * Z_blk M 0 ω ^ 2 := by
          ext ω; dsimp only [Xn]; ring
        rw [hrw, integral_const_mul, hs_sq, inv_mul_cancel₀ hσpos.ne']
      have hcn_sq : Tendsto (fun n ↦ ∑ r ∈ Finset.range (K M n), cn n r ^ 2)
          atTop (𝓝 (v_M M : ℝ)) := by
        have hlim : Tendsto (fun n ↦ σsq M * ∑ r ∈ Finset.range (K M n),
            w n ((r : ℤ) * (L M : ℤ) + 1) ^ 2) atTop (𝓝 (κ / (L M : ℝ) * σsq M)) := by
          rw [mul_comm (κ / (L M : ℝ)) (σsq M)]; exact (h_anchor_sq M).const_mul (σsq M)
        exact hlim.congr fun n ↦ by
          dsimp only [cn]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, hs_sq]
      have hcn_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r < K M n, |cn n r| ≤ ε := by
        intro ε hε
        filter_upwards [hw_max (ε / s) (div_pos hε hs_pos)] with n hn r hr
        have hmem_Icc : (r : ℤ) * (L M : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) (N n : ℤ) := by
          rw [Finset.mem_Icc]
          have h0 : (0 : ℤ) ≤ (r : ℤ) * (L M : ℤ) := by positivity
          have h2 : ((r : ℤ) + 1) * (L M : ℤ) ≤ (N n : ℤ) := by
            exact_mod_cast (Nat.mul_le_mul_right (L M) (Nat.succ_le_of_lt hr)).trans
              (Nat.div_mul_le_self (N n) (L M))
          have h3 : ((r : ℤ) + 1) * (L M : ℤ) = (r : ℤ) * (L M : ℤ) + (L M : ℤ) := by ring
          have hL1 : (1 : ℤ) ≤ (L M : ℤ) := by exact_mod_cast hL_pos M
          omega
        dsimp only [cn]; rw [abs_mul, abs_of_pos hs_pos]
        calc s * |w n ((r : ℤ) * (L M : ℤ) + 1)|
            ≤ s * (ε / s) := mul_le_mul_of_nonneg_left (hn _ hmem_Icc) hs_pos.le
          _ = ε := mul_div_cancel₀ ε hs_pos.ne'
      have hclt := tendstoInDistribution_sum_mul_of_identDistrib hX0_mean hX0_sq
        (hind.comp (fun _ x ↦ s⁻¹ * x) (fun _ ↦ by fun_prop))
        (fun r ↦ (hident r).comp (u := fun x ↦ s⁻¹ * x) (by fun_prop))
        hcn_sq hcn_max (HasLaw.id (μ := gaussianReal 0 (v_M M)))
      have hsum_eq : (fun n ω ↦ ∑ r ∈ Finset.range (K M n), cn n r * Xn r ω) = X_approx M := by
        ext n ω; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [cn, Xn]; field_simp [hs_pos.ne']
      rwa [hsum_eq] at hclt
  have hv_lim : Tendsto (fun M ↦ (v_M M : ℝ)) atTop (𝓝 (κ * mDependentLongRunVar P Y m)) := by
    have hratio : Tendsto (fun M : ℕ ↦ (M' M : ℝ) / (L M : ℝ)) atTop (𝓝 1) := by
      have hden : Tendsto (fun M : ℕ ↦ 1 + (m : ℝ) / (M' M : ℝ)) atTop (𝓝 1) := by
        dsimp only [M']
        push_cast
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) _ _).add
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (m : ℝ)) _ _).div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      have hinv : Tendsto (fun M : ℕ ↦ (1 + (m : ℝ) / (M' M : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using hden.inv₀ one_ne_zero
      refine hinv.congr fun M ↦ ?_
      have hM'pos : (0 : ℝ) < M' M := by exact_mod_cast hM'_pos M
      dsimp only [L]; push_cast; field_simp [hM'pos.ne']
    have hvar_shift : Tendsto (fun M ↦ (M' M : ℝ)⁻¹ * σsq M)
        atTop (𝓝 (mDependentLongRunVar P Y m)) :=
      ((tendsto_inv_mul_integral_sq_sum_Icc_mDependent hm hmeas hstat hmdep hmem hmean).comp
        (tendsto_add_atTop_nat 1)).congr fun M ↦ by
        dsimp only [Function.comp_apply, σsq, Z_blk, M']; simp
    have hprod := (hratio.const_mul κ).mul hvar_shift
    rw [mul_one] at hprod
    refine hprod.congr fun M ↦ ?_
    have hM'pos : (0 : ℝ) < M' M := by exact_mod_cast hM'_pos M
    change κ * ((M' M : ℝ) / (L M : ℝ)) * ((M' M : ℝ)⁻¹ * σsq M) = κ / (L M : ℝ) * σsq M
    field_simp [hM'pos.ne', (hL_real_pos M).ne']
  have hZₘZ : TendstoInDistribution (fun _ ↦ (id : ℝ → ℝ)) atTop Z
      (fun M ↦ gaussianReal 0 (v_M M)) P' :=
    tendsto_gaussianReal_zero_of_tendsto hv_lim hZ
  have hY_meas : ∀ n : ℕ, AEMeasurable (W_sum n) P := fun n ↦
    Finset.aemeasurable_fun_sum _ fun t _ ↦ (hmeas t).const_mul _
  let I_B : ℕ → ℕ → Finset ℤ := fun M n ↦ (Finset.range (K M n)).biUnion (B M)
  let I_S : ℕ → ℕ → Finset ℤ := fun M n ↦ (Finset.range (K M n)).biUnion (S M)
  let R_rem : ℕ → ℕ → Finset ℤ := fun M n ↦ Finset.Icc ((K M n : ℤ) * (L M : ℤ) + 1) (N n : ℤ)
  let I_tail : ℕ → ℕ → Finset ℤ := fun M n ↦ I_S M n ∪ R_rem M n
  let w_blk : ℕ → ℕ → ℤ → ℝ := fun M n t ↦ w n (((t - 1) / (L M : ℤ)) * (L M : ℤ) + 1)
  let err_B : ℕ → ℕ → Ω → ℝ := fun M n ω ↦ ∑ t ∈ I_B M n, (w n t - w_blk M n t) * Y t ω
  let err_tail : ℕ → ℕ → Ω → ℝ := fun M n ω ↦ ∑ t ∈ I_tail M n, w n t * Y t ω
  have hB_sub_C (M r : ℕ) : B M r ⊆ C M r := fun t ht ↦ by
    rw [Finset.mem_Icc] at ht ⊢
    have hLdef : (L M : ℤ) = (M' M : ℤ) + (m : ℤ) := Nat.cast_add (M' M) m
    have hmul : ((r : ℤ) + 1) * (L M : ℤ) = (r : ℤ) * (L M : ℤ) + (L M : ℤ) := by ring
    omega
  have hS_sub_C (M r : ℕ) : S M r ⊆ C M r := fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega
  have hB_disj (M n : ℕ) :
      Set.Pairwise (Finset.range (K M n) : Set ℕ) fun r₁ r₂ ↦ Disjoint (B M r₁) (B M r₂) :=
    fun _ hr₁ _ hr₂ hne ↦ (pairwise_disjoint_cycle_Icc (L M) (K M n) hr₁ hr₂ hne).mono
      (hB_sub_C M _) (hB_sub_C M _)
  have hS_disj (M n : ℕ) :
      Set.Pairwise (Finset.range (K M n) : Set ℕ) fun r₁ r₂ ↦ Disjoint (S M r₁) (S M r₂) :=
    fun _ hr₁ _ hr₂ hne ↦ (pairwise_disjoint_cycle_Icc (L M) (K M n) hr₁ hr₂ hne).mono
      (hS_sub_C M _) (hS_sub_C M _)
  have hIS_R_disj (M n : ℕ) : Disjoint (I_S M n) (R_rem M n) := by
    rw [Finset.disjoint_left]; intro t htS htR
    rcases Finset.mem_biUnion.mp htS with ⟨r, hr, htr⟩
    have htC := Finset.mem_Icc.mp (hS_sub_C M r htr)
    rw [Finset.mem_Icc] at htR
    have hle : ((r : ℤ) + 1) * (L M : ℤ) ≤ (K M n : ℤ) * (L M : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr))
        (by omega)
    omega
  have hw_blk_eq (M n r : ℕ) {t : ℤ} (ht : t ∈ B M r) :
      w_blk M n t = w n ((r : ℤ) * (L M : ℤ) + 1) := by
    rw [Finset.mem_Icc] at ht
    have hLpos_z : (0 : ℤ) < (L M : ℤ) := by exact_mod_cast hL_pos M
    have hdiv := Int.mul_ediv_add_emod (t - 1) (L M : ℤ)
    have hrem0 := Int.emod_nonneg (t - 1) hLpos_z.ne'
    have hremL := Int.emod_lt_of_pos (t - 1) hLpos_z
    have hLdef : (L M : ℤ) = (M' M : ℤ) + (m : ℤ) := Nat.cast_add (M' M) m
    have hqr : (t - 1) / (L M : ℤ) = (r : ℤ) := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    dsimp only [w_blk]; rw [hqr]
  have hdiff_eq (M n : ℕ) (ω : Ω) :
      W_sum n ω - X_approx M n ω = err_B M n ω + err_tail M n ω := by
    have hC_split (r : ℕ) :
        ∑ t ∈ Finset.Icc ((r : ℤ) * L M + 1) (((r : ℤ) + 1) * L M), w n t * Y t ω =
          (∑ t ∈ B M r, w n t * Y t ω) + ∑ t ∈ S M r, w n t * Y t ω := by
      have hBS : Finset.Icc ((r : ℤ) * L M + 1) (((r : ℤ) + 1) * L M) = B M r ∪ S M r := by
        ext t; simp only [B, S, Finset.mem_union, Finset.mem_Icc]
        have hLdef : (L M : ℤ) = (M' M : ℤ) + (m : ℤ) := Nat.cast_add (M' M) m
        have hmul : ((r : ℤ) + 1) * (L M : ℤ) = (r : ℤ) * (L M : ℤ) + (L M : ℤ) := by ring
        omega
      rw [hBS, Finset.sum_union (Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega)]
    have hW_split : W_sum n ω =
        (∑ t ∈ I_B M n, w n t * Y t ω) + ∑ t ∈ I_tail M n, w n t * Y t ω := by
      change ∑ t ∈ Finset.Icc (1 : ℤ) (N n : ℤ), w n t * Y t ω = _
      rw [sum_Icc_split_cycles (fun t ↦ w n t * Y t ω) (N n) (L M) (hL_pos M)]
      simp_rw [hC_split, Finset.sum_add_distrib]
      rw [← Finset.sum_biUnion (hB_disj M n), ← Finset.sum_biUnion (hS_disj M n),
        add_assoc, Finset.sum_union (hIS_R_disj M n)]
    have hX_eq : X_approx M n ω = ∑ t ∈ I_B M n, w_blk M n t * Y t ω := by
      rw [Finset.sum_biUnion (hB_disj M n)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hZ_blk_eq M r ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hw_blk_eq M n r ht]
    rw [hW_split, hX_eq, add_sub_right_comm]
    congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  refine MeasureTheory.tendstoInDistribution_of_double_limit_l2 hY_meas hXZ_M hZₘZ ?_ ?_
  · refine .of_forall fun M ↦ .of_forall fun n ↦ ?_
    have hmem_err : MemLp (fun ω ↦ err_B M n ω + err_tail M n ω) 2 P :=
      (memLp_two_finset_sum_weighted hmeas hstat hmem _ (I_B M n)).add
        (memLp_two_finset_sum_weighted hmeas hstat hmem _ (I_tail M n))
    refine hmem_err.integrable_sq.congr (.of_forall fun ω ↦ ?_)
    change (err_B M n ω + err_tail M n ω) ^ 2 = dist (X_approx M n ω) (W_sum n ω) ^ 2
    rw [Real.dist_eq, sq_abs,
      show X_approx M n ω - W_sum n ω = -(W_sum n ω - X_approx M n ω) by ring, neg_sq,
      hdiff_eq M n ω]
  · intro δ hδ
    let C₀ : ℝ := ∫ ω, Y 0 ω ^ 2 ∂P
    let K₀ : ℝ := 2 * ((2 * (m : ℝ) - 1) * C₀)
    have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have hm2 : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]
    have hK₀ : 0 ≤ K₀ := mul_nonneg zero_le_two (mul_nonneg hm2 hC₀)
    have hM_lim : Tendsto (fun M ↦ K₀ * ((m : ℝ) / (L M : ℝ) * κ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun M : ℕ ↦ (L M : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat m).comp (tendsto_add_atTop_nat 1)))
      have hmul : Tendsto (fun M ↦ (K₀ * ((m : ℝ) * κ)) * (L M : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hinv.const_mul (K₀ * ((m : ℝ) * κ))
      exact hmul.congr fun M ↦ by ring
    filter_upwards [(tendsto_order.mp hM_lim).2 (δ / 2) (by linarith)] with M _
    have hB_sum_le (n : ℕ) :
        ∑ t ∈ I_B M n, (w n t - w_blk M n t) ^ 2 ≤
          (L M : ℝ) ^ 2 * ∑ s ∈ Finset.Ico (1 : ℤ) (N n : ℤ), (w n (s + 1) - w n s) ^ 2 := by
      let J : ℕ → Finset ℤ := fun r ↦ Finset.Ico ((r : ℤ) * L M + 1) (((r : ℤ) + 1) * L M)
      rw [Finset.sum_biUnion (hB_disj M n)]
      have hr_le (r : ℕ) : ∑ t ∈ B M r, (w n t - w_blk M n t) ^ 2 ≤
          (L M : ℝ) ^ 2 * ∑ s ∈ J r, (w n (s + 1) - w n s) ^ 2 := by
        have hpt (t : ℤ) (ht : t ∈ B M r) :
            (w n t - w_blk M n t) ^ 2 ≤ (L M : ℝ) * ∑ s ∈ J r, (w n (s + 1) - w n s) ^ 2 := by
          rw [hw_blk_eq M n r ht]
          have ht' : t ∈ Finset.Icc ((r : ℤ) * L M + 1) ((r : ℤ) * L M + (L M : ℤ)) := by
            have htC := Finset.mem_Icc.mp (hB_sub_C M r ht)
            rw [show ((r : ℤ) + 1) * (L M : ℤ) = (r : ℤ) * (L M : ℤ) + (L M : ℤ) by ring] at htC
            exact Finset.mem_Icc.mpr htC
          have hsq := sq_sub_anchor_le_mul_sum_diff_sq (w n) ((r : ℤ) * L M) (L M) ht'
          rwa [show ((r : ℤ) * L M + (L M : ℤ)) = ((r : ℤ) + 1) * L M by ring] at hsq
        calc ∑ t ∈ B M r, (w n t - w_blk M n t) ^ 2
            ≤ ((B M r).card : ℝ) * ((L M : ℝ) * ∑ s ∈ J r, (w n (s + 1) - w n s) ^ 2) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
          _ ≤ (L M : ℝ) * ((L M : ℝ) * ∑ s ∈ J r, (w n (s + 1) - w n s) ^ 2) := by
              gcongr; dsimp only [B, L]; rw [Int.card_Icc]; exact_mod_cast (by omega :
                ((r : ℤ) * ↑(M' M + m) + ↑(M' M) + 1 - ((r : ℤ) * ↑(M' M + m) + 1)).toNat ≤
                  M' M + m)
          _ = (L M : ℝ) ^ 2 * ∑ s ∈ J r, (w n (s + 1) - w n s) ^ 2 := by ring
      calc ∑ r ∈ Finset.range (K M n), ∑ t ∈ B M r, (w n t - w_blk M n t) ^ 2
          ≤ (L M : ℝ) ^ 2 * ∑ s ∈ (Finset.range (K M n)).biUnion J,
              (w n (s + 1) - w n s) ^ 2 := by
            rw [Finset.sum_biUnion (pairwise_disjoint_cycle_Ico (L M) (K M n)), Finset.mul_sum]
            exact Finset.sum_le_sum fun r _ ↦ hr_le r
        _ ≤ (L M : ℝ) ^ 2 * ∑ s ∈ Finset.Ico (1 : ℤ) (N n : ℤ), (w n (s + 1) - w n s) ^ 2 := by
            gcongr
            exact biUnion_cycle_Ico_subset (Nat.div_mul_le_self (N n) (L M))
    have h_errB_lim : Tendsto (fun n ↦
        K₀ * ((L M : ℝ) ^ 2 * ∑ s ∈ Finset.Ico (1 : ℤ) (N n : ℤ), (w n (s + 1) - w n s) ^ 2))
        atTop (𝓝 0) := by
      have h := hw_diff.const_mul (K₀ * (L M : ℝ) ^ 2)
      simp only [mul_zero, mul_assoc] at h
      exact h
    have h_tail_lim : Tendsto (fun n ↦ K₀ * ∑ t ∈ I_tail M n, w n t ^ 2)
        atTop (𝓝 (K₀ * ((m : ℝ) / (L M : ℝ) * κ))) := by
      have h := ((h_small_sq M).add (tendsto_tail_Icc_sq_zero hw_max (hL_pos M))).const_mul K₀
      rw [add_zero] at h
      refine h.congr fun n ↦ ?_
      dsimp only [I_tail]; rw [Finset.sum_union (hIS_R_disj M n), Finset.sum_biUnion (hS_disj M n)]
    filter_upwards [(tendsto_order.mp h_errB_lim).2 (δ / 4) (by linarith),
      (tendsto_order.mp h_tail_lim).2 (K₀ * ((m : ℝ) / (L M : ℝ) * κ) + δ / 4) (by linarith)]
      with n hnB hnT
    change ∫ ω, dist (X_approx M n ω) (W_sum n ω) ^ 2 ∂P ≤ δ
    have hdist_eq (ω : Ω) :
        dist (X_approx M n ω) (W_sum n ω) ^ 2 = (err_B M n ω + err_tail M n ω) ^ 2 := by
      rw [Real.dist_eq, sq_abs,
        show X_approx M n ω - W_sum n ω = -(W_sum n ω - X_approx M n ω) by ring, neg_sq,
        hdiff_eq M n ω]
    simp_rw [hdist_eq]
    have hmemB := memLp_two_finset_sum_weighted hmeas hstat hmem
      (fun t ↦ w n t - w_blk M n t) (I_B M n)
    have hmemT := memLp_two_finset_sum_weighted hmeas hstat hmem (w n) (I_tail M n)
    have hint_le : ∫ ω, (err_B M n ω + err_tail M n ω) ^ 2 ∂P ≤
        2 * ∫ ω, err_B M n ω ^ 2 ∂P + 2 * ∫ ω, err_tail M n ω ^ 2 ∂P := by
      calc ∫ ω, (err_B M n ω + err_tail M n ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * err_B M n ω ^ 2 + 2 * err_tail M n ω ^ 2) ∂P :=
            integral_mono (hmemB.add hmemT).integrable_sq
              ((hmemB.integrable_sq.const_mul 2).add (hmemT.integrable_sq.const_mul 2))
              fun ω ↦ by nlinarith [sq_nonneg (err_B M n ω - err_tail M n ω)]
        _ = 2 * ∫ ω, err_B M n ω ^ 2 ∂P + 2 * ∫ ω, err_tail M n ω ^ 2 ∂P := by
            rw [integral_add (hmemB.integrable_sq.const_mul 2) (hmemT.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hbdB := integral_sq_weighted_sum_mDependent_le hm hmeas hstat hmdep hmem hmean
      (fun t ↦ w n t - w_blk M n t) (I_B M n)
    have hbdT := integral_sq_weighted_sum_mDependent_le hm hmeas hstat hmdep hmem hmean
      (w n) (I_tail M n)
    have hB2 : 2 * ∫ ω, err_B M n ω ^ 2 ∂P < δ / 4 := by
      calc 2 * ∫ ω, err_B M n ω ^ 2 ∂P
          ≤ K₀ * ∑ t ∈ I_B M n, (w n t - w_blk M n t) ^ 2 := by dsimp only [K₀, C₀]; linarith
        _ ≤ K₀ * ((L M : ℝ) ^ 2 * ∑ s ∈ Finset.Ico (1 : ℤ) (N n : ℤ),
              (w n (s + 1) - w n s) ^ 2) := mul_le_mul_of_nonneg_left (hB_sum_le n) hK₀
        _ < δ / 4 := hnB
    have hT2 : 2 * ∫ ω, err_tail M n ω ^ 2 ∂P < K₀ * ((m : ℝ) / (L M : ℝ) * κ) + δ / 4 := by
      calc 2 * ∫ ω, err_tail M n ω ^ 2 ∂P
          ≤ K₀ * ∑ t ∈ I_tail M n, w n t ^ 2 := by dsimp only [K₀, C₀]; linarith
        _ < K₀ * ((m : ℝ) / (L M : ℝ) * κ) + δ / 4 := hnT
    linarith

/-- **Unweighted stationary $m$-dependent central limit theorem** (Brockwell and Davis, 1991,
Theorem 6.4.2): for a strictly stationary, centered, square-integrable $m$-dependent sequence
`Y : ℤ → Ω → ℝ` (`1 ≤ m`) on a probability space `(Ω, P)`, the normalized sums
`(√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω` converge in distribution to
`gaussianReal 0 ⟨mDependentLongRunVar P Y m, ...⟩`. -/
theorem tendstoInDistribution_unweighted_sum_mDependent {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨mDependentLongRunVar P Y m,
      mDependentLongRunVar_nonneg hm hmeas hstat hmdep hmem hmean⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω)
      atTop Z (fun _ ↦ P) P' := by
  have hw_max : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ _ ∈ Finset.Icc (1 : ℤ) (n : ℤ), |(√(n : ℝ))⁻¹| ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (ε⁻¹ ^ 2)
    filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn _ _
    have hn_gt : ε⁻¹ ^ 2 < (n : ℝ) := hn₀.trans_le (by exact_mod_cast (le_max_left n₀ 1).trans hn)
    have hsqrt_gt : ε⁻¹ < √(n : ℝ) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (inv_le_of_inv_le₀ hε hsqrt_gt.le).trans_eq rfl
  have hw_sq : Tendsto (fun n : ℕ ↦ ∑ _ ∈ Finset.Icc (1 : ℤ) (n : ℤ), ((√(n : ℝ))⁻¹) ^ 2)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      show ((n : ℤ) + 1 - 1).toNat = n by omega, mul_inv_cancel₀ hn_pos.ne']
  have hw_diff : Tendsto (fun n : ℕ ↦
      ∑ _ ∈ Finset.Ico (1 : ℤ) (n : ℤ), ((√(n : ℝ))⁻¹ - (√(n : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    simp
  have hZ' : HasLaw Z (gaussianReal 0 ⟨1 * mDependentLongRunVar P Y m,
      mul_nonneg zero_le_one (mDependentLongRunVar_nonneg hm hmeas hstat hmdep hmem hmean)⟩)
      P' := by
    simpa only [one_mul] using hZ
  simpa only [← Finset.mul_sum] using tendstoInDistribution_weighted_sum_mDependent
    hm hmeas hstat hmdep hmem hmean zero_le_one hw_max hw_sq hw_diff hZ'

/-- **Unweighted stationary $m$-dependent CLT over `Finset.range n`**: under the assumptions of
`tendstoInDistribution_unweighted_sum_mDependent`,
`(√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, Y (t : ℤ) ω` converges in distribution to `Z`. -/
theorem tendstoInDistribution_unweighted_sum_range_mDependent {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmeas : ∀ t : ℤ, AEMeasurable (Y t) P)
    (hstat : ∀ k : ℤ, P.map (fun ω (t : ℤ) ↦ Y (t + k) ω) = P.map (fun ω (t : ℤ) ↦ Y t ω))
    (hmdep : ∀ (A B : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, m ≤ (a - b).natAbs) →
      IndepFun (fun ω (a : A) ↦ Y a.1 ω) (fun ω (b : B) ↦ Y b.1 ω) P)
    (hmem : MemLp (Y 0) 2 P) (hmean : ∫ ω, Y 0 ω ∂P = 0) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨mDependentLongRunVar P Y m,
      mDependentLongRunVar_nonneg hm hmeas hstat hmdep hmem hmean⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, Y (t : ℤ) ω)
      atTop Z (fun _ ↦ P) P' := by
  have hIcc := tendstoInDistribution_unweighted_sum_mDependent hm hmeas hstat hmdep hmem hmean hZ
  have hmap (n : ℕ) :
      P.map (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, Y (t : ℤ) ω) =
        P.map (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω) := by
    let φ : (ℤ → ℝ) → ℝ := fun f ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, f (t : ℤ)
    have hφ : Measurable φ :=
      measurable_const.mul (Finset.measurable_fun_sum _ fun t _ ↦ measurable_pi_apply (t : ℤ))
    have hpi₁ : AEMeasurable (fun ω (t : ℤ) ↦ Y (t + 1) ω) P :=
      aemeasurable_pi_iff.mpr fun t ↦ hmeas (t + 1)
    have hpi₂ : AEMeasurable (fun ω (t : ℤ) ↦ Y t ω) P := aemeasurable_pi_iff.mpr hmeas
    have heq₁ : (φ ∘ fun ω (t : ℤ) ↦ Y (t + 1) ω) =
        fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω := by
      ext ω; simp only [Function.comp_apply, φ]; congr 1
      refine Finset.sum_bij (fun j _ ↦ (j : ℤ) + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun t ht ↦ by rw [Finset.mem_Icc] at ht; exact ⟨(t - 1).toNat, Finset.mem_range.mpr
          (by omega), by omega⟩) (fun _ _ ↦ rfl)
    rw [show (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, Y (t : ℤ) ω) =
        φ ∘ fun ω (t : ℤ) ↦ Y t ω from rfl, ← heq₁,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hpi₂,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hpi₁, hstat 1]
  refine ⟨fun n ↦ (Finset.aemeasurable_fun_sum (Finset.range n)
      fun t _ ↦ hmeas (t : ℤ)).const_mul (√(n : ℝ))⁻¹,
    hIcc.aemeasurable_limit, ?_⟩
  have hfn : (fun n : ℕ ↦ (⟨P.map (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, Y (t : ℤ) ω),
      inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n : ℕ ↦ ⟨P.map (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω),
        inferInstance⟩ := funext fun n ↦ Subtype.ext (hmap n)
  rw [hfn]
  exact hIcc.tendsto

end WeightedMDependentCLT

end ProbabilityTheory

