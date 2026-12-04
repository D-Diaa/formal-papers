module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Random-Subset Hölder Inequalities and Inverse-Cardinality Moments

This module develops random-subset geometric-mean inequalities and inverse-cardinality moment
estimates for interacting particle systems and propagation of chaos on random graphs:

1. **Random-Subset Hölder / AM-GM Inequality**: pointwise AM-GM and exchangeable set-integral /
   conditional-probability upper bounds on the random geometric mean over a measurable random
   `Finset I`, together with a conditional-probability integral upper bound.
2. **Inverse-Cardinality Moments**: Hoeffding-type exponential lower-tail concentration and
   non-asymptotic / `limsup` inverse-cardinality `ℓ`-th moment bounds for both conditionally
   independent (`iCondIndepFun`) and unconditionally independent (`iIndepSet`) subset indicators.

## Main definitions

* `PaperLib.ProbabilityTheory.randomSubsetGeomMean`: geometric mean of a family `X : I → Ω → ℝ`
  over a random finite subset `S : Ω → Finset I`, with empty-product convention `1`.

## Main results

* `PaperLib.ProbabilityTheory.exp_inv_card_mul_sum_eq_randomSubsetGeomMean`: exact identity between
  the exponential empirical average over `S ω` and `randomSubsetGeomMean S (exp ∘ Y) ω`.
* `PaperLib.ProbabilityTheory.prod_rpow_inv_card_le_one_add_sum_div_card` and
  `PaperLib.ProbabilityTheory.randomSubsetGeomMean_le_one_add_sum_div_card`: pointwise AM-GM upper
  bounds including the empty-subset convention.
* `PaperLib.ProbabilityTheory.measureReal_mem_mul_card_eq_integral_card`: expected subset
  cardinality under permutation invariance of `(X i, 1_{i ∈ S})`.
* `PaperLib.ProbabilityTheory.integral_randomSubsetGeomMean_le_one_add_card_mul_setIntegral`,
  `PaperLib.ProbabilityTheory.integral_randomSubsetGeomMean_le_integral_card_mul_cond_add_one`,
  and `PaperLib.ProbabilityTheory.integral_randomSubsetGeomMean_le_of_decide`: random-subset
  Hölder / AM-GM bounds in set-integral, conditional-probability, and Boolean-indicator forms.
* `PaperLib.ProbabilityTheory.integral_cond_le_div_of_measureReal_ge`: upper bound on conditional
  expectations given an event of probability at least `δ > 0`.
* `PaperLib.ProbabilityTheory.measureReal_card_le_half_inter_le_exp_of_iCondIndepFun` and
  `PaperLib.ProbabilityTheory.measureReal_card_le_half_le_exp_of_iIndepSet`: Hoeffding exponential
  lower-tail bounds for conditionally and unconditionally independent subset indicators.
* `PaperLib.ProbabilityTheory.setIntegral_div_card_pow_le_measureReal_mul_of_iCondIndepFun`,
  `PaperLib.ProbabilityTheory.setIntegral_div_card_pow_le_of_iCondIndepFun`,
  `PaperLib.ProbabilityTheory.setIntegral_div_card_pow_le_of_iCondIndepFun_decide`, and
  `PaperLib.ProbabilityTheory.integral_div_card_pow_le_of_iIndepSet`: non-asymptotic
  inverse-cardinality `ℓ`-th moment bounds.
* `PaperLib.ProbabilityTheory.card_mul_le_integral_card` and
  `PaperLib.ProbabilityTheory.card_mul_le_integral_card_of_condExp`: expected cardinality lower
  bounds.
* `PaperLib.ProbabilityTheory.limsup_integral_div_card_pow_le_of_iCondIndepFun` and
  `PaperLib.ProbabilityTheory.limsup_integral_div_card_pow_le_of_iCondIndepFun_decide`: asymptotic
  `limsup` inverse-cardinality `ℓ`-th moment bounds.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013. DOI: `10.1093/acprof:oso/9780199535255.001.0001`
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, J. Amer. Statist.
  Assoc. **58** (1963), no. 301, 13–30. DOI: `10.1080/01621459.1963.10500830`
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`
* A.-S. Sznitman, *Topics in propagation of chaos*, in *École d'Été de Probabilités de Saint-Flour
  XIX — 1989*, Lecture Notes in Math. **1464**, Springer, 1991, 165–251.
  DOI: `10.1007/bfb0085169`
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section RandomSubsetHolder

variable {I Ω : Type*}

/-- For an index type `I`, a random subset `S : Ω → Finset I`, and a family `X : I → Ω → ℝ`,
`randomSubsetGeomMean S X ω` is the geometric mean `∏ i ∈ S ω, (X i ω) ^ (((S ω).card : ℝ)⁻¹)`
with the canonical empty-product convention `1` when `S ω = ∅`. -/
def randomSubsetGeomMean (S : Ω → Finset I) (X : I → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i ∈ S ω, X i ω ^ (((S ω).card : ℝ)⁻¹)

theorem randomSubsetGeomMean_def (S : Ω → Finset I) (X : I → Ω → ℝ) :
    randomSubsetGeomMean S X = fun ω ↦ ∏ i ∈ S ω, X i ω ^ (((S ω).card : ℝ)⁻¹) := by
  rfl

theorem randomSubsetGeomMean_apply (S : Ω → Finset I) (X : I → Ω → ℝ) (ω : Ω) :
    randomSubsetGeomMean S X ω = ∏ i ∈ S ω, X i ω ^ (((S ω).card : ℝ)⁻¹) := by
  rfl

theorem randomSubsetGeomMean_of_eq_empty {S : Ω → Finset I} {X : I → Ω → ℝ} {ω : Ω}
    (hS : S ω = ∅) :
    randomSubsetGeomMean S X ω = 1 := by
  simp [randomSubsetGeomMean, hS]

theorem randomSubsetGeomMean_empty (X : I → Ω → ℝ) (ω : Ω) :
    randomSubsetGeomMean (fun _ ↦ (∅ : Finset I)) X ω = 1 := by
  simp [randomSubsetGeomMean]

theorem randomSubsetGeomMean_of_eq_singleton {S : Ω → Finset I} {X : I → Ω → ℝ} {ω : Ω} {i : I}
    (hS : S ω = {i}) :
    randomSubsetGeomMean S X ω = X i ω := by
  simp [randomSubsetGeomMean, hS, Real.rpow_one]

theorem randomSubsetGeomMean_singleton (i : I) (X : I → Ω → ℝ) (ω : Ω) :
    randomSubsetGeomMean (fun _ ↦ ({i} : Finset I)) X ω = X i ω := by
  simp [randomSubsetGeomMean, Real.rpow_one]

/-- When each coordinate is nonnegative on `S ω`, the random-subset geometric mean is
nonnegative. -/
theorem randomSubsetGeomMean_nonneg {S : Ω → Finset I} {X : I → Ω → ℝ} {ω : Ω}
    (hX : ∀ i ∈ S ω, 0 ≤ X i ω) :
    0 ≤ randomSubsetGeomMean S X ω :=
  Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hX i hi) _

/-- Exact exponential-average identity: for every family `Y : I → Ω → ℝ` and every sample point
`ω : Ω` (including `S ω = ∅`, where both sides equal `1`), the exponential of the empirical
average over `S ω` equals `randomSubsetGeomMean` applied to `exp ∘ Y`. -/
theorem exp_inv_card_mul_sum_eq_randomSubsetGeomMean (S : Ω → Finset I) (Y : I → Ω → ℝ) (ω : Ω) :
    Real.exp (((S ω).card : ℝ)⁻¹ * ∑ i ∈ S ω, Y i ω) =
      randomSubsetGeomMean S (fun i ω' ↦ Real.exp (Y i ω')) ω := by
  rw [randomSubsetGeomMean_apply, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_mul, mul_comm]

private lemma card_eq_sum_indicator [Fintype I] (S : Ω → Finset I) (ω : Ω) :
    ((S ω).card : ℝ) = ∑ i : I, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω := by
  classical
  have hsub : S ω = Finset.univ.filter (fun i ↦ i ∈ S ω) := by ext i; simp
  rw [hsub, Finset.card_filter]
  simp [Set.indicator_apply]

private lemma measurable_card_of_measurableSet [Finite I] {_ : MeasurableSpace Ω}
    {S : Ω → Finset I} (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω}) :
    Measurable fun ω ↦ ((S ω).card : ℝ) := by
  cases nonempty_fintype I
  rw [show (fun ω ↦ ((S ω).card : ℝ)) =
      fun ω ↦ ∑ i : I, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω from
    funext (card_eq_sum_indicator S)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hS i)

private lemma perm_indicator_of_decide [DecidableEq I]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX : ∀ i : I, Measurable (X i))
    (hexch : ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, decide (σ i ∈ S ω))) =
        μ.map (fun ω i ↦ (X i ω, decide (i ∈ S ω)))) :
    ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, ({ω' | σ i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) =
        μ.map (fun ω i ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) := fun σ ↦ by
  let ψ : (I → ℝ × Bool) → (I → ℝ × ℝ) := fun p i ↦ ((p i).1, if (p i).2 then 1 else 0)
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      ((measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else 0).comp
        (measurable_snd.comp (measurable_pi_apply i)))
  have hdec : ∀ i : I, Measurable fun ω ↦ decide (i ∈ S ω) := fun i ↦ by
    have heq : (fun ω ↦ decide (i ∈ S ω)) = fun ω ↦ if i ∈ S ω then true else false := by
      ext ω; by_cases h : i ∈ S ω <;> simp [h]
    rw [heq]; exact Measurable.ite (hS i) measurable_const measurable_const
  have h1 : Measurable fun ω i ↦ (X (σ i) ω, decide (σ i ∈ S ω)) :=
    measurable_pi_iff.mpr fun i ↦ (hX (σ i)).prodMk (hdec (σ i))
  have h2 : Measurable fun ω i ↦ (X i ω, decide (i ∈ S ω)) :=
    measurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hdec i)
  have hc1 : ψ ∘ (fun ω i ↦ (X (σ i) ω, decide (σ i ∈ S ω))) =
      fun ω i ↦ (X (σ i) ω, ({ω' | σ i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω) := by
    ext ω i <;> by_cases h : σ i ∈ S ω <;> simp [ψ, h]
  have hc2 : ψ ∘ (fun ω i ↦ (X i ω, decide (i ∈ S ω))) =
      fun ω i ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω) := by
    ext ω i <;> by_cases h : i ∈ S ω <;> simp [ψ, h]
  rw [← hc1, ← hc2, ← Measure.map_map hψ h1, ← Measure.map_map hψ h2, hexch σ]

/-- Measurability of `randomSubsetGeomMean S X` on a finite index set `I` when each membership
event `{ω | i ∈ S ω}` is measurable and each `X i` is measurable. -/
theorem measurable_randomSubsetGeomMean [Finite I] {_ : MeasurableSpace Ω}
    {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX : ∀ i : I, Measurable (X i)) :
    Measurable (randomSubsetGeomMean S X) := by
  classical
  cases nonempty_fintype I
  have hcard : Measurable fun ω ↦ ((S ω).card : ℝ) := measurable_card_of_measurableSet hS
  have heq : randomSubsetGeomMean S X =
      fun ω ↦ ∏ i : I, if i ∈ S ω then X i ω ^ (((S ω).card : ℝ)⁻¹) else 1 := by
    ext ω
    rw [randomSubsetGeomMean_apply, ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i; simp
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    Measurable.ite (hS i) ((hX i).pow hcard.inv) measurable_const

/-- Deterministic pointwise AM-GM bound over an arbitrary `Finset I` (handling `s = ∅` without
vacuity via the empty-product `1` and `0 / 0 = 0`): for `x ≥ 0` on `s`,
`∏ i ∈ s, x i ^ (s.card)⁻¹ ≤ 1 + (∑ i ∈ s, x i) / s.card`. -/
theorem prod_rpow_inv_card_le_one_add_sum_div_card (s : Finset I) {x : I → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i ^ ((s.card : ℝ)⁻¹) ≤ 1 + (∑ i ∈ s, x i) / (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hw : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ by positivity
    have hw_sum : ∑ _i ∈ s, ((s.card : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) x hw hw_sum hx
    have hsum : ∑ i ∈ s, (s.card : ℝ)⁻¹ * x i = (∑ i ∈ s, x i) / (s.card : ℝ) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    linarith

/-- Pointwise bound `randomSubsetGeomMean S X ω ≤ 1 + (∑ i ∈ S ω, X i ω) / (S ω).card` for
nonnegative `X`. -/
theorem randomSubsetGeomMean_le_one_add_sum_div_card {S : Ω → Finset I} {X : I → Ω → ℝ} {ω : Ω}
    (hX : ∀ i ∈ S ω, 0 ≤ X i ω) :
    randomSubsetGeomMean S X ω ≤ 1 + (∑ i ∈ S ω, X i ω) / ((S ω).card : ℝ) :=
  prod_rpow_inv_card_le_one_add_sum_div_card (S ω) hX

section Exchangeable

variable {_ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Under permutation invariance of the joint law of `i ↦ (X i ω, 1_{i ∈ S ω})`, every
index `j : I` has identical inclusion probability, hence
`μ.real {ω | j ∈ S ω} * Fintype.card I = ∫ ω, ((S ω).card : ℝ) ∂μ`. -/
theorem measureReal_mem_mul_card_eq_integral_card [Fintype I] [IsFiniteMeasure μ]
    {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX : ∀ i : I, Measurable (X i))
    (hexch : ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, ({ω' | σ i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) =
        μ.map (fun ω i ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)))
    (j : I) :
    μ.real {ω | j ∈ S ω} * (Fintype.card I : ℝ) = ∫ ω, ((S ω).card : ℝ) ∂μ := by
  classical
  have hind : ∀ i : I, Measurable ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) :=
    fun i ↦ measurable_const.indicator (hS i)
  have hΦ : Measurable fun ω (i : I) ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω) :=
    measurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hind i)
  have heq_prob : ∀ i : I, μ.real {ω | i ∈ S ω} = μ.real {ω | j ∈ S ω} := fun i ↦ by
    let σ : Equiv.Perm I := Equiv.swap j i
    let A : Set (I → ℝ × ℝ) := {p | (p j).2 = 1}
    have hA : MeasurableSet A :=
      (measurable_snd.comp (measurable_pi_apply j)) (measurableSet_singleton 1)
    have hΦσ : Measurable fun ω (k : I) ↦
        (X (σ k) ω, ({ω' | σ k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω) :=
      measurable_pi_iff.mpr fun k ↦ (hX (σ k)).prodMk (hind (σ k))
    have h1 := congrArg (fun ν : Measure (I → ℝ × ℝ) ↦ ν.real A) (hexch σ)
    simp only [Measure.real, Measure.map_apply hΦσ hA, Measure.map_apply hΦ hA] at h1
    have hpre1 : (fun ω (k : I) ↦
        (X (σ k) ω, ({ω' | σ k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) ⁻¹' A = {ω | i ∈ S ω} := by
      ext ω; simp [A, σ, Set.indicator_apply]
    have hpre2 : (fun ω (k : I) ↦
        (X k ω, ({ω' | k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) ⁻¹' A = {ω | j ∈ S ω} := by
      ext ω; simp [A, Set.indicator_apply]
    simpa only [Measure.real, hpre1, hpre2] using h1
  rw [show (fun ω ↦ ((S ω).card : ℝ)) =
      fun ω ↦ ∑ i : I, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω from
    funext (card_eq_sum_indicator S),
    integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hS i)]
  have hterm : ∀ i : I, ∫ ω, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ =
      μ.real {ω | j ∈ S ω} := fun i ↦ by
    rw [← heq_prob i]
    exact integral_indicator_one (hS i)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma setIntegral_div_card_eq_of_perm [Finite I]
    {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX : ∀ i : I, Measurable (X i))
    (hexch : ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, ({ω' | σ i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) =
        μ.map (fun ω i ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)))
    (i j : I) :
    ∫ ω in {ω | i ∈ S ω}, X i ω / ((S ω).card : ℝ) ∂μ =
      ∫ ω in {ω | j ∈ S ω}, X j ω / ((S ω).card : ℝ) ∂μ := by
  classical
  cases nonempty_fintype I
  let σ : Equiv.Perm I := Equiv.swap j i
  have hind : ∀ k : I, Measurable ({ω' | k ∈ S ω'}.indicator (1 : Ω → ℝ)) :=
    fun k ↦ measurable_const.indicator (hS k)
  let Φ : Ω → (I → ℝ × ℝ) := fun ω k ↦ (X k ω, ({ω' | k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)
  let Φσ : Ω → (I → ℝ × ℝ) :=
    fun ω k ↦ (X (σ k) ω, ({ω' | σ k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun k ↦ (hX k).prodMk (hind k)
  have hΦσ : Measurable Φσ := measurable_pi_iff.mpr fun k ↦ (hX (σ k)).prodMk (hind (σ k))
  let g : (I → ℝ × ℝ) → ℝ := fun p ↦ (p j).2 * (p j).1 / (∑ k : I, (p k).2)
  have hg : Measurable g :=
    ((measurable_snd.comp (measurable_pi_apply j)).mul
      (measurable_fst.comp (measurable_pi_apply j))).div
      (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_snd.comp (measurable_pi_apply k))
  have hmap_int : ∫ p, g p ∂(μ.map Φσ) = ∫ p, g p ∂(μ.map Φ) := by rw [hexch σ]
  rw [integral_map hΦσ.aemeasurable hg.aestronglyMeasurable,
    integral_map hΦ.aemeasurable hg.aestronglyMeasurable] at hmap_int
  rw [← integral_indicator (hS i), ← integral_indicator (hS j)]
  have hlhs : ∀ ω, ({ω' | i ∈ S ω'}.indicator fun ω' ↦ X i ω' / ((S ω').card : ℝ)) ω =
      g (Φσ ω) := fun ω ↦ by
    have hsum : ∑ k : I, (Φσ ω k).2 = ((S ω).card : ℝ) := by
      change ∑ k : I, ({ω' | σ k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω = ((S ω).card : ℝ)
      rw [Equiv.sum_comp σ fun k ↦ ({ω' | k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω]
      exact (card_eq_sum_indicator S ω).symm
    change ({ω' | i ∈ S ω'}.indicator fun ω' ↦ X i ω' / ((S ω').card : ℝ)) ω =
      (Φσ ω j).2 * (Φσ ω j).1 / ∑ k : I, (Φσ ω k).2
    rw [hsum]
    simp only [Φσ, σ, Equiv.swap_apply_left, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have hrhs : ∀ ω, ({ω' | j ∈ S ω'}.indicator fun ω' ↦ X j ω' / ((S ω').card : ℝ)) ω =
      g (Φ ω) := fun ω ↦ by
    have hsum : ∑ k : I, (Φ ω k).2 = ((S ω).card : ℝ) := (card_eq_sum_indicator S ω).symm
    change ({ω' | j ∈ S ω'}.indicator fun ω' ↦ X j ω' / ((S ω').card : ℝ)) ω =
      (Φ ω j).2 * (Φ ω j).1 / ∑ k : I, (Φ ω k).2
    rw [hsum]
    simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  simpa only [hlhs, hrhs] using hmap_int

/-- **Random-Subset Hölder's Inequality (set-integral form)**: if `(X i, 1_{i ∈ S})` has a
permutation-invariant joint law across `i : I` under a probability measure `μ`, `X ≥ 0`, and
`X j` is integrable, then
`∫ ω, randomSubsetGeomMean S X ω ∂μ ≤ 1 + card I * ∫ ω in {ω | j ∈ S ω}, X j ω / (S ω).card ∂μ`. -/
theorem integral_randomSubsetGeomMean_le_one_add_card_mul_setIntegral [Fintype I]
    [IsProbabilityMeasure μ] {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX_meas : ∀ i : I, Measurable (X i))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    (hexch : ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, ({ω' | σ i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) =
        μ.map (fun ω i ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)))
    (j : I) (hX_int : Integrable (X j) μ) :
    ∫ ω, randomSubsetGeomMean S X ω ∂μ ≤
      1 + (Fintype.card I : ℝ) * ∫ ω in {ω | j ∈ S ω}, X j ω / ((S ω).card : ℝ) ∂μ := by
  classical
  have hind : ∀ k : I, Measurable ({ω' | k ∈ S ω'}.indicator (1 : Ω → ℝ)) :=
    fun k ↦ measurable_const.indicator (hS k)
  have hcard : Measurable fun ω ↦ ((S ω).card : ℝ) := measurable_card_of_measurableSet hS
  have hX_int_all : ∀ i : I, Integrable (X i) μ := fun i ↦ by
    let σ : Equiv.Perm I := Equiv.swap j i
    let Φ : Ω → (I → ℝ × ℝ) := fun ω k ↦ (X k ω, ({ω' | k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)
    let Φσ : Ω → (I → ℝ × ℝ) :=
      fun ω k ↦ (X (σ k) ω, ({ω' | σ k ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun k ↦ (hX_meas k).prodMk (hind k)
    have hΦσ : Measurable Φσ := measurable_pi_iff.mpr fun k ↦ (hX_meas (σ k)).prodMk (hind (σ k))
    have hproj : Measurable fun p : I → ℝ × ℝ ↦ (p j).1 :=
      measurable_fst.comp (measurable_pi_apply j)
    have hint_map : Integrable (fun p : I → ℝ × ℝ ↦ (p j).1) (μ.map Φ) := by
      rw [integrable_map_measure hproj.aestronglyMeasurable hΦ.aemeasurable]; exact hX_int
    rw [← hexch σ, integrable_map_measure hproj.aestronglyMeasurable hΦσ.aemeasurable] at hint_map
    have heq_comp : ((fun p : I → ℝ × ℝ ↦ (p j).1) ∘ Φσ) = X i := by ext ω; simp [Φσ, σ]
    rwa [heq_comp] at hint_map
  have hdiv_int : ∀ i : I,
      Integrable (fun ω ↦ ({ω' | i ∈ S ω'}.indicator fun ω' ↦ X i ω' / ((S ω').card : ℝ)) ω) μ :=
    fun i ↦ by
      refine (hX_int_all i).mono'
        (((hX_meas i).div hcard).indicator (hS i)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hi
      · have hpos : (1 : ℝ) ≤ (S ω).card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
        rw [Real.norm_of_nonneg (div_nonneg (hX_nonneg i ω) (by positivity))]
        exact div_le_self (hX_nonneg i ω) hpos
      · simp [hX_nonneg i ω]
  have hsum_eq : (fun ω ↦ (∑ i ∈ S ω, X i ω) / ((S ω).card : ℝ)) =
      fun ω ↦ ∑ i : I, ({ω' | i ∈ S ω'}.indicator fun ω' ↦ X i ω' / ((S ω').card : ℝ)) ω := by
    ext ω
    rw [Finset.sum_div]
    have hsub : S ω = Finset.univ.filter (fun i ↦ i ∈ S ω) := by ext i; simp
    conv_lhs => rw [hsub]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply]
  have hsum_int : Integrable (fun ω ↦ (∑ i ∈ S ω, X i ω) / ((S ω).card : ℝ)) μ := by
    rw [hsum_eq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hdiv_int i
  have hrhs_int : Integrable (fun ω ↦ 1 + (∑ i ∈ S ω, X i ω) / ((S ω).card : ℝ)) μ :=
    (integrable_const 1).add hsum_int
  have hgm_int : Integrable (randomSubsetGeomMean S X) μ := by
    refine hrhs_int.mono' (measurable_randomSubsetGeomMean hS hX_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (randomSubsetGeomMean_nonneg fun i _ ↦ hX_nonneg i ω)]
    exact randomSubsetGeomMean_le_one_add_sum_div_card fun i _ ↦ hX_nonneg i ω
  calc ∫ ω, randomSubsetGeomMean S X ω ∂μ
      ≤ ∫ ω, (1 + (∑ i ∈ S ω, X i ω) / ((S ω).card : ℝ)) ∂μ :=
        integral_mono hgm_int hrhs_int fun ω ↦
          randomSubsetGeomMean_le_one_add_sum_div_card fun i _ ↦ hX_nonneg i ω
    _ = 1 + ∫ ω, (∑ i ∈ S ω, X i ω) / ((S ω).card : ℝ) ∂μ := by
        rw [integral_add (integrable_const 1) hsum_int, integral_const, probReal_univ, one_smul]
    _ = 1 + ∑ i : I, ∫ ω in {ω | i ∈ S ω}, X i ω / ((S ω).card : ℝ) ∂μ := by
        congr 1
        rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ hdiv_int i]
        exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (hS i)
    _ = 1 + (Fintype.card I : ℝ) * ∫ ω in {ω | j ∈ S ω}, X j ω / ((S ω).card : ℝ) ∂μ := by
        congr 1
        have hcongr : ∀ i : I, ∫ ω in {ω | i ∈ S ω}, X i ω / ((S ω).card : ℝ) ∂μ =
            ∫ ω in {ω | j ∈ S ω}, X j ω / ((S ω).card : ℝ) ∂μ :=
          fun i ↦ setIntegral_div_card_eq_of_perm hS hX_meas hexch i j
        simp_rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Random-Subset Hölder's Inequality (conditional-probability form)**: under permutation
invariance of `(X i, 1_{i ∈ S})`, for every `j : I` (unconditionally, including the degenerate
case `μ {ω | j ∈ S ω} = 0` where both sides equal `1`), the expectation of
`randomSubsetGeomMean S X` is at most
`(∫ (S ω).card ∂μ) * ∫ (X j / (S ω).card) ∂μ[|{j ∈ S}] + 1`. -/
theorem integral_randomSubsetGeomMean_le_integral_card_mul_cond_add_one [Finite I]
    [IsProbabilityMeasure μ] {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX_meas : ∀ i : I, Measurable (X i))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    (hexch : ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, ({ω' | σ i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)) =
        μ.map (fun ω i ↦ (X i ω, ({ω' | i ∈ S ω'}.indicator (1 : Ω → ℝ)) ω)))
    (j : I) (hX_int : Integrable (X j) μ) :
    ∫ ω, randomSubsetGeomMean S X ω ∂μ ≤
      (∫ ω, ((S ω).card : ℝ) ∂μ) *
        (∫ ω, X j ω / ((S ω).card : ℝ) ∂(μ[|{ω | j ∈ S ω}])) + 1 := by
  classical
  cases nonempty_fintype I
  have hset := integral_randomSubsetGeomMean_le_one_add_card_mul_setIntegral
    hS hX_meas hX_nonneg hexch j hX_int
  have hcard := measureReal_mem_mul_card_eq_integral_card hS hX_meas hexch j
  set A : Set Ω := {ω | j ∈ S ω}
  by_cases hμA : μ A = 0
  · have hcard0 : ∫ ω, ((S ω).card : ℝ) ∂μ = 0 := by rw [← hcard, Measure.real, hμA]; simp
    have hset0 : ∫ ω in A, X j ω / ((S ω).card : ℝ) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hμA, integral_zero_measure]
    rw [hcard0, zero_mul, zero_add]
    rwa [hset0, mul_zero, add_zero] at hset
  · have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
    have hcond_eq : ∫ ω, X j ω / ((S ω).card : ℝ) ∂(μ[|A]) =
        (μ.real A)⁻¹ * ∫ ω in A, X j ω / ((S ω).card : ℝ) ∂μ := by
      rw [_root_.ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        Measure.real]
    rw [hcond_eq, ← hcard]
    have hcancel : μ.real A * (Fintype.card I : ℝ) *
        ((μ.real A)⁻¹ * ∫ ω in A, X j ω / ((S ω).card : ℝ) ∂μ) =
        (Fintype.card I : ℝ) * ∫ ω in A, X j ω / ((S ω).card : ℝ) ∂μ := by
      field_simp [hreal_pos.ne']
    linarith

/-- Boolean-indicator (`decide (i ∈ S ω)`) form of Random-Subset Hölder's Inequality (set-integral
and conditional-probability bounds). -/
theorem integral_randomSubsetGeomMean_le_of_decide [Fintype I] [DecidableEq I]
    [IsProbabilityMeasure μ] {S : Ω → Finset I} {X : I → Ω → ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hX_meas : ∀ i : I, Measurable (X i))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    (hexch : ∀ σ : Equiv.Perm I,
      μ.map (fun ω i ↦ (X (σ i) ω, decide (σ i ∈ S ω))) =
        μ.map (fun ω i ↦ (X i ω, decide (i ∈ S ω))))
    (j : I) (hX_int : Integrable (X j) μ) :
    ∫ ω, randomSubsetGeomMean S X ω ∂μ ≤
        1 + (Fintype.card I : ℝ) * ∫ ω in {ω | j ∈ S ω}, X j ω / ((S ω).card : ℝ) ∂μ ∧
      ∫ ω, randomSubsetGeomMean S X ω ∂μ ≤
        (∫ ω, ((S ω).card : ℝ) ∂μ) *
          (∫ ω, X j ω / ((S ω).card : ℝ) ∂(μ[|{ω | j ∈ S ω}])) + 1 :=
  let hexch' := perm_indicator_of_decide hS hX_meas hexch
  ⟨integral_randomSubsetGeomMean_le_one_add_card_mul_setIntegral hS hX_meas hX_nonneg hexch' j
      hX_int,
    integral_randomSubsetGeomMean_le_integral_card_mul_cond_add_one hS hX_meas hX_nonneg hexch' j
      hX_int⟩

end Exchangeable

/-- Upper bound on the integral against a conditional probability measure `μ[|A]`: for any
nonnegative integrable `Z : Ω → ℝ` and any event `A` with `0 < δ ≤ μ.real A`,
`∫ ω, Z ω ∂(μ[|A]) ≤ (∫ ω, Z ω ∂μ) / δ`. -/
theorem integral_cond_le_div_of_measureReal_ge {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : Ω → ℝ} {A : Set Ω} {δ : ℝ}
    (hZ_int : Integrable Z μ) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hδ : 0 < δ) (hA : δ ≤ μ.real A) :
    ∫ ω, Z ω ∂(μ[|A]) ≤ (∫ ω, Z ω ∂μ) / δ := by
  have hμA_real_pos : 0 < μ.real A := hδ.trans_le hA
  rw [_root_.ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← Measure.real, ← div_eq_inv_mul]
  calc (∫ ω in A, Z ω ∂μ) / μ.real A
      ≤ (∫ ω, Z ω ∂μ) / μ.real A :=
        div_le_div_of_nonneg_right (setIntegral_le_integral hZ_int hZ_nonneg) hμA_real_pos.le
    _ ≤ (∫ ω, Z ω ∂μ) / δ := div_le_div_of_nonneg_left (integral_nonneg_of_ae hZ_nonneg) hδ hA

end RandomSubsetHolder

section InverseCardMoments

/-- Deterministic Hoeffding bound for a Bernoulli parameter `u ∈ [0, 1]`: for every `t ≥ 0` and
`0 ≤ p ≤ u ≤ 1`, `1 - u + u * exp (-t) ≤ exp (-p * t + t ^ 2 / 8)`. -/
private lemma one_sub_add_mul_exp_neg_le {u p t : ℝ} (hp0 : 0 ≤ p) (hpu : p ≤ u) (hu1 : u ≤ 1)
    (ht : 0 ≤ t) :
    1 - u + u * Real.exp (-t) ≤ Real.exp (-p * t + t ^ 2 / 8) := by
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  refine (show 1 - u + u * Real.exp (-t) ≤ 1 - p + p * Real.exp (-t) by nlinarith).trans ?_
  have hp1 : p ≤ 1 := hpu.trans hu1
  let ν₁ : Measure Bool := ENNReal.ofReal p • Measure.dirac true
  let ν₂ : Measure Bool := ENNReal.ofReal (1 - p) • Measure.dirac false
  have hν₁_fin : IsFiniteMeasure ν₁ := ⟨by simp [ν₁]⟩
  have hν₂_fin : IsFiniteMeasure ν₂ := ⟨by simp [ν₂]⟩
  let ν : Measure Bool := ν₁ + ν₂
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, ν₁, ν₂, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩
  let Z : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hZ_mean : ν[Z] = p := by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure,
      integral_dirac' Z true (measurable_of_finite Z).stronglyMeasurable,
      integral_dirac' Z false (measurable_of_finite Z).stronglyMeasurable]
    simp [Z, ENNReal.toReal_ofReal hp0]
  have hZ_Icc : ∀ᵐ b ∂ν, Z b ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun b ↦ by cases b <;> simp [Z]
  have hmgf := (_root_.ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (measurable_of_finite Z).aemeasurable hZ_Icc).mgf_le (-t)
  rw [hZ_mean] at hmgf
  have hmgf_eval : mgf (fun b ↦ Z b - p) ν (-t) =
      Real.exp (p * t) * (1 - p + p * Real.exp (-t)) := by
    rw [mgf, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ true (measurable_of_finite _).stronglyMeasurable,
      integral_dirac' _ false (measurable_of_finite _).stronglyMeasurable]
    simp only [Z, ↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg, neg_mul, neg_neg,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul]
    have h1 : Real.exp (-(t * (1 - p))) = Real.exp (p * t) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (t * p) = Real.exp (p * t) := by ring_nf
    rw [h1, h2]; ring
  have hparam : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * (-t) ^ 2 / 2 = t ^ 2 / 8 := by
    push_cast; simp only [sub_zero, norm_one]; ring
  rw [hmgf_eval, hparam] at hmgf
  have hmul : Real.exp (-p * t) * (Real.exp (p * t) * (1 - p + p * Real.exp (-t))) ≤
      Real.exp (-p * t) * Real.exp (t ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
  have hlhs : Real.exp (-p * t) * (Real.exp (p * t) * (1 - p + p * Real.exp (-t))) =
      1 - p + p * Real.exp (-t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rwa [hlhs, ← Real.exp_add] at hmul

private lemma prod_indicator_one_eq_biInter_indicator {I Ω : Type*} (A : I → Set Ω)
    (t : Finset I) :
    (fun ω ↦ ∏ i ∈ t, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) =
      (⋂ i ∈ t, A i).indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases hω : ∀ i ∈ t, ω ∈ A i
  · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr hω)]
    exact Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hω i hi) _
  · rw [Set.indicator_of_notMem fun hmem ↦ hω fun i hi ↦ Set.mem_iInter₂.mp hmem i hi]
    push Not at hω
    obtain ⟨i₀, hi₀, hnot₀⟩ := hω
    exact Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hnot₀ _)

/-- Conditional expectation factorization for a product of conditionally independent `{0, 1}`-valued
event indicators: if the indicator functions `1_{A i}` (`i : I`) are conditionally independent
given `m ≤ m₀`, then for every `s : Finset I` and `c : I → ℝ`,
`μ[∏ i ∈ s, (1 + c i * 1_{A i}) | m] =ᵐ[μ] ∏ i ∈ s, (1 + c i * μ[1_{A i} | m])`. -/
private lemma condExp_prod_one_add_mul_indicator_ae_eq {I Ω : Type*}
    {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : I → Set Ω}
    (hA : ∀ i : I, MeasurableSet (A i))
    (hCI : iCondIndepFun m hm (fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ))) μ)
    (c : I → ℝ) (s : Finset I) :
    μ[fun ω ↦ ∏ i ∈ s, (1 + c i * (A i).indicator (fun _ ↦ (1 : ℝ)) ω) | m] =ᵐ[μ]
      fun ω ↦ ∏ i ∈ s, (1 + c i * μ[(A i).indicator (fun _ ↦ (1 : ℝ)) | m] ω) := by
  classical
  have hind_meas : ∀ i : I, Measurable ((A i).indicator (fun _ ↦ (1 : ℝ))) :=
    fun i ↦ measurable_const.indicator (hA i)
  have hfac := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul
    (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) _ hind_meas).mp hCI
  have hinter_eq : ∀ t : Finset I,
      μ[fun ω ↦ ∏ i ∈ t, (A i).indicator (fun _ ↦ (1 : ℝ)) ω | m] =ᵐ[μ]
        fun ω ↦ ∏ i ∈ t, μ[(A i).indicator (fun _ ↦ (1 : ℝ)) | m] ω := fun t ↦ by
    have hpre : ∀ i : I, ((A i).indicator (fun _ ↦ (1 : ℝ))) ⁻¹' ({1} : Set ℝ) = A i := fun i ↦ by
      ext ω; simp [Set.indicator_apply]
    have hstep := hfac t (sets := fun _ ↦ ({1} : Set ℝ)) (fun _ _ ↦ measurableSet_singleton 1)
    simp only [hpre] at hstep
    rw [prod_indicator_one_eq_biInter_indicator A t]
    filter_upwards [hstep] with ω hω
    simpa only [Finset.prod_apply] using hω
  let term : Finset I → Ω → ℝ :=
    fun t ω ↦ (∏ i ∈ t, c i) * ∏ i ∈ t, (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hexpand_lhs : (fun ω ↦ ∏ i ∈ s, (1 + c i * (A i).indicator (fun _ ↦ (1 : ℝ)) ω)) =
      ∑ t ∈ s.powerset, term t := by
    ext ω
    simp only [Finset.sum_apply, term]
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_mul_distrib
  have hexpand_rhs :
      (fun ω ↦ ∏ i ∈ s, (1 + c i * μ[(A i).indicator (fun _ ↦ (1 : ℝ)) | m] ω)) =
      fun ω ↦ ∑ t ∈ s.powerset,
        (∏ i ∈ t, c i) * ∏ i ∈ t, μ[(A i).indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
    ext ω
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_mul_distrib
  have hint_term : ∀ t ∈ s.powerset, Integrable (term t) μ := fun t _ ↦ by
    refine Integrable.const_mul ?_ _
    rw [prod_indicator_one_eq_biInter_indicator A t]
    exact (integrable_const (1 : ℝ)).indicator
      (MeasurableSet.biInter t.countable_toSet fun i _ ↦ hA i)
  rw [hexpand_lhs, hexpand_rhs]
  refine (condExp_finsetSum hint_term m).trans ?_
  have hall : ∀ t ∈ s.powerset,
      μ[term t | m] =ᵐ[μ]
        fun ω ↦ (∏ i ∈ t, c i) * ∏ i ∈ t, μ[(A i).indicator (fun _ ↦ (1 : ℝ)) | m] ω :=
    fun t _ ↦ by
      have hterm_eq : term t =
          (∏ i ∈ t, c i) • fun ω ↦ ∏ i ∈ t, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
        ext ω; simp [term]
      rw [hterm_eq]
      filter_upwards [condExp_smul (∏ i ∈ t, c i)
        (fun ω ↦ ∏ i ∈ t, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) m, hinter_eq t] with ω h1 h2
      simpa only [Pi.smul_apply, smul_eq_mul, h2] using h1
  filter_upwards [(ae_ball_iff s.powerset.countable_toSet).mpr hall] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun t ht ↦ hω t ht

private lemma iCondIndepFun_indicator_of_decide {I Ω : Type*} [DecidableEq I]
    {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset I}
    (hCI : iCondIndepFun m hm (fun i ω ↦ decide (i ∈ S ω)) μ) :
    iCondIndepFun m hm (fun i ↦ ({ω | i ∈ S ω}).indicator (fun _ ↦ (1 : ℝ))) μ := by
  have heq : (fun i ↦ ({ω | i ∈ S ω}).indicator (fun _ ↦ (1 : ℝ))) =
      fun i ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω ↦ decide (i ∈ S ω)) := by
    funext i ω; by_cases h : i ∈ S ω <;> simp [h]
  rw [heq]
  exact Kernel.iIndepFun.comp hCI (fun _ b ↦ if b then (1 : ℝ) else 0)
    fun _ ↦ measurable_of_finite _

private lemma integrable_div_card_pow {I Ω : Type*} [Fintype I]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Finset I}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω}) (ℓ : ℕ) :
    Integrable (fun ω ↦ if 0 < (S ω).card
      then ((Fintype.card I : ℝ) / ((S ω).card : ℝ)) ^ ℓ else 0) μ := by
  have hcard_meas : Measurable fun ω ↦ ((S ω).card : ℝ) := measurable_card_of_measurableSet hS
  have hpos_meas : MeasurableSet {ω | 0 < (S ω).card} := by
    rw [show {ω | 0 < (S ω).card} = {ω | (0 : ℝ) < ((S ω).card : ℝ)} by ext ω; simp]
    exact measurableSet_lt measurable_const hcard_meas
  refine Integrable.of_bound
    (Measurable.ite hpos_meas ((measurable_const.div hcard_meas).pow_const ℓ)
      measurable_const).aestronglyMeasurable
    ((Fintype.card I : ℝ) ^ ℓ) (ae_of_all _ fun ω ↦ ?_)
  split_ifs with hpos
  · have hge1 : (1 : ℝ) ≤ (S ω).card := by exact_mod_cast Nat.succ_le_of_lt hpos
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hge1) ℓ
  · rw [norm_zero]; positivity

private lemma div_card_pow_le_indicator_add {I Ω : Type*} [Fintype I] [Nonempty I]
    {S : Ω → Finset I} {E : Set Ω} {p : ℝ} (hp0 : 0 < p) (ℓ : ℕ) {ω : Ω} (hωE : ω ∈ E) :
    (if 0 < (S ω).card then ((Fintype.card I : ℝ) / ((S ω).card : ℝ)) ^ ℓ else 0) ≤
      ((Fintype.card I : ℝ) ^ ℓ) *
        ({ω' | ω' ∈ E ∧ ((S ω').card : ℝ) ≤ (Fintype.card I : ℝ) * p / 2}).indicator
          (fun _ ↦ (1 : ℝ)) ω +
        (2 / p) ^ ℓ := by
  set N : ℝ := (Fintype.card I : ℝ)
  set B : Set Ω := {ω' | ω' ∈ E ∧ ((S ω').card : ℝ) ≤ N * p / 2}
  by_cases hle : ((S ω).card : ℝ) ≤ N * p / 2
  · have hωB : ω ∈ B := ⟨hωE, hle⟩
    rw [Set.indicator_of_mem hωB, mul_one]
    split_ifs with hpos
    · have hge1 : (1 : ℝ) ≤ (S ω).card := by exact_mod_cast Nat.succ_le_of_lt hpos
      have hpow_le : (N / ((S ω).card : ℝ)) ^ ℓ ≤ N ^ ℓ :=
        pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hge1) ℓ
      linarith [(by positivity : (0 : ℝ) ≤ (2 / p) ^ ℓ)]
    · positivity
  · have hωB : ω ∉ B := fun h ↦ hle h.2
    rw [Set.indicator_of_notMem hωB, mul_zero, zero_add]
    push Not at hle
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_pos_real : 0 < ((S ω).card : ℝ) := (by positivity : 0 < N * p / 2).trans hle
    have hpos : 0 < (S ω).card := Nat.cast_pos.mp hcard_pos_real
    simp only [hpos, ↓reduceIte]
    have hdiv_le : N / ((S ω).card : ℝ) ≤ 2 / p := by
      rw [div_le_div_iff₀ hcard_pos_real hp0]; linarith
    exact pow_le_pow_left₀ (by positivity) hdiv_le ℓ

/-- Exponential lower-tail concentration on an `m`-measurable event `E` for the cardinality of a
random subset `S : Ω → Finset I` whose membership indicators are conditionally independent given
`m ≤ m₀` and have conditional inclusion probability at least `p ∈ (0, 1]` a.e. on `E`:
`μ.real ({ω ∈ E | (S ω).card ≤ card I * p / 2}) ≤ exp (- card I * p ^ 2 / 2)`. -/
theorem measureReal_card_le_half_inter_le_exp_of_iCondIndepFun {I Ω : Type*} [Fintype I]
    {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset I} {E : Set Ω} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hE : MeasurableSet[m] E)
    (hCI : iCondIndepFun m hm (fun i ↦ ({ω | i ∈ S ω}).indicator (fun _ ↦ (1 : ℝ))) μ)
    (hp0 : 0 < p)
    (hprob : ∀ i : I, ∀ᵐ ω ∂μ, ω ∈ E →
      p ≤ μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    μ.real {ω | ω ∈ E ∧ ((S ω).card : ℝ) ≤ (Fintype.card I : ℝ) * p / 2} ≤
      Real.exp (-(Fintype.card I : ℝ) * p ^ 2 / 2) := by
  classical
  set N : ℝ := (Fintype.card I : ℝ)
  set t : ℝ := 2 * p
  have ht : 0 ≤ t := by positivity
  have hE₀ : MeasurableSet E := hm E hE
  have hexp_card_eq : (fun ω ↦ Real.exp (-t * ((S ω).card : ℝ))) =
      fun ω ↦ ∏ i : I,
        (1 + (Real.exp (-t) - 1) * ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω) := by
    ext ω
    rw [card_eq_sum_indicator S ω, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S ω <;> simp [hi]
  have hfac := condExp_prod_one_add_mul_indicator_ae_eq hm hS hCI
    (fun _ ↦ Real.exp (-t) - 1) Finset.univ
  rw [← hexp_card_eq] at hfac
  have hu_le_one : ∀ i : I, ∀ᵐ ω ∂μ,
      μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 := fun i ↦ by
    have hmono : μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ]
        μ[fun _ : Ω ↦ (1 : ℝ) | m] :=
      condExp_mono (m := m) (m₀ := m₀) ((integrable_const (1 : ℝ)).indicator (hS i))
        (integrable_const (1 : ℝ))
        (ae_of_all _ fun ω ↦ by by_cases hi : ω ∈ {ω' | i ∈ S ω'} <;> simp [hi])
    have hconst : μ[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
    filter_upwards [hmono] with ω hω
    simpa only [hconst] using hω
  have hcond_bound : ∀ᵐ ω ∂μ, ω ∈ E →
      μ[fun ω' ↦ Real.exp (-t * ((S ω').card : ℝ)) | m] ω ≤
        Real.exp (N * (-p * t + t ^ 2 / 8)) := by
    filter_upwards [hfac, ae_all_iff.mpr hprob, ae_all_iff.mpr hu_le_one] with ω hfac_ω hp_ω h1_ω
      hωE
    rw [hfac_ω]
    have hfactor : ∀ i ∈ (Finset.univ : Finset I),
        0 ≤ 1 + (Real.exp (-t) - 1) *
            μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω ∧
          1 + (Real.exp (-t) - 1) *
              μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤
            Real.exp (-p * t + t ^ 2 / 8) := fun i _ ↦ by
      set u := μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω
      have hpu : p ≤ u := hp_ω i hωE
      have hu1 : u ≤ 1 := h1_ω i
      rw [show 1 + (Real.exp (-t) - 1) * u = 1 - u + u * Real.exp (-t) by ring]
      exact ⟨by nlinarith [Real.exp_pos (-t)], one_sub_add_mul_exp_neg_le hp0.le hpu hu1 ht⟩
    calc ∏ i : I,
          (1 + (Real.exp (-t) - 1) * μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω)
        ≤ ∏ _i : I, Real.exp (-p * t + t ^ 2 / 8) :=
          Finset.prod_le_prod₀ (fun i hi ↦ (hfactor i hi).1) (fun i hi ↦ (hfactor i hi).2)
      _ = Real.exp (N * (-p * t + t ^ 2 / 8)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nsmul, nsmul_eq_mul]
  have hcard_meas : Measurable fun ω ↦ ((S ω).card : ℝ) := measurable_card_of_measurableSet hS
  have hexp_int : Integrable (fun ω ↦ Real.exp (-t * ((S ω).card : ℝ))) μ := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp (hcard_meas.const_mul (-t))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity))
  have hset_int_le : ∫ ω in E, Real.exp (-t * ((S ω).card : ℝ)) ∂μ ≤
      Real.exp (N * (-p * t + t ^ 2 / 8)) := by
    rw [← setIntegral_condExp hm hexp_int hE]
    calc ∫ ω in E, μ[fun ω' ↦ Real.exp (-t * ((S ω').card : ℝ)) | m] ω ∂μ
        ≤ ∫ _ω in E, Real.exp (N * (-p * t + t ^ 2 / 8)) ∂μ :=
          setIntegral_mono_on_ae integrable_condExp.integrableOn integrableOn_const hE₀ hcond_bound
      _ = μ.real E * Real.exp (N * (-p * t + t ^ 2 / 8)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (N * (-p * t + t ^ 2 / 8)) := by gcongr; exact measureReal_le_one
      _ = Real.exp (N * (-p * t + t ^ 2 / 8)) := one_mul _
  set B : Set Ω := {ω | ω ∈ E ∧ ((S ω).card : ℝ) ≤ N * p / 2}
  have hB_meas : MeasurableSet B := hE₀.inter (measurableSet_le hcard_meas measurable_const)
  calc μ.real B
      = ∫ _ω in B, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ω in B, Real.exp (t * (N * p / 2)) * Real.exp (-t * ((S ω).card : ℝ)) ∂μ := by
        refine setIntegral_mono_on integrableOn_const ((hexp_int.const_mul _).integrableOn)
          hB_meas fun ω hω ↦ ?_
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [hω.2])
    _ = Real.exp (t * (N * p / 2)) * ∫ ω in B, Real.exp (-t * ((S ω).card : ℝ)) ∂μ :=
        integral_const_mul _ _
    _ ≤ Real.exp (t * (N * p / 2)) * ∫ ω in E, Real.exp (-t * ((S ω).card : ℝ)) ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_mono_set hexp_int.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hω ↦ hω.1)
    _ ≤ Real.exp (t * (N * p / 2)) * Real.exp (N * (-p * t + t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hset_int_le (Real.exp_pos _).le
    _ = Real.exp (-N * p ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; simp only [t]; ring

/-- Tight set-integral inverse-cardinality moment bound on an `m`-measurable event `E`, retaining
the event probability factor `μ.real E * (2 / p) ^ ℓ`. -/
theorem setIntegral_div_card_pow_le_measureReal_mul_of_iCondIndepFun {I Ω : Type*} [Fintype I]
    {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset I} {E : Set Ω} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hE : MeasurableSet[m] E)
    (hCI : iCondIndepFun m hm (fun i ↦ ({ω | i ∈ S ω}).indicator (fun _ ↦ (1 : ℝ))) μ)
    (hp0 : 0 < p)
    (hprob : ∀ i : I, ∀ᵐ ω ∂μ, ω ∈ E →
      p ≤ μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω)
    (ℓ : ℕ) :
    ∫ ω in E, (if 0 < (S ω).card then ((Fintype.card I : ℝ) / ((S ω).card : ℝ)) ^ ℓ else 0) ∂μ ≤
      ((Fintype.card I : ℝ) ^ ℓ) * Real.exp (-(Fintype.card I : ℝ) * p ^ 2 / 2) +
        μ.real E * (2 / p) ^ ℓ := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · have hempty : ∀ ω, (S ω).card = 0 := fun ω ↦ Finset.card_eq_zero.mpr (Subsingleton.elim _ _)
    simp only [hempty, lt_self_iff_false, ↓reduceIte, integral_zero]
    positivity
  set N : ℝ := (Fintype.card I : ℝ)
  set B : Set Ω := {ω | ω ∈ E ∧ ((S ω).card : ℝ) ≤ N * p / 2}
  have hE₀ : MeasurableSet E := hm E hE
  have hB_meas : MeasurableSet B :=
    hE₀.inter (measurableSet_le (measurable_card_of_measurableSet hS) measurable_const)
  have hB_sub : B ⊆ E := fun _ h ↦ h.1
  have hrhs_int : Integrable (fun ω ↦ N ^ ℓ * B.indicator (fun _ ↦ (1 : ℝ)) ω + (2 / p) ^ ℓ) μ :=
    (((integrable_const (1 : ℝ)).indicator hB_meas).const_mul (N ^ ℓ)).add (integrable_const _)
  calc ∫ ω in E, (if 0 < (S ω).card then (N / ((S ω).card : ℝ)) ^ ℓ else 0) ∂μ
      ≤ ∫ ω in E, (N ^ ℓ * B.indicator (fun _ ↦ (1 : ℝ)) ω + (2 / p) ^ ℓ) ∂μ :=
        setIntegral_mono_on (integrable_div_card_pow hS ℓ).integrableOn hrhs_int.integrableOn hE₀
          fun _ hωE ↦ div_card_pow_le_indicator_add hp0 ℓ hωE
    _ = N ^ ℓ * ∫ ω in E, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ + μ.real E * (2 / p) ^ ℓ := by
        rw [integral_add
          ((((integrable_const (1 : ℝ)).indicator hB_meas).const_mul (N ^ ℓ)).integrableOn)
          integrableOn_const, integral_const_mul, setIntegral_const, smul_eq_mul]
    _ = N ^ ℓ * μ.real B + μ.real E * (2 / p) ^ ℓ := by
        congr 2
        rw [setIntegral_indicator hB_meas, Set.inter_eq_right.mpr hB_sub,
          setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ N ^ ℓ * Real.exp (-N * p ^ 2 / 2) + μ.real E * (2 / p) ^ ℓ := by
        gcongr
        exact measureReal_card_le_half_inter_le_exp_of_iCondIndepFun hm hS hE hCI hp0 hprob

/-- Non-asymptotic inverse-cardinality moment bound on an `m`-measurable event `E` under
conditional independence of the membership indicators given `m ≤ m₀`: for every `ℓ : ℕ`,
the set integral of `(card I / (S ω).card) ^ ℓ` (with value `0` when `S ω = ∅`) over `E` is at
most `(card I) ^ ℓ * exp (- card I * p ^ 2 / 2) + (2 / p) ^ ℓ`. -/
theorem setIntegral_div_card_pow_le_of_iCondIndepFun {I Ω : Type*} [Fintype I]
    {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset I} {E : Set Ω} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hE : MeasurableSet[m] E)
    (hCI : iCondIndepFun m hm (fun i ↦ ({ω | i ∈ S ω}).indicator (fun _ ↦ (1 : ℝ))) μ)
    (hp0 : 0 < p)
    (hprob : ∀ i : I, ∀ᵐ ω ∂μ, ω ∈ E →
      p ≤ μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω)
    (ℓ : ℕ) :
    ∫ ω in E, (if 0 < (S ω).card then ((Fintype.card I : ℝ) / ((S ω).card : ℝ)) ^ ℓ else 0) ∂μ ≤
      ((Fintype.card I : ℝ) ^ ℓ) * Real.exp (-(Fintype.card I : ℝ) * p ^ 2 / 2) +
        (2 / p) ^ ℓ :=
  (setIntegral_div_card_pow_le_measureReal_mul_of_iCondIndepFun hm hS hE hCI hp0 hprob ℓ).trans <|
    by nlinarith [measureReal_le_one (μ := μ) (s := E), (by positivity : (0 : ℝ) ≤ (2 / p) ^ ℓ)]

/-- Boolean-indicator (`decide (i ∈ S ω)`) form of `setIntegral_div_card_pow_le_of_iCondIndepFun`.
-/
theorem setIntegral_div_card_pow_le_of_iCondIndepFun_decide {I Ω : Type*} [Fintype I]
    [DecidableEq I] {m m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset I} {E : Set Ω} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hE : MeasurableSet[m] E)
    (hCI : iCondIndepFun m hm (fun i ω ↦ decide (i ∈ S ω)) μ)
    (hp0 : 0 < p)
    (hprob : ∀ i : I, ∀ᵐ ω ∂μ, ω ∈ E →
      p ≤ μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω)
    (ℓ : ℕ) :
    ∫ ω in E, (if 0 < (S ω).card then ((Fintype.card I : ℝ) / ((S ω).card : ℝ)) ^ ℓ else 0) ∂μ ≤
      ((Fintype.card I : ℝ) ^ ℓ) * Real.exp (-(Fintype.card I : ℝ) * p ^ 2 / 2) +
        (2 / p) ^ ℓ :=
  setIntegral_div_card_pow_le_of_iCondIndepFun hm hS hE
    (iCondIndepFun_indicator_of_decide hm hCI) hp0 hprob ℓ

/-- Unconditional exponential lower-tail concentration for the cardinality of a random subset
`S : Ω → Finset I` with mutually independent membership events `{ω | i ∈ S ω}` of probability at
least `p > 0` (requiring no `[StandardBorelSpace Ω]`):
`μ.real {ω | (S ω).card ≤ card I * p / 2} ≤ exp (- card I * p ^ 2 / 2)`. -/
theorem measureReal_card_le_half_le_exp_of_iIndepSet {I Ω : Type*} [Fintype I]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Finset I} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hindep : iIndepSet (fun i ↦ {ω | i ∈ S ω}) μ)
    (hp0 : 0 < p)
    (hprob : ∀ i : I, p ≤ μ.real {ω | i ∈ S ω}) :
    μ.real {ω | ((S ω).card : ℝ) ≤ (Fintype.card I : ℝ) * p / 2} ≤
      Real.exp (-(Fintype.card I : ℝ) * p ^ 2 / 2) := by
  classical
  set N : ℝ := (Fintype.card I : ℝ)
  set t : ℝ := 2 * p
  have ht : 0 ≤ t := by positivity
  have hcard_meas : Measurable fun ω ↦ ((S ω).card : ℝ) := measurable_card_of_measurableSet hS
  have hexp_int : Integrable (fun ω ↦ Real.exp (-t * ((S ω).card : ℝ))) μ := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp (hcard_meas.const_mul (-t))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity))
  have hindep_exp :
      iIndepFun (fun i ω ↦ Real.exp (-t * ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω)) μ :=
    (hindep.iIndepFun_indicator (β := ℝ) (m := inferInstance)).comp
      (fun _ x ↦ Real.exp (-t * x)) fun _ ↦ Real.measurable_exp.comp (measurable_id.const_mul (-t))
  have hmgf_eq : ∫ ω, Real.exp (-t * ((S ω).card : ℝ)) ∂μ =
      ∏ i : I, (1 - μ.real {ω | i ∈ S ω} + μ.real {ω | i ∈ S ω} * Real.exp (-t)) := by
    have hprod_eq : (fun ω ↦ Real.exp (-t * ((S ω).card : ℝ))) =
        fun ω ↦ ∏ i : I, Real.exp (-t * ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω) := by
      ext ω; rw [card_eq_sum_indicator S ω, Finset.mul_sum, Real.exp_sum]
    rw [hprod_eq, hindep_exp.integral_fun_prod_eq_prod_integral
      fun i ↦ (Real.measurable_exp.comp
        ((measurable_const.indicator (hS i)).const_mul (-t))).aestronglyMeasurable]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcoord : (fun ω ↦ Real.exp (-t * ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω)) =
        fun ω ↦ 1 + (Real.exp (-t) - 1) * ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω := by
      ext ω; by_cases hi : i ∈ S ω <;> simp [hi]
    rw [hcoord, integral_add (integrable_const 1)
      (((integrable_const (1 : ℝ)).indicator (hS i)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      show ∫ a, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) a ∂μ = μ.real {ω | i ∈ S ω} from
        integral_indicator_one (hS i)]
    ring
  have hmgf_le : ∫ ω, Real.exp (-t * ((S ω).card : ℝ)) ∂μ ≤
      Real.exp (N * (-p * t + t ^ 2 / 8)) := by
    rw [hmgf_eq]
    have hfactor : ∀ i ∈ (Finset.univ : Finset I),
        0 ≤ 1 - μ.real {ω | i ∈ S ω} + μ.real {ω | i ∈ S ω} * Real.exp (-t) ∧
          1 - μ.real {ω | i ∈ S ω} + μ.real {ω | i ∈ S ω} * Real.exp (-t) ≤
            Real.exp (-p * t + t ^ 2 / 8) := fun i _ ↦ by
      exact ⟨by nlinarith [measureReal_le_one (μ := μ) (s := {ω | i ∈ S ω}),
          measureReal_nonneg (μ := μ) (s := {ω | i ∈ S ω}), Real.exp_pos (-t)],
        one_sub_add_mul_exp_neg_le hp0.le (hprob i) measureReal_le_one ht⟩
    calc ∏ i : I, (1 - μ.real {ω | i ∈ S ω} + μ.real {ω | i ∈ S ω} * Real.exp (-t))
        ≤ ∏ _i : I, Real.exp (-p * t + t ^ 2 / 8) :=
          Finset.prod_le_prod₀ (fun i hi ↦ (hfactor i hi).1) (fun i hi ↦ (hfactor i hi).2)
      _ = Real.exp (N * (-p * t + t ^ 2 / 8)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nsmul, nsmul_eq_mul]
  set B : Set Ω := {ω | ((S ω).card : ℝ) ≤ N * p / 2}
  have hB_meas : MeasurableSet B := measurableSet_le hcard_meas measurable_const
  calc μ.real B
      = ∫ _ω in B, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ω in B, Real.exp (t * (N * p / 2)) * Real.exp (-t * ((S ω).card : ℝ)) ∂μ := by
        refine setIntegral_mono_on integrableOn_const ((hexp_int.const_mul _).integrableOn)
          hB_meas fun ω hω ↦ ?_
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [show ((S ω).card : ℝ) ≤ N * p / 2 from hω])
    _ = Real.exp (t * (N * p / 2)) * ∫ ω in B, Real.exp (-t * ((S ω).card : ℝ)) ∂μ :=
        integral_const_mul _ _
    _ ≤ Real.exp (t * (N * p / 2)) * ∫ ω, Real.exp (-t * ((S ω).card : ℝ)) ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_le_integral hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    _ ≤ Real.exp (t * (N * p / 2)) * Real.exp (N * (-p * t + t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
    _ = Real.exp (-N * p ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; simp only [t]; ring

/-- Unconditional mutually-independent inverse-cardinality moment bound (without requiring
`[StandardBorelSpace Ω]`): if the events `{ω | i ∈ S ω}` (`i : I`) are mutually independent under
`μ` with `0 < p ≤ μ.real {ω | i ∈ S ω}` for all `i : I`, then for every `ℓ : ℕ`, the expectation
of `(card I / (S ω).card) ^ ℓ` (with value `0` on `S ω = ∅`) is bounded by
`(card I) ^ ℓ * exp (- card I * p ^ 2 / 2) + (2 / p) ^ ℓ`. -/
theorem integral_div_card_pow_le_of_iIndepSet {I Ω : Type*} [Fintype I]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Finset I} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hindep : iIndepSet (fun i ↦ {ω | i ∈ S ω}) μ)
    (hp0 : 0 < p)
    (hprob : ∀ i : I, p ≤ μ.real {ω | i ∈ S ω})
    (ℓ : ℕ) :
    ∫ ω, (if 0 < (S ω).card then ((Fintype.card I : ℝ) / ((S ω).card : ℝ)) ^ ℓ else 0) ∂μ ≤
      ((Fintype.card I : ℝ) ^ ℓ) * Real.exp (-(Fintype.card I : ℝ) * p ^ 2 / 2) +
        (2 / p) ^ ℓ := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · have hempty : ∀ ω, (S ω).card = 0 := fun ω ↦ Finset.card_eq_zero.mpr (Subsingleton.elim _ _)
    simp only [hempty, lt_self_iff_false, ↓reduceIte, integral_zero]
    positivity
  set N : ℝ := (Fintype.card I : ℝ)
  set B : Set Ω := {ω | ((S ω).card : ℝ) ≤ N * p / 2}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (measurable_card_of_measurableSet hS) measurable_const
  have hB_univ : {ω : Ω | ω ∈ (Set.univ : Set Ω) ∧ ((S ω).card : ℝ) ≤ N * p / 2} = B := by
    ext ω; simp [B]
  have hrhs_int : Integrable (fun ω ↦ N ^ ℓ * B.indicator (fun _ ↦ (1 : ℝ)) ω + (2 / p) ^ ℓ) μ :=
    (((integrable_const (1 : ℝ)).indicator hB_meas).const_mul (N ^ ℓ)).add (integrable_const _)
  calc ∫ ω, (if 0 < (S ω).card then (N / ((S ω).card : ℝ)) ^ ℓ else 0) ∂μ
      ≤ ∫ ω, (N ^ ℓ * B.indicator (fun _ ↦ (1 : ℝ)) ω + (2 / p) ^ ℓ) ∂μ :=
        integral_mono (integrable_div_card_pow hS ℓ) hrhs_int fun ω ↦ by
          simpa only [N, hB_univ] using
            div_card_pow_le_indicator_add (I := I) (S := S) (E := Set.univ) (ω := ω) hp0 ℓ trivial
    _ = N ^ ℓ * μ.real B + (2 / p) ^ ℓ := by
        rw [integral_add (((integrable_const (1 : ℝ)).indicator hB_meas).const_mul (N ^ ℓ))
          (integrable_const _), integral_const_mul,
          show ∫ a, B.indicator (fun _ ↦ (1 : ℝ)) a ∂μ = μ.real B from
            integral_indicator_one hB_meas,
          integral_const, probReal_univ, one_smul]
    _ ≤ N ^ ℓ * Real.exp (-N * p ^ 2 / 2) + (2 / p) ^ ℓ := by
        gcongr
        exact measureReal_card_le_half_le_exp_of_iIndepSet hS hindep hp0 hprob

/-- Lower bound on expected cardinality: if each membership event satisfies
`p ≤ μ.real {ω | i ∈ S ω}`, then `Fintype.card I * p ≤ ∫ ω, ((S ω).card : ℝ) ∂μ`. -/
theorem card_mul_le_integral_card {I Ω : Type*} [Fintype I]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → Finset I} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hprob : ∀ i : I, p ≤ μ.real {ω | i ∈ S ω}) :
    (Fintype.card I : ℝ) * p ≤ ∫ ω, ((S ω).card : ℝ) ∂μ := by
  classical
  rw [show (fun ω ↦ ((S ω).card : ℝ)) =
      fun ω ↦ ∑ i : I, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω from
    funext (card_eq_sum_indicator S),
    integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hS i)]
  calc (Fintype.card I : ℝ) * p
      = ∑ _i : I, p := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ i : I, μ.real {ω | i ∈ S ω} := Finset.sum_le_sum fun i _ ↦ hprob i
    _ = ∑ i : I, ∫ ω, ({ω' | i ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (hS i)).symm

/-- Conditional-expectation form of `card_mul_le_integral_card`: if each membership indicator has
conditional expectation at least `p` almost everywhere on `Ω`, then
`Fintype.card I * p ≤ ∫ ω, ((S ω).card : ℝ) ∂μ`. -/
theorem card_mul_le_integral_card_of_condExp {I Ω : Type*} [Fintype I]
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Finset I} {p : ℝ}
    (hS : ∀ i : I, MeasurableSet {ω | i ∈ S ω})
    (hprob : ∀ i : I, ∀ᵐ ω ∂μ, p ≤ μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    (Fintype.card I : ℝ) * p ≤ ∫ ω, ((S ω).card : ℝ) ∂μ := by
  refine card_mul_le_integral_card hS fun i ↦ ?_
  calc p = ∫ _ω, p ∂μ := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, μ[({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ :=
        integral_mono_ae (integrable_const p) integrable_condExp (hprob i)
    _ = ∫ ω, ({ω' | i ∈ S ω'}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := integral_condExp hm
    _ = μ.real {ω | i ∈ S ω} := integral_indicator_one (hS i)

/-- Asymptotic inverse-cardinality moment bound: let `(Ω n, μ n)` be a sequence of standard Borel
probability spaces, `I n` finite index types with `Fintype.card (I n) → ∞`,
`S n : Ω n → Finset (I n)` random subsets, and `E n` `m n`-measurable
events (`m n ≤ m₀ n`). Assume on `E n` the membership indicators are conditionally independent
given `m n` with conditional inclusion probability at least `p > 0`, and on `(E n)ᶜ` each
`S n ω` is either empty or `Finset.univ`. Then for every `ℓ : ℕ`, the inverse-cardinality
`ℓ`-th moments are eventually bounded by `max 1 ((2 / p) ^ ℓ) + 1` (hence bounded above in `ℝ`),
and their `EReal` `limsup` is at most `max 1 ((2 / p) ^ ℓ)`. -/
theorem limsup_integral_div_card_pow_le_of_iCondIndepFun
    {I Ω : ℕ → Type*} [∀ n, Fintype (I n)]
    {m m₀ : ∀ n, MeasurableSpace (Ω n)} [∀ n, StandardBorelSpace (Ω n)]
    (hm : ∀ n, m n ≤ m₀ n)
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S : ∀ n, Ω n → Finset (I n)} {E : ∀ n, Set (Ω n)} {p : ℝ}
    (hcard_top : Tendsto (fun n ↦ (Fintype.card (I n) : ℝ)) atTop atTop)
    (hS : ∀ n (i : I n), MeasurableSet {ω | i ∈ S n ω})
    (hE : ∀ n, MeasurableSet[m n] (E n))
    (hCI : ∀ n, iCondIndepFun (m n) (hm n)
      (fun i ↦ ({ω | i ∈ S n ω}).indicator (fun _ ↦ (1 : ℝ))) (μ n))
    (hp0 : 0 < p)
    (hprob : ∀ n (i : I n), ∀ᵐ ω ∂(μ n), ω ∈ E n →
      p ≤ (μ n)[({ω' | i ∈ S n ω'}).indicator (fun _ ↦ (1 : ℝ)) | m n] ω)
    (hcompl : ∀ n, ∀ᵐ ω ∂(μ n), ω ∉ E n → S n ω = ∅ ∨ S n ω = Finset.univ)
    (ℓ : ℕ) :
    (∀ᶠ n in atTop,
      ∫ ω, (if 0 < (S n ω).card then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0)
        ∂(μ n) ≤ max 1 ((2 / p) ^ ℓ) + 1) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦
      ∫ ω, (if 0 < (S n ω).card then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0)
        ∂(μ n)) ∧
    Filter.limsup (fun n ↦
      ((∫ ω, (if 0 < (S n ω).card
        then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0) ∂(μ n) : ℝ) : EReal))
      atTop ≤ ((max 1 ((2 / p) ^ ℓ) : ℝ) : EReal) := by
  classical
  set C : ℝ := max 1 ((2 / p) ^ ℓ)
  have hpoint : ∀ n : ℕ,
      ∫ ω, (if 0 < (S n ω).card then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0)
        ∂(μ n) ≤
        ((Fintype.card (I n) : ℝ) ^ ℓ) * Real.exp (-(Fintype.card (I n) : ℝ) * p ^ 2 / 2) +
          C := fun n ↦ by
    set N : ℝ := (Fintype.card (I n) : ℝ)
    let Y : Ω n → ℝ := fun ω ↦ if 0 < (S n ω).card then (N / ((S n ω).card : ℝ)) ^ ℓ else 0
    have hY_int : Integrable Y (μ n) := integrable_div_card_pow (hS n) ℓ
    have hE₀ : MeasurableSet (E n) := hm n (E n) (hE n)
    rw [← integral_add_compl hE₀ hY_int]
    have hpartE := setIntegral_div_card_pow_le_measureReal_mul_of_iCondIndepFun
      (hm n) (hS n) (hE n) (hCI n) hp0 (hprob n) ℓ
    have hpartC : ∫ ω in (E n)ᶜ, Y ω ∂(μ n) ≤ (μ n).real (E n)ᶜ := by
      calc ∫ ω in (E n)ᶜ, Y ω ∂(μ n)
          ≤ ∫ _ω in (E n)ᶜ, (1 : ℝ) ∂(μ n) := by
            refine setIntegral_mono_on_ae hY_int.integrableOn integrableOn_const hE₀.compl ?_
            filter_upwards [hcompl n] with ω hω hωC
            rcases hω hωC with hempty | huniv
            · simp [Y, hempty]
            · dsimp only [Y]
              rw [huniv, Finset.card_univ]
              split_ifs with hpos
              · rw [div_self (Nat.cast_pos.mpr hpos).ne', one_pow]
              · exact zero_le_one
        _ = (μ n).real (E n)ᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hsum_prob : (μ n).real (E n) + (μ n).real (E n)ᶜ = 1 := by
      rw [probReal_compl_eq_one_sub hE₀]; ring
    have hconvex : (μ n).real (E n) * (2 / p) ^ ℓ + (μ n).real (E n)ᶜ ≤ C := by
      calc (μ n).real (E n) * (2 / p) ^ ℓ + (μ n).real (E n)ᶜ
          ≤ (μ n).real (E n) * C + (μ n).real (E n)ᶜ * C := by
            have h1 : (μ n).real (E n) * (2 / p) ^ ℓ ≤ (μ n).real (E n) * C :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) measureReal_nonneg
            have h2 : (μ n).real (E n)ᶜ * 1 ≤ (μ n).real (E n)ᶜ * C :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) measureReal_nonneg
            linarith
        _ = ((μ n).real (E n) + (μ n).real (E n)ᶜ) * C := by ring
        _ = C := by rw [hsum_prob, one_mul]
    linarith
  have hdecay : Tendsto (fun n ↦
      ((Fintype.card (I n) : ℝ) ^ ℓ) * Real.exp (-(Fintype.card (I n) : ℝ) * p ^ 2 / 2))
      atTop (𝓝 0) := by
    have hcomp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ℓ : ℝ) (p ^ 2 / 2)
      (by positivity)).comp hcard_top
    refine hcomp.congr' ?_
    filter_upwards [hcard_top.eventually_ge_atTop 0] with n _
    simp only [Function.comp_apply, Real.rpow_natCast]
    congr 2; ring
  have hev : ∀ᶠ n in atTop,
      ∫ ω, (if 0 < (S n ω).card then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0)
        ∂(μ n) ≤ C + 1 := by
    filter_upwards [hdecay.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    linarith [hpoint n]
  refine ⟨hev, ⟨C + 1, hev⟩, ?_⟩
  have hlim_rhs : Tendsto (fun n ↦
        ((((Fintype.card (I n) : ℝ) ^ ℓ) * Real.exp (-(Fintype.card (I n) : ℝ) * p ^ 2 / 2) +
          C : ℝ) : EReal))
      atTop (𝓝 (C : EReal)) := by
    have hreal : Tendsto (fun n ↦
        ((Fintype.card (I n) : ℝ) ^ ℓ) * Real.exp (-(Fintype.card (I n) : ℝ) * p ^ 2 / 2) + C)
        atTop (𝓝 C) := by simpa using hdecay.add_const C
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  rw [← hlim_rhs.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hpoint n))

/-- Boolean-indicator (`decide (i ∈ S n ω)`) form of
`limsup_integral_div_card_pow_le_of_iCondIndepFun`. -/
theorem limsup_integral_div_card_pow_le_of_iCondIndepFun_decide
    {I Ω : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    {m m₀ : ∀ n, MeasurableSpace (Ω n)} [∀ n, StandardBorelSpace (Ω n)]
    (hm : ∀ n, m n ≤ m₀ n)
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S : ∀ n, Ω n → Finset (I n)} {E : ∀ n, Set (Ω n)} {p : ℝ}
    (hcard_top : Tendsto (fun n ↦ (Fintype.card (I n) : ℝ)) atTop atTop)
    (hS : ∀ n (i : I n), MeasurableSet {ω | i ∈ S n ω})
    (hE : ∀ n, MeasurableSet[m n] (E n))
    (hCI : ∀ n, iCondIndepFun (m n) (hm n) (fun i ω ↦ decide (i ∈ S n ω)) (μ n))
    (hp0 : 0 < p)
    (hprob : ∀ n (i : I n), ∀ᵐ ω ∂(μ n), ω ∈ E n →
      p ≤ (μ n)[({ω' | i ∈ S n ω'}).indicator (fun _ ↦ (1 : ℝ)) | m n] ω)
    (hcompl : ∀ n, ∀ᵐ ω ∂(μ n), ω ∉ E n → S n ω = ∅ ∨ S n ω = Finset.univ)
    (ℓ : ℕ) :
    (∀ᶠ n in atTop,
      ∫ ω, (if 0 < (S n ω).card then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0)
        ∂(μ n) ≤ max 1 ((2 / p) ^ ℓ) + 1) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦
      ∫ ω, (if 0 < (S n ω).card then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0)
        ∂(μ n)) ∧
    Filter.limsup (fun n ↦
      ((∫ ω, (if 0 < (S n ω).card
        then ((Fintype.card (I n) : ℝ) / ((S n ω).card : ℝ)) ^ ℓ else 0) ∂(μ n) : ℝ) : EReal))
      atTop ≤ ((max 1 ((2 / p) ^ ℓ) : ℝ) : EReal) :=
  limsup_integral_div_card_pow_le_of_iCondIndepFun hm hcard_top hS hE
    (fun n ↦ iCondIndepFun_indicator_of_decide (hm n) (hCI n)) hp0 hprob hcompl ℓ

end InverseCardMoments

end PaperLib.ProbabilityTheory
