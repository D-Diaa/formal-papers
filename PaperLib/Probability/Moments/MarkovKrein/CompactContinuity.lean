/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.MarkovKrein.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Independence.InfinitePi

/-!
# Moment Determinacy and Weak Continuity of the Markov--Krein Transform on Compact Intervals

Portmanteau closed-interval concentration inheritance, Weierstrass polynomial moment determinacy
and weak convergence on closed bounded intervals `[a, b]`, the Sethuraman polynomial moment
recursion for `PaperLib.ProbabilityTheory.markovKreinTransform`, and weak continuity of the
Markov--Krein transform along families of probability measures supported on a common compact
interval `[a, b]`, together with concrete `[Nontrivial]` positive and sharpness witnesses,
formalized under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.markovKreinProbMeasure`: bundled `ProbabilityMeasure ℝ`
  Markov--Krein transform of order `c > 0` for a measure `μ` with finite logarithmic moment.

## Main results

* `PaperLib.ProbabilityTheory.HasFiniteLogMoment.of_compl_Icc_eq_zero`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto`: finite logarithmic
  moment and Portmanteau inheritance of concentration on `[a, b]`.
* `PaperLib.MeasureTheory.eq_of_forall_integral_pow_eq_of_compl_Icc_eq_zero` and
  `PaperLib.MeasureTheory`'s
  `tendsto_probabilityMeasure_of_forall_tendsto_integral_pow_of_compl_Icc_eq_zero`:
  Weierstrass polynomial moment determinacy for finite measures and weak convergence criterion for
  probability measures concentrated on `[a, b]`.
* `PaperLib.ProbabilityTheory.markovKreinProbMeasure_def`,
  `PaperLib.ProbabilityTheory.coe_markovKreinProbMeasure`,
  `PaperLib.ProbabilityTheory.map_affineStep_markovKreinTransform`,
  `PaperLib.ProbabilityTheory.one_sub_integral_one_sub_pow_betaMeasure_pos`,
  `PaperLib.ProbabilityTheory.integral_pow_markovKreinTransform_recursion`,
  `PaperLib.ProbabilityTheory.integral_id_markovKreinTransform_of_compl_Icc_eq_zero`,
  `PaperLib.ProbabilityTheory.tendsto_integral_pow_markovKreinTransform_of_tendsto`:
  defining equation and coercion for `markovKreinProbMeasure`, single-step affine fixed-point
  law, positivity of the Beta stick-contraction gap, Sethuraman polynomial moment recursion, first
  moment identity, and moment convergence along weakly converging laws on `[a, b]`.
* `PaperLib.ProbabilityTheory.tendsto_markovKreinTransform_of_tendsto_of_compl_Icc_eq_zero`,
  `PaperLib.ProbabilityTheory.tendsto_markovKreinTransform_eventually_of_compl_Icc_eq_zero`,
  `PaperLib.ProbabilityTheory.tendsto_markovKreinTransform_nat_of_compl_Icc_eq_zero`:
  weak continuity of `markovKreinTransform` on a common closed bounded interval `[a, b]`.
* `PaperLib.ProbabilityTheory.tendsto_markovKreinTransform_dirac_inv_succ`,
  `PaperLib.ProbabilityTheory.exists_tendsto_not_tendsto_integral_id_markovKreinTransform`:
  concrete `[Nontrivial]` positive and unbounded-support sharpness witnesses on `ℝ`.

## Implementation notes

tex` for a companion
exposition with Two-Anchor `\lean{...}` cross-references.

## References

* M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*, Transl. Math.
  Monogr. **50**, Amer. Math. Soc., 1977, doi:10.1090/mmono/050.
* N. I. Akhiezer, *The Classical Moment Problem and Some Related Questions in Analysis*, Soc.
  Indust. Appl. Math., 2020, doi:10.1137/1.9781611976397.
* S. Kerov, *Interlacing measures*, Amer. Math. Soc. Transl. Ser. 2 **181**, Amer. Math. Soc.,
  1997, doi:10.1090/trans2/181/02.
* D. M. Cifarelli and E. Regazzini, *Distribution Functions of Means of a Dirichlet Process*,
  Ann. Statist. **18** (1990), 429--442, doi:10.1214/aos/1176347509.
* A. Lijoi and E. Regazzini, *Means of a Dirichlet process and multiple hypergeometric functions*,
  Ann. Probab. **32** (2004), 1469--1495, doi:10.1214/009117904000000270.
-/

public section

noncomputable section

open Filter Function _root_.MeasureTheory _root_.ProbabilityTheory Polynomial Set TauCeti
  TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### Portmanteau closed-interval support inheritance and finite logarithmic moment -/

namespace PaperLib.ProbabilityTheory

/-- Every probability measure on `ℝ` assigning zero mass to `(Icc a b)ᶜ` has finite logarithmic
moment. -/
theorem HasFiniteLogMoment.of_compl_Icc_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : μ (Icc a b)ᶜ = 0) : HasFiniteLogMoment μ :=
  .of_ae_mem_Icc (ae_iff.mpr h)

end PaperLib.ProbabilityTheory

namespace PaperLib.MeasureTheory

/-- **Portmanteau closed-interval concentration inheritance.** If a family `μs` of probability
measures on `ℝ` converges weakly to `μ` along a nontrivial filter `l` and eventually assigns zero
mass to `(Icc a b)ᶜ`, then `μ` also assigns zero mass to `(Icc a b)ᶜ`. -/
theorem ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ}
    (hlim : Tendsto μs l (𝓝 μ)) (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Icc a b)ᶜ = 0) :
    (μ : Measure ℝ) (Icc a b)ᶜ = 0 := by
  have hle := _root_.MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (G := (Icc a b)ᶜ) isClosed_Icc.isOpen_compl
  rw [liminf_congr hsupp, liminf_const] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ### Weierstrass polynomial moment determinacy and weak convergence on `[a, b]` -/

private lemma integrable_pow_of_compl_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (hν : ν (Icc a b)ᶜ = 0) (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) ν := by
  refine Integrable.of_bound (continuous_pow k).aestronglyMeasurable ((max |a| |b|) ^ k) ?_
  filter_upwards [ae_iff.mpr hν] with x hx
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le_max_abs_abs hx.1 hx.2) k

private lemma integrable_eval_of_compl_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (hν : ν (Icc a b)ᶜ = 0) (P : ℝ[X]) : Integrable (fun x : ℝ ↦ P.eval x) ν := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_pow_of_compl_Icc_eq_zero hν k).const_mul (P.coeff k)

private lemma integral_eval_eq_sum_support_of_compl_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a b : ℝ} (hν : ν (Icc a b)ᶜ = 0) (P : ℝ[X]) :
    ∫ x, P.eval x ∂ν = ∑ k ∈ P.support, P.coeff k * ∫ x, x ^ k ∂ν := by
  have heval : (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ ∑ k ∈ P.support, P.coeff k * x ^ k := by
    ext x; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heval, integral_finsetSum P.support fun k _ ↦
    (integrable_pow_of_compl_Icc_eq_zero hν k).const_mul (P.coeff k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (P.coeff k) _

private lemma abs_integral_eval_sub_le_of_compl_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a b δ : ℝ} (hν : ν (Icc a b)ᶜ = 0) {f : ℝ →ᵇ ℝ} {P : ℝ[X]}
    (hP : ∀ x ∈ Icc a b, |P.eval x - f x| < δ) :
    |∫ x, P.eval x ∂ν - ∫ x, f x ∂ν| ≤ δ * ν.real univ := by
  have hle : ‖∫ x, (P.eval x - f x) ∂ν‖ ≤ δ * ν.real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [ae_iff.mpr hν] with x hx
    exact (Real.norm_eq_abs _).trans_le (hP x hx).le
  rwa [integral_sub (integrable_eval_of_compl_Icc_eq_zero hν P) (f.integrable ν),
    Real.norm_eq_abs] at hle

/-- **Weierstrass polynomial moment determinacy on `[a, b]`.** Two finite Borel measures on `ℝ`
concentrated on a common closed interval `Icc a b` whose raw moments `∫ x, x ^ n ∂νᵢ` agree for
every `n : ℕ` are equal. -/
theorem eq_of_forall_integral_pow_eq_of_compl_Icc_eq_zero {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {a b : ℝ}
    (hν₁ : ν₁ (Icc a b)ᶜ = 0) (hν₂ : ν₂ (Icc a b)ᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂ν₁ = ∫ x, x ^ n ∂ν₂) : ν₁ = ν₂ := by
  suffices hfin : (⟨ν₁, inferInstance⟩ : FiniteMeasure ℝ) = ⟨ν₂, inferInstance⟩ from
    congrArg Subtype.val hfin
  refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  change ∫ x, f x ∂ν₁ = ∫ x, f x ∂ν₂
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let C : ℝ := ν₁.real univ + ν₂.real univ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn δ hδ
  have hpoly : ∫ x, P.eval x ∂ν₁ = ∫ x, P.eval x ∂ν₂ := by
    rw [integral_eval_eq_sum_support_of_compl_Icc_eq_zero hν₁ P,
      integral_eval_eq_sum_support_of_compl_Icc_eq_zero hν₂ P]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hmom k]
  have h1 := abs_integral_eval_sub_le_of_compl_Icc_eq_zero hν₁ hP
  have h2 := abs_integral_eval_sub_le_of_compl_Icc_eq_zero hν₂ hP
  have hsum : δ * ν₁.real univ + δ * ν₂.real univ ≤ ε := by
    calc δ * ν₁.real univ + δ * ν₂.real univ
        = (ε / (2 * C)) * (ν₁.real univ + ν₂.real univ) := by dsimp [δ]; ring
      _ ≤ (ε / (2 * C)) * (2 * C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [C]; linarith [@measureReal_nonneg ℝ _ ν₁ univ, @measureReal_nonneg ℝ _ ν₂ univ]
      _ = ε := div_mul_cancel₀ ε (by positivity)
  rw [Real.dist_eq]
  calc |∫ x, f x ∂ν₁ - ∫ x, f x ∂ν₂|
      = |(∫ x, f x ∂ν₁ - ∫ x, P.eval x ∂ν₁) + (∫ x, P.eval x ∂ν₂ - ∫ x, f x ∂ν₂)| := by
          rw [hpoly]; ring_nf
    _ ≤ |∫ x, f x ∂ν₁ - ∫ x, P.eval x ∂ν₁| + |∫ x, P.eval x ∂ν₂ - ∫ x, f x ∂ν₂| := abs_add_le _ _
    _ = |∫ x, P.eval x ∂ν₁ - ∫ x, f x ∂ν₁| + |∫ x, P.eval x ∂ν₂ - ∫ x, f x ∂ν₂| := by
          rw [abs_sub_comm]
    _ ≤ δ * ν₁.real univ + δ * ν₂.real univ := add_le_add h1 h2
    _ ≤ ε := hsum

/-- **Weierstrass weak-convergence criterion on `[a, b]`.** If a family `ηs` of probability
measures on `ℝ` eventually assigns zero mass to `(Icc a b)ᶜ`, `η` assigns zero mass to `(Icc a b)ᶜ`,
and every raw moment `∫ x, x ^ k ∂(ηs i)` converges along `l` to `∫ x, x ^ k ∂η`, then `ηs`
converges weakly to `η` along `l`. -/
theorem tendsto_probabilityMeasure_of_forall_tendsto_integral_pow_of_compl_Icc_eq_zero
    {ι : Type*} {l : Filter ι} {ηs : ι → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}
    {a b : ℝ} (hηs : ∀ᶠ i in l, (ηs i : Measure ℝ) (Icc a b)ᶜ = 0)
    (hη : (η : Measure ℝ) (Icc a b)ᶜ = 0)
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(ηs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(η : Measure ℝ)))) :
    Tendsto ηs l (𝓝 η) := by
  rw [_root_.MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn δ hδ
  have hP_lim : Tendsto (fun i ↦ ∫ x, P.eval x ∂(ηs i : Measure ℝ)) l
      (𝓝 (∫ x, P.eval x ∂(η : Measure ℝ))) := by
    rw [integral_eval_eq_sum_support_of_compl_Icc_eq_zero hη P]
    refine (tendsto_finsetSum P.support fun k _ ↦ (hmom k).const_mul (P.coeff k)).congr' ?_
    filter_upwards [hηs] with i hi
    exact (integral_eval_eq_sum_support_of_compl_Icc_eq_zero hi P).symm
  have h_lim_err : |∫ x, P.eval x ∂(η : Measure ℝ) - ∫ x, f x ∂(η : Measure ℝ)| ≤ δ := by
    simpa using abs_integral_eval_sub_le_of_compl_Icc_eq_zero hη hP
  filter_upwards [hηs, Metric.tendsto_nhds.mp hP_lim δ hδ] with i hi hPi
  have h_i_err : |∫ x, P.eval x ∂(ηs i : Measure ℝ) - ∫ x, f x ∂(ηs i : Measure ℝ)| ≤ δ := by
    simpa using abs_integral_eval_sub_le_of_compl_Icc_eq_zero hi hP
  rw [Real.dist_eq] at hPi ⊢
  calc |∫ x, f x ∂(ηs i : Measure ℝ) - ∫ x, f x ∂(η : Measure ℝ)|
      = |(∫ x, f x ∂(ηs i : Measure ℝ) - ∫ x, P.eval x ∂(ηs i : Measure ℝ)) +
          ((∫ x, P.eval x ∂(ηs i : Measure ℝ) - ∫ x, P.eval x ∂(η : Measure ℝ)) +
            (∫ x, P.eval x ∂(η : Measure ℝ) - ∫ x, f x ∂(η : Measure ℝ)))| := by ring_nf
    _ ≤ |∫ x, f x ∂(ηs i : Measure ℝ) - ∫ x, P.eval x ∂(ηs i : Measure ℝ)| +
          (|∫ x, P.eval x ∂(ηs i : Measure ℝ) - ∫ x, P.eval x ∂(η : Measure ℝ)| +
            |∫ x, P.eval x ∂(η : Measure ℝ) - ∫ x, f x ∂(η : Measure ℝ)|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ < δ + (δ + δ) := by
          rw [abs_sub_comm (∫ x, f x ∂(ηs i : Measure ℝ))]
          linarith
    _ = ε := by dsimp [δ]; ring

end PaperLib.MeasureTheory

/-! ### Sethuraman polynomial moment recursion and weak continuity of `markovKreinTransform` -/

namespace PaperLib.ProbabilityTheory

/-- Bundled `ProbabilityMeasure ℝ` Markov--Krein transform of order `c > 0` for a measure `μ`
with finite logarithmic moment. -/
@[expose] def markovKreinProbMeasure {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) : ProbabilityMeasure ℝ :=
  ⟨markovKreinTransform c μ, isProbabilityMeasure_markovKreinTransform hc hμ⟩

/-- Defining equation for `markovKreinProbMeasure`. -/
theorem markovKreinProbMeasure_def {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) :
    markovKreinProbMeasure hc hμ =
      ⟨markovKreinTransform c μ, isProbabilityMeasure_markovKreinTransform hc hμ⟩ := rfl

/-- Coercing `markovKreinProbMeasure hc hμ` to `Measure ℝ` recovers `markovKreinTransform c μ`. -/
@[simp, grind =]
theorem coe_markovKreinProbMeasure {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) :
    (markovKreinProbMeasure hc hμ : Measure ℝ) = markovKreinTransform c μ := rfl

private lemma base_smul_props_local {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    let α := ENNReal.ofReal c • μ
    α univ ≠ 0 ∧ α univ < ∞ ∧ α.real univ = c ∧ (α univ)⁻¹ • α = μ := by
  intro α; have huniv : α univ = ENNReal.ofReal c := by simp [α]
  exact ⟨by simp [huniv, hc], by simp [huniv], by simp [measureReal_def, huniv, hc.le], by
    rw [huniv, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_smul]⟩

private lemma infinitePi_split_zero_tail_local {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : ℕ → γ ↦ (x 0, fun m ↦ x (m + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ ρ) (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ρ)) := by
  have hdisj : Disjoint (Set.range fun _ : Unit ↦ (0 : ℕ)) (Set.range Nat.succ) :=
    Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨m, hm⟩ ↦ Nat.succ_ne_zero m (hm.trans ha.symm)
  have hm0 : Measurable fun (x : ℕ → γ) (_ : Unit) ↦ x 0 :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply 0
  have h1 : MeasurePreserving (fun x : ℕ → γ ↦ (fun _ : Unit ↦ x 0, fun m : ℕ ↦ x (m + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (((Measure.infinitePi fun _ : ℕ ↦ ρ).map fun x (_ : Unit) ↦ x 0).prod
        (Measure.infinitePi fun _ : ℕ ↦ ρ)) :=
    ⟨hm0.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1)),
      infinitePi_map_pair_comp (fun _ : ℕ ↦ ρ) (fun _ _ h ↦ Nat.succ.inj h) hdisj⟩
  refine (MeasurePreserving.prod ⟨measurable_pi_apply (), ?_⟩ (MeasurePreserving.id _)).comp h1
  rw [Measure.map_map (measurable_pi_apply ()) hm0]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0

private lemma measurePreserving_four_rearr_local {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun q : (α₁ × α₂) × (β₁ × β₂) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) :=
  ((measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).symm MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)).comp <|
      ((MeasurePreserving.id μ₁).prod ((Measure.measurePreserving_swap (μ := μ₂) (ν := ν₁)).prod
        (MeasurePreserving.id ν₂))).comp <|
        ((MeasurePreserving.id μ₁).prod
          ((measurePreserving_prodAssoc μ₂ ν₁ ν₂).symm MeasurableEquiv.prodAssoc)).comp
          (measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂))

/-- **Single-step affine fixed-point law of `markovKreinTransform`.** For `0 < c` and
`HasFiniteLogMoment μ`, if `(v, (x, y))` is distributed according to
`(betaMeasure 1 c).prod (μ.prod (markovKreinTransform c μ))`, then `v * x + (1 - v) * y` has law
`markovKreinTransform c μ`. -/
theorem map_affineStep_markovKreinTransform {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) :
    ((betaMeasure 1 c).prod (μ.prod (markovKreinTransform c μ))).map
        (fun q : ℝ × (ℝ × ℝ) ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2) =
      markovKreinTransform c μ := by
  let _ := hμ.isProbabilityMeasure
  let _ := isProbabilityMeasureBeta one_pos hc
  let _ := isProbabilityMeasure_markovKreinTransform hc hμ
  obtain ⟨hα0, hαfin, hreal, hnorm⟩ := base_smul_props_local hc (μ := μ)
  let βLaw := betaMeasure 1 c
  let P := sethuramanSampleLaw (ENNReal.ofReal c • μ)
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  have hcan := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  have hP_eq : P = (Measure.infinitePi fun _ : ℕ ↦ βLaw).prod
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    dsimp [P, βLaw]; rw [sethuramanSampleLaw_def, hreal, hnorm]
  let splitMap (p : (ℕ → ℝ) × (ℕ → ℝ)) : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
    ((p.1 0, p.2 0), (fun m ↦ p.1 (m + 1), fun m ↦ p.2 (m + 1)))
  have hsplit_mp : MeasurePreserving splitMap P ((βLaw.prod μ).prod P) := by
    have hmp := (measurePreserving_four_rearr_local βLaw (Measure.infinitePi fun _ : ℕ ↦ βLaw)
      μ (Measure.infinitePi fun _ : ℕ ↦ μ)).comp
      ((infinitePi_split_zero_tail_local βLaw).prod (infinitePi_split_zero_tail_local μ))
    rw [← hP_eq] at hmp; exact hmp
  let Yfn (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ := ∫ x, x ∂sethuramanMeasure p.1 p.2
  have hYfn_eq : Yfn = fun p ↦ dirichletMean (sethuramanMeasure p.1 p.2) :=
    funext fun p ↦ (dirichletMean_def _).symm
  have hYfn_m : Measurable Yfn :=
    hYfn_eq ▸ measurable_dirichletMean.comp measurable_sethuramanMeasure
  have hYfn_law : P.map Yfn = markovKreinTransform c μ :=
    (IsDirichletProcess.hasLaw_dirichletMean hcan hc hμ).map_eq
  let stepFn (q : ℝ × (ℝ × ℝ)) : ℝ := q.1 * q.2.1 + (1 - q.1) * q.2.2
  have hstep_m : Measurable stepFn := by dsimp [stepFn]; fun_prop
  let reassoc (r : (ℝ × ℝ) × ℝ) : ℝ × (ℝ × ℝ) := (r.1.1, (r.1.2, r.2))
  have hreassoc_mp : MeasurePreserving reassoc
      ((βLaw.prod μ).prod (markovKreinTransform c μ))
      (βLaw.prod (μ.prod (markovKreinTransform c μ))) :=
    measurePreserving_prodAssoc βLaw μ (markovKreinTransform c μ)
  have htriple_map : P.map (reassoc ∘ Prod.map id Yfn ∘ splitMap) =
      βLaw.prod (μ.prod (markovKreinTransform c μ)) := by
    rw [← Measure.map_map hreassoc_mp.measurable
        ((measurable_id.prodMap hYfn_m).comp hsplit_mp.measurable),
      ← Measure.map_map (measurable_id.prodMap hYfn_m) hsplit_mp.measurable,
      hsplit_mp.map_eq, ← Measure.map_prod_map _ _ measurable_id hYfn_m,
      Measure.map_id, hYfn_law, hreassoc_mp.map_eq]
  have hae_v01 : ∀ᵐ p ∂P, ∀ n, p.1 n ∈ Ioo (0 : ℝ) 1 := by
    have hfst : MeasurePreserving Prod.fst P (Measure.infinitePi fun _ : ℕ ↦ βLaw) :=
      ⟨measurable_fst, by rw [hP_eq, Measure.map_fst_prod, measure_univ, one_smul]⟩
    refine ae_all_iff.mpr fun n ↦ ?_
    have hVn : HasLaw (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 n) βLaw P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ βLaw) n).comp_hasLaw hfst.hasLaw
    exact (ae_map_iff hVn.aemeasurable measurableSet_Ioo).mp
      (hVn.map_eq ▸ ae_mem_Ioo_betaMeasure 1 c)
  have hint_tail : ∀ᵐ p ∂P,
      Integrable id (sethuramanMeasure (fun m ↦ p.1 (m + 1)) (fun m ↦ p.2 (m + 1))) :=
    ((measurePreserving_snd (μ := βLaw.prod μ) (ν := P)).comp hsplit_mp).quasiMeasurePreserving.ae
      (IsDirichletProcess.ae_integrable_id hcan hc hμ)
  have hae_eq : (stepFn ∘ reassoc ∘ Prod.map id Yfn ∘ splitMap) =ᵐ[P] Yfn := by
    filter_upwards [hae_v01, hint_tail] with p hp01 htail
    dsimp [stepFn, reassoc, splitMap, Yfn]
    symm
    change ∫ x, (id : ℝ → ℝ) x ∂sethuramanMeasure p.1 p.2 = _
    rw [sethuramanMeasure_eq_add_shift (fun n ↦ ⟨(hp01 n).1.le, (hp01 n).2.le⟩),
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (htail.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hp01 0).1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp01 0).2.le)]
    simp [id_eq, smul_eq_mul]
  calc (βLaw.prod (μ.prod (markovKreinTransform c μ))).map stepFn
      = (P.map (reassoc ∘ Prod.map id Yfn ∘ splitMap)).map stepFn := by rw [← htriple_map]
    _ = P.map (stepFn ∘ reassoc ∘ Prod.map id Yfn ∘ splitMap) := by
          rw [Measure.map_map hstep_m (hreassoc_mp.measurable.comp
            ((measurable_id.prodMap hYfn_m).comp hsplit_mp.measurable))]
    _ = P.map Yfn := Measure.map_congr hae_eq
    _ = markovKreinTransform c μ := hYfn_law

/-- For `0 < c` and `k ≥ 1`, the Beta stick-contraction gap
`1 - ∫ v, (1 - v) ^ k ∂(betaMeasure 1 c)` is strictly positive (in fact equal to `k / (c + k)`). -/
theorem one_sub_integral_one_sub_pow_betaMeasure_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - ∫ v, (1 - v) ^ k ∂betaMeasure 1 c := by
  let _ := isProbabilityMeasureBeta one_pos hc
  have hmap : (betaMeasure 1 c).map (fun v : ℝ ↦ 1 - v) = betaMeasure c 1 :=
    betaMeasure_map_one_sub 1 c
  have hint : ∫ v, (1 - v) ^ k ∂betaMeasure 1 c = c / (c + k) := by
    calc ∫ v, (1 - v) ^ k ∂betaMeasure 1 c
        = ∫ u, u ^ k ∂(betaMeasure 1 c).map (fun v : ℝ ↦ 1 - v) :=
            (integral_map (by fun_prop) (continuous_pow k).aestronglyMeasurable).symm
      _ = ∫ u, u ^ k ∂betaMeasure c 1 := by rw [hmap]
      _ = Real.Gamma (c + k) * Real.Gamma (c + 1) /
            (Real.Gamma c * Real.Gamma (c + 1 + k)) := integral_pow_betaMeasure hc one_pos k
      _ = c / (c + k) := by
            have hck : 0 < c + (k : ℝ) := by positivity
            rw [Real.Gamma_add_one hc.ne', show c + 1 + (k : ℝ) = (c + k) + 1 by ring,
              Real.Gamma_add_one hck.ne']
            field_simp [(Real.Gamma_pos_of_pos hc).ne', (Real.Gamma_pos_of_pos hck).ne']
  rw [hint, sub_pos, div_lt_one (by positivity)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
  linarith

private lemma integrable_beta_mixed {c : ℝ} (hc : 0 < c) (j m : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ j * (1 - v) ^ m) (betaMeasure 1 c) := by
  let _ := isProbabilityMeasureBeta one_pos hc
  exact Integrable.of_bound (by fun_prop) 1 <|
    (ae_mem_Ioo_betaMeasure 1 c).mono fun v hv ↦ by
      have hv0 : 0 ≤ v := hv.1.le
      have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hv0 j) (pow_nonneg hv1 m))]
      exact (mul_le_of_le_one_left (pow_nonneg hv1 m) (pow_le_one₀ hv0 hv.2.le)).trans
        (pow_le_one₀ hv1 (sub_le_self 1 hv0))

/-- **Sethuraman polynomial moment recursion for `markovKreinTransform`.** For `0 < c`, any
probability measure `ν` concentrated on `[a, b]`, and `k ≥ 1`, the `k`-th raw moment of
`markovKreinTransform c ν` satisfies
`(1 - ∫ (1 - v)^k dBeta(1, c)) ∫ y^k d(𝓜_c ν) =
  ∑_{j=1}^k C(k, j) (∫ v^j (1 - v)^{k-j} dBeta(1, c)) (∫ x^j dν) (∫ y^{k-j} d(𝓜_c ν))`. -/
theorem integral_pow_markovKreinTransform_recursion {c : ℝ} (hc : 0 < c) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {a b : ℝ} (hν : ν (Icc a b)ᶜ = 0) {k : ℕ} (hk : 1 ≤ k) :
    (1 - ∫ v, (1 - v) ^ k ∂betaMeasure 1 c) * ∫ y, y ^ k ∂markovKreinTransform c ν =
      ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) *
        (∫ v, v ^ j * (1 - v) ^ (k - j) ∂betaMeasure 1 c) *
        (∫ x, x ^ j ∂ν) *
        (∫ y, y ^ (k - j) ∂markovKreinTransform c ν) := by
  have hν_log : HasFiniteLogMoment ν := .of_compl_Icc_eq_zero hν
  let η : Measure ℝ := markovKreinTransform c ν
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_markovKreinTransform hc hν_log
  let _ := isProbabilityMeasureBeta one_pos hc
  have hη_supp : η (Icc a b)ᶜ = 0 :=
    (markovKreinTransform_compl_Icc_eq_zero_iff hc hν_log a b).mpr hν
  let Q : Measure (ℝ × (ℝ × ℝ)) := (betaMeasure 1 c).prod (ν.prod η)
  let stepFn (q : ℝ × (ℝ × ℝ)) : ℝ := q.1 * q.2.1 + (1 - q.1) * q.2.2
  have hstep_m : Measurable stepFn := by dsimp [stepFn]; fun_prop
  have hmoment_eq : ∫ y, y ^ k ∂η = ∫ q, (stepFn q) ^ k ∂Q := by
    change ∫ y, y ^ k ∂markovKreinTransform c ν = _
    rw [← map_affineStep_markovKreinTransform hc hν_log]
    exact integral_map hstep_m.aemeasurable (continuous_pow k).aestronglyMeasurable
  have hterm_int (j : ℕ) : Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦ (k.choose j : ℝ) *
        ((q.1 ^ j * (1 - q.1) ^ (k - j)) * (q.2.1 ^ j * q.2.2 ^ (k - j)))) Q := by
    have hxy : Integrable (fun r : ℝ × ℝ ↦ r.1 ^ j * r.2 ^ (k - j)) (ν.prod η) :=
      (PaperLib.MeasureTheory.integrable_pow_of_compl_Icc_eq_zero hν j).mul_prod
        (PaperLib.MeasureTheory.integrable_pow_of_compl_Icc_eq_zero hη_supp (k - j))
    exact ((integrable_beta_mixed hc j (k - j)).mul_prod hxy).const_mul (k.choose j : ℝ)
  have hterm_eval (j : ℕ) :
      ∫ q : ℝ × (ℝ × ℝ), (k.choose j : ℝ) *
          ((q.1 ^ j * (1 - q.1) ^ (k - j)) * (q.2.1 ^ j * q.2.2 ^ (k - j))) ∂Q =
        (k.choose j : ℝ) * (∫ v, v ^ j * (1 - v) ^ (k - j) ∂betaMeasure 1 c) *
          (∫ x, x ^ j ∂ν) * (∫ y, y ^ (k - j) ∂η) := by
    rw [integral_const_mul,
      integral_prod_mul (μ := betaMeasure 1 c) (ν := ν.prod η)
        (fun v : ℝ ↦ v ^ j * (1 - v) ^ (k - j)) (fun r : ℝ × ℝ ↦ r.1 ^ j * r.2 ^ (k - j)),
      integral_prod_mul (μ := ν) (ν := η) (fun x : ℝ ↦ x ^ j) (fun y : ℝ ↦ y ^ (k - j))]
    ring
  have hexpand (q : ℝ × (ℝ × ℝ)) : (stepFn q) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ((q.1 ^ j * (1 - q.1) ^ (k - j)) * (q.2.1 ^ j * q.2.2 ^ (k - j))) := by
    dsimp [stepFn]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow]
    ring
  have hsum_all : ∫ y, y ^ k ∂η = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (∫ v, v ^ j * (1 - v) ^ (k - j) ∂betaMeasure 1 c) *
        (∫ x, x ^ j ∂ν) * (∫ y, y ^ (k - j) ∂η) := by
    rw [hmoment_eq, funext hexpand, integral_finsetSum _ fun j _ ↦ hterm_int j]
    exact Finset.sum_congr rfl fun j _ ↦ hterm_eval j
  have hsplit_range : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  rw [hsplit_range, Finset.sum_insert h0_notMem] at hsum_all
  have hzero_term : ((k.choose 0 : ℝ) * (∫ v, v ^ 0 * (1 - v) ^ (k - 0) ∂betaMeasure 1 c) *
      (∫ x, x ^ 0 ∂ν) * (∫ y, y ^ (k - 0) ∂η)) =
      (∫ v, (1 - v) ^ k ∂betaMeasure 1 c) * ∫ y, y ^ k ∂η := by
    simp [Nat.choose_zero_right]
  rw [hzero_term] at hsum_all
  dsimp [η] at hsum_all
  linarith

/-- **Moment convergence of `markovKreinTransform` on `[a, b]`.** For `0 < c`, if a family `μs`
of probability measures on `ℝ` converges weakly to `μ` along `l` and both `μs` (eventually) and `μ`
assign zero mass to `(Icc a b)ᶜ`, then every raw moment `∫ y, y ^ k ∂markovKreinTransform c (μs i)`
converges to `∫ y, y ^ k ∂markovKreinTransform c μ` along `l`. -/
theorem tendsto_integral_pow_markovKreinTransform_of_tendsto {ι : Type*} {l : Filter ι}
    {c : ℝ} (hc : 0 < c) {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ}
    (hlim : Tendsto μs l (𝓝 μ)) (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Icc a b)ᶜ = 0)
    (hμ_supp : (μ : Measure ℝ) (Icc a b)ᶜ = 0) (k : ℕ) :
    Tendsto (fun i ↦ ∫ y, y ^ k ∂markovKreinTransform c (μs i : Measure ℝ)) l
      (𝓝 (∫ y, y ^ k ∂markovKreinTransform c (μ : Measure ℝ))) := by
  have hbase_mom (j : ℕ) : Tendsto (fun i ↦ ∫ x, x ^ j ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ j ∂(μ : Measure ℝ))) := by
    let R : ℝ := max |a| |b|
    have hR : 0 ≤ R := by positivity
    let g : ℝ →ᵇ ℝ :=
      { toFun := fun x ↦ (clipSymm R x) ^ j
        continuous_toFun := (continuous_clipSymm R).pow j
        map_bounded' := ⟨2 * R ^ j, fun x y ↦ by
          have hx : |clipSymm R x| ^ j ≤ R ^ j :=
            pow_le_pow_left₀ (abs_nonneg _)
              ((abs_clipSymm_le_abs_bound R x).trans_eq (abs_of_nonneg hR)) j
          have hy : |clipSymm R y| ^ j ≤ R ^ j :=
            pow_le_pow_left₀ (abs_nonneg _)
              ((abs_clipSymm_le_abs_bound R y).trans_eq (abs_of_nonneg hR)) j
          rw [Real.dist_eq]
          calc |(clipSymm R x) ^ j - (clipSymm R y) ^ j|
              ≤ |(clipSymm R x) ^ j| + |(clipSymm R y) ^ j| := abs_sub _ _
            _ = |clipSymm R x| ^ j + |clipSymm R y| ^ j := by rw [abs_pow, abs_pow]
            _ ≤ 2 * R ^ j := by linarith⟩ }
    have hg_eq {ν : Measure ℝ} (hν : ν (Icc a b)ᶜ = 0) :
        ∫ x, g x ∂ν = ∫ x, x ^ j ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hν] with x hx
      change (clipSymm R x) ^ j = x ^ j
      rw [clipSymm_of_abs_le (abs_le_max_abs_abs hx.1 hx.2)]
    have hg_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
    rw [hg_eq hμ_supp] at hg_lim
    refine hg_lim.congr' ?_
    filter_upwards [hsupp] with i hi
    exact hg_eq hi
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero]
      have hμ_log : HasFiniteLogMoment (μ : Measure ℝ) := .of_compl_Icc_eq_zero hμ_supp
      let _ := isProbabilityMeasure_markovKreinTransform hc hμ_log
      rw [integral_const, probReal_univ, one_smul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsupp] with i hi
      have hi_log : HasFiniteLogMoment (μs i : Measure ℝ) := .of_compl_Icc_eq_zero hi
      let _ := isProbabilityMeasure_markovKreinTransform hc hi_log
      rw [integral_const, probReal_univ, one_smul]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let gap : ℝ := 1 - ∫ v, (1 - v) ^ k ∂betaMeasure 1 c
      have hgap : 0 < gap := one_sub_integral_one_sub_pow_betaMeasure_pos hc hk1
      let rhs (ν : Measure ℝ) : ℝ :=
        ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) *
          (∫ v, v ^ j * (1 - v) ^ (k - j) ∂betaMeasure 1 c) *
          (∫ x, x ^ j ∂ν) * (∫ y, y ^ (k - j) ∂markovKreinTransform c ν)
      have hrhs_lim : Tendsto (fun i ↦ gap⁻¹ * rhs (μs i : Measure ℝ)) l
          (𝓝 (gap⁻¹ * rhs (μ : Measure ℝ))) := by
        refine Filter.Tendsto.const_mul gap⁻¹ <| tendsto_finsetSum (Finset.Icc 1 k) fun j hj ↦ ?_
        have hj_ge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hkj_lt : k - j < k := Nat.sub_lt hk1 hj_ge
        exact (((hbase_mom j).const_mul _).mul (ih (k - j) hkj_lt))
      have heq_lim : ∫ y, y ^ k ∂markovKreinTransform c (μ : Measure ℝ) =
          gap⁻¹ * rhs (μ : Measure ℝ) := by
        have hrec := integral_pow_markovKreinTransform_recursion hc hμ_supp hk1
        exact eq_inv_mul_iff_mul_eq₀ hgap.ne' |>.mpr hrec
      rw [heq_lim]
      refine hrhs_lim.congr' ?_
      filter_upwards [hsupp] with i hi
      have hrec := integral_pow_markovKreinTransform_recursion hc hi hk1
      exact (eq_inv_mul_iff_mul_eq₀ hgap.ne' |>.mpr hrec).symm

/-- **Weak continuity of `markovKreinTransform` on a common closed interval `[a, b]` (filter
form).** If `0 < c`, `l` is a nontrivial filter, `μs` converges weakly to `μ` along `l`,
`(μs i) (Icc a b)ᶜ = 0` eventually along `l`, and every `μs i` has finite logarithmic moment, then
`markovKreinProbMeasure hc (hlog i)` converges weakly along `l` to the Markov--Krein transform of
`μ`. -/
theorem tendsto_markovKreinTransform_of_tendsto_of_compl_Icc_eq_zero {ι : Type*} {l : Filter ι}
    [l.NeBot] {c : ℝ} (hc : 0 < c) {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    {a b : ℝ} (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Icc a b)ᶜ = 0)
    (hlim : Tendsto μs l (𝓝 μ)) (hlog : ∀ i, HasFiniteLogMoment (μs i : Measure ℝ)) :
    Tendsto (fun i ↦ markovKreinProbMeasure hc (hlog i)) l
      (𝓝 (markovKreinProbMeasure hc (.of_compl_Icc_eq_zero
        (PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto hlim hsupp)))) := by
  have hμ_supp : (μ : Measure ℝ) (Icc a b)ᶜ = 0 :=
    PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto hlim hsupp
  have hμ_log : HasFiniteLogMoment (μ : Measure ℝ) := .of_compl_Icc_eq_zero hμ_supp
  open PaperLib.MeasureTheory in
  apply tendsto_probabilityMeasure_of_forall_tendsto_integral_pow_of_compl_Icc_eq_zero
      (a := a) (b := b)
  · filter_upwards [hsupp] with i hi
    exact (markovKreinTransform_compl_Icc_eq_zero_iff hc (hlog i) a b).mpr hi
  · exact (markovKreinTransform_compl_Icc_eq_zero_iff hc hμ_log a b).mpr hμ_supp
  · exact fun k ↦ tendsto_integral_pow_markovKreinTransform_of_tendsto hc hlim hsupp hμ_supp k

/-- **Weak continuity of `markovKreinTransform` along eventually compactly supported filters**
without global finite-logarithmic-moment assumptions outside the support event. -/
theorem tendsto_markovKreinTransform_eventually_of_compl_Icc_eq_zero {ι : Type*} {l : Filter ι}
    [l.NeBot] {c : ℝ} (hc : 0 < c) {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    {a b : ℝ} (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Icc a b)ᶜ = 0)
    (hlim : Tendsto μs l (𝓝 μ)) {ηs : ι → ProbabilityMeasure ℝ}
    (hηs : ∀ᶠ i in l, (ηs i : Measure ℝ) = markovKreinTransform c (μs i : Measure ℝ)) :
    Tendsto ηs l (𝓝 (markovKreinProbMeasure hc (.of_compl_Icc_eq_zero
      (PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto hlim hsupp)))) := by
  have hμ_supp : (μ : Measure ℝ) (Icc a b)ᶜ = 0 :=
    PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto hlim hsupp
  have hμ_log : HasFiniteLogMoment (μ : Measure ℝ) := .of_compl_Icc_eq_zero hμ_supp
  open PaperLib.MeasureTheory in
  apply tendsto_probabilityMeasure_of_forall_tendsto_integral_pow_of_compl_Icc_eq_zero
      (a := a) (b := b)
  · filter_upwards [hsupp, hηs] with i hi hηi
    rw [hηi]
    exact (markovKreinTransform_compl_Icc_eq_zero_iff hc (.of_compl_Icc_eq_zero hi) a b).mpr hi
  · exact (markovKreinTransform_compl_Icc_eq_zero_iff hc hμ_log a b).mpr hμ_supp
  · intro k
    refine (tendsto_integral_pow_markovKreinTransform_of_tendsto hc hlim hsupp hμ_supp k).congr' ?_
    filter_upwards [hηs] with i hηi
    rw [hηi]

/-- **Weak continuity of `markovKreinTransform` for sequences supported on `[a, b]`.** If `0 < c`,
`μs : ℕ → ProbabilityMeasure ℝ` satisfies `(μs n : Measure ℝ) (Icc a b)ᶜ = 0` for every `n`, and
`μs` converges weakly to `μ` as `n → ∞`, then `markovKreinTransform c (μs n)` converges weakly to
`markovKreinTransform c μ` as `n → ∞`. -/
theorem tendsto_markovKreinTransform_nat_of_compl_Icc_eq_zero {c : ℝ} (hc : 0 < c)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ}
    (hsupp : ∀ n, (μs n : Measure ℝ) (Icc a b)ᶜ = 0) (hlim : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ markovKreinProbMeasure hc (.of_compl_Icc_eq_zero (hsupp n))) atTop
      (𝓝 (markovKreinProbMeasure hc (.of_compl_Icc_eq_zero
        (PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto hlim
          (Eventually.of_forall hsupp))))) :=
  tendsto_markovKreinTransform_of_tendsto_of_compl_Icc_eq_zero hc (Eventually.of_forall hsupp)
    hlim fun n ↦ .of_compl_Icc_eq_zero (hsupp n)

/-! ### Concrete `[Nontrivial]` positive and sharpness witnesses -/

/-- **Concrete `[Nontrivial]` positive witness on `[0, 1] ⊆ ℝ`.** For `0 < c`, the sequence of
Dirac probability measures `δ_{1 / (n + 1)}` is supported in `[0, 1]`, converges weakly to `δ_0`,
and its Markov--Krein transforms converge weakly to `markovKreinTransform c δ_0 = δ_0`. -/
theorem tendsto_markovKreinTransform_dirac_inv_succ {c : ℝ} (hc : 0 < c) :
    let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
      ⟨Measure.dirac (1 / ((n : ℝ) + 1)), Measure.dirac.isProbabilityMeasure⟩
    let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    (∀ n, (μs n : Measure ℝ) (Icc 0 1)ᶜ = 0) ∧
      Tendsto μs atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦
          markovKreinProbMeasure hc (hasFiniteLogMoment_dirac (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (markovKreinProbMeasure hc (hasFiniteLogMoment_dirac 0))) := by
  intro μs μ₀
  have hsupp (n : ℕ) : (μs n : Measure ℝ) (Icc 0 1)ᶜ = 0 := by
    have hnot : (1 / ((n : ℝ) + 1)) ∉ (Icc (0 : ℝ) 1)ᶜ := by
      rw [notMem_compl_iff]
      exact ⟨by positivity,
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    change Measure.dirac (1 / ((n : ℝ) + 1)) (Icc 0 1)ᶜ = 0
    rw [Measure.dirac_apply' _ isClosed_Icc.isOpen_compl.measurableSet, indicator_of_notMem hnot]
  have hlim : Tendsto μs atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hf0 : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 (f 0)) :=
      (f.continuous.tendsto 0).comp h0
    simpa only [μs, μ₀, ProbabilityMeasure.coe_mk, integral_dirac] using hf0
  refine ⟨hsupp, hlim, ?_⟩
  have hmk := tendsto_markovKreinTransform_nat_of_compl_Icc_eq_zero hc hsupp hlim
  have hlim_eq : markovKreinProbMeasure hc
      (.of_compl_Icc_eq_zero
        (PaperLib.MeasureTheory.ProbabilityMeasure.compl_Icc_eq_zero_of_tendsto hlim
          (Eventually.of_forall hsupp))) =
      markovKreinProbMeasure hc (hasFiniteLogMoment_dirac 0) :=
    Subtype.ext (by
      change markovKreinTransform c (Measure.dirac 0) = markovKreinTransform c (Measure.dirac 0)
      rfl)
  rw [← hlim_eq]
  exact hmk.congr fun n ↦ Subtype.ext rfl

/-- First moment of `markovKreinTransform c μ` equals `∫ x, x ∂μ` for any probability measure `μ`
concentrated on `[a, b]` and `0 < c`. -/
theorem integral_id_markovKreinTransform_of_compl_Icc_eq_zero {c : ℝ} (hc : 0 < c)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) :
    ∫ y, y ∂markovKreinTransform c μ = ∫ x, x ∂μ := by
  have hrec := integral_pow_markovKreinTransform_recursion hc hμ (le_rfl : 1 ≤ 1)
  have hgap : 0 < 1 - ∫ v, (1 - v) ^ 1 ∂betaMeasure 1 c :=
    one_sub_integral_one_sub_pow_betaMeasure_pos hc le_rfl
  let _ := isProbabilityMeasureBeta one_pos hc
  have hsum : (∑ j ∈ Finset.Icc 1 1, ((1 : ℕ).choose j : ℝ) *
      (∫ v, v ^ j * (1 - v) ^ (1 - j) ∂betaMeasure 1 c) *
      (∫ x, x ^ j ∂μ) * (∫ y, y ^ (1 - j) ∂markovKreinTransform c μ)) =
      (∫ v, v ∂betaMeasure 1 c) * ∫ x, x ∂μ := by
    have hμ_log : HasFiniteLogMoment μ := .of_compl_Icc_eq_zero hμ
    let _ := isProbabilityMeasure_markovKreinTransform hc hμ_log
    simp
  have hbeta : 1 - ∫ v, (1 - v) ^ 1 ∂betaMeasure 1 c = ∫ v, v ∂betaMeasure 1 c := by
    simp only [pow_one]
    have hint_v : Integrable (fun v : ℝ ↦ v) (betaMeasure 1 c) := by
      simpa using integrable_pow_betaMeasure one_pos hc 1
    rw [integral_sub (integrable_const (1 : ℝ)) hint_v, integral_const, probReal_univ, one_smul]
    ring
  rw [hsum, hbeta] at hrec
  simp only [pow_one] at hrec
  have hv_pos : (∫ v, v ∂betaMeasure 1 c) ≠ 0 := (hbeta ▸ hgap).ne'
  exact mul_left_cancel₀ hv_pos hrec

/-- **Sharpness witness without uniform compact support.** For every `0 < c`, the sequence of
compactly supported probability measures
`μ_n = (1 - (n + 1)⁻¹) • δ_0 + (n + 1)⁻¹ • δ_{n + 1}` converges weakly to `δ_0`, yet each `μ_n` is
concentrated on `[0, n + 1]` with `∫ y, y ∂markovKreinTransform c μ_n = 1`, whereas
`∫ y, y ∂markovKreinTransform c δ_0 = 0`, so the first moments fail to converge. -/
theorem exists_tendsto_not_tendsto_integral_id_markovKreinTransform {c : ℝ} (hc : 0 < c) :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ),
      (∀ n, ∃ b : ℝ, (μs n : Measure ℝ) (Icc 0 b)ᶜ = 0) ∧
      Tendsto μs atTop (𝓝 μ₀) ∧
      (∀ n, ∫ y, y ∂markovKreinTransform c (μs n : Measure ℝ) = 1) ∧
      ∫ y, y ∂markovKreinTransform c (μ₀ : Measure ℝ) = 0 ∧
      ¬ Tendsto (fun n ↦ ∫ y, y ∂markovKreinTransform c (μs n : Measure ℝ)) atTop
          (𝓝 (∫ y, y ∂markovKreinTransform c (μ₀ : Measure ℝ))) := by
  let w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hw_pos (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hw_le (n : ℕ) : w n ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let raw (n : ℕ) : Measure ℝ :=
    ENNReal.ofReal (1 - w n) • Measure.dirac 0 +
      ENNReal.ofReal (w n) • Measure.dirac ((n : ℝ) + 1)
  have hprob (n : ℕ) : IsProbabilityMeasure (raw n) := by
    refine ⟨?_⟩
    simp only [raw, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hw_le n)) (hw_pos n).le]
    ring_nf; exact ENNReal.ofReal_one
  let μs (n : ℕ) : ProbabilityMeasure ℝ := ⟨raw n, hprob n⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  have hsupp_n (n : ℕ) : (μs n : Measure ℝ) (Icc 0 ((n : ℝ) + 1))ᶜ = 0 := by
    have hm : MeasurableSet (Icc (0 : ℝ) ((n : ℝ) + 1))ᶜ := isClosed_Icc.isOpen_compl.measurableSet
    have h0 : (0 : ℝ) ∉ (Icc 0 ((n : ℝ) + 1))ᶜ :=
      notMem_compl_iff.mpr ⟨le_rfl, by positivity⟩
    have hn1 : ((n : ℝ) + 1) ∉ (Icc 0 ((n : ℝ) + 1))ᶜ :=
      notMem_compl_iff.mpr ⟨by positivity, le_rfl⟩
    change raw n (Icc 0 ((n : ℝ) + 1))ᶜ = 0
    simp only [raw, add_apply, smul_apply, Measure.dirac_apply' _ hm,
      indicator_of_notMem h0, indicator_of_notMem hn1, smul_zero, add_zero]
  have hlim : Tendsto μs atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hint_n (n : ℕ) : ∫ x, f x ∂(μs n : Measure ℝ) =
        (1 - w n) * f 0 + w n * f ((n : ℝ) + 1) := by
      change ∫ x, f x ∂raw n = _
      rw [integral_add_measure
          ((f.integrable (Measure.dirac 0)).smul_measure ENNReal.ofReal_ne_top)
          ((f.integrable (Measure.dirac ((n : ℝ) + 1))).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hw_le n)), ENNReal.toReal_ofReal (hw_pos n).le]
      simp [smul_eq_mul]
    simp_rw [hint_n]
    have hw_lim : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htail : Tendsto (fun n : ℕ ↦ w n * f ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hw_lim.mul_const ‖f‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos n)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _)
        (hw_pos n).le
    have hmain : Tendsto (fun n : ℕ ↦ (1 - w n) * f 0 + w n * f ((n : ℝ) + 1)) atTop
        (𝓝 ((1 - 0) * f 0 + 0)) :=
      ((tendsto_const_nhds.sub hw_lim).mul_const (f 0)).add htail
    simpa [μ₀] using hmain
  have hmean_n (n : ℕ) : ∫ y, y ∂markovKreinTransform c (μs n : Measure ℝ) = 1 := by
    let _ := hprob n
    rw [integral_id_markovKreinTransform_of_compl_Icc_eq_zero hc (hsupp_n n)]
    change ∫ x, (id : ℝ → ℝ) x ∂raw n = 1
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hw_le n)), ENNReal.toReal_ofReal (hw_pos n).le]
    simp only [id_eq, smul_eq_mul, mul_zero, zero_add]
    dsimp [w]
    field_simp
  have hmean_0 : ∫ y, y ∂markovKreinTransform c (μ₀ : Measure ℝ) = 0 := by
    change ∫ y, y ∂markovKreinTransform c (Measure.dirac 0) = 0
    rw [markovKreinTransform_dirac hc 0, integral_dirac]
  refine ⟨μs, μ₀, fun n ↦ ⟨(n : ℝ) + 1, hsupp_n n⟩, hlim, hmean_n, hmean_0, ?_⟩
  rw [funext hmean_n, hmean_0]
  intro hbad
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hbad)

end PaperLib.ProbabilityTheory
