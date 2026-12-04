module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Minimum

/-!
# Competing Exponential Clocks

This module develops the competing-exponential disintegration theory for a finite nonempty
independent family of exponential random variables `W : ι → Ω → ℝ` with positive rates
`r : ι → ℝ`.

1. **Minimum and canonical argmin (`expMin`, `expArgmin`)**:
   pointwise minimum `expMin W ω = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω)` and
   canonically tie-broken argmin `expArgmin W ω` via `Fintype.truncEquivFin ι`, with
   measurability, strict-inequality characterization, and almost-sure uniqueness of the minimizer.
2. **Residual post-minimum law (`competingExpResidualLaw`)**:
   product measure placing `Measure.dirac 0` at the winning coordinate `i₀` and
   `expMeasure (r j)` at all remaining coordinates `j ≠ i₀`.
3. **Competing-exponential disintegration and conditional independence**:
   joint Lebesgue integral disintegration `lintegral_competingExp` and its auxiliary-variable
   extension `lintegral_competingExp_prod`, winning-clock probabilities `measure_expArgmin_eq`
   and `measureReal_expArgmin_eq`, exponential law of the minimum `hasLaw_expMin`, independence of
   `(expArgmin W, expMin W)` (`indepFun_expArgmin_expMin`), conditional laws and independence of
   the residual clocks given `{ω | expArgmin W ω = i₀}` (`hasLaw_cond_expMin`,
   `hasLaw_cond_sub_expMin`, `indepFun_cond_expMin_sub_expMin`, `iIndepFun_cond_sub_expMin`),
   and binomial-factorial shift identities.

## Main definitions

* `PaperLib.ProbabilityTheory.expMin`: minimum of a finite nonempty family of real random
  variables.
* `PaperLib.ProbabilityTheory.expArgmin`: canonical argmin of a finite nonempty family of real
  random variables.
* `PaperLib.ProbabilityTheory.competingExpResidualLaw`: product residual law with a point mass
  at zero on the winning coordinate.

## Main results

* `PaperLib.ProbabilityTheory.expMin_def`, `PaperLib.ProbabilityTheory.expMin_apply`,
  `PaperLib.ProbabilityTheory.measurable_expMin`, `PaperLib.ProbabilityTheory.expMin_le`,
  `PaperLib.ProbabilityTheory.le_expMin_iff`, `PaperLib.ProbabilityTheory.lt_expMin_iff`:
  order and measurability properties of `PaperLib.ProbabilityTheory.expMin`.
* `PaperLib.ProbabilityTheory.expArgmin_def`,
  `PaperLib.ProbabilityTheory.expMin_eq_apply_expArgmin`,
  `PaperLib.ProbabilityTheory.measurable_expArgmin`,
  `PaperLib.ProbabilityTheory.expArgmin_eq_of_lt`,
  `PaperLib.ProbabilityTheory.ae_expArgmin_eq_iff`:
  canonical argmin identities, measurability, and almost-sure characterization.
* `PaperLib.ProbabilityTheory.competingExpResidualLaw_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_competingExpResidualLaw`,
  `PaperLib.ProbabilityTheory.ae_apply_self_competingExpResidualLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_coord_competingExpResidualLaw`,
  `PaperLib.ProbabilityTheory.iIndepFun_competingExpResidualLaw`:
  probability measure, marginal laws, and coordinate independence of
  `PaperLib.ProbabilityTheory.competingExpResidualLaw`.
* `PaperLib.ProbabilityTheory.lintegral_competingExp`,
  `PaperLib.ProbabilityTheory.lintegral_competingExp_prod`,
  `PaperLib.ProbabilityTheory.measure_expArgmin_eq`,
  `PaperLib.ProbabilityTheory.measureReal_expArgmin_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_expMin`,
  `PaperLib.ProbabilityTheory.indepFun_expArgmin_expMin`,
  `PaperLib.ProbabilityTheory.hasLaw_cond_expMin`,
  `PaperLib.ProbabilityTheory.hasLaw_cond_sub_expMin`,
  `PaperLib.ProbabilityTheory.indepFun_cond_expMin_sub_expMin`,
  `PaperLib.ProbabilityTheory.iIndepFun_cond_sub_expMin`:
  competing-exponential disintegration and conditional independence theorems.
* `PaperLib.ProbabilityTheory.choose_succ_mul_factorial_succ`,
  `PaperLib.ProbabilityTheory.sum_choose_mul_factorial_div_pow`,
  `PaperLib.ProbabilityTheory.sum_choose_mul_factorial_div_pow_ennreal`:
  binomial-factorial shift identities.

## References

* [J. F. C. Kingman, *Poisson Processes*][kingman_1992]
  (DOI: `10.1093/oso/9780198536932.001.0001`).
* [J. R. Norris, *Markov Chains*][norris_1997]
  (DOI: `10.1017/cbo9780511810633`).
* [T. M. Liggett, *Interacting Particle Systems*][liggett_1985]
  (DOI: `10.1007/978-1-4613-8542-4`).
* [E. Reich, *Waiting Times When Queues are in Tandem*][reich_1957]
  (DOI: `10.1214/aoms/1177706889`).
* [S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov
  process*][watanabe_1964] (DOI: `10.4099/jjm1924.34.0_53`).
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Minimum and Canonical Argmin -/

section MinArgmin

/-- The minimum of a finite nonempty family of real-valued random variables. -/
def expMin {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.expMin`. -/
theorem expMin_def {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) :
    expMin W = fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.expMin`. -/
@[grind =]
theorem expMin_apply {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) :
    expMin W ω = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω) :=
  (rfl)

/-- Measurability of `expMin W` when each coordinate `W i` is measurable. -/
@[fun_prop]
theorem measurable_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (expMin W) := by
  simp_rw [expMin_def, Finset.inf'_univ_eq_ciInf]
  exact Measurable.iInf hW

/-- The minimum `expMin W ω` is at most every coordinate `W i ω`. -/
theorem expMin_le {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) (i : ι) :
    expMin W ω ≤ W i ω :=
  Finset.inf'_le (fun j ↦ W j ω) (Finset.mem_univ i)

/-- A real number is at most `expMin W ω` if and only if it is at most every `W i ω`. -/
theorem le_expMin_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) (x : ℝ) :
    x ≤ expMin W ω ↔ ∀ i, x ≤ W i ω := by
  simp [expMin_apply, Finset.le_inf'_iff]

/-- A real number is strictly less than `expMin W ω` if and only if it is strictly less than
every `W i ω`. -/
theorem lt_expMin_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) (x : ℝ) :
    x < expMin W ω ↔ ∀ i, x < W i ω := by
  simp [expMin_apply, Finset.lt_inf'_iff]

/-- Canonical argmin index of a finite nonempty family of real-valued random variables, breaking
ties by choosing the least `Fin (Fintype.card ι)` index under `Fintype.truncEquivFin ι` achieving
`expMin W ω`. -/
def expArgmin {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) : ι :=
  let _ := Classical.decEq ι
  let _ := Classical.decPred fun k : Fin (Fintype.card ι) ↦
    W ((Fintype.truncEquivFin ι).out.symm k) ω = expMin W ω
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  e.symm (WithTop.untopD ⟨0, Fintype.card_pos⟩
    (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ W (e.symm k) ω = expMin W ω).min)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.expArgmin`. -/
theorem expArgmin_def {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) :
    expArgmin W = fun ω ↦
      let _ := Classical.decEq ι
      let _ := Classical.decPred fun k : Fin (Fintype.card ι) ↦
        W ((Fintype.truncEquivFin ι).out.symm k) ω = expMin W ω
      let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
      e.symm (WithTop.untopD ⟨0, Fintype.card_pos⟩
        (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦
          W (e.symm k) ω = expMin W ω).min) :=
  (rfl)

private lemma expArgmin_eq_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) (i : ι) :
    expArgmin W ω = i ↔
      W i ω = expMin W ω ∧
        ∀ k : Fin (Fintype.card ι),
          let _ := Classical.decEq ι
          k < (Fintype.truncEquivFin ι).out i →
            W ((Fintype.truncEquivFin ι).out.symm k) ω ≠ expMin W ω := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  let s : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun k ↦ W (e.symm k) ω = expMin W ω
  have hex : s.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ W j ω)
    exact ⟨e j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [s, e, expMin_apply] using hj.symm⟩⟩
  have huntop : WithTop.untopD ⟨0, Fintype.card_pos⟩ s.min = s.min' hex := by
    rw [← Finset.coe_min' hex, WithTop.untopD_coe]
  have hdef : expArgmin W ω = e.symm (s.min' hex) := by
    rw [expArgmin_def]
    dsimp only
    convert congrArg e.symm huntop using 2
  rw [hdef, e.symm_apply_eq]
  constructor
  · intro hmin
    refine ⟨?_, fun k hk hwk ↦ ?_⟩
    · have hmem : e i ∈ s := hmin ▸ Finset.min'_mem s hex
      simpa [s, e] using (Finset.mem_filter.mp hmem).2
    · have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩
      have hle : s.min' hex ≤ k := Finset.min'_le s k hmem
      exact absurd (hmin ▸ hk) (not_lt_of_ge hle)
  · rintro ⟨hwi, hlt⟩
    have hmem : e i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hwi⟩
    refine le_antisymm (Finset.min'_le s (e i) hmem) ?_
    refine Finset.le_min' s hex (e i) fun k hk ↦ ?_
    by_contra! hklt
    exact hlt k hklt (Finset.mem_filter.mp hk).2

/-- The minimum `expMin W ω` equals `W (expArgmin W ω) ω`. -/
theorem expMin_eq_apply_expArgmin {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) :
    expMin W ω = W (expArgmin W ω) ω :=
  ((expArgmin_eq_iff W ω (expArgmin W ω)).mp rfl).1.symm

private lemma measurableSet_expArgmin_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (i : ι) :
    MeasurableSet {ω | expArgmin W ω = i} := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  have hset : {ω | expArgmin W ω = i} =
      {ω | W i ω = expMin W ω} ∩
        ⋂ k ∈ Finset.univ.filter (· < e i), {ω | W (e.symm k) ω = expMin W ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, expArgmin_eq_iff, mem_inter_iff, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_compl_iff]
    rfl
  rw [hset]
  refine (measurableSet_eq_fun (hW i) (measurable_expMin hW)).inter ?_
  refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
  exact (measurableSet_eq_fun (hW (e.symm k)) (measurable_expMin hW)).compl

/-- Measurability of `expArgmin W` when each coordinate `W i` is measurable. -/
@[fun_prop]
theorem measurable_expArgmin {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Fintype ι] [Nonempty ι] {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (expArgmin W) := by
  intro S _
  have hpre : (expArgmin W) ⁻¹' S = ⋃ i : {i : ι // i ∈ S}, {ω | expArgmin W ω = i.1} := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_expArgmin_eq hW i.1

/-- If `W i ω` is strictly less than `W j ω` for all `j ≠ i`, then `expArgmin W ω = i`. -/
theorem expArgmin_eq_of_lt {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → Ω → ℝ} {ω : Ω} {i : ι} (h : ∀ j ≠ i, W i ω < W j ω) :
    expArgmin W ω = i := by
  classical
  have hmin : W i ω = expMin W ω := by
    refine le_antisymm ?_ (expMin_le W ω i)
    refine (le_expMin_iff W ω (W i ω)).mpr fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · exact le_rfl
    · exact (h j hj).le
  rw [expArgmin_eq_iff]
  refine ⟨hmin, fun k hk hwk ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  have hne : e.symm k ≠ i := fun heq ↦ hk.ne (e.symm.injective (by simpa [e] using heq))
  have hlt := h (e.symm k) hne
  linarith

/-- Under independent exponential clocks with positive rates, the event `expArgmin W ω = i`
agrees almost surely with the strict-minimum event `∀ j ≠ i, W i ω < W j ω`. -/
theorem ae_expArgmin_eq_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i : ι) :
    {ω | expArgmin W ω = i} =ᵐ[P] {ω | ∀ j ≠ i, W i ω < W j ω} := by
  have hprob : ∀ j, IsProbabilityMeasure (expMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr j)
  have hP : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  have hne : ∀ᵐ ω ∂P, ∀ j : ι, j ≠ i → W i ω ≠ W j ω := by
    refine ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : j = i
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    · have hpair : HasLaw (fun ω ↦ (W i ω, W j ω))
          ((expMeasure (r i)).prod (expMeasure (r j))) P :=
        (hindep.indepFun (Ne.symm hij)).hasLaw_prod (hlaw i) (hlaw j)
      have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hdiag : ((expMeasure (r i)).prod (expMeasure (r j))) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
        rw [Measure.prod_apply hdiag_meas]
        have hsec : ∀ x : ℝ, (expMeasure (r j)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
          intro x
          have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
            ext y
            simp [eq_comm]
          rw [hsub, measure_singleton]
        simp only [hsec, lintegral_const, zero_mul]
      have hnull : P {ω | W i ω = W j ω} = 0 := by
        have hmeas_pair : AEMeasurable (fun ω ↦ (W i ω, W j ω)) P :=
          (hlaw i).aemeasurable.prodMk (hlaw j).aemeasurable
        have hpre : (fun ω ↦ (W i ω, W j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
            {ω | W i ω = W j ω} := rfl
        rw [← hpre, ← Measure.map_apply_of_aemeasurable hmeas_pair hdiag_meas, hpair.map_eq, hdiag]
      exact (ae_iff.mpr (by simpa using hnull)).mono fun ω hω _ ↦ hω
  filter_upwards [hne] with ω hω
  constructor
  · rintro rfl j hj
    have hle : W (expArgmin W ω) ω ≤ W j ω := by
      rw [← expMin_eq_apply_expArgmin W ω]
      exact expMin_le W ω j
    exact lt_of_le_of_ne hle (hω j hj)
  · exact expArgmin_eq_of_lt

end MinArgmin

/-! ### 2. Residual Post-Minimum Law -/

section ResidualLaw

/-- Residual post-minimum product law on `ι → ℝ` given winning clock `i₀`, placing a Dirac mass at
`0` on coordinate `i₀` and `expMeasure (r j)` on all remaining coordinates `j ≠ i₀`. -/
def competingExpResidualLaw {ι : Type*} [Fintype ι] (r : ι → ℝ) (i₀ : ι) : Measure (ι → ℝ) :=
  let _ := Classical.decEq ι
  Measure.pi (fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j))

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.competingExpResidualLaw`. -/
theorem competingExpResidualLaw_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (i₀ : ι) :
    competingExpResidualLaw r i₀ =
      let _ := Classical.decEq ι
      Measure.pi (fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)) :=
  (rfl)

/-- When all rates are positive, `competingExpResidualLaw r i₀` is a probability measure. -/
theorem isProbabilityMeasure_competingExpResidualLaw {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) :
    IsProbabilityMeasure (competingExpResidualLaw r i₀) := by
  classical
  have hprob : ∀ j : ι,
      IsProbabilityMeasure (if j = i₀ then Measure.dirac (0 : ℝ) else expMeasure (r j)) := by
    intro j
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_expMeasure (hr j)
  rw [competingExpResidualLaw_def]
  infer_instance

/-- Under `competingExpResidualLaw r i₀`, the winning coordinate `i₀` equals `0` almost surely. -/
theorem ae_apply_self_competingExpResidualLaw {ι : Type*} [Fintype ι] (r : ι → ℝ) (i₀ : ι) :
    ∀ᵐ z ∂competingExpResidualLaw r i₀, z i₀ = 0 := by
  classical
  rw [ae_iff, competingExpResidualLaw_def]
  let μ : ι → Measure ℝ := fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)
  have hsig : ∀ j : ι, SigmaFinite (μ j) := by
    intro j
    dsimp [μ]
    split_ifs
    · infer_instance
    · rcases lt_or_ge 0 (r j) with hj | hj
      · have := isProbabilityMeasure_expMeasure hj
        infer_instance
      · rw [expMeasure_of_nonpos hj]
        infer_instance
  have hset : {z : ι → ℝ | ¬ z i₀ = 0} =
      Set.univ.pi (fun j : ι ↦ if j = i₀ then ({(0 : ℝ)}ᶜ : Set ℝ) else Set.univ) := by
    ext z
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j
      split_ifs with hj
      · exact hj ▸ h
      · trivial
    · intro h
      simpa using h i₀
  change (Measure.pi μ) {z : ι → ℝ | ¬ z i₀ = 0} = 0
  rw [hset, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  simp [μ]

/-- Under `competingExpResidualLaw r i₀` with positive rates, each non-winning coordinate `j ≠ i₀`
has law `expMeasure (r j)`. -/
theorem hasLaw_coord_competingExpResidualLaw {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) {j : ι} (hj : j ≠ i₀) :
    HasLaw (fun z : ι → ℝ ↦ z j) (expMeasure (r j)) (competingExpResidualLaw r i₀) := by
  classical
  let _ : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr i₀
  refine ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
  let μ : ι → Measure ℝ := fun k ↦ if k = i₀ then Measure.dirac 0 else expMeasure (r k)
  have hprob : ∀ k : ι, IsProbabilityMeasure (μ k) := by
    intro k
    dsimp [μ]
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_expMeasure (hr k)
  rw [competingExpResidualLaw_def]
  change (Measure.pi μ).map (Function.eval j) = expMeasure (r j)
  rw [(measurePreserving_eval μ j).map_eq]
  simp [μ, hj]

/-- Under `competingExpResidualLaw r i₀` with positive rates, the coordinate projections are
mutually independent. -/
theorem iIndepFun_competingExpResidualLaw {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) :
    iIndepFun (fun (j : ι) (z : ι → ℝ) ↦ z j) (competingExpResidualLaw r i₀) := by
  classical
  have hprob : ∀ k : ι,
      IsProbabilityMeasure (if k = i₀ then Measure.dirac (0 : ℝ) else expMeasure (r k)) := by
    intro k
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_expMeasure (hr k)
  rw [competingExpResidualLaw_def]
  convert iIndepFun_pi
    (μ := fun k : ι ↦ if k = i₀ then Measure.dirac (0 : ℝ) else expMeasure (r k))
    fun _ ↦ measurable_id.aemeasurable
  rfl

end ResidualLaw

/-! ### 3. Disintegration and Competing-Exponential Theorems -/

section Disintegration

private lemma pi_smul_nnreal {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (c : ι → ℝ≥0) (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, Measure.pi_pi]
  simp_rw [smul_apply, Algebra.smul_def]
  rw [map_prod, Finset.prod_mul_distrib]

private def splitCoordEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({j : ι // j ≠ i₀} → ℝ) where
  toEquiv :=
    { toFun := fun w ↦ (w i₀, fun j ↦ w j.1)
      invFun := fun p j ↦ if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
      left_inv := fun w ↦ by
        funext j
        dsimp only
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨x, y⟩ ↦ by
        ext j
        · simp
        · simp [j.2] }
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun p : ℝ × ({j : ι // j ≠ i₀} → ℝ) ↦
      if h' : j = i₀ then p.1 else p.2 ⟨j, h'⟩
    by_cases h : j = i₀
    · have h_eq : (fun p : ℝ × ({j : ι // j ≠ i₀} → ℝ) ↦
          if h' : j = i₀ then p.1 else p.2 ⟨j, h'⟩) = fun p ↦ p.1 := by
        funext p
        exact dite_eq_left h
      rw [h_eq]
      exact measurable_fst
    · have h_eq : (fun p : ℝ × ({j : ι // j ≠ i₀} → ℝ) ↦
          if h' : j = i₀ then p.1 else p.2 ⟨j, h'⟩) = fun p ↦ p.2 ⟨j, h⟩ := by
        funext p
        exact dite_eq_right h
      rw [h_eq]
      exact (measurable_pi_apply (⟨j, h⟩ : {j : ι // j ≠ i₀})).comp measurable_snd

private lemma splitCoordEquiv_symm_apply {ι : Type*} [DecidableEq ι] (i₀ : ι)
    (x : ℝ) (y : {j : ι // j ≠ i₀} → ℝ) (j : ι) :
    (splitCoordEquiv i₀).symm (x, y) j = if h : j = i₀ then x else y ⟨j, h⟩ :=
  rfl

private lemma measurePreserving_splitCoordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (i₀ : ι) :
    MeasurePreserving (splitCoordEquiv i₀) (Measure.pi μ)
      ((μ i₀).prod (Measure.pi (fun j : {j : ι // j ≠ i₀} ↦ μ j.1))) := by
  refine MeasurePreserving.symm _
    ⟨(splitCoordEquiv i₀).symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : (splitCoordEquiv i₀).symm ⁻¹' (Set.univ.pi s) =
      (s i₀) ×ˢ (Set.univ.pi fun j : {j : ι // j ≠ i₀} ↦ s j.1) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, splitCoordEquiv_symm_apply]
    constructor
    · intro h
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa using h i₀
      · simpa [j.2] using h j.1
    · rintro ⟨hx, hy⟩ j
      split_ifs with hj
      · subst hj; exact hx
      · exact hy ⟨j, hj⟩
  rw [(splitCoordEquiv i₀).symm.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (s j)) (Finset.mem_univ i₀)]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.erase i₀)
    (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
    fun j ↦ μ j (s j)).symm

private lemma lintegral_pi_expMeasure_competing {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι)
    {f : ℝ → (ι → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ w in {w : ι → ℝ | ∀ j ≠ i₀, w i₀ < w j},
        f (w i₀) (fun j ↦ if j = i₀ then 0 else w j - w i₀)
        ∂(Measure.pi fun j ↦ expMeasure (r j)) =
      (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
        ∫⁻ x, ∫⁻ z, f x z ∂(competingExpResidualLaw r i₀) ∂(expMeasure (∑ i, r i)) := by
  let ι' := {j : ι // j ≠ i₀}
  let eSplit := splitCoordEquiv i₀
  let μ : ι → Measure ℝ := fun j ↦ expMeasure (r j)
  let ρ : Measure (ι → ℝ) := Measure.pi μ
  let ρ' : Measure (ι' → ℝ) := Measure.pi (fun j : ι' ↦ expMeasure (r j.1))
  have hprob : ∀ j : ι, IsProbabilityMeasure (μ j) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr j)
  have hprob' : ∀ j : ι', IsProbabilityMeasure (expMeasure (r j.1)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr j.1)
  have hmp : MeasurePreserving eSplit ρ ((expMeasure (r i₀)).prod ρ') :=
    measurePreserving_splitCoordEquiv μ i₀
  let T : (ι → ℝ) → (ι → ℝ) := fun w j ↦ if j = i₀ then 0 else w j - w i₀
  have hT : Measurable T := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    dsimp only [T]
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply j).sub (measurable_pi_apply i₀)
  let S : Set (ι → ℝ) := {w | ∀ j ≠ i₀, w i₀ < w j}
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ j : ι, if j = i₀ then Set.univ else {w : ι → ℝ | w i₀ < w j} := by
      ext w
      simp [S]
    rw [hEq]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j)
  let g : (ι → ℝ) → ℝ≥0∞ := S.indicator fun w ↦ f (w i₀) (T w)
  have hg : Measurable g :=
    (hf.comp ((measurable_pi_apply i₀).prodMk hT)).indicator hS
  have hT_symm : ∀ (x : ℝ) (y : ι' → ℝ),
      T (eSplit.symm (x, y)) = eSplit.symm (0, fun j : ι' ↦ y j - x) := by
    intro x y
    funext j
    simp only [T, eSplit, splitCoordEquiv_symm_apply]
    split_ifs with hj
    · rfl
    · rfl
  have hS_symm : ∀ (x : ℝ) (y : ι' → ℝ),
      eSplit.symm (x, y) ∈ S ↔ y ∈ Set.univ.pi (fun _ : ι' ↦ Set.Ioi x) := by
    intro x y
    simp only [S, mem_ofPred_eq, mem_univ_pi, mem_Ioi]
    constructor
    · intro h ⟨j, hj⟩
      have h1 := h j hj
      rw [splitCoordEquiv_symm_apply, splitCoordEquiv_symm_apply,
        dite_eq_left rfl, dite_eq_right hj] at h1
      exact h1
    · intro h j hj
      rw [splitCoordEquiv_symm_apply, splitCoordEquiv_symm_apply,
        dite_eq_left rfl, dite_eq_right hj]
      exact h ⟨j, hj⟩
  have h_lhs : ∫⁻ w in S, f (w i₀) (T w) ∂ρ =
      ∫⁻ x, ∫⁻ y in Set.univ.pi (fun _ : ι' ↦ Set.Ioi x),
        f x (eSplit.symm (0, fun j : ι' ↦ y j - x)) ∂ρ' ∂(expMeasure (r i₀)) := by
    rw [← lintegral_indicator hS, ← hmp.symm.lintegral_comp hg]
    have hg_meas : Measurable (fun p : ℝ × (ι' → ℝ) ↦ g (eSplit.symm p)) :=
      hg.comp eSplit.symm.measurable
    rw [lintegral_prod _ hg_meas.aemeasurable]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsec : MeasurableSet (Set.univ.pi (fun _ : ι' ↦ Set.Ioi x)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    rw [← lintegral_indicator hsec]
    refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [g, Set.indicator_apply]
    split_ifs with hy
    · have h0 : eSplit.symm (x, y) i₀ = x := by
        rw [splitCoordEquiv_symm_apply, dite_eq_left rfl]
      rw [h0, hT_symm, Set.indicator_of_mem ((hS_symm x y).mp hy)]
    · rw [Set.indicator_of_notMem ((hS_symm x y).not.mp hy)]
  have h_res_mp : MeasurePreserving eSplit (competingExpResidualLaw r i₀)
      ((Measure.dirac (0 : ℝ)).prod ρ') := by
    let μ' : ι → Measure ℝ := fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)
    have hprob' : ∀ j, IsProbabilityMeasure (μ' j) := by
      intro j
      dsimp only [μ']
      split_ifs
      · infer_instance
      · exact isProbabilityMeasure_expMeasure (hr j)
    have h_res_eq : competingExpResidualLaw r i₀ = Measure.pi μ' := by
      rw [competingExpResidualLaw_def]
      dsimp only
      congr 1
      funext j
      by_cases h : j = i₀
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    have hprod_eq : ((Measure.dirac (0 : ℝ)).prod ρ') =
        (μ' i₀).prod (Measure.pi fun j : ι' ↦ μ' j.1) := by
      congr 1
      · exact (ite_eq_left (rfl : i₀ = i₀)).symm
      · dsimp only [ρ', μ']
        congr 1
        funext ⟨j, hj⟩
        exact (ite_eq_right hj).symm
    rw [h_res_eq, hprod_eq]
    exact measurePreserving_splitCoordEquiv μ' i₀
  have h_rhs_inner : ∀ x : ℝ,
      ∫⁻ z, f x z ∂(competingExpResidualLaw r i₀) =
        ∫⁻ y, f x (eSplit.symm (0, y)) ∂ρ' := by
    intro x
    have hfx : Measurable (fun z : ι → ℝ ↦ f x z) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [← h_res_mp.symm.lintegral_comp hfx]
    have hfx' : Measurable (fun p : ℝ × (ι' → ℝ) ↦ f x (eSplit.symm p)) :=
      hfx.comp eSplit.symm.measurable
    rw [lintegral_prod _ hfx'.aemeasurable, lintegral_dirac]
  have h_inner_shift : ∀ x : ℝ, 0 ≤ x →
      (∫⁻ y in Set.univ.pi (fun _ : ι' ↦ Set.Ioi x),
          f x (eSplit.symm (0, fun j : ι' ↦ y j - x)) ∂ρ') =
        ENNReal.ofReal (Real.exp (-((∑ j : ι', r j.1) * x))) *
          ∫⁻ y, f x (eSplit.symm (0, y)) ∂ρ' := by
    intro x hx
    have hfx : Measurable (fun y : ι' → ℝ ↦ f x (eSplit.symm (0, y))) :=
      hf.comp (measurable_const.prodMk (eSplit.symm.measurable.comp
        (measurable_const.prodMk measurable_id)))
    have hshift_meas : Measurable (fun (y : ι' → ℝ) (j : ι') ↦ y j - x) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const
    rw [← lintegral_map hfx hshift_meas]
    have hmap_eq : (ρ'.restrict (Set.univ.pi (fun _ : ι' ↦ Set.Ioi x))).map
        (fun (y : ι' → ℝ) (j : ι') ↦ y j - x) =
        (∏ j : ι', Real.toNNReal (Real.exp (-(r j.1 * x)))) • ρ' := by
      have hres : ρ'.restrict (Set.univ.pi (fun _ : ι' ↦ Set.Ioi x)) =
          Measure.pi (fun j : ι' ↦ (expMeasure (r j.1)).restrict (Set.Ioi x)) :=
        Measure.restrict_pi_pi _ _
      have hfin_map : ∀ j : ι',
          SigmaFinite (((expMeasure (r j.1)).restrict (Set.Ioi x)).map (fun u ↦ u - x)) :=
        fun _ ↦ inferInstance
      rw [hres, Measure.pi_map_pi (f := fun (_ : ι') (u : ℝ) ↦ u - x)
        fun _ ↦ (continuous_sub_right x).measurable.aemeasurable]
      have hcoord : ∀ j : ι',
          ((expMeasure (r j.1)).restrict (Set.Ioi x)).map (fun u ↦ u - x) =
            Real.toNNReal (Real.exp (-(r j.1 * x))) • expMeasure (r j.1) := by
        intro j
        have hcond := TauCeti.Probability.map_sub_cond_expMeasure (hr j.1) hx
        have hmeas_pos : expMeasure (r j.1) (Set.Ioi x) ≠ 0 := by
          rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) x, ite_eq_left hx]
          exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        have hmeas_top : expMeasure (r j.1) (Set.Ioi x) ≠ ⊤ := measure_ne_top _ _
        rw [_root_.ProbabilityTheory.cond,
          Measure.map_smul _ (continuous_sub_right x).measurable.aemeasurable] at hcond
        have hsmul := congrArg (fun ν ↦ expMeasure (r j.1) (Set.Ioi x) • ν) hcond
        rw [smul_smul, ENNReal.mul_inv_cancel hmeas_pos hmeas_top, one_smul,
          TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) x, ite_eq_left hx] at hsmul
        have hsmul_eq : (Real.toNNReal (Real.exp (-(r j.1 * x))) • expMeasure (r j.1)) =
            ENNReal.ofReal (Real.exp (-(r j.1 * x))) • expMeasure (r j.1) := by
          ext s _
          rw [smul_apply, smul_apply, ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
          congr 2
          ext
          exact Real.coe_toNNReal _ (Real.exp_nonneg _)
        rw [hsmul_eq, ← hsmul]
      simp_rw [hcoord]
      exact pi_smul_nnreal _ _
    rw [hmap_eq, lintegral_smul_measure]
    congr 1
    apply NNReal.coe_injective
    push_cast
    simp_rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  let H : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y, f x (eSplit.symm (0, y)) ∂ρ'
  have hH_meas : Measurable H :=
    (hf.comp (measurable_fst.prodMk (eSplit.symm.measurable.comp
      (measurable_const.prodMk measurable_snd)))).lintegral_prod_right'
  have h_ae_pos : ∀ᵐ x ∂(expMeasure (r i₀)), 0 ≤ x :=
    (TauCeti.Probability.ae_pos_expMeasure (r i₀)).mono fun _ hx ↦ hx.le
  rw [h_lhs]
  have h_lhs_eq : (∫⁻ x, ∫⁻ y in Set.univ.pi (fun _ : ι' ↦ Set.Ioi x),
        f x (eSplit.symm (0, fun j : ι' ↦ y j - x)) ∂ρ' ∂(expMeasure (r i₀))) =
      ∫⁻ x, (if 0 ≤ x then ENNReal.ofReal (Real.exp (-((∑ j : ι', r j.1) * x))) else 0) *
        H x ∂(expMeasure (r i₀)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_pos] with x hx
    rw [h_inner_shift x hx, ite_eq_left hx]
  rw [h_lhs_eq]
  simp_rw [h_rhs_inner]
  let S_shift : ℝ → ℝ≥0∞ := fun x ↦
    if 0 ≤ x then ENNReal.ofReal (Real.exp (-((∑ j : ι', r j.1) * x))) else 0
  have h_shift_meas : Measurable S_shift := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact ((continuous_const.mul continuous_id).neg.rexp.measurable).ennreal_ofReal
  change (∫⁻ x, (S_shift * H) x ∂(expMeasure (r i₀))) =
    (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
      ∫⁻ x, H x ∂(expMeasure (∑ i, r i))
  have hexp_meas : ∀ s : ℝ, Measurable (exponentialPDF s) :=
    fun s ↦ (measurable_exponentialPDFReal s).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity (r i₀),
    TauCeti.Probability.expMeasure_eq_withDensity (∑ i, r i),
    lintegral_withDensity_eq_lintegral_mul volume (hexp_meas (r i₀)) (h_shift_meas.mul hH_meas),
    lintegral_withDensity_eq_lintegral_mul volume (hexp_meas (∑ i, r i)) hH_meas,
    ← lintegral_const_mul _ ((hexp_meas (∑ i, r i)).mul hH_meas)]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.mul_apply, S_shift]
  by_cases hx : 0 ≤ x
  · have hR_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    have hsum_split : ∑ i, r i = r i₀ + ∑ j : ι', r j.1 := by
      rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)]
      congr 1
      exact Finset.sum_subtype (Finset.univ.erase i₀)
        (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j))) r
    rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, ite_eq_left hx,
      ← mul_assoc, ← mul_assoc]
    congr 1
    have hR0 : ENNReal.ofReal (∑ i, r i) ≠ 0 := (ENNReal.ofReal_pos.mpr hR_pos).ne'
    have hRT : ENNReal.ofReal (∑ i, r i) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_mul (mul_nonneg (hr i₀).le (Real.exp_nonneg _))]
    conv_rhs =>
      rw [ENNReal.ofReal_mul hR_pos.le, ← mul_assoc, ENNReal.div_mul_cancel hR0 hRT,
        ← ENNReal.ofReal_mul (hr i₀).le]
    congr 1
    rw [mul_assoc, ← Real.exp_add, hsum_split]
    ring_nf
  · have hx_lt : x < 0 := lt_of_not_ge hx
    rw [exponentialPDF_of_neg hx_lt, exponentialPDF_of_neg hx_lt, zero_mul, zero_mul, mul_zero]

/-- **Competing-exponential disintegration.** For an independent family `W : ι → Ω → ℝ` of
exponential random variables with positive rates `r : ι → ℝ`, on the event `expArgmin W ω = i₀`
the joint law of `(expMin W ω, fun j ↦ W j ω - expMin W ω)` factors into the winning
probability `ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)`, the total-rate exponential law
`expMeasure (∑ i, r i)` for the minimum, and `competingExpResidualLaw r i₀` for the vector of
post-minimum excesses. -/
theorem lintegral_competingExp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) {f : ℝ → (ι → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω in {ω | expArgmin W ω = i₀},
        f (expMin W ω) (fun j ↦ W j ω - expMin W ω) ∂P =
      (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
        ∫⁻ x, ∫⁻ z, f x z ∂(competingExpResidualLaw r i₀) ∂(expMeasure (∑ i, r i)) := by
  classical
  let Φ : Ω → ι → ℝ := fun ω j ↦ W j ω
  have hΦ_meas : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun j ↦ (hlaw j).aemeasurable
  have hΦ_law : P.map Φ = Measure.pi (fun j ↦ expMeasure (r j)) := by
    rw [hindep.map_fun_eq_infinitePi_map₀' fun j ↦ (hlaw j).aemeasurable,
      Measure.infinitePi_eq_pi]
    congr 1
    funext j
    exact (hlaw j).map_eq
  let S : Set (ι → ℝ) := {w | ∀ j ≠ i₀, w i₀ < w j}
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ j : ι, if j = i₀ then Set.univ else {w : ι → ℝ | w i₀ < w j} := by
      ext w
      simp [S]
    rw [hEq]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j)
  let T : (ι → ℝ) → (ι → ℝ) := fun w j ↦ if j = i₀ then 0 else w j - w i₀
  have hT : Measurable T := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    dsimp only [T]
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply j).sub (measurable_pi_apply i₀)
  let g : (ι → ℝ) → ℝ≥0∞ := S.indicator fun w ↦ f (w i₀) (T w)
  have hg : Measurable g :=
    (hf.comp ((measurable_pi_apply i₀).prodMk hT)).indicator hS
  have h_ae : {ω | expArgmin W ω = i₀} =ᵐ[P] Φ ⁻¹' S :=
    ae_expArgmin_eq_iff hr hindep hlaw i₀
  rw [setLIntegral_congr h_ae, ← lintegral_indicator₀ (hΦ_meas.nullMeasurableSet_preimage hS)]
  have h_ind_eq : ∀ ω : Ω,
      (Φ ⁻¹' S).indicator (fun ω ↦ f (expMin W ω) (fun j ↦ W j ω - expMin W ω)) ω =
        g (Φ ω) := by
    intro ω
    simp only [g, Set.indicator_apply, Set.mem_preimage]
    split_ifs with hω
    · have hmin : expMin W ω = W i₀ ω := by
        refine le_antisymm (expMin_le W ω i₀) ((le_expMin_iff W ω (W i₀ ω)).mpr fun j ↦ ?_)
        rcases eq_or_ne j i₀ with rfl | hj
        · exact le_rfl
        · exact (hω j hj).le
      rw [hmin]
      congr 1
      funext j
      simp only [T, Φ]
      split_ifs with hj
      · subst hj
        exact sub_self _
      · rfl
    · rfl
  simp_rw [h_ind_eq]
  rw [← lintegral_map' hg.aemeasurable hΦ_meas, hΦ_law]
  dsimp only [g]
  rw [lintegral_indicator hS]
  exact lintegral_pi_expMeasure_competing hr i₀ hf

/-- **Competing-exponential disintegration with an auxiliary independent random variable.**
Extends `PaperLib.ProbabilityTheory.lintegral_competingExp` to include an independent
measurable random variable `Z : Ω → α`. -/
theorem lintegral_competingExp_prod {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) {α : Type*} [MeasurableSpace α] {Z : Ω → α} (hZ : Measurable Z)
    (hindepZ : IndepFun (fun ω i ↦ W i ω) Z P)
    {f : ℝ → (ι → ℝ) → α → ℝ≥0∞}
    (hf : Measurable (fun p : (ℝ × (ι → ℝ)) × α ↦ f p.1.1 p.1.2 p.2)) :
    ∫⁻ ω in {ω | expArgmin W ω = i₀},
        f (expMin W ω) (fun j ↦ W j ω - expMin W ω) (Z ω) ∂P =
      (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
        ∫⁻ x, ∫⁻ z, ∫⁻ a, f x z a ∂(P.map Z) ∂(competingExpResidualLaw r i₀)
          ∂(expMeasure (∑ i, r i)) := by
  classical
  let ν : Measure α := P.map Z
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let f' : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x z ↦ ∫⁻ a, f x z a ∂ν
  have hf' : Measurable (Function.uncurry f') := by
    have h_unc : Function.uncurry f' = fun p : ℝ × (ι → ℝ) ↦ ∫⁻ a, f p.1 p.2 a ∂ν := rfl
    rw [h_unc]
    exact hf.lintegral_prod_right'
  let Φ : Ω → ι → ℝ := fun ω j ↦ W j ω
  have hΦ_meas : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun j ↦ (hlaw j).aemeasurable
  have hpair_law : P.map (fun ω ↦ (Φ ω, Z ω)) = (P.map Φ).prod ν :=
    hindepZ.map_prod_eq_prod_map_map hΦ_meas hZ.aemeasurable
  let S : Set (ι → ℝ) := {w | ∀ j ≠ i₀, w i₀ < w j}
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ j : ι, if j = i₀ then Set.univ else {w : ι → ℝ | w i₀ < w j} := by
      ext w
      simp [S]
    rw [hEq]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j)
  let T : (ι → ℝ) → (ι → ℝ) := fun w j ↦ if j = i₀ then 0 else w j - w i₀
  have hT : Measurable T := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    dsimp only [T]
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply j).sub (measurable_pi_apply i₀)
  let G : (ι → ℝ) × α → ℝ≥0∞ := fun p ↦ S.indicator (fun w ↦ f (w i₀) (T w) p.2) p.1
  have hG : Measurable G := by
    have hbase : Measurable (fun p : (ι → ℝ) × α ↦ f (p.1 i₀) (T p.1) p.2) :=
      hf.comp ((((measurable_pi_apply i₀).comp measurable_fst).prodMk
        (hT.comp measurable_fst)).prodMk measurable_snd)
    have hS' : MeasurableSet (S ×ˢ (Set.univ : Set α)) := hS.prod MeasurableSet.univ
    have hG_eq : G = (S ×ˢ (Set.univ : Set α)).indicator
        (fun p : (ι → ℝ) × α ↦ f (p.1 i₀) (T p.1) p.2) := by
      ext ⟨w, a⟩
      simp [G, Set.indicator_apply]
    rw [hG_eq]
    exact hbase.indicator hS'
  have h_ae : {ω | expArgmin W ω = i₀} =ᵐ[P] Φ ⁻¹' S :=
    ae_expArgmin_eq_iff hr hindep hlaw i₀
  rw [setLIntegral_congr h_ae, ← lintegral_indicator₀ (hΦ_meas.nullMeasurableSet_preimage hS)]
  have h_ind_eq : ∀ ω : Ω,
      (Φ ⁻¹' S).indicator (fun ω ↦ f (expMin W ω) (fun j ↦ W j ω - expMin W ω) (Z ω)) ω =
        G (Φ ω, Z ω) := by
    intro ω
    simp only [G, Set.indicator_apply, Set.mem_preimage]
    split_ifs with hω
    · have hmin : expMin W ω = W i₀ ω := by
        refine le_antisymm (expMin_le W ω i₀) ((le_expMin_iff W ω (W i₀ ω)).mpr fun j ↦ ?_)
        rcases eq_or_ne j i₀ with rfl | hj
        · exact le_rfl
        · exact (hω j hj).le
      rw [hmin]
      congr 1
      funext j
      simp only [T, Φ]
      split_ifs with hj
      · subst hj
        exact sub_self _
      · rfl
    · rfl
  simp_rw [h_ind_eq]
  let _ : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas).mpr inferInstance
  rw [← lintegral_map' hG.aemeasurable (hΦ_meas.prodMk hZ.aemeasurable), hpair_law,
    lintegral_prod _ hG.aemeasurable]
  have h_fubini : (∫⁻ w, ∫⁻ a, G (w, a) ∂ν ∂(P.map Φ)) =
      ∫⁻ ω in {ω | expArgmin W ω = i₀},
        f' (expMin W ω) (fun j ↦ W j ω - expMin W ω) ∂P := by
    rw [setLIntegral_congr h_ae, ← lintegral_indicator₀ (hΦ_meas.nullMeasurableSet_preimage hS)]
    let g' : (ι → ℝ) → ℝ≥0∞ := S.indicator fun w ↦ f' (w i₀) (T w)
    have hg' : Measurable g' :=
      (hf'.comp ((measurable_pi_apply i₀).prodMk hT)).indicator hS
    have h_ind_eq' : ∀ ω : Ω,
        (Φ ⁻¹' S).indicator (fun ω ↦ f' (expMin W ω) (fun j ↦ W j ω - expMin W ω)) ω =
          g' (Φ ω) := by
      intro ω
      simp only [g', Set.indicator_apply, Set.mem_preimage]
      split_ifs with hω
      · have hmin : expMin W ω = W i₀ ω := by
          refine le_antisymm (expMin_le W ω i₀) ((le_expMin_iff W ω (W i₀ ω)).mpr fun j ↦ ?_)
          rcases eq_or_ne j i₀ with rfl | hj
          · exact le_rfl
          · exact (hω j hj).le
        rw [hmin]
        congr 1
        funext j
        simp only [T, Φ]
        split_ifs with hj
        · subst hj
          exact sub_self _
        · rfl
      · rfl
    simp_rw [h_ind_eq']
    rw [← lintegral_map' hg'.aemeasurable hΦ_meas]
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [G, g', Set.indicator_apply]
    split_ifs
    · rfl
    · simp
  rw [h_fubini]
  exact lintegral_competingExp hr hindep hlaw i₀ hf'

/-- Under independent exponential clocks with positive rates, the probability that clock `i₀` wins
is `ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)`. -/
theorem measure_expArgmin_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) :
    P {ω | expArgmin W ω = i₀} = ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i) := by
  have hprob_res : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr i₀
  have hprob_min : IsProbabilityMeasure (expMeasure (∑ i, r i)) :=
    isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty)
  have hdis := lintegral_competingExp hr hindep hlaw i₀
    (f := fun (_ : ℝ) (_ : ι → ℝ) ↦ (1 : ℝ≥0∞)) measurable_const
  simpa using hdis

/-- Under independent exponential clocks with positive rates, the real probability that clock `i₀`
wins is `r i₀ / ∑ i, r i`. -/
theorem measureReal_expArgmin_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) :
    P.real {ω | expArgmin W ω = i₀} = r i₀ / ∑ i, r i := by
  have hsum_nonneg : 0 ≤ ∑ i, r i :=
    Finset.sum_nonneg fun i _ ↦ (hr i).le
  rw [measureReal_def, measure_expArgmin_eq hr hindep hlaw i₀, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (hr i₀).le, ENNReal.toReal_ofReal hsum_nonneg]

/-- The minimum `expMin W` of independent exponential clocks with positive rates has the
exponential law with rate `∑ i, r i`. -/
theorem hasLaw_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P) :
    HasLaw (expMin W) (expMeasure (∑ i, r i)) P := by
  have hprob : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  have hsum_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hprob_sum : IsProbabilityMeasure (expMeasure (∑ i, r i)) :=
    isProbabilityMeasure_expMeasure hsum_pos
  have hae : AEMeasurable (expMin W) P := by
    simp_rw [expMin_def, Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i ↦ (hlaw i).aemeasurable
  refine ⟨hae, ?_⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  have hcdf : cdf (P.map (expMin W)) x = 1 - ∏ i, (1 - cdf (expMeasure (r i)) x) :=
    TauCeti.Probability.cdf_min_indep hindep hlaw x
  rw [hcdf, cdf_expMeasure_eq hsum_pos x]
  by_cases hx : 0 ≤ x
  · simp_rw [cdf_expMeasure_eq (hr _) x, ite_eq_left hx, sub_sub_cancel]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  · simp_rw [cdf_expMeasure_eq (hr _) x, ite_eq_right hx]
    norm_num

/-- Under independent exponential clocks with positive rates, `expArgmin W` and `expMin W` are
independent. -/
theorem indepFun_expArgmin_expMin {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {W : ι → Ω → ℝ} (hindep : iIndepFun W P)
    (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P) :
    IndepFun (expArgmin W) (expMin W) P := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ ht
  have hmin_law := hasLaw_expMin hr hindep hlaw
  have hae_min : AEMeasurable (expMin W) P := hmin_law.aemeasurable
  have h_single : ∀ i₀ : ι,
      P ({ω | expArgmin W ω = i₀} ∩ (expMin W) ⁻¹' t) =
        P {ω | expArgmin W ω = i₀} * P ((expMin W) ⁻¹' t) := by
    intro i₀
    have hdis := lintegral_competingExp hr hindep hlaw i₀
      (f := fun (x : ℝ) (_ : ι → ℝ) ↦ t.indicator (1 : ℝ → ℝ≥0∞) x)
      ((measurable_const.indicator ht).comp measurable_fst)
    have hprob_res : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
      isProbabilityMeasure_competingExpResidualLaw hr i₀
    have h_ind_min : ∀ ω : Ω,
        t.indicator (1 : ℝ → ℝ≥0∞) (expMin W ω) =
          ((expMin W) ⁻¹' t).indicator (1 : Ω → ℝ≥0∞) ω :=
      fun _ ↦ rfl
    simp_rw [h_ind_min] at hdis
    have hnull_t : NullMeasurableSet ((expMin W) ⁻¹' t)
        (P.restrict {ω | expArgmin W ω = i₀}) :=
      (hae_min.nullMeasurableSet_preimage ht).mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [setLIntegral_indicator₀ (1 : Ω → ℝ≥0∞) hnull_t] at hdis
    simp only [Pi.one_apply, setLIntegral_one] at hdis
    simp_rw [lintegral_const, measure_univ, mul_one] at hdis
    rw [Set.inter_comm, lintegral_indicator ht] at hdis
    simp only [Pi.one_apply, setLIntegral_one] at hdis
    rw [← measure_expArgmin_eq hr hindep hlaw i₀, ← hmin_law.map_eq,
      Measure.map_apply_of_aemeasurable hae_min ht] at hdis
    exact hdis
  let s' : Finset ι := Finset.univ.filter (· ∈ s)
  have hpre_s : (expArgmin W) ⁻¹' s = ⋃ i₀ ∈ s', {ω | expArgmin W ω = i₀} := by
    ext ω
    simp [s']
  have hdisj : Set.Pairwise (s' : Set ι)
      (Function.onFun (AEDisjoint P) fun i₀ ↦ {ω | expArgmin W ω = i₀}) := by
    intro i _ j _ hij
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω hi hj ↦ ?_)
    exact hij (hi.symm.trans hj)
  have hdisj_inter : Set.Pairwise (s' : Set ι)
      (Function.onFun (AEDisjoint P) fun i₀ ↦ {ω | expArgmin W ω = i₀} ∩ (expMin W) ⁻¹' t) :=
    fun i hi j hj hij ↦ (hdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hΦ : AEMeasurable (fun ω (j : ι) ↦ W j ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hnull_eq : ∀ i₀ : ι, NullMeasurableSet {ω | expArgmin W ω = i₀} P := by
    intro i₀
    have hmeas_w : MeasurableSet {w : ι → ℝ | expArgmin (fun j (w : ι → ℝ) ↦ w j) w = i₀} :=
      measurableSet_expArgmin_eq (fun j ↦ measurable_pi_apply j) i₀
    exact hΦ.nullMeasurableSet_preimage hmeas_w
  rw [hpre_s, Set.iUnion₂_inter,
    measure_biUnion_finset₀ hdisj_inter (fun i₀ _ ↦ (hnull_eq i₀).inter
      (hae_min.nullMeasurableSet_preimage ht)),
    measure_biUnion_finset₀ hdisj (fun i₀ _ ↦ hnull_eq i₀),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i₀ _ ↦ h_single i₀

private lemma lintegral_cond_competingExp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) {f : ℝ → (ι → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (expMin W ω) (fun j ↦ W j ω - expMin W ω) ∂(P[|{ω | expArgmin W ω = i₀}]) =
      ∫⁻ x, ∫⁻ z, f x z ∂(competingExpResidualLaw r i₀) ∂(expMeasure (∑ i, r i)) := by
  let E : Set Ω := {ω | expArgmin W ω = i₀}
  have hE_pos : P E ≠ 0 := by
    rw [measure_expArgmin_eq hr hindep hlaw i₀]
    exact ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr (hr i₀)).ne', ENNReal.ofReal_ne_top⟩
  have hE_top : P E ≠ ⊤ := measure_ne_top P E
  rw [_root_.ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
    lintegral_competingExp hr hindep hlaw i₀ hf,
    ← measure_expArgmin_eq hr hindep hlaw i₀, ← mul_assoc,
    ENNReal.inv_mul_cancel hE_pos hE_top, one_mul]

/-- Conditional on `{ω | expArgmin W ω = i₀}`, the minimum `expMin W` still has the total-rate
exponential law `expMeasure (∑ i, r i)`. -/
theorem hasLaw_cond_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) :
    HasLaw (expMin W) (expMeasure (∑ i, r i)) (P[|{ω | expArgmin W ω = i₀}]) := by
  have hmin_ae : AEMeasurable (expMin W) P := (hasLaw_expMin hr hindep hlaw).aemeasurable
  have hae : AEMeasurable (expMin W) (P[|{ω | expArgmin W ω = i₀}]) := by
    rw [_root_.ProbabilityTheory.cond]
    exact hmin_ae.restrict.smul_measure _
  refine ⟨hae, ?_⟩
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hae hB]
  have hprob_res : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr i₀
  have hdis := lintegral_cond_competingExp hr hindep hlaw i₀
    (f := fun (x : ℝ) (_ : ι → ℝ) ↦ B.indicator (1 : ℝ → ℝ≥0∞) x)
    ((measurable_const.indicator hB).comp measurable_fst)
  have hind : ∀ ω : Ω,
      B.indicator (1 : ℝ → ℝ≥0∞) (expMin W ω) =
        ((expMin W) ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) ω :=
    fun _ ↦ rfl
  simp_rw [hind] at hdis
  rw [lintegral_indicator₀ (hae.nullMeasurableSet_preimage hB)] at hdis
  simp only [Pi.one_apply, setLIntegral_one] at hdis
  rw [hdis]
  simp_rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_indicator hB]
  simp only [Pi.one_apply, setLIntegral_one]

/-- Conditional on `{ω | expArgmin W ω = i₀}`, the residual vector `fun j ↦ W j ω - expMin W ω`
has law `competingExpResidualLaw r i₀`. -/
theorem hasLaw_cond_sub_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) :
    HasLaw (fun ω j ↦ W j ω - expMin W ω) (competingExpResidualLaw r i₀)
      (P[|{ω | expArgmin W ω = i₀}]) := by
  have hmin_ae : AEMeasurable (expMin W) P := (hasLaw_expMin hr hindep hlaw).aemeasurable
  have hsub_ae : AEMeasurable (fun ω j ↦ W j ω - expMin W ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hlaw j).aemeasurable.sub hmin_ae
  have hae : AEMeasurable (fun ω j ↦ W j ω - expMin W ω) (P[|{ω | expArgmin W ω = i₀}]) := by
    rw [_root_.ProbabilityTheory.cond]
    exact hsub_ae.restrict.smul_measure _
  refine ⟨hae, ?_⟩
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hae hB]
  have hprob_min : IsProbabilityMeasure (expMeasure (∑ i, r i)) :=
    isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty)
  have hdis := lintegral_cond_competingExp hr hindep hlaw i₀
    (f := fun (_ : ℝ) (z : ι → ℝ) ↦ B.indicator (1 : (ι → ℝ) → ℝ≥0∞) z)
    ((measurable_const.indicator hB).comp measurable_snd)
  have hind : ∀ ω : Ω,
      B.indicator (1 : (ι → ℝ) → ℝ≥0∞) (fun j ↦ W j ω - expMin W ω) =
        ((fun ω j ↦ W j ω - expMin W ω) ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) ω :=
    fun _ ↦ rfl
  simp_rw [hind] at hdis
  rw [lintegral_indicator₀ (hae.nullMeasurableSet_preimage hB)] at hdis
  simp only [Pi.one_apply, setLIntegral_one] at hdis
  rw [hdis, lintegral_indicator hB]
  simp only [Pi.one_apply, setLIntegral_one]
  rw [lintegral_const, measure_univ, mul_one]

/-- Conditional on `{ω | expArgmin W ω = i₀}`, the minimum `expMin W` and the residual vector
`fun j ↦ W j ω - expMin W ω` are independent. -/
theorem indepFun_cond_expMin_sub_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) :
    IndepFun (expMin W) (fun ω j ↦ W j ω - expMin W ω) (P[|{ω | expArgmin W ω = i₀}]) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hlaw1 := hasLaw_cond_expMin hr hindep hlaw i₀
  have hlaw2 := hasLaw_cond_sub_expMin hr hindep hlaw i₀
  have hf : Measurable (Function.uncurry
      fun (x : ℝ) (z : ι → ℝ) ↦ A.indicator (1 : ℝ → ℝ≥0∞) x *
        B.indicator (1 : (ι → ℝ) → ℝ≥0∞) z) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  have hdis := lintegral_cond_competingExp hr hindep hlaw i₀ hf
  have hind : ∀ ω : Ω,
      A.indicator (1 : ℝ → ℝ≥0∞) (expMin W ω) *
          B.indicator (1 : (ι → ℝ) → ℝ≥0∞) (fun j ↦ W j ω - expMin W ω) =
        ((expMin W) ⁻¹' A ∩ (fun ω j ↦ W j ω - expMin W ω) ⁻¹' B).indicator
          (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    change ((expMin W) ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) ω *
        ((fun ω j ↦ W j ω - expMin W ω) ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) ω =
      ((expMin W) ⁻¹' A ∩ (fun ω j ↦ W j ω - expMin W ω) ⁻¹' B).indicator
        (1 : Ω → ℝ≥0∞) ω
    rw [← Set.inter_indicator_mul]
    exact congrArg (fun f : Ω → ℝ≥0∞ ↦
      ((expMin W) ⁻¹' A ∩ (fun ω j ↦ W j ω - expMin W ω) ⁻¹' B).indicator f ω)
      (funext fun _ ↦ mul_one 1)
  simp_rw [hind] at hdis
  rw [lintegral_indicator₀ ((hlaw1.aemeasurable.nullMeasurableSet_preimage hA).inter
    (hlaw2.aemeasurable.nullMeasurableSet_preimage hB))] at hdis
  simp only [Pi.one_apply, setLIntegral_one] at hdis
  rw [hdis]
  let _ : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr i₀
  let _ : IsProbabilityMeasure (expMeasure (∑ i, r i)) :=
    isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty)
  have hB_meas : Measurable (B.indicator (1 : (ι → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator hB
  have hA_meas : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have hinner : ∀ x : ℝ,
      (∫⁻ z : ι → ℝ, A.indicator (1 : ℝ → ℝ≥0∞) x *
          B.indicator (1 : (ι → ℝ) → ℝ≥0∞) z ∂(competingExpResidualLaw r i₀)) =
        A.indicator (1 : ℝ → ℝ≥0∞) x * (competingExpResidualLaw r i₀) B := by
    intro x
    rw [lintegral_const_mul _ hB_meas, lintegral_indicator hB]
    simp only [Pi.one_apply, setLIntegral_one]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hA_meas, lintegral_indicator hA]
  simp only [Pi.one_apply, setLIntegral_one]
  rw [← hlaw1.map_eq, ← hlaw2.map_eq,
    Measure.map_apply_of_aemeasurable hlaw1.aemeasurable hA,
    Measure.map_apply_of_aemeasurable hlaw2.aemeasurable hB]

/-- Conditional on `{ω | expArgmin W ω = i₀}`, the residual clocks `fun j ω ↦ W j ω - expMin W ω`
are mutually independent. -/
theorem iIndepFun_cond_sub_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) :
    iIndepFun (fun j ω ↦ W j ω - expMin W ω) (P[|{ω | expArgmin W ω = i₀}]) := by
  classical
  let E : Set Ω := {ω | expArgmin W ω = i₀}
  have hE_pos : P E ≠ 0 := by
    rw [measure_expArgmin_eq hr hindep hlaw i₀]
    exact ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr (hr i₀)).ne', ENNReal.ofReal_ne_top⟩
  have hprob_cond : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE_pos
  have hsub := hasLaw_cond_sub_expMin hr hindep hlaw i₀
  let μ : ι → Measure ℝ := fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)
  have hprob_μ : ∀ j, IsProbabilityMeasure (μ j) := by
    intro j
    dsimp [μ]
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_expMeasure (hr j)
  have hcoord : ∀ j : ι, HasLaw (fun ω ↦ W j ω - expMin W ω) (μ j) (P[|E]) := by
    intro j
    have heval : HasLaw (fun z : ι → ℝ ↦ z j) (μ j) (competingExpResidualLaw r i₀) := by
      refine ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
      rw [competingExpResidualLaw_def]
      convert (measurePreserving_eval μ j).map_eq
    exact heval.comp hsub
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord hsub.aemeasurable).mpr ?_
  have hpi : competingExpResidualLaw r i₀ = Measure.pi μ := by
    rw [competingExpResidualLaw_def]
  rw [Measure.infinitePi_eq_pi, ← hpi]
  exact hsub

end Disintegration

/-! ### 4. Binomial-Factorial Shift Identities and Witness -/

section IdentitiesAndWitness

/-- Combinatorial shift identity `(m + 1).choose (j + 1) * (j + 1)! = (m + 1) * (m.choose j * j !)`
for binomial coefficients and factorials. -/
theorem choose_succ_mul_factorial_succ (m j : ℕ) :
    (m + 1).choose (j + 1) * (j + 1)! = (m + 1) * (m.choose j * j !) := by
  have h := Nat.add_one_mul_choose_eq m j
  calc
    (m + 1).choose (j + 1) * (j + 1)! =
        (m + 1).choose (j + 1) * ((j + 1) * j !) := by
      rw [Nat.factorial_succ]
    _ = ((m + 1).choose (j + 1) * (j + 1)) * j ! := by
      ring
    _ = ((m + 1) * m.choose j) * j ! := by
      rw [h]
    _ = (m + 1) * (m.choose j * j !) := by
      ring

private lemma icc_one_eq_ico (m : ℕ) : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- Real-valued binomial-factorial index-shift identity over `Finset.Icc 1 (m + 1)` and
`Finset.range (m + 1)`. -/
theorem sum_choose_mul_factorial_div_pow (D : ℝ) (hD : D ≠ 0) (m : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (m + 1),
        ((Nat.choose (m + 1) j : ℝ) * ((Nat.factorial j : ℝ) / D ^ j)) * u (m + 1 - j)) =
      ((m + 1 : ℝ) / D) * ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : ℝ) * ((Nat.factorial j : ℝ) / D ^ j)) * u (m - j) := by
  rw [icc_one_eq_ico, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : ((Nat.choose (m + 1) (j + 1) : ℝ) * (Nat.factorial (j + 1) : ℝ)) =
      (m + 1 : ℝ) * ((Nat.choose m j : ℝ) * (Nat.factorial j : ℝ)) := by
    exact_mod_cast choose_succ_mul_factorial_succ m j
  rw [Nat.add_comm 1 j, Nat.succ_sub_succ, pow_succ']
  field_simp [hD]
  rw [hcast]
  ring

/-- Extended nonnegative real (`ℝ≥0∞`) binomial-factorial index-shift identity over
`Finset.Icc 1 (m + 1)` and `Finset.range (m + 1)`. -/
theorem sum_choose_mul_factorial_div_pow_ennreal (D : ℝ≥0∞) (hD0 : D ≠ 0) (hDT : D ≠ ⊤)
    (m : ℕ) (u : ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.Icc 1 (m + 1),
        (((Nat.choose (m + 1) j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) / D ^ j)) *
          u (m + 1 - j))) =
      ((m + 1 : ℝ≥0∞) / D) * ∑ j ∈ Finset.range (m + 1),
        (((Nat.choose m j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) / D ^ j)) * u (m - j)) := by
  rw [icc_one_eq_ico, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : ((Nat.choose (m + 1) (j + 1) : ℝ≥0∞) * (Nat.factorial (j + 1) : ℝ≥0∞)) =
      (m + 1 : ℝ≥0∞) * ((Nat.choose m j : ℝ≥0∞) * (Nat.factorial j : ℝ≥0∞)) := by
    exact_mod_cast choose_succ_mul_factorial_succ m j
  rw [Nat.add_comm 1 j, Nat.succ_sub_succ]
  simp only [div_eq_mul_inv, pow_succ', ENNReal.mul_inv (.inl hD0) (.inl hDT)]
  calc
    (Nat.choose (m + 1) (j + 1) : ℝ≥0∞) * ((Nat.factorial (j + 1) : ℝ≥0∞) * (D⁻¹ * (D ^ j)⁻¹)) *
        u (m - j) =
        ((Nat.choose (m + 1) (j + 1) : ℝ≥0∞) * (Nat.factorial (j + 1) : ℝ≥0∞)) *
          (D⁻¹ * (D ^ j)⁻¹) * u (m - j) := by
      ring
    _ = ((m + 1 : ℝ≥0∞) * ((Nat.choose m j : ℝ≥0∞) * (Nat.factorial j : ℝ≥0∞))) *
          (D⁻¹ * (D ^ j)⁻¹) * u (m - j) := by
      rw [hcast]
    _ = (m + 1 : ℝ≥0∞) * D⁻¹ *
          ((Nat.choose m j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) * (D ^ j)⁻¹) * u (m - j)) := by
      ring

-- Non-degenerate competing-exponential witness on `Fin 2` with rates `r 0 = 2` and `r 1 = 3`:
-- the winning-clock probabilities are `2 / 5` and `3 / 5`, and the minimum has law
-- `expMeasure 5`.
example :
    let r : Fin 2 → ℝ := ![2, 3]
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun i ↦ expMeasure (r i))
    let W : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    P.real {ω | expArgmin W ω = 0} = 2 / 5 ∧
      P.real {ω | expArgmin W ω = 1} = 3 / 5 ∧
      HasLaw (expMin W) (expMeasure 5) P := by
  intro r P W
  have hr : ∀ i : Fin 2, 0 < r i := by
    rw [Fin.forall_fin_two]
    dsimp [r]
    constructor <;> norm_num
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  have hindep : iIndepFun W P :=
    iIndepFun_pi (μ := fun i ↦ expMeasure (r i)) fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin 2, HasLaw (W i) (expMeasure (r i)) P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hsum : ∑ i : Fin 2, r i = 5 := by
    rw [Fin.sum_univ_two]
    norm_num [r]
  refine ⟨?_, ?_, ?_⟩
  · rw [measureReal_expArgmin_eq hr hindep hlaw 0, hsum]
    norm_num [r]
  · rw [measureReal_expArgmin_eq hr hindep hlaw 1, hsum]
    norm_num [r]
  · simpa only [hsum] using hasLaw_expMin hr hindep hlaw

end IdentitiesAndWitness

end PaperLib.ProbabilityTheory
