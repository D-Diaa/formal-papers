module

public import PaperLib.Analysis.PDE.TorusParabolicDiffusion
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.InteractingParticleSystem.YauEntropy
public import PaperLib.Probability.MarkovProcess.GradientExclusion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exclusion Ensembles, Finite Relative Entropy, Dirichlet Forms, and Empirical Measures

This module develops paper-independent probabilistic foundations for interacting particle systems
on finite configuration spaces and discrete tori `DiscreteTorus d n`, reusing
`UnitAddTorus.discreteTorusPoint`, `InformationTheory.discreteKLDiv`, `ProbabilityTheory.siteSwap`,
and `ProbabilityTheory.GradientExclusionProcess`, using standard Lean axioms:

1. **Inhomogeneous Bernoulli product measures** on finite configuration spaces `V → Bool`,
   including normalization, site occupation marginals, integration formulas, and specialization to
   density profiles on `UnitAddTorus (Fin d)`.
2. **Finite-state relative entropy** `finiteRelativeEntropy` and density-form relative entropy
   `densityRelativeEntropy`, together with Gibbs' inequality, the equality characterization, a
   bridge to `InformationTheory.klDiv`, the Donsker–Varadhan entropy inequality, and explicit
   tensorization for inhomogeneous Bernoulli product measures.
3. **Exclusion carré du champ / Dirichlet form** `exclusionDirichletForm` associated with
   nearest-neighbor bond swaps on the discrete torus, establishing nonnegativity, vanishing on
   constants, positive homogeneity, and convexity on nonnegative densities.
4. **Empirical measures** `torusEmpiricalMeasure` on `UnitAddTorus (Fin d)` with total-mass bounds
   and explicit integration against arbitrary real-valued test functions.
5. **Sharpness and non-vacuity witnesses** verified under standard Lean axioms.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace ProbabilityTheory

/-! ### Private measure-sum helpers -/

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Inhomogeneous Bernoulli product measures -/

/-- Product weight of a binary configuration `η : V → Bool` under inhomogeneous site occupation
probabilities `p : V → ℝ`. -/
def inhomogBernoulliWeight {V : Type*} [Fintype V] (p : V → ℝ) (η : V → Bool) : ℝ :=
  ∏ x : V, if η x then p x else 1 - p x

/-- Unfolding formula for `inhomogBernoulliWeight`. -/
theorem inhomogBernoulliWeight_def {V : Type*} [Fintype V] (p : V → ℝ) (η : V → Bool) :
    inhomogBernoulliWeight p η = ∏ x : V, if η x then p x else 1 - p x := rfl

/-- Product weights are nonnegative whenever every site parameter lies in `[0, 1]`. -/
theorem inhomogBernoulliWeight_nonneg {V : Type*} [Fintype V] {p : V → ℝ}
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (η : V → Bool) :
    0 ≤ inhomogBernoulliWeight p η := by
  rw [inhomogBernoulliWeight_def]
  refine Finset.prod_nonneg fun x _ ↦ ?_
  have h0 := (hp x).1
  have h1 := (hp x).2
  cases η x <;> simp <;> linarith

/-- Product weights are strictly positive whenever every site parameter lies in `(0, 1)`. -/
theorem inhomogBernoulliWeight_pos {V : Type*} [Fintype V] {p : V → ℝ}
    (hp : ∀ x, p x ∈ Set.Ioo (0 : ℝ) 1) (η : V → Bool) :
    0 < inhomogBernoulliWeight p η := by
  rw [inhomogBernoulliWeight_def]
  refine Finset.prod_pos fun x _ ↦ ?_
  have h0 := (hp x).1
  have h1 := (hp x).2
  cases η x <;> simp <;> linarith

/-- The inhomogeneous Bernoulli product weights sum to `1` over all configurations `V → Bool`,
for any real-valued parameter function `p : V → ℝ`. -/
theorem sum_inhomogBernoulliWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    ∑ η : V → Bool, inhomogBernoulliWeight p η = 1 := by
  simp_rw [inhomogBernoulliWeight_def]
  rw [← Fintype.prod_sum (fun (x : V) (b : Bool) ↦ if b then p x else 1 - p x)]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  simp

/-- At site `x`, the weighted sum of the occupation indicator `η x` equals `p x`. -/
theorem sum_inhomogBernoulliWeight_site_occ {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (x : V) :
    ∑ η : V → Bool, inhomogBernoulliWeight p η * (if η x then (1 : ℝ) else 0) = p x := by
  have hterm : ∀ η : V → Bool,
      inhomogBernoulliWeight p η * (if η x then (1 : ℝ) else 0) =
        ∏ y : V, (if η y then p y else 1 - p y) *
          (if y = x then (if η y then (1 : ℝ) else 0) else 1) := by
    intro η
    rw [inhomogBernoulliWeight_def, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ x]
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (y : V) (b : Bool) ↦
      (if b then p y else 1 - p y) * (if y = x then (if b then (1 : ℝ) else 0) else 1))]
  rw [Finset.prod_eq_single x]
  · simp
  · intro y _ hyx
    simp [hyx]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Under the constant parameter `1 / 2`, every configuration has weight `(1 / 2) ^ |V|`. -/
theorem inhomogBernoulliWeight_const_half {V : Type*} [Fintype V] (η : V → Bool) :
    inhomogBernoulliWeight (fun _ ↦ (1 / 2 : ℝ)) η = (1 / 2 : ℝ) ^ Fintype.card V := by
  rw [inhomogBernoulliWeight_def]
  have hsite : ∀ x : V, (if η x then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
    intro x
    cases η x <;> norm_num
  simp_rw [hsite]
  simp

/-- The inhomogeneous Bernoulli product measure on the finite configuration space `V → Bool`. -/
noncomputable def inhomogBernoulliMeasure {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    Measure (V → Bool) :=
  ∑ η : V → Bool, ENNReal.ofReal (inhomogBernoulliWeight p η) • Measure.dirac η

/-- Unfolding formula for `inhomogBernoulliMeasure`. -/
theorem inhomogBernoulliMeasure_def {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    inhomogBernoulliMeasure p =
      ∑ η : V → Bool, ENNReal.ofReal (inhomogBernoulliWeight p η) • Measure.dirac η := rfl

/-- Evaluation of `inhomogBernoulliMeasure` on a singleton configuration. -/
theorem inhomogBernoulliMeasure_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (η : V → Bool) :
    inhomogBernoulliMeasure p {η} = ENNReal.ofReal (inhomogBernoulliWeight p η) := by
  rw [inhomogBernoulliMeasure_def, finset_sum_measure_apply]
  rw [Finset.sum_eq_single η]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton η)]
  · intro ξ _ hξη
    have hmem : ξ ∉ ({η} : Set (V → Bool)) := by simpa using hξη
    simp [Measure.dirac_apply' _ (measurableSet_singleton η), hmem]
  · intro hmem
    exact (hmem (Finset.mem_univ η)).elim

/-- The inhomogeneous Bernoulli measure is a probability measure when `p x ∈ [0, 1]` for all `x`. -/
theorem isProbabilityMeasure_inhomogBernoulliMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (inhomogBernoulliMeasure p) := by
  refine ⟨?_⟩
  rw [inhomogBernoulliMeasure_def, finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ inhomogBernoulliWeight_nonneg hp η)]
  rw [sum_inhomogBernoulliWeight_eq_one, ENNReal.ofReal_one]

/-- Integration against `inhomogBernoulliMeasure` reduces to a finite weighted sum. -/
theorem integral_inhomogBernoulliMeasure {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (f : (V → Bool) → ℝ) :
    ∫ η, f η ∂(inhomogBernoulliMeasure p) = ∑ η : V → Bool, inhomogBernoulliWeight p η * f η := by
  rw [inhomogBernoulliMeasure_def, integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inhomogBernoulliWeight_nonneg hp η), smul_eq_mul]
  · intro η _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Product weight on the discrete torus `DiscreteTorus d n` induced by a continuous-torus density
profile `ρ : UnitAddTorus (Fin d) → ℝ`. -/
noncomputable def torusProductWeight (d n : ℕ) [NeZero n] (ρ : UnitAddTorus (Fin d) → ℝ)
    (η : TorusConfig d n) : ℝ :=
  inhomogBernoulliWeight (fun x ↦ ρ (UnitAddTorus.discreteTorusPoint d n x)) η

/-- Unfolding formula for `torusProductWeight`. -/
theorem torusProductWeight_def (d n : ℕ) [NeZero n] (ρ : UnitAddTorus (Fin d) → ℝ)
    (η : TorusConfig d n) :
    torusProductWeight d n ρ η =
      inhomogBernoulliWeight (fun x ↦ ρ (UnitAddTorus.discreteTorusPoint d n x)) η := by
  rw [torusProductWeight]

/-- The homogeneous Bernoulli product weight `torusBernoulliWeight` coincides with
`inhomogBernoulliWeight` at a constant profile. -/
theorem torusBernoulliWeight_eq_inhomogBernoulliWeight {d n : ℕ} [NeZero n]
    (α : ℝ) (η : TorusConfig d n) :
    torusBernoulliWeight α η = inhomogBernoulliWeight (fun _ ↦ α) η := by
  rw [torusBernoulliWeight_def, inhomogBernoulliWeight_def]
  simp_rw [boolSiteBernoulliWeight_def]

/-- Product measure on `TorusConfig d n` induced by a profile `ρ` on
`UnitAddTorus (Fin d)`. -/
noncomputable def torusProductMeasure (d n : ℕ) [NeZero n] (ρ : UnitAddTorus (Fin d) → ℝ) :
    Measure (TorusConfig d n) :=
  inhomogBernoulliMeasure (fun x ↦ ρ (UnitAddTorus.discreteTorusPoint d n x))

/-- Unfolding formula for `torusProductMeasure`. -/
theorem torusProductMeasure_def (d n : ℕ) [NeZero n] (ρ : UnitAddTorus (Fin d) → ℝ) :
    torusProductMeasure d n ρ =
      inhomogBernoulliMeasure (fun x ↦ ρ (UnitAddTorus.discreteTorusPoint d n x)) := by
  rw [torusProductMeasure]

/-- `torusProductMeasure` is a probability measure whenever `ρ` takes values in `[0, 1]`. -/
theorem isProbabilityMeasure_torusProductMeasure {d n : ℕ} [NeZero n]
    {ρ : UnitAddTorus (Fin d) → ℝ} (hρ : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (torusProductMeasure d n ρ) := by
  rw [torusProductMeasure_def]
  exact isProbabilityMeasure_inhomogBernoulliMeasure
    (fun x ↦ hρ (UnitAddTorus.discreteTorusPoint d n x))

/-! ### Finite-state relative entropy and Gibbs / Donsker–Varadhan inequalities -/

/-- Finite-state relative entropy `∑ ω, μ ω * log (μ ω / ν ω)`, recalling
`InformationTheory.discreteKLDiv`. -/
noncomputable abbrev finiteRelativeEntropy {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv μ ν

/-- Explicit unfiltered sum representation of `finiteRelativeEntropy`. -/
theorem finiteRelativeEntropy_eq_sum {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) :
    finiteRelativeEntropy μ ν = ∑ ω : Ω, μ ω * Real.log (μ ω / ν ω) :=
  InformationTheory.discreteKLDiv_eq_sum μ ν

/-- Density-form relative entropy `∑ ω, ν ω * (f ω * log (f ω))` on a finite state space. -/
noncomputable def densityRelativeEntropy {Ω : Type*} [Fintype Ω] (f ν : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, ν ω * (f ω * Real.log (f ω))

/-- Unfolding formula for `densityRelativeEntropy`. -/
theorem densityRelativeEntropy_def {Ω : Type*} [Fintype Ω] (f ν : Ω → ℝ) :
    densityRelativeEntropy f ν = ∑ ω : Ω, ν ω * (f ω * Real.log (f ω)) := by
  rw [densityRelativeEntropy]

/-- Identification of `finiteRelativeEntropy μ ν` with `densityRelativeEntropy f ν` for the
Radon–Nikodym density `f = μ / ν`. -/
theorem finiteRelativeEntropy_eq_densityRelativeEntropy {Ω : Type*} [Fintype Ω]
    {μ ν f : Ω → ℝ} (hν : ∀ ω, 0 < ν ω) (hf : ∀ ω, f ω = μ ω / ν ω) :
    finiteRelativeEntropy μ ν = densityRelativeEntropy f ν := by
  rw [finiteRelativeEntropy_eq_sum, densityRelativeEntropy_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hf ω]
  have hne : ν ω ≠ 0 := ne_of_gt (hν ω)
  field_simp [hne]

/-- Pointwise Gibbs bound `a - b ≤ a * log (a / b)` for `0 ≤ a` and `0 < b`. -/
private theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp; linarith
  · have hlog : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt ha_pos)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha_pos),
        Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb)]
      ring
    have hrhs : a * (b / a - 1) = b - a := by field_simp [ne_of_gt ha_pos]
    rw [hinv, hrhs] at hmul
    linarith

/-- Gibbs' inequality: finite-state relative entropy between probability weights is nonnegative. -/
theorem finiteRelativeEntropy_nonneg {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hν_pos : ∀ ω, 0 < ν ω)
    (hμ_sum : ∑ ω, μ ω = 1) (hν_sum : ∑ ω, ν ω = 1) :
    0 ≤ finiteRelativeEntropy μ ν :=
  InformationTheory.discreteKLDiv_nonneg hμ_nn (fun ω ↦ (hν_pos ω).le) hμ_sum hν_sum
    (fun ω h0 ↦ absurd h0 (ne_of_gt (hν_pos ω)))

/-- Equality case in Gibbs' inequality: relative entropy vanishes if and only if `μ = ν`. -/
theorem finiteRelativeEntropy_eq_zero_iff {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hν_pos : ∀ ω, 0 < ν ω)
    (hμ_sum : ∑ ω, μ ω = 1) (hν_sum : ∑ ω, ν ω = 1) :
    finiteRelativeEntropy μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hH
    have hsum : ∑ ω : Ω, (μ ω * Real.log (μ ω / ν ω) - (μ ω - ν ω)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← finiteRelativeEntropy_eq_sum, hH,
        hμ_sum, hν_sum]
      ring
    have hterm_nn : ∀ ω ∈ (Finset.univ : Finset Ω),
        0 ≤ μ ω * Real.log (μ ω / ν ω) - (μ ω - ν ω) :=
      fun ω _ ↦ sub_nonneg.mpr (sub_le_mul_log_div (hμ_nn ω) (hν_pos ω))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum
    funext ω
    have hω : μ ω * Real.log (μ ω / ν ω) = μ ω - ν ω :=
      sub_eq_zero.mp (hall ω (Finset.mem_univ ω))
    rcases eq_or_lt_of_le (hμ_nn ω) with h0 | hpos
    · rw [← h0] at hω
      simp only [zero_mul, zero_sub] at hω
      linarith [hν_pos ω]
    · have hinv : Real.log (ν ω / μ ω) = -Real.log (μ ω / ν ω) := by
        rw [Real.log_div (ne_of_gt (hν_pos ω)) (ne_of_gt hpos),
          Real.log_div (ne_of_gt hpos) (ne_of_gt (hν_pos ω))]
        ring
      have hlog_eq : Real.log (ν ω / μ ω) = ν ω / μ ω - 1 := by
        have h1 : μ ω * Real.log (ν ω / μ ω) = μ ω * (ν ω / μ ω - 1) := by
          rw [hinv, mul_neg, hω]
          field_simp [ne_of_gt hpos]
          ring
        exact mul_left_cancel₀ (ne_of_gt hpos) h1
      by_contra hne
      have hne_div : ν ω / μ ω ≠ 1 := fun hdiv ↦
        hne ((div_eq_one_iff_eq (ne_of_gt hpos)).mp hdiv).symm
      have hlt : Real.log (ν ω / μ ω) < ν ω / μ ω - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos (hν_pos ω) hpos) hne_div
      linarith
  · rintro rfl
    exact InformationTheory.discreteKLDiv_self _

/-- Bridge between `finiteRelativeEntropy` and Mathlib's `InformationTheory.klDiv` on a finite
discrete probability space, via `ProbabilityTheory.toReal_klDiv_prob_eq_sum_log_singleton`. -/
theorem finiteRelativeEntropy_eq_toReal_klDiv {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ ω : Ω, ν {ω} ≠ 0) :
    finiteRelativeEntropy (fun ω ↦ μ.real {ω}) (fun ω ↦ ν.real {ω}) =
      (InformationTheory.klDiv μ ν).toReal := by
  have hν_pos : ∀ ω : Ω, 0 < ν.real {ω} := fun ω ↦
    ENNReal.toReal_pos (hν ω) (measure_ne_top ν {ω})
  rw [finiteRelativeEntropy_eq_sum, toReal_klDiv_prob_eq_sum_log_singleton hν_pos]

/-- Donsker–Varadhan entropy inequality on a finite state space: for any `γ > 0` and observable
`V : Ω → ℝ`, the expectation of `V` under `μ` is controlled by the relative entropy plus the
cumulant generating function under `ν`. -/
theorem finiteEntropy_inequality {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1)
    (hν_pos : ∀ ω, 0 < ν ω) (hν_sum : ∑ ω, ν ω = 1) (V : Ω → ℝ) :
    ∑ ω, μ ω * V ω ≤
      (1 / γ) * (finiteRelativeEntropy μ ν + Real.log (∑ ω, ν ω * Real.exp (γ * V ω))) := by
  set Z : ℝ := ∑ ω, ν ω * Real.exp (γ * V ω) with hZ_def
  have hne_univ : (Finset.univ : Finset Ω).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hν_sum
  have hZ_pos : 0 < Z := by
    obtain ⟨ω₀, hω₀⟩ := hne_univ
    exact Finset.sum_pos'
      (fun ω _ ↦ mul_nonneg (le_of_lt (hν_pos ω)) (le_of_lt (Real.exp_pos _)))
      ⟨ω₀, hω₀, mul_pos (hν_pos ω₀) (Real.exp_pos _)⟩
  let ν' : Ω → ℝ := fun ω ↦ ν ω * Real.exp (γ * V ω) / Z
  have hν'_pos : ∀ ω, 0 < ν' ω :=
    fun ω ↦ div_pos (mul_pos (hν_pos ω) (Real.exp_pos _)) hZ_pos
  have hν'_sum : ∑ ω, ν' ω = 1 := by
    simp only [ν', ← Finset.sum_div, ← hZ_def]
    exact div_self (ne_of_gt hZ_pos)
  have hH_nn : 0 ≤ finiteRelativeEntropy μ ν' :=
    finiteRelativeEntropy_nonneg hμ_nn hν'_pos hμ_sum hν'_sum
  have hident : finiteRelativeEntropy μ ν' =
      finiteRelativeEntropy μ ν + Real.log Z - γ * ∑ ω, μ ω * V ω := by
    rw [finiteRelativeEntropy_eq_sum, finiteRelativeEntropy_eq_sum, Finset.mul_sum]
    have hterm : ∀ ω : Ω,
        μ ω * Real.log (μ ω / ν' ω) =
          μ ω * Real.log (μ ω / ν ω) + μ ω * Real.log Z - γ * (μ ω * V ω) := by
      intro ω
      rcases eq_or_lt_of_le (hμ_nn ω) with h0 | hpos
      · rw [← h0]; ring
      · have hdiv : μ ω / ν' ω = (μ ω / ν ω) * Z / Real.exp (γ * V ω) := by
          simp only [ν']
          field_simp [ne_of_gt (hν_pos ω), ne_of_gt hZ_pos, ne_of_gt (Real.exp_pos (γ * V ω))]
        rw [hdiv, Real.log_div (ne_of_gt (mul_pos (div_pos hpos (hν_pos ω)) hZ_pos))
            (ne_of_gt (Real.exp_pos _)),
          Real.log_mul (ne_of_gt (div_pos hpos (hν_pos ω))) (ne_of_gt hZ_pos),
          Real.log_exp]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum,
      one_mul]
  rw [hident] at hH_nn
  have hle : γ * ∑ ω, μ ω * V ω ≤ finiteRelativeEntropy μ ν + Real.log Z := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hγ]
  exact hle

/-- Tensorization of relative entropy for inhomogeneous Bernoulli product measures. -/
theorem finiteRelativeEntropy_inhomogBernoulli {V : Type*} [Fintype V] [DecidableEq V]
    {p q : V → ℝ} (hp : ∀ x, p x ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1) :
    finiteRelativeEntropy (inhomogBernoulliWeight p) (inhomogBernoulliWeight q) =
      ∑ x : V, (p x * Real.log (p x / q x) + (1 - p x) * Real.log ((1 - p x) / (1 - q x))) := by
  rw [finiteRelativeEntropy_eq_sum]
  have hlog : ∀ η : V → Bool,
      Real.log (inhomogBernoulliWeight p η / inhomogBernoulliWeight q η) =
        ∑ x : V, if η x then Real.log (p x / q x) else Real.log ((1 - p x) / (1 - q x)) := by
    intro η
    rw [inhomogBernoulliWeight_def, inhomogBernoulliWeight_def, ← Finset.prod_div_distrib]
    rw [Real.log_prod fun x _ ↦ by
      have hp0 := (hp x).1; have hp1 := (hp x).2
      have hq0 := (hq x).1; have hq1 := (hq x).2
      cases η x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact div_ne_zero (sub_ne_zero.mpr (ne_of_gt hp1)) (sub_ne_zero.mpr (ne_of_gt hq1))
      · simp only [↓reduceIte]
        exact div_ne_zero (ne_of_gt hp0) (ne_of_gt hq0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases η x <;> simp
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsplit : ∀ η : V → Bool,
      inhomogBernoulliWeight p η *
        (if η x then Real.log (p x / q x) else Real.log ((1 - p x) / (1 - q x))) =
      inhomogBernoulliWeight p η * (if η x then (1 : ℝ) else 0) * Real.log (p x / q x) +
        (inhomogBernoulliWeight p η -
          inhomogBernoulliWeight p η * (if η x then (1 : ℝ) else 0)) *
          Real.log ((1 - p x) / (1 - q x)) := by
    intro η
    cases η x <;> simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    sum_inhomogBernoulliWeight_site_occ, sum_inhomogBernoulliWeight_eq_one]

/-! ### Exclusion carré du champ / Dirichlet form -/

/-- Exclusion carré du champ / Dirichlet form `I_n(h; μ)` on the discrete torus `DiscreteTorus d n`
with nearest-neighbor jump rates `c`, using canonical Kawasaki swaps `siteSwap`. -/
noncomputable def exclusionDirichletForm {d n : ℕ} [NeZero n]
    (c : Fin d → DiscreteTorus d n → TorusConfig d n → ℝ)
    (h : TorusConfig d n → ℝ)
    (μ : TorusConfig d n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
    μ η * c j x η *
      (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2

/-- Unfolding formula for `exclusionDirichletForm`. -/
theorem exclusionDirichletForm_def {d n : ℕ} [NeZero n]
    (c : Fin d → DiscreteTorus d n → TorusConfig d n → ℝ)
    (h : TorusConfig d n → ℝ)
    (μ : TorusConfig d n → ℝ) :
    exclusionDirichletForm c h μ =
      (1 / 2 : ℝ) * ∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
        μ η * c j x η *
          (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2 := rfl

/-- The exclusion Dirichlet form is nonnegative when the reference weight `μ` and jump rates `c`
are nonnegative. -/
theorem exclusionDirichletForm_nonneg {d n : ℕ} [NeZero n]
    {c : Fin d → (Fin d → ZMod n) → ((Fin d → ZMod n) → Bool) → ℝ}
    {μ : ((Fin d → ZMod n) → Bool) → ℝ}
    (hc : ∀ j x η, 0 ≤ c j x η) (hμ : ∀ η, 0 ≤ μ η)
    (h : ((Fin d → ZMod n) → Bool) → ℝ) :
    0 ≤ exclusionDirichletForm c h μ := by
  rw [exclusionDirichletForm_def]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun η _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hμ η) (hc j x η)) (sq_nonneg _)

/-- The exclusion Dirichlet form vanishes on constant functions. -/
@[simp]
theorem exclusionDirichletForm_const_zero {d n : ℕ} [NeZero n]
    (c : Fin d → (Fin d → ZMod n) → ((Fin d → ZMod n) → Bool) → ℝ)
    (a : ℝ) (μ : ((Fin d → ZMod n) → Bool) → ℝ) :
    exclusionDirichletForm c (fun _ ↦ a) μ = 0 := by
  simp [exclusionDirichletForm_def]

/-- Positive homogeneity of the exclusion Dirichlet form in the density argument `h`. -/
theorem exclusionDirichletForm_smul_nonneg {d n : ℕ} [NeZero n]
    (c : Fin d → DiscreteTorus d n → TorusConfig d n → ℝ)
    (h : TorusConfig d n → ℝ)
    (μ : TorusConfig d n → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    exclusionDirichletForm c (fun η ↦ a * h η) μ = a * exclusionDirichletForm c h μ := by
  rw [exclusionDirichletForm_def, exclusionDirichletForm_def]
  have hterm : ∀ j x η,
      μ η * c j x η *
        (Real.sqrt (a * h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (a * h η)) ^ 2 =
      a * (μ η * c j x η *
        (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2) := by
    intro j x η
    rw [Real.sqrt_mul ha, Real.sqrt_mul ha, ← mul_sub, mul_pow, Real.sq_sqrt ha]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Pointwise convexity of `(u, v) ↦ (√u - √v)^2` on `[0, ∞)²`. -/
private theorem sq_sub_sqrt_convex {t u₁ u₂ v₁ v₂ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    (Real.sqrt (t * u₁ + (1 - t) * u₂) - Real.sqrt (t * v₁ + (1 - t) * v₂)) ^ 2 ≤
      t * (Real.sqrt u₁ - Real.sqrt v₁) ^ 2 + (1 - t) * (Real.sqrt u₂ - Real.sqrt v₂) ^ 2 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hu : 0 ≤ t * u₁ + (1 - t) * u₂ := by positivity
  have hv : 0 ≤ t * v₁ + (1 - t) * v₂ := by positivity
  have hsu : Real.sqrt (t * u₁ + (1 - t) * u₂) ^ 2 = t * u₁ + (1 - t) * u₂ := Real.sq_sqrt hu
  have hsv : Real.sqrt (t * v₁ + (1 - t) * v₂) ^ 2 = t * v₁ + (1 - t) * v₂ := Real.sq_sqrt hv
  have hsu₁ : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt hu₁
  have hsu₂ : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu₂
  have hsv₁ : Real.sqrt v₁ ^ 2 = v₁ := Real.sq_sqrt hv₁
  have hsv₂ : Real.sqrt v₂ ^ 2 = v₂ := Real.sq_sqrt hv₂
  have hcs : t * (Real.sqrt u₁ * Real.sqrt v₁) + (1 - t) * (Real.sqrt u₂ * Real.sqrt v₂) ≤
      Real.sqrt (t * u₁ + (1 - t) * u₂) * Real.sqrt (t * v₁ + (1 - t) * v₂) := by
    have hsq_le :
        (t * (Real.sqrt u₁ * Real.sqrt v₁) + (1 - t) * (Real.sqrt u₂ * Real.sqrt v₂)) ^ 2 ≤
          (Real.sqrt (t * u₁ + (1 - t) * u₂) * Real.sqrt (t * v₁ + (1 - t) * v₂)) ^ 2 := by
      rw [mul_pow, hsu, hsv]
      have hid :
          (t * (Real.sqrt u₁ ^ 2) + (1 - t) * (Real.sqrt u₂ ^ 2)) *
            (t * (Real.sqrt v₁ ^ 2) + (1 - t) * (Real.sqrt v₂ ^ 2)) -
            (t * (Real.sqrt u₁ * Real.sqrt v₁) + (1 - t) * (Real.sqrt u₂ * Real.sqrt v₂)) ^ 2 =
          t * (1 - t) * (Real.sqrt u₁ * Real.sqrt v₂ - Real.sqrt u₂ * Real.sqrt v₁) ^ 2 := by
        ring
      rw [hsu₁, hsu₂, hsv₁, hsv₂] at hid
      have hnn : 0 ≤ t * (1 - t) *
          (Real.sqrt u₁ * Real.sqrt v₂ - Real.sqrt u₂ * Real.sqrt v₁) ^ 2 := by positivity
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (t * u₁ + (1 - t) * u₂) * Real.sqrt (t * v₁ + (1 - t) * v₂) :=
      by positivity
    nlinarith [sq_nonneg (t * (Real.sqrt u₁ * Real.sqrt v₁) +
      (1 - t) * (Real.sqrt u₂ * Real.sqrt v₂) -
      Real.sqrt (t * u₁ + (1 - t) * u₂) * Real.sqrt (t * v₁ + (1 - t) * v₂))]
  nlinarith

/-- Convexity of the exclusion Dirichlet form on nonnegative densities when `c ≥ 0` and `μ ≥ 0`. -/
theorem exclusionDirichletForm_convex {d n : ℕ} [NeZero n]
    {c : Fin d → DiscreteTorus d n → TorusConfig d n → ℝ}
    {μ : TorusConfig d n → ℝ}
    (hc : ∀ j x η, 0 ≤ c j x η) (hμ : ∀ η, 0 ≤ μ η)
    {h₁ h₂ : TorusConfig d n → ℝ}
    (hh₁ : ∀ η, 0 ≤ h₁ η) (hh₂ : ∀ η, 0 ≤ h₂ η)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    exclusionDirichletForm c (fun η ↦ t * h₁ η + (1 - t) * h₂ η) μ ≤
      t * exclusionDirichletForm c h₁ μ + (1 - t) * exclusionDirichletForm c h₂ μ := by
  rw [exclusionDirichletForm_def, exclusionDirichletForm_def, exclusionDirichletForm_def]
  have hsum :
      ∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
        μ η * c j x η *
          (Real.sqrt (t * h₁ (siteSwap x (x + torusUnit d n j) η) +
              (1 - t) * h₂ (siteSwap x (x + torusUnit d n j) η)) -
            Real.sqrt (t * h₁ η + (1 - t) * h₂ η)) ^ 2 ≤
      t * (∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
        μ η * c j x η *
          (Real.sqrt (h₁ (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h₁ η)) ^ 2) +
      (1 - t) * (∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
        μ η * c j x η *
          (Real.sqrt (h₂ (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h₂ η)) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun η _ ↦ ?_
    have hpt := sq_sub_sqrt_convex ht0 ht1 (hh₁ (siteSwap x (x + torusUnit d n j) η))
      (hh₂ (siteSwap x (x + torusUnit d n j) η)) (hh₁ η) (hh₂ η)
    have hmul := mul_le_mul_of_nonneg_left hpt (mul_nonneg (hμ η) (hc j x η))
    linarith
  linarith

/-- Bridge between `exclusionDirichletForm` and the `GradientExclusionProcess` generator `L_n`
under homogeneous Bernoulli product weights `torusBernoulliWeight α`. -/
theorem exclusionDirichletForm_eq_neg_div_sum_exclusionGenerator {d n : ℕ} [NeZero n]
    {M : GradientExclusionProcess d} (hn : M.ValidTorusSize n) (α : ℝ)
    (h : TorusConfig d n → ℝ) :
    exclusionDirichletForm (fun j x η ↦ M.bondRate j x η) h (torusBernoulliWeight α) =
      -(1 / (n : ℝ) ^ 2) * ∑ η : TorusConfig d n,
        torusBernoulliWeight α η * Real.sqrt (h η) *
          M.exclusionGenerator n (fun ξ ↦ Real.sqrt (h ξ)) η := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [M.exclusionGenerator_dirichletForm hn α (fun η ↦ Real.sqrt (h η)) (fun η ↦ Real.sqrt (h η)),
    exclusionDirichletForm_def]
  have hswap :
      (∑ η : TorusConfig d n, ∑ x : DiscreteTorus d n, ∑ j : Fin d,
        torusBernoulliWeight α η * M.bondRate j x η *
          (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) *
          (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η))) =
      ∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
        torusBernoulliWeight α η * M.bondRate j x η *
          (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2 := by
    have hsq : ∀ η x j,
        torusBernoulliWeight α η * M.bondRate j x η *
            (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) *
            (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) =
          torusBernoulliWeight α η * M.bondRate j x η *
            (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2 := by
      intro η x j; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    calc (∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n, ∑ j : Fin d,
            torusBernoulliWeight α η * M.bondRate j x η *
              (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2)
        = ∑ x : DiscreteTorus d n, ∑ j : Fin d, ∑ η : TorusConfig d n,
            torusBernoulliWeight α η * M.bondRate j x η *
              (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ j : Fin d, ∑ x : DiscreteTorus d n, ∑ η : TorusConfig d n,
            torusBernoulliWeight α η * M.bondRate j x η *
              (Real.sqrt (h (siteSwap x (x + torusUnit d n j) η)) - Real.sqrt (h η)) ^ 2 :=
          Finset.sum_comm
  rw [hswap]
  field_simp [hn0]

/-! ### Empirical measure on the continuous torus -/

/-- Empirical measure `π^n(η)` on `UnitAddTorus (Fin d)` assigning mass `n ^ (-d)` to each
occupied site `UnitAddTorus.discreteTorusPoint d n x`. -/
noncomputable def torusEmpiricalMeasure {d n : ℕ} [NeZero n]
    (η : TorusConfig d n) : Measure (UnitAddTorus (Fin d)) :=
  ((n : ℝ≥0∞) ^ d)⁻¹ •
    ∑ x : DiscreteTorus d n,
      (if η x then (1 : ℝ≥0∞) else 0) •
        Measure.dirac (UnitAddTorus.discreteTorusPoint d n x)

/-- Unfolding formula for `torusEmpiricalMeasure`. -/
theorem torusEmpiricalMeasure_def {d n : ℕ} [NeZero n]
    (η : TorusConfig d n) :
    torusEmpiricalMeasure η =
      ((n : ℝ≥0∞) ^ d)⁻¹ •
        ∑ x : DiscreteTorus d n,
          (if η x then (1 : ℝ≥0∞) else 0) •
            Measure.dirac (UnitAddTorus.discreteTorusPoint d n x) := rfl

/-- The empirical measure on `UnitAddTorus (Fin d)` has total mass at most `1`. -/
theorem torusEmpiricalMeasure_univ_le_one {d n : ℕ} [NeZero n]
    (η : TorusConfig d n) :
    torusEmpiricalMeasure η Set.univ ≤ 1 := by
  rw [torusEmpiricalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  have hsum_le : ∑ x : DiscreteTorus d n, (if η x then (1 : ℝ≥0∞) else 0) ≤ (n : ℝ≥0∞) ^ d := by
    calc ∑ x : DiscreteTorus d n, (if η x then (1 : ℝ≥0∞) else 0)
        ≤ ∑ _x : DiscreteTorus d n, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun x _ ↦ by cases η x <;> simp
      _ = (Fintype.card (DiscreteTorus d n) : ℝ≥0∞) := by simp
      _ = (n : ℝ≥0∞) ^ d := by simp [ZMod.card]
  have hne0 : (n : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hne_top : (n : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  calc ((n : ℝ≥0∞) ^ d)⁻¹ * ∑ x : DiscreteTorus d n, (if η x then (1 : ℝ≥0∞) else 0)
      ≤ ((n : ℝ≥0∞) ^ d)⁻¹ * ((n : ℝ≥0∞) ^ d) := mul_le_mul_of_nonneg_left hsum_le zero_le
    _ = 1 := ENNReal.inv_mul_cancel hne0 hne_top

/-- The empirical measure `torusEmpiricalMeasure η` is a finite measure. -/
theorem isFiniteMeasure_torusEmpiricalMeasure {d n : ℕ} [NeZero n]
    (η : TorusConfig d n) :
    IsFiniteMeasure (torusEmpiricalMeasure η) :=
  ⟨lt_of_le_of_lt (torusEmpiricalMeasure_univ_le_one η) ENNReal.one_lt_top⟩

/-- Integration against `torusEmpiricalMeasure η` evaluates a test function `F` as the normalized
sum over occupied lattice sites. -/
theorem integral_torusEmpiricalMeasure {d n : ℕ} [NeZero n]
    (η : TorusConfig d n) (F : UnitAddTorus (Fin d) → ℝ) :
    ∫ y, F y ∂(torusEmpiricalMeasure η) =
      ((n : ℝ) ^ d)⁻¹ *
        ∑ x : DiscreteTorus d n,
          (if η x then (1 : ℝ) else 0) * F (UnitAddTorus.discreteTorusPoint d n x) := by
  rw [torusEmpiricalMeasure_def, integral_smul_measure, integral_finset_sum_measure]
  · have hscale : (((n : ℝ≥0∞) ^ d)⁻¹).toReal = ((n : ℝ) ^ d)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    rw [hscale, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    cases η x <;> simp
  · intro x _
    refine (integrable_dirac (by simp)).smul_measure ?_
    cases η x <;> simp

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: on two sites with `p = (1/4, 3/4)` and `q = (1/2, 1/2)`, the relative
entropy equals the tensorized binary entropy sum and is strictly positive. -/
theorem finiteRelativeEntropy_twoSite_witness :
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    finiteRelativeEntropy (inhomogBernoulliWeight p) (inhomogBernoulliWeight q) =
      (1 / 2 : ℝ) * Real.log (1 / 2) + (3 / 2 : ℝ) * Real.log (3 / 2) ∧
    0 < finiteRelativeEntropy (inhomogBernoulliWeight p) (inhomogBernoulliWeight q) := by
  intro p q
  have hp : ∀ x : Fin 2, p x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦ by fin_cases x <;> norm_num [p]
  have hq : ∀ x : Fin 2, q x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦ by fin_cases x <;> norm_num [q]
  have heq :
      finiteRelativeEntropy (inhomogBernoulliWeight p) (inhomogBernoulliWeight q) =
        (1 / 2 : ℝ) * Real.log (1 / 2) + (3 / 2 : ℝ) * Real.log (3 / 2) := by
    rw [finiteRelativeEntropy_inhomogBernoulli hp hq, Fin.sum_univ_two]
    simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlog :
      (1 / 2 : ℝ) * Real.log (1 / 2) + (3 / 2 : ℝ) * Real.log (3 / 2) =
        (1 / 2 : ℝ) * Real.log (27 / 16) := by
    rw [show (27 / 16 : ℝ) = (1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ 3) by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hlog]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Positive witness: on the 1-dimensional 2-site torus with unit rates and uniform weight,
the exclusion Dirichlet form of a non-constant density is strictly positive. -/
theorem exclusionDirichletForm_oneDim_witness :
    let c : Fin 1 → DiscreteTorus 1 2 → TorusConfig 1 2 → ℝ := fun _ _ _ ↦ 1
    let μ : TorusConfig 1 2 → ℝ := fun _ ↦ 1
    let h : TorusConfig 1 2 → ℝ := fun η ↦ if η (fun _ ↦ 0) then 4 else 1
    0 < exclusionDirichletForm c h μ := by
  intro c μ h
  rw [exclusionDirichletForm_def]
  refine mul_pos (by norm_num) ?_
  let x₀ : DiscreteTorus 1 2 := fun _ ↦ 0
  let η₀ : TorusConfig 1 2 := fun x ↦ decide (x = x₀)
  refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun η _ ↦
    mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (sq_nonneg _))
    ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun x _ ↦ Finset.sum_nonneg fun η _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (sq_nonneg _))
      ⟨x₀, Finset.mem_univ x₀, Finset.sum_pos' (fun η _ ↦
        mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (sq_nonneg _))
        ⟨η₀, Finset.mem_univ η₀, ?_⟩⟩⟩
  have hne : x₀ + torusUnit 1 2 0 ≠ x₀ := by
    intro heq
    have h0 := congrFun heq 0
    simp [x₀, torusUnit_apply] at h0
  have hη₀ : η₀ x₀ = true := by simp [η₀]
  have hswap : siteSwap x₀ (x₀ + torusUnit 1 2 0) η₀ x₀ = false := by
    rw [siteSwap_apply_left]; simp [η₀, hne]
  have hh1 : h η₀ = 4 := by
    change (if η₀ x₀ then (4 : ℝ) else 1) = 4
    simp [hη₀]
  have hh2 : h (siteSwap x₀ (x₀ + torusUnit 1 2 0) η₀) = 1 := by
    change (if siteSwap x₀ (x₀ + torusUnit 1 2 0) η₀ x₀ = true then (4 : ℝ) else 1) = 1
    rw [hswap]; simp
  rw [hh1, hh2]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [c, μ, mul_one, Real.sqrt_one, h4]
  norm_num

/-- Negative sharpness witness: dropping `p x ∈ [0, 1]` allows negative `inhomogBernoulliWeight`
values, e.g., at `p = 2` on the empty configuration. -/
theorem inhomogBernoulliWeight_not_nonneg_witness :
    ∃ (p : Unit → ℝ) (η : Unit → Bool), ¬ (0 ≤ inhomogBernoulliWeight p η) := by
  refine ⟨fun _ ↦ 2, fun _ ↦ false, ?_⟩
  rw [inhomogBernoulliWeight_def]
  norm_num

end ProbabilityTheory
