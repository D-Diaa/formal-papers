module

public import PaperLib.Probability.Diffusion.PropagationOfChaos.Conditional
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Non-Vacuity Witnesses for Propagation of Chaos Predicates

This module provides positive and negative `[Nontrivial]` witnesses on authentic carriers (`Bool`,
`ℝ`) for the exchangeability, continuous-dependence, convenient-array, and conditional propagation
of chaos predicates defined in
`PaperLib.Probability.Diffusion.PropagationOfChaos.ExchangeableSample` and
`PaperLib.Probability.Diffusion.PropagationOfChaos.Conditional`.

## Main results

* `PaperLib.ProbabilityTheory.exists_isTupleExchangeable_bool`,
  `PaperLib.ProbabilityTheory.exists_not_isTupleExchangeable_bool`
* `PaperLib.ProbabilityTheory.exists_isJointlyExchangeable_bool`,
  `PaperLib.ProbabilityTheory.exists_not_isJointlyExchangeable_bool`
* `PaperLib.ProbabilityTheory.exists_isExchangeableExcluding_bool`,
  `PaperLib.ProbabilityTheory.exists_not_isExchangeableExcluding_bool`
* `PaperLib.ProbabilityTheory.exists_dependsContinuouslyOn_real`,
  `PaperLib.ProbabilityTheory.exists_not_dependsContinuouslyOn_gaussianReal`
* `PaperLib.ProbabilityTheory.exists_isConvenientArray_bool`,
  `PaperLib.ProbabilityTheory.exists_not_isConvenientArray_bool`
* `PaperLib.ProbabilityTheory.exists_satisfiesCondPropagationOfChaos_bool`,
  `PaperLib.ProbabilityTheory.exists_not_satisfiesCondPropagationOfChaos_bool`

## References

* Olav Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005.
  DOI: `10.1007/0-387-28861-9`.
* Alain-Sol Sznitman, *Topics in Propagation of Chaos*, in École d'Été de Probabilités de
  Saint-Flour XIX — 1989, Lecture Notes in Mathematics 1464, Springer, 1991, pp. 165–251.
  DOI: `10.1007/bfb0085169`.
* Persi W. Diaconis and David Freedman, *Finite Exchangeable Sequences*, The Annals of Probability
  8 (1980), no. 4, 745–764. DOI: `10.1214/aop/1176994663`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction TopologicalSpace Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Exchangeability Witnesses -/

/-- Positive witness for `IsTupleExchangeable` on the nontrivial carrier `Bool`: constant
deterministic array `Fin 2 → Bool → Bool` under `Measure.dirac false`. -/
theorem exists_isTupleExchangeable_bool :
    ∃ (X : Fin 2 → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ IsTupleExchangeable X μ := by
  refine ⟨fun _ b ↦ b, Measure.dirac false, inferInstance,
    (isTupleExchangeable_iff _ _).mpr fun _ ↦ rfl⟩

/-- Helper: refuting `IsTupleExchangeable` for `fun i _ ↦ decide (i = 1)` under `dirac false`. -/
private lemma not_isTupleExchangeable_decide_eq_one :
    ¬ IsTupleExchangeable (fun i : Fin 2 ↦ fun _ : Bool ↦ decide (i = 1))
      (Measure.dirac false) := by
  intro hexch
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h1 := congrArg (fun ν : Measure (Fin 2 → Bool) ↦ ν {f | f 0 = false})
    ((isTupleExchangeable_iff _ _).mp hexch σ)
  have hmeas : MeasurableSet {f : Fin 2 → Bool | f 0 = false} :=
    (measurableSet_singleton false).preimage (measurable_pi_apply 0)
  rw [Measure.map_dirac' (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _),
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas] at h1
  simp [σ] at h1

/-- Helper: refuting `IsExchangeableExcluding id (fun j _ ↦ decide (j = 2)) 0 (dirac false)`. -/
private lemma not_isExchangeableExcluding_decide_eq_two :
    ¬ IsExchangeableExcluding (id : Bool → Bool)
      (fun j : Fin 3 ↦ fun _ : Bool ↦ decide (j = 2)) 0 (Measure.dirac false) := by
  intro hexch
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ0 : σ 0 = 0 := by decide
  have h1 := congrArg (fun ν : Measure (Bool × (Fin 3 → Bool)) ↦ ν {p | p.2 1 = false})
    ((isExchangeableExcluding_iff _ _ _ _).mp hexch σ hσ0)
  have hmeas : MeasurableSet {p : Bool × (Fin 3 → Bool) | p.2 1 = false} :=
    (measurableSet_singleton false).preimage ((measurable_pi_apply (1 : Fin 3)).comp measurable_snd)
  rw [Measure.map_dirac' (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _),
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas] at h1
  simp [σ] at h1

/-- Negative witness for `IsTupleExchangeable` on the nontrivial carrier `Bool`: the pair
`(false, true)` under `Measure.dirac false` is not invariant under swapping coordinates `0` and `1`.
-/
theorem exists_not_isTupleExchangeable_bool :
    ∃ (X : Fin 2 → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ ¬ IsTupleExchangeable X μ :=
  ⟨fun i _ ↦ decide (i = 1), Measure.dirac false, inferInstance,
    not_isTupleExchangeable_decide_eq_one⟩

/-- Positive witness for `IsJointlyExchangeable` on `Bool`. -/
theorem exists_isJointlyExchangeable_bool :
    ∃ (X : Fin 2 → Bool → Bool) (M : Fin 2 → Fin 2 → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ IsJointlyExchangeable X M μ :=
  ⟨fun _ b ↦ b, fun _ _ b ↦ b, Measure.dirac false, inferInstance,
    (isJointlyExchangeable_iff _ _ _).mpr fun _ ↦ rfl⟩

/-- Negative witness for `IsJointlyExchangeable` on `Bool`: asymmetric node labels break joint
exchangeability under coordinate swap. -/
theorem exists_not_isJointlyExchangeable_bool :
    ∃ (X : Fin 2 → Bool → Bool) (M : Fin 2 → Fin 2 → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ ¬ IsJointlyExchangeable X M μ :=
  ⟨fun i _ ↦ decide (i = 1), fun _ _ _ ↦ false, Measure.dirac false, inferInstance, fun hexch ↦
    not_isTupleExchangeable_decide_eq_one
      (hexch.isTupleExchangeable (fun _ ↦ aemeasurable_const) (fun _ _ ↦ aemeasurable_const))⟩

/-- Positive witness for `IsExchangeableExcluding` on `Bool` with index `0 : Fin 3` excluded while
the distinguished coordinate differs from coordinates `1` and `2`. -/
theorem exists_isExchangeableExcluding_bool :
    ∃ (X : Bool → Bool) (Y : Fin 3 → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ IsExchangeableExcluding X Y 0 μ := by
  let Y : Fin 3 → Bool → Bool := fun j _ ↦ decide (j = 0)
  refine ⟨id, Y, Measure.dirac false, inferInstance,
    (isExchangeableExcluding_iff _ _ _ _).mpr fun σ hσ ↦ ?_⟩
  have hfun : (fun ω : Bool ↦ (id ω, fun j : Fin 3 ↦ Y (σ j) ω)) =
      fun ω : Bool ↦ (id ω, fun j : Fin 3 ↦ Y j ω) := by
    funext ω
    refine Prod.ext rfl (funext fun j ↦ ?_)
    dsimp only [Y]
    have hiff : σ j = 0 ↔ j = 0 := ⟨fun h ↦ σ.injective (h.trans hσ.symm), fun h ↦ h ▸ hσ⟩
    simp [hiff]
  rw [hfun]

/-- Negative witness for `IsExchangeableExcluding` on `Bool`: distinct values at non-excluded
coordinates `1` and `2` violate exchangeability excluding `0`. -/
theorem exists_not_isExchangeableExcluding_bool :
    ∃ (X : Bool → Bool) (Y : Fin 3 → Bool → Bool) (μ : Measure Bool),
      IsProbabilityMeasure μ ∧ ¬ IsExchangeableExcluding X Y 0 μ :=
  ⟨id, fun j _ ↦ decide (j = 2), Measure.dirac false, inferInstance,
    not_isExchangeableExcluding_decide_eq_two⟩

/-! ### 2. Continuous Dependence Witnesses -/

/-- Positive witness for `DependsContinuouslyOn` on `ℝ`: the squaring map `x ↦ x ^ 2` depends
continuously on `id` under the standard Gaussian measure `gaussianReal 0 1`. -/
theorem exists_dependsContinuouslyOn_real :
    DependsContinuouslyOn (fun x : ℝ ↦ x ^ 2) (id : ℝ → ℝ) (gaussianReal 0 1) :=
  dependsContinuouslyOn_of_continuous (continuous_pow 2) (measurable_id.pow_const 2) id
    (gaussianReal 0 1)

/-- Negative witness for `DependsContinuouslyOn` on `ℝ`: on `ℝ × ℝ` with independent standard
Gaussian coordinates, the second coordinate `Prod.snd` does not depend continuously (or even
measurably as a deterministic function) on `Prod.fst`. -/
theorem exists_not_dependsContinuouslyOn_gaussianReal :
    ¬ DependsContinuouslyOn (Prod.snd : ℝ × ℝ → ℝ) (Prod.fst : ℝ × ℝ → ℝ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  intro hdep
  obtain ⟨φ, hφ_meas, -, hφ_eq⟩ := (dependsContinuouslyOn_iff _ _ _).mp hdep
  let γ : Measure ℝ := gaussianReal 0 1
  have hprod_zero : (γ.prod γ) {p : ℝ × ℝ | p.2 ≠ φ p.1} = 0 :=
    ae_iff.mp (hφ_eq.mono fun _ h ↦ h)
  have hmeas_ne : MeasurableSet {p : ℝ × ℝ | p.2 ≠ φ p.1} :=
    (isClosed_diagonal (X := ℝ)).measurableSet.compl.preimage
      (measurable_snd.prodMk (hφ_meas.comp measurable_fst))
  rw [Measure.prod_apply hmeas_ne] at hprod_zero
  have hslice_zero : ∀ᵐ x ∂γ, γ {y : ℝ | y ≠ φ x} = 0 :=
    (lintegral_eq_zero_iff (_root_.measurable_measure_prodMk_left hmeas_ne)).mp hprod_zero
  obtain ⟨x, hx⟩ := hslice_zero.exists
  have hsingle : γ {φ x} = 1 := by
    have h1 : γ {φ x} + γ {φ x}ᶜ = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton _), measure_univ]
    have hcompl : {φ x}ᶜ = {y : ℝ | y ≠ φ x} := rfl
    rw [hcompl, hx, add_zero] at h1
    exact h1
  have hno_atoms : γ {φ x} = 0 :=
    (gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0))
      (measure_singleton (φ x))
  rw [hno_atoms] at hsingle
  exact zero_ne_one hsingle

/-! ### 3. Convenient Array and Conditional Propagation of Chaos Witnesses -/

/-- Positive witness for `IsConvenientArray` on `Bool` with constant kernel `diracProba false`. -/
theorem exists_isConvenientArray_bool :
    ∃ (Xn : ℕ → Bool → Bool) (Yn : (n : ℕ) → Fin (n + 1) → Bool → Bool)
      (i₀ : (n : ℕ) → Fin (n + 1)) (X : Bool → Bool) (η : Bool → ProbabilityMeasure Bool),
      IsConvenientArray Xn Yn i₀ X η (fun _ ↦ Measure.dirac false) (Measure.dirac false) :=
  ⟨fun _ b ↦ b, fun _ _ b ↦ b, fun _ ↦ 0, id, fun _ ↦ diracProba false,
    isConvenientArray_of_ae_continuousAt
      (fun _ ↦ (isExchangeableExcluding_iff _ _ _ _).mpr fun _ _ ↦ rfl)
      measurable_const (ae_of_all _ fun _ ↦ continuousAt_const)⟩

/-- Negative witness for `IsConvenientArray` on `Bool`: violating index-excluding exchangeability
in row `0` refutes `IsConvenientArray`. -/
theorem exists_not_isConvenientArray_bool :
    ∃ (Xn : ℕ → Bool → Bool) (Yn : (n : ℕ) → Fin 3 → Bool → Bool)
      (i₀ : ℕ → Fin 3) (X : Bool → Bool) (η : Bool → ProbabilityMeasure Bool),
      ¬ IsConvenientArray Xn Yn i₀ X η (fun _ ↦ Measure.dirac false) (Measure.dirac false) :=
  ⟨fun _ ↦ id, fun _ j _ ↦ decide (j = 2), fun _ ↦ 0, id, fun _ ↦ diracProba false,
    fun hconv ↦ not_isExchangeableExcluding_decide_eq_two (hconv.isExchangeableExcluding 0)⟩

/-- Positive witness for `SatisfiesCondPropagationOfChaos` on `Bool`: constant deterministic array
converging to `(false, δ_{(false, false)})`. -/
theorem exists_satisfiesCondPropagationOfChaos_bool :
    ∃ (Xn : ℕ → Bool → Bool) (Yn : (n : ℕ) → Fin (n + 1) → Bool → Bool)
      (i₀ : (n : ℕ) → Fin (n + 1)) (X : Bool → Bool) (η : Bool → ProbabilityMeasure Bool),
      SatisfiesCondPropagationOfChaos
        (μ := fun _ ↦ Measure.dirac false) (μ' := Measure.dirac false) Xn Yn i₀ X η := by
  refine ⟨fun _ b ↦ b, fun _ _ b ↦ b, fun _ ↦ 0, id, fun _ ↦ diracProba false,
    satisfiesCondPropagationOfChaos_iff.mpr
      ⟨isConvenientArray_of_ae_continuousAt
          (fun _ ↦ (isExchangeableExcluding_iff _ _ _ _).mpr fun _ _ ↦ rfl)
          measurable_const (ae_of_all _ fun _ ↦ continuousAt_const), ?_⟩⟩
  have hmeas_l (n : ℕ) : Measurable (fun ω : Bool ↦
      (ω, jointEmpiricalMeasure ω (fun _ : Fin (n + 1) ↦ ω))) :=
    measurable_of_countable _
  have hmeas_r : Measurable (fun ω' : Bool ↦
      (ω', condJointLaw (fun _ ↦ diracProba false) ω')) :=
    measurable_of_countable _
  have heq (n : ℕ) :
      (Measure.dirac false).map (fun ω : Bool ↦
        (ω, jointEmpiricalMeasure ω (fun _ : Fin (n + 1) ↦ ω))) =
      (Measure.dirac false).map (fun ω' : Bool ↦
        (ω', condJointLaw (fun _ ↦ diracProba false) ω')) := by
    rw [Measure.map_dirac' (hmeas_l n), Measure.map_dirac' hmeas_r]
    refine congrArg Measure.dirac (Prod.ext rfl ?_)
    rw [jointEmpiricalMeasure_eq_diracProba_prod, condJointLaw_def]
    refine congrArg ((diracProba false).prod) (ProbabilityMeasure.toMeasure_injective ?_)
    have hd : (diracProba false).toMeasure = Measure.dirac false := rfl
    rw [hd, TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_const,
      measure_univ, one_smul]
  refine ⟨fun n ↦ (hmeas_l n).aemeasurable, hmeas_r.aemeasurable, ?_⟩
  have hconst : (fun n ↦ (⟨(Measure.dirac false).map (fun ω : Bool ↦
      (ω, jointEmpiricalMeasure ω (fun _ : Fin (n + 1) ↦ ω))), inferInstance⟩ :
      ProbabilityMeasure (Bool × ProbabilityMeasure (Bool × Bool)))) =
      fun _ ↦ ⟨(Measure.dirac false).map (fun ω' : Bool ↦
        (ω', condJointLaw (fun _ ↦ diracProba false) ω')), inferInstance⟩ :=
    funext fun n ↦ ProbabilityMeasure.toMeasure_injective (heq n)
  rw [hconst]
  exact tendsto_const_nhds

/-- Negative witness for `SatisfiesCondPropagationOfChaos` on `Bool`: constant array of `true` does
not converge in distribution to `diracProba false`. -/
theorem exists_not_satisfiesCondPropagationOfChaos_bool :
    ∃ (Xn : ℕ → Bool → Bool) (Yn : (n : ℕ) → Fin (n + 1) → Bool → Bool)
      (i₀ : (n : ℕ) → Fin (n + 1)) (X : Bool → Bool) (η : Bool → ProbabilityMeasure Bool),
      ¬ SatisfiesCondPropagationOfChaos
        (μ := fun _ ↦ Measure.dirac false) (μ' := Measure.dirac false) Xn Yn i₀ X η := by
  refine ⟨fun _ _ ↦ true, fun _ _ _ ↦ true, fun _ ↦ 0, fun _ ↦ false, fun _ ↦ diracProba false,
    fun hcpc ↦ ?_⟩
  have hfst := (satisfiesCondPropagationOfChaos_iff.mp hcpc).2.continuous_comp
    (continuous_fst : Continuous (Prod.fst : Bool × ProbabilityMeasure (Bool × Bool) → Bool))
  let f : Bool →ᵇ ℝ :=
    ⟨⟨fun b : Bool ↦ if b then (1 : ℝ) else 0, continuous_of_discreteTopology⟩, 1,
      fun b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num [Real.dist_eq]⟩
  have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hfst.forall_aemeasurable hfst.aemeasurable_limit).mp hfst f
  simp only [Function.comp_apply, f, BoundedContinuousFunction.coe_mk,
    ↓reduceIte, Bool.false_eq_true, integral_const, probReal_univ, one_smul] at h1
  exact zero_ne_one (tendsto_nhds_unique h1 tendsto_const_nhds)

end PaperLib.ProbabilityTheory
