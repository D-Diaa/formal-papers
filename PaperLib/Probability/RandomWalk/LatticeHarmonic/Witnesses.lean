module

public import PaperLib.Probability.RandomWalk.LatticeHarmonic.Rigidity
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.MarkovChain.RandomWalk

import TauCeti.Probability.Kernel.Reachability

/-!
# Concrete Examples and Sharpness Counterexamples for Lattice Harmonic Characters

This module constructs explicit non-degenerate step measures on `ℤ` and `Fin 2 → ℤ`, together with
the `Measure.dirac 0` counterexample showing that the hypotheses of the lattice harmonic rigidity
results are jointly satisfiable and sharp.

## Main declarations

- `ProbabilityTheory.asymmetricIntStepMeasure`,
  `ProbabilityTheory.asymmetricIntStepMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureAsymmetricIntStepMeasure`,
  `ProbabilityTheory.asymmetricIntStepMeasure_ne_dirac_zero`,
  `ProbabilityTheory.intExpHarmonicSet_asymmetricIntStepMeasure`,
  `ProbabilityTheory.encard_intExpHarmonicSet_asymmetricIntStepMeasure`: the asymmetric 1D law
  `(1/3) δ_{-1} + (2/3) δ_1`, attaining `intExpHarmonicSet = {0, Real.log (1 / 2)}` of cardinality
  `2`.
- `ProbabilityTheory.asymmetricLattice2StepMeasure`,
  `ProbabilityTheory.asymmetricLattice2StepMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureAsymmetricLattice2StepMeasure`,
  `ProbabilityTheory.isIrreducible_additiveWalk_asymmetricLattice2StepMeasure`,
  `ProbabilityTheory.hasSuperExpMoment_asymmetricLattice2StepMeasure`,
  `ProbabilityTheory.exists_ne_zero_mem_latticeExpHarmonicSet_asymmetricLattice2StepMeasure`:
  an irreducible asymmetric nearest-neighbor walk on `Fin 2 → ℤ` with finite super-exponential
  moment and a non-constant positive harmonic character `s ≠ 0` in `E_μ^1`.
- `ProbabilityTheory.not_finite_intExpHarmonicSet_dirac_zero`,
  `ProbabilityTheory.encard_intExpHarmonicSet_dirac_zero`: sharpness of the hypothesis
  `μ ≠ Measure.dirac 0` in `encard_intExpHarmonicSet_le_two`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- Asymmetric 1D nearest-neighbor step law `(1/3) δ_{-1} + (2/3) δ_1` on `ℤ`. -/
noncomputable def asymmetricIntStepMeasure : Measure ℤ :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (-1) + (2 / 3 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional expansion of `asymmetricIntStepMeasure`. -/
theorem asymmetricIntStepMeasure_def :
    asymmetricIntStepMeasure =
      (1 / 3 : ℝ≥0∞) • Measure.dirac (-1) + (2 / 3 : ℝ≥0∞) • Measure.dirac 1 :=
  (rfl)

/-- `asymmetricIntStepMeasure` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureAsymmetricIntStepMeasure :
    IsProbabilityMeasure asymmetricIntStepMeasure := by
  refine ⟨?_⟩
  rw [asymmetricIntStepMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp only [smul_eq_mul, mul_one, ← ENNReal.add_div]
  have h3 : (1 + 2 : ℝ≥0∞) = 3 := by norm_num
  rw [h3, ENNReal.div_self (by norm_num) (by norm_num)]

/-- `asymmetricIntStepMeasure` is distinct from `Measure.dirac 0`. -/
theorem asymmetricIntStepMeasure_ne_dirac_zero :
    asymmetricIntStepMeasure ≠ Measure.dirac 0 := by
  intro heq
  have h1 := congrArg (fun ν : Measure ℤ ↦ ν {1}) heq
  have hlhs : asymmetricIntStepMeasure {1} = (2 / 3 : ℝ≥0∞) := by
    simp [asymmetricIntStepMeasure_def]
  have hrhs : (Measure.dirac (0 : ℤ)) {1} = 0 := by simp
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- Exact calculation of `intExpHarmonicSet asymmetricIntStepMeasure = {0, Real.log (1 / 2)}`. -/
theorem intExpHarmonicSet_asymmetricIntStepMeasure :
    intExpHarmonicSet asymmetricIntStepMeasure = {0, Real.log (1 / 2)} := by
  ext s
  have h13_ne : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h23_ne : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hint : Integrable (fun x : ℤ ↦ intPositiveChar s x) asymmetricIntStepMeasure := by
    rw [asymmetricIntStepMeasure_def]
    exact ((integrable_dirac (by simp)).smul_measure h13_ne).add_measure
      ((integrable_dirac (by simp)).smul_measure h23_ne)
  have hintegral :
      ∫ x : ℤ, intPositiveChar s x ∂asymmetricIntStepMeasure =
        (1 / 3 : ℝ) * Real.exp (-s) + (2 / 3 : ℝ) * Real.exp s := by
    rw [asymmetricIntStepMeasure_def, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure h13_ne)
      ((integrable_dirac (by simp)).smul_measure h23_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [smul_eq_mul, intPositiveChar_neg_one, intPositiveChar_one]
    have h13 : ((1 / 3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) := by norm_num
    have h23 : ((2 / 3 : ℝ≥0∞)).toReal = (2 / 3 : ℝ) := by norm_num
    rw [h13, h23]
  rw [mem_intExpHarmonicSet_iff, and_iff_right hint, hintegral]
  constructor
  · intro heq
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    have hfac : (2 * Real.exp s - 1) * (Real.exp s - 1) = 0 := by
      have hmul := congrArg (fun z : ℝ ↦ 3 * Real.exp s * z) heq
      rw [Real.exp_neg] at hmul; field_simp [hexp_pos.ne'] at hmul; linarith
    rcases mul_eq_zero.mp hfac with h2 | h1
    · right; have hexp_half : Real.exp s = 1 / 2 := by linarith
      rw [Set.mem_singleton_iff, ← hexp_half, Real.log_exp]
    · left
      have hexp_one : Real.exp s = 1 := by linarith
      rw [← Real.log_exp s, hexp_one, Real.log_one]
  · intro hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
    · norm_num
    · rw [Set.mem_singleton_iff] at hmem'; subst hmem'
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- `asymmetricIntStepMeasure` attains the exact upper bound `2` of
`encard_intExpHarmonicSet_le_two`. -/
theorem encard_intExpHarmonicSet_asymmetricIntStepMeasure :
    (intExpHarmonicSet asymmetricIntStepMeasure).encard = 2 := by
  rw [intExpHarmonicSet_asymmetricIntStepMeasure]
  exact Set.encard_pair (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)).symm

/-- Asymmetric nearest-neighbor step distribution on `Fin 2 → ℤ`:
`(1/6) δ_{-e₀} + (1/3) δ_{e₀} + (1/4) δ_{-e₁} + (1/4) δ_{e₁}`. -/
noncomputable def asymmetricLattice2StepMeasure : Measure (Fin 2 → ℤ) :=
  (1 / 6 : ℝ≥0∞) • Measure.dirac (-Pi.single 0 1) +
    (1 / 3 : ℝ≥0∞) • Measure.dirac (Pi.single 0 1) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-Pi.single 1 1) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single 1 1)

/-- Definitional expansion of `asymmetricLattice2StepMeasure`. -/
theorem asymmetricLattice2StepMeasure_def :
    asymmetricLattice2StepMeasure =
      (1 / 6 : ℝ≥0∞) • Measure.dirac (-Pi.single 0 1) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (Pi.single 0 1) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (-Pi.single 1 1) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single 1 1) :=
  (rfl)

/-- `asymmetricLattice2StepMeasure` is a probability measure on `Fin 2 → ℤ`. -/
instance instIsProbabilityMeasureAsymmetricLattice2StepMeasure :
    IsProbabilityMeasure asymmetricLattice2StepMeasure := by
  refine ⟨?_⟩
  rw [asymmetricLattice2StepMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  have h16 : (1 / 6 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [show (1 / 3 : ℝ≥0∞) = (2 / 6 : ℝ≥0∞) by
      rw [← ENNReal.mul_div_mul_left 1 3 (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
      norm_num, ← ENNReal.add_div]
    rw [show (1 + 2 : ℝ≥0∞) = 3 by norm_num,
      ← ENNReal.mul_div_mul_left 1 2 (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)]
    norm_num
  have h14 : (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.add_div, show (1 + 1 : ℝ≥0∞) = 2 by norm_num,
      ← ENNReal.mul_div_mul_left 1 2 (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    norm_num
  have h12 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 + 1 : ℝ≥0∞) = 2 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [add_assoc, h14, h16, h12]

private lemma integrable_asymmetricLattice2 (f : (Fin 2 → ℤ) → ℝ) :
    Integrable f asymmetricLattice2StepMeasure := by
  have h16 : (1 / 6 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h14 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [asymmetricLattice2StepMeasure_def]
  exact (((integrable_dirac (by simp)).smul_measure h16).add_measure
    ((integrable_dirac (by simp)).smul_measure h13)).add_measure
    ((integrable_dirac (by simp)).smul_measure h14) |>.add_measure
    ((integrable_dirac (by simp)).smul_measure h14)

private lemma reaches_add_nat_smul_asymmetricLattice2 (v : Fin 2 → ℤ)
    (hv : 0 < asymmetricLattice2StepMeasure {v}) :
    ∀ (k : ℕ) (x : Fin 2 → ℤ),
      (Measure.additiveWalk asymmetricLattice2StepMeasure).Reaches x (x + (k : ℤ) • v)
  | 0, x => by simp
  | k + 1, x => by
    have h1 : (Measure.additiveWalk asymmetricLattice2StepMeasure).Reaches x (x + v) := by
      apply ProbabilityTheory.Kernel.reaches_of_pos
      rw [Measure.additiveWalk_apply' _ _ (measurableSet_singleton _)]
      have hpre : (fun b : Fin 2 → ℤ ↦ x + b) ⁻¹' {x + v} = {v} := by ext b; simp
      rwa [hpre]
    refine h1.trans ?_
    have heq : (x + v) + (k : ℤ) • v = x + ((k + 1 : ℕ) : ℤ) • v := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [← heq]
    exact reaches_add_nat_smul_asymmetricLattice2 v hv k (x + v)

private lemma smul_dirac_singleton_eq (c : ℝ≥0∞) (v : Fin 2 → ℤ) :
    (c • Measure.dirac v) {v} = c := by
  rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton v), smul_eq_mul, mul_one]

private lemma reaches_add_zsmul_single_asymmetricLattice2 (i : Fin 2) (c : ℤ) (x : Fin 2 → ℤ) :
    (Measure.additiveWalk asymmetricLattice2StepMeasure).Reaches x (x + c • Pi.single i 1) := by
  have hpos : 0 < asymmetricLattice2StepMeasure {Pi.single i 1} := by
    fin_cases i
    · refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 3) ?_
      calc (1 / 3 : ℝ≥0∞) =
            ((1 / 3 : ℝ≥0∞) • Measure.dirac (Pi.single 0 1)) {Pi.single 0 1} :=
            (smul_dirac_singleton_eq _ _).symm
        _ ≤ asymmetricLattice2StepMeasure {Pi.single 0 1} := by
            rw [asymmetricLattice2StepMeasure_def, add_apply, add_apply, add_apply]
            exact le_trans le_add_self (le_trans le_self_add le_self_add)
    · refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 4) ?_
      calc (1 / 4 : ℝ≥0∞) =
            ((1 / 4 : ℝ≥0∞) • Measure.dirac (Pi.single 1 1)) {Pi.single 1 1} :=
            (smul_dirac_singleton_eq _ _).symm
        _ ≤ asymmetricLattice2StepMeasure {Pi.single 1 1} := by
            rw [asymmetricLattice2StepMeasure_def, add_apply, add_apply, add_apply]
            exact le_add_self
  have hneg : 0 < asymmetricLattice2StepMeasure {-Pi.single i 1} := by
    fin_cases i
    · refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 6) ?_
      calc (1 / 6 : ℝ≥0∞) =
            ((1 / 6 : ℝ≥0∞) • Measure.dirac (-Pi.single 0 1)) {-Pi.single 0 1} :=
            (smul_dirac_singleton_eq _ _).symm
        _ ≤ asymmetricLattice2StepMeasure {-Pi.single 0 1} := by
            rw [asymmetricLattice2StepMeasure_def, add_apply, add_apply, add_apply]
            exact le_trans le_self_add (le_trans le_self_add le_self_add)
    · refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 4) ?_
      calc (1 / 4 : ℝ≥0∞) =
            ((1 / 4 : ℝ≥0∞) • Measure.dirac (-Pi.single 1 1)) {-Pi.single 1 1} :=
            (smul_dirac_singleton_eq _ _).symm
        _ ≤ asymmetricLattice2StepMeasure {-Pi.single 1 1} := by
            rw [asymmetricLattice2StepMeasure_def, add_apply, add_apply, add_apply]
            exact le_trans le_add_self le_self_add
  rcases Int.eq_nat_or_neg c with ⟨k, rfl | rfl⟩
  · exact reaches_add_nat_smul_asymmetricLattice2 _ hpos k x
  · convert reaches_add_nat_smul_asymmetricLattice2 _ hneg k x using 1; ext j; simp

/-- The additive random walk generated by `asymmetricLattice2StepMeasure` is irreducible with
respect to counting measure on `Fin 2 → ℤ`. -/
theorem isIrreducible_additiveWalk_asymmetricLattice2StepMeasure :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count
      (Measure.additiveWalk asymmetricLattice2StepMeasure) := by
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  suffices h : ∀ s : Finset (Fin 2),
      (Measure.additiveWalk asymmetricLattice2StepMeasure).Reaches x
        (x + ∑ i ∈ s, (y i - x i) • Pi.single i 1) by
    convert h Finset.univ using 1; ext j; fin_cases j <;> simp
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_comm (∑ j ∈ s, _), ← add_assoc]
    exact ih.trans (reaches_add_zsmul_single_asymmetricLattice2 i (y i - x i) _)

/-- `asymmetricLattice2StepMeasure` has a finite super-exponential moment. -/
theorem hasSuperExpMoment_asymmetricLattice2StepMeasure :
    HasSuperExpMoment asymmetricLattice2StepMeasure := by
  rw [hasSuperExpMoment_def]
  exact ⟨1, normSeminorm ℝ (Fin 2 → ℝ), zero_lt_one, fun _ hv ↦ norm_eq_zero.mp hv,
    integrable_asymmetricLattice2 _⟩

/-- `asymmetricLattice2StepMeasure` admits a nontrivial parameter `s ≠ 0` in
`latticeExpHarmonicSet`, yielding a non-constant positive harmonic character. -/
theorem exists_ne_zero_mem_latticeExpHarmonicSet_asymmetricLattice2StepMeasure :
    ∃ s : Fin 2 → ℝ, s ≠ 0 ∧
      s ∈ latticeExpHarmonicSet asymmetricLattice2StepMeasure ∧
      IsLatticeNonnegHarmonic asymmetricLattice2StepMeasure (latticePositiveChar s) := by
  let s : Fin 2 → ℝ := Pi.single 0 (Real.log (1 / 2))
  have hs0 : s ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [s, Pi.single_eq_same, Pi.zero_apply] at h0
    exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num) h0
  have hintegral :
      ∫ x : Fin 2 → ℤ, latticePositiveChar s x ∂asymmetricLattice2StepMeasure = 1 := by
    have h16_ne : (1 / 6 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have h13_ne : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have h14_ne : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have h12 : Integrable (fun x : Fin 2 → ℤ ↦ latticePositiveChar s x)
        ((1 / 6 : ℝ≥0∞) • Measure.dirac (-Pi.single 0 1) +
          (1 / 3 : ℝ≥0∞) • Measure.dirac (Pi.single 0 1)) :=
      ((integrable_dirac (by simp)).smul_measure h16_ne).add_measure
        ((integrable_dirac (by simp)).smul_measure h13_ne)
    have h123 : Integrable (fun x : Fin 2 → ℤ ↦ latticePositiveChar s x)
        ((1 / 6 : ℝ≥0∞) • Measure.dirac (-Pi.single 0 1) +
          (1 / 3 : ℝ≥0∞) • Measure.dirac (Pi.single 0 1) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (-Pi.single 1 1)) :=
      h12.add_measure ((integrable_dirac (by simp)).smul_measure h14_ne)
    rw [asymmetricLattice2StepMeasure_def,
      integral_add_measure h123 ((integrable_dirac (by simp)).smul_measure h14_ne),
      integral_add_measure h12 ((integrable_dirac (by simp)).smul_measure h14_ne),
      integral_add_measure ((integrable_dirac (by simp)).smul_measure h16_ne)
        ((integrable_dirac (by simp)).smul_measure h13_ne),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp only [smul_eq_mul, latticePositiveChar_neg_single, latticePositiveChar_single,
      s, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero,
      Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    have c16 : ((1 / 6 : ℝ≥0∞)).toReal = (1 / 6 : ℝ) := by norm_num
    have c13 : ((1 / 3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) := by norm_num
    have c14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
    rw [c16, c13, c14]; norm_num
  have hmem : s ∈ latticeExpHarmonicSet asymmetricLattice2StepMeasure :=
    (mem_latticeExpHarmonicSet_iff _ _).mpr ⟨integrable_asymmetricLattice2 _, hintegral⟩
  exact ⟨s, hs0, hmem, (isLatticeNonnegHarmonic_latticePositiveChar_iff _ _).mpr hmem⟩

/-- For `Measure.dirac 0` on `ℤ`, `intExpHarmonicSet (Measure.dirac 0)` is infinite (`Set.univ`),
showing the hypothesis `μ ≠ Measure.dirac 0` in `encard_intExpHarmonicSet_le_two` is necessary. -/
theorem not_finite_intExpHarmonicSet_dirac_zero :
    ¬ (intExpHarmonicSet (Measure.dirac (0 : ℤ))).Finite := by
  rw [intExpHarmonicSet_dirac_zero]
  exact Set.infinite_univ

/-- For `Measure.dirac 0` on `ℤ`, `(intExpHarmonicSet (Measure.dirac 0)).encard = ⊤`,
showing sharpness of the hypothesis `μ ≠ Measure.dirac 0` in `encard_intExpHarmonicSet_le_two`. -/
theorem encard_intExpHarmonicSet_dirac_zero :
    (intExpHarmonicSet (Measure.dirac (0 : ℤ))).encard = ⊤ := by
  rw [intExpHarmonicSet_dirac_zero, Set.encard_univ, ENat.card_eq_top_of_infinite]

end ProbabilityTheory
