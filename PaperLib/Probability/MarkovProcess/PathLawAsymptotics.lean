module

public import PaperLib.Probability.MarkovProcess.PathRealization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ConditionalProbability

import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.Probability.MarkovProcess.ContinuousMixing
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Path-Law Conditionals, Kolmogorov Derivatives, and Small-Time Asymptotics

This module extends `Matrix.markovPathLaw` (`PaperLib.Probability.MarkovProcess.PathRealization`)
and `Matrix.markovEvolution` / `NormedSpace.exp (t • Q)` with finite-state two-time conditional
probabilities, smooth marginal trajectories, forward Kolmogorov differentiability directly on the
path-space measure, strict diagonal persistence positivity, and small-horizon `o(h)` conditional
transition expansions:

1. **Semigroup entry calculus and smooth marginal trajectories**: `Matrix.exp_smul_isLittleO`,
   `Matrix.exp_smul_sum_filter_isLittleO`, `Matrix.exp_smul_diag_pos`, and
   `Matrix.markovMarginalProb` with its forward Kolmogorov derivatives
   `Matrix.hasDerivAt_markovMarginalProb`, `Matrix.hasDerivAt_markovMarginalProb_offDiag`, and
   `Matrix.hasDerivAt_integral_markovMarginalProb`.
2. **Two-time joint and conditional path laws**: `Matrix.markovPathLaw_eval_pair`,
   `Matrix.markovPathLaw_eval_set_pair`, `Matrix.markovPathLaw_cond_eval`, and
   `Matrix.markovPathLaw_cond_eval_set`.
3. **Time-homogeneous path-law marginals, persistence positivity, Kolmogorov ODEs, and small-`Δt`
   asymptotics**: `Matrix.markovPathLaw_eval_singleton_const`,
   `Matrix.markovPathLaw_eval_singleton_dirac_const`,
   `Matrix.markovPathLaw_eval_singleton_dirac_pos`,
   `Matrix.markovPathLaw_eval_singleton_pos_of_pos`,
   `Matrix.hasDerivWithinAt_markovPathLaw_eval_singleton`,
   `Matrix.hasDerivAt_markovPathLaw_eval_singleton`,
   `Matrix.hasDerivWithinAt_integral_eval_markovPathLaw`,
   `Matrix.hasDerivAt_integral_eval_markovPathLaw`,
   `Matrix.markovPathLaw_cond_eval_const_isLittleO`,
   `Matrix.markovPathLaw_cond_eval_set_const_isLittleO`, and
   `Matrix.markovPathLaw_cond_eval_disjoint_const_isLittleO`.
4. **Two-state symmetric flip-chain examples**:
   `Matrix.markovPathLaw_flipGeneratorFinTwo_cond_isLittleO` and
   `Matrix.not_markovPathLaw_cond_eval_const_zero_flip`.

## Main declarations

* `Matrix.exp_smul_isLittleO`, `Matrix.exp_smul_sum_filter_isLittleO`,
  `Matrix.exp_smul_diag_pos`.
* `Matrix.markovMarginalProb`, `Matrix.markovMarginalProb_def`, `Matrix.markovMarginalProb_apply`,
  `Matrix.markovMarginalProb_dirac`, `Matrix.markovMarginalProb_nonneg`,
  `Matrix.sum_markovMarginalProb`, `Matrix.hasDerivAt_markovMarginalProb`,
  `Matrix.hasDerivAt_markovMarginalProb_offDiag`, `Matrix.hasDerivAt_integral_markovMarginalProb`.
* `Matrix.markovPathLaw_eval_pair`, `Matrix.markovPathLaw_eval_set_pair`,
  `Matrix.markovPathLaw_cond_eval`, `Matrix.markovPathLaw_cond_eval_set`.
* `Matrix.markovPathLaw_eval_singleton_const`,
  `Matrix.markovPathLaw_eval_singleton_dirac_const`,
  `Matrix.markovPathLaw_eval_singleton_dirac_pos`,
  `Matrix.markovPathLaw_eval_singleton_pos_of_pos`,
  `Matrix.hasDerivWithinAt_markovPathLaw_eval_singleton`,
  `Matrix.hasDerivAt_markovPathLaw_eval_singleton`,
  `Matrix.hasDerivWithinAt_integral_eval_markovPathLaw`,
  `Matrix.hasDerivAt_integral_eval_markovPathLaw`,
  `Matrix.markovPathLaw_cond_eval_const_isLittleO`,
  `Matrix.markovPathLaw_cond_eval_set_const_isLittleO`,
  `Matrix.markovPathLaw_cond_eval_disjoint_const_isLittleO`.
* `Matrix.markovPathLaw_flipGeneratorFinTwo_cond_isLittleO`,
  `Matrix.not_markovPathLaw_cond_eval_const_zero_flip`.
-/

public section

open Asymptotics Filter Finset MeasureTheory Set
open scoped ENNReal Matrix ProbabilityTheory Topology

namespace Matrix

/-! ### 1. Semigroup entry asymptotics and smooth marginal trajectories -/

section SemigroupEntryCalculus

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise small-time linear expansion of `NormedSpace.exp (h • Q)`:
`NormedSpace.exp (h • Q) i j = I i j + h * Q i j + o(h)` as `h → 0`. -/
theorem exp_smul_isLittleO (Q : Matrix S S ℝ) (i j : S) :
    (fun h : ℝ ↦ NormedSpace.exp (h • Q) i j - ((1 : Matrix S S ℝ) i j + h * Q i j))
      =o[𝓝 (0 : ℝ)] id := by
  have hd := hasDerivAt_iff_isLittleO.mp (hasDerivAt_exp_smul_const_apply Q 0 i j)
  rw [Asymptotics.isLittleO_iff] at hd ⊢
  intro c hc
  filter_upwards [hd hc] with h hh
  have h1 : NormedSpace.exp (h • Q) i j - ((1 : Matrix S S ℝ) i j + h * Q i j) =
      NormedSpace.exp (h • Q) i j - NormedSpace.exp ((0 : ℝ) • Q) i j -
        (h - 0) • (NormedSpace.exp ((0 : ℝ) • Q) * Q) i j := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, sub_zero, smul_eq_mul]
    ring
  rw [h1]
  simpa [sub_zero] using hh

/-- Summed entrywise small-time linear expansion over a finite target subset `B : Finset S`. -/
theorem exp_smul_sum_filter_isLittleO (Q : Matrix S S ℝ) (i : S) (B : Finset S) :
    (fun h : ℝ ↦ (∑ y ∈ B, NormedSpace.exp (h • Q) i y) -
      ((if i ∈ B then (1 : ℝ) else 0) + h * ∑ y ∈ B, Q i y)) =o[𝓝 (0 : ℝ)] id := by
  have hsum := Asymptotics.IsLittleO.sum (fun y (_ : y ∈ B) ↦ exp_smul_isLittleO Q i y)
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hones : (∑ y ∈ B, (1 : Matrix S S ℝ) i y) = if i ∈ B then 1 else 0 := by
    simp [Matrix.one_apply]
  rw [hones]

/-- Strict positivity of every diagonal entry `NormedSpace.exp (t • Q) i i` for any finite-state
Markov generator `Q` and `0 ≤ t`. -/
theorem exp_smul_diag_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    (i : S) : 0 < NormedSpace.exp (t • Q) i i := by
  have hlb := exp_smul_ge_exp_neg_mul_one hQ (totalOffDiagRate_nonneg hQ.isMetzler)
    (departureRate_le_totalOffDiagRate hQ.isMetzler) ht i i
  simp only [Matrix.one_apply_eq, mul_one] at hlb
  exact lt_of_lt_of_le (Real.exp_pos _) hlb

variable [MeasurableSpace S]

/-- Smooth semigroup one-time marginal weight at time `t : ℝ` started from measure `ν₀` at `t₀`:
`∑ x₀, ν₀.real {x₀} * NormedSpace.exp ((t - t₀) • Q) x₀ y`. -/
@[expose] noncomputable def markovMarginalProb (Q : Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (t : ℝ) (y : S) : ℝ :=
  ∑ x₀ : S, ν₀.real {x₀} * NormedSpace.exp ((t - t₀) • Q) x₀ y

/-- Definitional unfolding of `Matrix.markovMarginalProb`. -/
theorem markovMarginalProb_def (Q : Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S) (t : ℝ) (y : S) :
    markovMarginalProb Q t₀ ν₀ t y =
      ∑ x₀ : S, ν₀.real {x₀} * NormedSpace.exp ((t - t₀) • Q) x₀ y := rfl

/-- Evaluation lemma for `Matrix.markovMarginalProb`. -/
theorem markovMarginalProb_apply (Q : Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S) (t : ℝ) (y : S) :
    markovMarginalProb Q t₀ ν₀ t y =
      ∑ x₀ : S, ν₀.real {x₀} * NormedSpace.exp ((t - t₀) • Q) x₀ y := rfl

/-- Evaluation of `Matrix.markovMarginalProb` from a Dirac initial distribution. -/
@[simp, grind =]
theorem markovMarginalProb_dirac [DiscreteMeasurableSpace S] (Q : Matrix S S ℝ) (t₀ : ℝ)
    (x₀ : S) (t : ℝ) (y : S) :
    markovMarginalProb Q t₀ (Measure.dirac x₀) t y = NormedSpace.exp ((t - t₀) • Q) x₀ y := by
  rw [markovMarginalProb_apply, Finset.sum_eq_single x₀]
  · simp [Measure.real]
  · intro x _ hx
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x), hx]
  · simp

/-- Nonnegativity of `Matrix.markovMarginalProb` for `t₀ ≤ t` and any Markov generator `Q`. -/
theorem markovMarginalProb_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t₀ t : ℝ}
    (ht : t₀ ≤ t) (ν₀ : Measure S) (y : S) : 0 ≤ markovMarginalProb Q t₀ ν₀ t y := by
  refine Finset.sum_nonneg fun x₀ _ ↦ mul_nonneg measureReal_nonneg ?_
  exact (isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr ht)).nonneg x₀ y

/-- Total probability mass of `Matrix.markovMarginalProb` over `y : S` equals `1` for any initial
probability measure `ν₀` and `t₀ ≤ t`. -/
theorem sum_markovMarginalProb [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t₀ t : ℝ} (ht : t₀ ≤ t) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] :
    ∑ y : S, markovMarginalProb Q t₀ ν₀ t y = 1 := by
  simp only [markovMarginalProb_apply]
  rw [Finset.sum_comm]
  have hrow (x₀ : S) :
      ∑ y : S, ν₀.real {x₀} * NormedSpace.exp ((t - t₀) • Q) x₀ y = ν₀.real {x₀} := by
    rw [← Finset.mul_sum, (isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr ht)).row_sum x₀, mul_one]
  simp_rw [hrow]
  have hsum : (∑ x₀ : S, ν₀ {x₀}) = 1 := by
    rw [← measure_biUnion_finset (fun x₁ _ x₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x₀ _ ↦ measurableSet_singleton x₀)]
    have huniv : (⋃ x₀ ∈ (Finset.univ : Finset S), ({x₀} : Set S)) = Set.univ := by ext z; simp
    rw [huniv, measure_univ]
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν₀ _), hsum, ENNReal.toReal_one]

/-- Smooth two-sided forward Kolmogorov derivative of `Matrix.markovMarginalProb` on all `ℝ`. -/
theorem hasDerivAt_markovMarginalProb (Q : Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (t : ℝ) (y : S) :
    HasDerivAt (fun u : ℝ ↦ markovMarginalProb Q t₀ ν₀ u y)
      (∑ z : S, markovMarginalProb Q t₀ ν₀ t z * Q z y) t := by
  have hterm (x₀ : S) :
      HasDerivAt (fun u : ℝ ↦ ν₀.real {x₀} * NormedSpace.exp ((u - t₀) • Q) x₀ y)
        (ν₀.real {x₀} * (NormedSpace.exp ((t - t₀) • Q) * Q) x₀ y) t := by
    have hcomp := HasDerivAt.comp t (hasDerivAt_exp_smul_const_apply Q (t - t₀) x₀ y)
      ((hasDerivAt_id t).sub_const t₀)
    convert hcomp.const_mul (ν₀.real {x₀}) using 1
    · ext u
      simp [sub_eq_neg_add]
    · ring
  refine (HasDerivAt.fun_sum fun x₀ _ ↦ hterm x₀).congr_deriv ?_
  simp only [Matrix.mul_apply, markovMarginalProb_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Off-diagonal flux form of the forward Kolmogorov derivative for a Markov generator `Q`. -/
theorem hasDerivAt_markovMarginalProb_offDiag {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (t₀ : ℝ) (ν₀ : Measure S) (t : ℝ) (y : S) :
    HasDerivAt (fun u : ℝ ↦ markovMarginalProb Q t₀ ν₀ u y)
      ((∑ z ∈ Finset.univ.erase y, markovMarginalProb Q t₀ ν₀ t z * Q z y) -
        markovMarginalProb Q t₀ ν₀ t y * departureRate Q y) t := by
  refine (hasDerivAt_markovMarginalProb Q t₀ ν₀ t y).congr_deriv ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), hQ.diag_eq_neg_departureRate y]
  ring

/-- Smooth forward Kolmogorov derivative of an observable expectation under
`Matrix.markovMarginalProb`. -/
theorem hasDerivAt_integral_markovMarginalProb (Q : Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (φ : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ y : S, markovMarginalProb Q t₀ ν₀ u y * φ y)
      (∑ x : S, markovMarginalProb Q t₀ ν₀ t x * ∑ y : S, Q x y * φ y) t := by
  have hterm (y : S) :=
    (hasDerivAt_markovMarginalProb Q t₀ ν₀ t y).mul_const (φ y)
  refine (HasDerivAt.fun_sum fun y _ ↦ hterm y).congr_deriv ?_
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end SemigroupEntryCalculus

/-! ### 2. Two-time joint and conditional path laws -/

section TwoTimeConditionals

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [Fintype S] [DecidableEq S] in
private lemma measurableSet_eval_eq {t₀ : ℝ} (s : Set.Ici t₀) (x : S) :
    MeasurableSet {ω : (∀ _ : Set.Ici t₀, S) | ω s = x} := by
  rw [show {ω : (∀ _ : Set.Ici t₀, S) | ω s = x} = (fun ω ↦ ω s) ⁻¹' {x} by ext; simp]
  exact (measurable_pi_apply s) (measurableSet_singleton x)

omit [Fintype S] [DecidableEq S] in
private lemma measurableSet_eval_mem {t₀ : ℝ} (s : Set.Ici t₀) (A : Finset S) :
    MeasurableSet {ω : (∀ _ : Set.Ici t₀, S) | ω s ∈ A} := by
  rw [show {ω : (∀ _ : Set.Ici t₀, S) | ω s ∈ A} = (fun ω ↦ ω s) ⁻¹' (A : Set S) by
    ext; simp]
  exact (measurable_pi_apply s) MeasurableSet.of_discrete

private lemma sort_pair_of_lt {t₀ : ℝ} {s u : Set.Ici t₀} (hsu : s < u) :
    ({s, u} : Finset (Set.Ici t₀)).sort (· ≤ ·) = [s, u] := by
  have hperm1 : List.Perm (({s, u} : Finset (Set.Ici t₀)).sort (· ≤ ·)) [s, u] := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (by simp [hsu.ne])).mpr fun a ↦ ?_
    simp [Finset.mem_sort]
  exact hperm1.eq_of_pairwise' (Finset.pairwise_sort _ _) (by simp [hsu.le])

/-- **Two-time joint event probability** under `Matrix.markovPathLaw`: for `t₀ ≤ s ≤ u`,
`ℙ(ω s = x, ω u = y) = ℙ(ω s = x) * markovEvolution a s u x y`. -/
theorem markovPathLaw_eval_pair {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    {s u : Set.Ici t₀} (hsu : s ≤ u) (x y : S) :
    (markovPathLaw a t₀ ν₀).real {ω | ω s = x ∧ ω u = y} =
      (markovPathLaw a t₀ ν₀).real {ω | ω s = x} * markovEvolution a s.1 u.1 x y := by
  rcases hsu.eq_or_lt with rfl | hlt
  · by_cases hxy : x = y
    · subst hxy
      simp [markovEvolution_self]
    · have hempty : {ω : ∀ _ : Set.Ici t₀, S | ω s = x ∧ ω s = y} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hxy (h1.symm.trans h2)
      rw [hempty, measureReal_empty, markovEvolution_self, Matrix.one_apply_ne hxy, mul_zero]
  · let I : Finset (Set.Ici t₀) := {s, u}
    let y₀ : ∀ _ : I, S := fun t ↦ if t.1 = s then x else y
    have hsI : s ∈ I := Finset.mem_insert_self s {u}
    have huI : u ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    have hpre : {ω : ∀ _ : Set.Ici t₀, S | ω s = x ∧ ω u = y} =
        I.restrict ⁻¹' ({y₀} : Set (I → S)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Finset.restrict_def]
      constructor
      · rintro ⟨hωs, hωu⟩ ⟨t, ht⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simpa [y₀] using hωs
        · obtain rfl := Finset.mem_singleton.mp ht'
          simp [y₀, hlt.ne.symm, hωu]
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [y₀] using h ⟨s, hsI⟩
        · simpa [y₀, hlt.ne.symm] using h ⟨u, huI⟩
    have hres := map_measureReal_apply (μ := markovPathLaw a t₀ ν₀)
      (Finset.measurable_restrict I) (measurableSet_singleton y₀)
    rw [map_restrict_markovPathLaw ha ht₀ ν₀ I,
      markovProjectiveFamily_real_singleton ha ht₀ ν₀ I y₀] at hres
    have hsort : I.sort (· ≤ ·) = [s, u] := sort_pair_of_lt hlt
    have hpairs : ((I.sort (· ≤ ·)).attach.map fun t ↦
        (t.1, y₀ ⟨t.1, (Finset.mem_sort (· ≤ ·)).mp t.2⟩)) = [(s, x), (u, y)] := by
      have hlen : ((I.sort (· ≤ ·)).attach.map fun t ↦
          (t.1, y₀ ⟨t.1, (Finset.mem_sort (· ≤ ·)).mp t.2⟩)).length = 2 := by
        simp [hsort]
      refine List.ext_getElem (by simpa using hlen) fun i hi₁ hi₂ ↦ ?_
      have hi2 : i < 2 := by simpa using hi₂
      interval_cases i
      · simp only [List.getElem_map, List.getElem_attach, List.getElem_cons_zero]
        have h0 : (I.sort (· ≤ ·))[0]'(by simp [hsort]) = s := by simp [hsort]
        exact Prod.ext h0 (by simp [y₀, h0])
      · simp only [List.getElem_map, List.getElem_attach, List.getElem_cons_succ,
          List.getElem_cons_zero]
        have h1 : (I.sort (· ≤ ·))[1]'(by simp [hsort]) = u := by simp [hsort]
        exact Prod.ext h1 (by simp [y₀, h1, hlt.ne.symm])
    rw [hpre, ← hres, hpairs, markovListWeight_cons, markovChainProd_cons, markovChainProd_nil,
      mul_one]
    congr 1
    rw [Measure.real, markovPathLaw_eval_singleton ha ht₀ ν₀ s x,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun x₀ _ ↦ mul_nonneg measureReal_nonneg
        ((isStochasticMatrix_markovEvolution ha ht₀ s.2).nonneg x₀ x))]

/-- **Two-time joint subset probability** under `Matrix.markovPathLaw` for `t₀ ≤ s ≤ u`. -/
theorem markovPathLaw_eval_set_pair {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    {s u : Set.Ici t₀} (hsu : s ≤ u) (A B : Finset S) :
    (markovPathLaw a t₀ ν₀).real {ω | ω s ∈ A ∧ ω u ∈ B} =
      ∑ x ∈ A, (markovPathLaw a t₀ ν₀).real {ω | ω s = x} *
        ∑ y ∈ B, markovEvolution a s.1 u.1 x y := by
  have _ := isProbabilityMeasure_markovPathLaw ha ht₀ ν₀
  have hdec : {ω : ∀ _ : Set.Ici t₀, S | ω s ∈ A ∧ ω u ∈ B} =
      ⋃ p ∈ (A ×ˢ B : Finset (S × S)), {ω | ω s = p.1 ∧ ω u = p.2} := by
    ext ω
    simp [Finset.mem_product]
  have hdisj : Set.PairwiseDisjoint ((A ×ˢ B : Finset (S × S)) : Set (S × S))
      fun p ↦ {ω : ∀ _ : Set.Ici t₀, S | ω s = p.1 ∧ ω u = p.2} := by
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    exact hne (Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂))
  have hm (p : S × S) : MeasurableSet {ω : ∀ _ : Set.Ici t₀, S | ω s = p.1 ∧ ω u = p.2} :=
    (measurableSet_eval_eq s p.1).inter (measurableSet_eval_eq u p.2)
  rw [hdec, measureReal_biUnion_finset hdisj (fun p _ ↦ hm p), Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ markovPathLaw_eval_pair ha ht₀ ν₀ hsu x y

/-- **Two-time pointwise conditional probability** under `Matrix.markovPathLaw` using canonical
`ProbabilityTheory.cond`: for `t₀ ≤ s ≤ u` and `0 < ℙ(ω s = x)`,
`ℙ[ω u = y | ω s = x] = markovEvolution a s u x y`. -/
theorem markovPathLaw_cond_eval {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    {s u : Set.Ici t₀} (hsu : s ≤ u) {x : S}
    (hx : 0 < (markovPathLaw a t₀ ν₀).real {ω | ω s = x}) (y : S) :
    ((markovPathLaw a t₀ ν₀)[{ω | ω u = y} | {ω | ω s = x}]).toReal =
      markovEvolution a s.1 u.1 x y := by
  have _ := isProbabilityMeasure_markovPathLaw ha ht₀ ν₀
  rw [ProbabilityTheory.cond_apply (measurableSet_eval_eq s x), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((markovPathLaw a t₀ ν₀).real {ω | ω s = x})⁻¹ *
    (markovPathLaw a t₀ ν₀).real {ω | ω s = x ∧ ω u = y} = _
  rw [markovPathLaw_eval_pair ha ht₀ ν₀ hsu x y]
  field_simp [hx.ne']

/-- **Two-time set-valued conditional probability** under `Matrix.markovPathLaw` using canonical
`ProbabilityTheory.cond`. Takes positivity of the conditioning event `{ω | ω s ∈ A}` for
probabilistic clarity; algebraically the identity holds unconditionally under `0 / 0 = 0`. -/
theorem markovPathLaw_cond_eval_set {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    {s u : Set.Ici t₀} (hsu : s ≤ u) {A B : Finset S}
    (_hA : 0 < (markovPathLaw a t₀ ν₀).real {ω | ω s ∈ A}) :
    ((markovPathLaw a t₀ ν₀)[{ω | ω u ∈ B} | {ω | ω s ∈ A}]).toReal =
      (∑ x ∈ A, (markovPathLaw a t₀ ν₀).real {ω | ω s = x} *
        ∑ y ∈ B, markovEvolution a s.1 u.1 x y) /
        (markovPathLaw a t₀ ν₀).real {ω | ω s ∈ A} := by
  have _ := isProbabilityMeasure_markovPathLaw ha ht₀ ν₀
  rw [ProbabilityTheory.cond_apply (measurableSet_eval_mem s A), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change ((markovPathLaw a t₀ ν₀).real {ω | ω s ∈ A})⁻¹ *
    (markovPathLaw a t₀ ν₀).real {ω | ω s ∈ A ∧ ω u ∈ B} = _
  rw [markovPathLaw_eval_set_pair ha ht₀ ν₀ hsu A B, inv_mul_eq_div]

end TwoTimeConditionals

/-! ### 3. Time-homogeneous marginals, Kolmogorov ODEs, and small-`Δt` asymptotics -/

section HomogeneousPathAsymptotics

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Identification of the time-homogeneous one-time marginal of `Matrix.markovPathLaw` with
`Matrix.markovMarginalProb`. -/
theorem markovPathLaw_eval_singleton_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀] {t : ℝ} (ht : t₀ ≤ t)
    (y : S) :
    (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = y} =
      markovMarginalProb Q t₀ ν₀ t y := by
  have ha := isLocallyIntegrableGenerator_const hQ
  rw [Measure.real, markovPathLaw_eval_singleton ha ht₀ ν₀ ⟨t, ht⟩ y]
  simp only [markovEvolution_const hQ ht₀ ht, markovMarginalProb_apply]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun x₀ _ ↦ mul_nonneg measureReal_nonneg
    ((isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr ht)).nonneg x₀ y))

/-- Closed-form Dirac one-time marginal for time-homogeneous `Matrix.markovPathLaw`. -/
theorem markovPathLaw_eval_singleton_dirac_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : S) {t : ℝ} (ht : t₀ ≤ t) (y : S) :
    (markovPathLaw (fun _ ↦ Q) t₀ (Measure.dirac x₀)).real {ω | ω ⟨t, ht⟩ = y} =
      NormedSpace.exp ((t - t₀) • Q) x₀ y := by
  rw [markovPathLaw_eval_singleton_const hQ ht₀ (Measure.dirac x₀) ht y,
    markovMarginalProb_dirac]

/-- Strict persistence positivity along any time-homogeneous CTMC path starting from `x₀`:
`0 < ℙ_{x₀}(ω s = x₀)` for all `s ≥ t₀`. -/
theorem markovPathLaw_eval_singleton_dirac_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : S) (s : Set.Ici t₀) :
    0 < (markovPathLaw (fun _ ↦ Q) t₀ (Measure.dirac x₀)).real {ω | ω s = x₀} := by
  rcases s with ⟨t, ht⟩
  rw [markovPathLaw_eval_singleton_dirac_const hQ ht₀ x₀ ht x₀]
  exact exp_smul_diag_pos hQ (sub_nonneg.mpr ht) x₀

/-- Strict persistence positivity whenever `0 < ν₀.real {x₀}`: `0 < ℙ_{ν₀}(ω s = x₀)`. -/
theorem markovPathLaw_eval_singleton_pos_of_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀] {x₀ : S}
    (hx₀ : 0 < ν₀.real {x₀}) (s : Set.Ici t₀) :
    0 < (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω s = x₀} := by
  rcases s with ⟨t, ht⟩
  rw [markovPathLaw_eval_singleton_const hQ ht₀ ν₀ ht x₀, markovMarginalProb_apply]
  have hterm : 0 < ν₀.real {x₀} * NormedSpace.exp ((t - t₀) • Q) x₀ x₀ :=
    mul_pos hx₀ (exp_smul_diag_pos hQ (sub_nonneg.mpr ht) x₀)
  have hle := Finset.single_le_sum (f := fun x : S ↦ ν₀.real {x} *
      NormedSpace.exp ((t - t₀) • Q) x x₀)
    (fun x _ ↦ mul_nonneg measureReal_nonneg
      ((isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr ht)).nonneg x x₀))
    (Finset.mem_univ x₀)
  exact lt_of_lt_of_le hterm hle

/-- **Forward Kolmogorov right-hand derivative on `Set.Ici t₀`** directly for the clamped
one-time marginal probabilities of `Matrix.markovPathLaw`. -/
theorem hasDerivWithinAt_markovPathLaw_eval_singleton {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] {t : ℝ} (ht : t₀ ≤ t) (y : S) :
    HasDerivWithinAt
      (fun u : ℝ ↦ (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real
        {ω | ω ⟨max u t₀, le_max_right u t₀⟩ = y})
      (∑ z : S, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = z} * Q z y)
      (Set.Ici t₀) t := by
  have hd := (hasDerivAt_markovMarginalProb Q t₀ ν₀ t y).hasDerivWithinAt (s := Set.Ici t₀)
  have hcongr : ∀ u ∈ Set.Ici t₀,
      (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨max u t₀, le_max_right u t₀⟩ = y} =
        markovMarginalProb Q t₀ ν₀ u y := fun u hu ↦ by
    have hmax : (⟨max u t₀, le_max_right u t₀⟩ : Set.Ici t₀) = ⟨u, hu⟩ :=
      Subtype.ext (max_eq_left hu)
    rw [hmax, markovPathLaw_eval_singleton_const hQ ht₀ ν₀ hu y]
  refine (hd.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin hcongr)
    (hcongr t ht)).congr_deriv ?_
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [markovPathLaw_eval_singleton_const hQ ht₀ ν₀ ht z]

/-- **Two-sided interior forward Kolmogorov derivative** for `t > t₀` directly on the clamped
one-time marginal probabilities of `Matrix.markovPathLaw`. -/
theorem hasDerivAt_markovPathLaw_eval_singleton {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀] {t : ℝ}
    (ht : t₀ < t) (y : S) :
    HasDerivAt
      (fun u : ℝ ↦ (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real
        {ω | ω ⟨max u t₀, le_max_right u t₀⟩ = y})
      (∑ z : S, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht.le⟩ = z} * Q z y) t := by
  have hd := hasDerivWithinAt_markovPathLaw_eval_singleton hQ ht₀ ν₀ ht.le y
  exact hd.hasDerivAt (Ici_mem_nhds ht)

/-- **Forward Kolmogorov right-hand derivative on `Set.Ici t₀`** for any observable expectation
`u ↦ ∫ ω, φ (ω (max u t₀)) ∂markovPathLaw`. -/
theorem hasDerivWithinAt_integral_eval_markovPathLaw {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] (φ : S → ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ ∫ ω, φ (ω ⟨max u t₀, le_max_right u t₀⟩)
        ∂(markovPathLaw (fun _ ↦ Q) t₀ ν₀))
      (∑ x : S, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} *
        ∑ y : S, Q x y * φ y) (Set.Ici t₀) t := by
  have ha := isLocallyIntegrableGenerator_const hQ
  have hd := (hasDerivAt_integral_markovMarginalProb Q t₀ ν₀ φ t).hasDerivWithinAt
    (s := Set.Ici t₀)
  have hcongr : ∀ u ∈ Set.Ici t₀,
      (∫ ω, φ (ω ⟨max u t₀, le_max_right u t₀⟩) ∂(markovPathLaw (fun _ ↦ Q) t₀ ν₀)) =
        ∑ y : S, markovMarginalProb Q t₀ ν₀ u y * φ y := fun u hu ↦ by
    have hmax : (⟨max u t₀, le_max_right u t₀⟩ : Set.Ici t₀) = ⟨u, hu⟩ :=
      Subtype.ext (max_eq_left hu)
    rw [hmax, integral_eval_markovPathLaw ha ht₀ ν₀ ⟨u, hu⟩ φ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [markovEvolution_const hQ ht₀ hu, markovMarginalProb_apply]
  refine (hd.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin hcongr)
    (hcongr t ht)).congr_deriv ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [markovPathLaw_eval_singleton_const hQ ht₀ ν₀ ht x]

/-- **Two-sided interior forward Kolmogorov derivative** for `t > t₀` directly on observable
expectations `u ↦ ∫ ω, φ (ω (max u t₀)) ∂markovPathLaw`. -/
theorem hasDerivAt_integral_eval_markovPathLaw {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀] (φ : S → ℝ)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ ω, φ (ω ⟨max u t₀, le_max_right u t₀⟩)
        ∂(markovPathLaw (fun _ ↦ Q) t₀ ν₀))
      (∑ x : S, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht.le⟩ = x} *
        ∑ y : S, Q x y * φ y) t := by
  exact (hasDerivWithinAt_integral_eval_markovPathLaw hQ ht₀ ν₀ φ ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- **Small-`Δt` pointwise conditional transition expansion**: for a time-homogeneous CTMC with
generator `Q` and `0 < ℙ(ω t = x)`, as `h → 0+`,
`ℙ[ω (t + h) = y | ω t = x] = δ_{xy} + Q x y * h + o(h)`. -/
theorem markovPathLaw_cond_eval_const_isLittleO {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    {t : ℝ} (ht : t₀ ≤ t) {x : S}
    (hx : 0 < (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x}) (y : S) :
    (fun h : ℝ ↦ ((markovPathLaw (fun _ ↦ Q) t₀ ν₀)[
        {ω | ω ⟨t + max h 0, ht.trans (le_add_of_nonneg_right (le_max_right h 0))⟩ = y} |
        {ω | ω ⟨t, ht⟩ = x}]).toReal - ((1 : Matrix S S ℝ) x y + h * Q x y))
      =o[𝓝[>] (0 : ℝ)] id := by
  have ha := isLocallyIntegrableGenerator_const hQ
  refine (exp_smul_isLittleO Q x y).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hmax : max h 0 = h := max_eq_left hh.le
  have hle : (⟨t, ht⟩ : Set.Ici t₀) ≤
      ⟨t + max h 0, ht.trans (le_add_of_nonneg_right (le_max_right h 0))⟩ := by
    change t ≤ t + max h 0
    exact le_add_of_nonneg_right (le_max_right h 0)
  rw [markovPathLaw_cond_eval ha ht₀ ν₀ hle hx y,
    markovEvolution_const hQ (ht₀.trans ht) hle, add_sub_cancel_left, hmax]

/-- **Small-`Δt` set-valued conditional transition expansion**: conditioning on `{ω t ∈ A}`
(`0 < ℙ(ω t ∈ A)`), as `h → 0+`,
`ℙ[ω (t + h) ∈ B | ω t ∈ A] = ℙ(ω t ∈ A ∩ B) / ℙ(ω t ∈ A) + h * r + o(h)`, where
`r = (∑ x ∈ A, ℙ(ω t = x) * ∑ y ∈ B, Q x y) / ℙ(ω t ∈ A)`. -/
theorem markovPathLaw_cond_eval_set_const_isLittleO {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] {t : ℝ} (ht : t₀ ≤ t) {A B : Finset S}
    (hA : 0 < (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A}) :
    (fun h : ℝ ↦ ((markovPathLaw (fun _ ↦ Q) t₀ ν₀)[
        {ω | ω ⟨t + max h 0, ht.trans (le_add_of_nonneg_right (le_max_right h 0))⟩ ∈ B} |
        {ω | ω ⟨t, ht⟩ ∈ A}]).toReal -
      (((∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} *
          if x ∈ B then (1 : ℝ) else 0) /
          (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A}) +
        h * ((∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} *
          ∑ y ∈ B, Q x y) /
          (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A})))
      =o[𝓝[>] (0 : ℝ)] id := by
  have ha := isLocallyIntegrableGenerator_const hQ
  set Pμ := markovPathLaw (fun _ ↦ Q) t₀ ν₀
  set P_A : ℝ := Pμ.real {ω | ω ⟨t, ht⟩ ∈ A}
  have hterm (x : S) :
      (fun h : ℝ ↦ Pμ.real {ω | ω ⟨t, ht⟩ = x} *
        ((∑ y ∈ B, NormedSpace.exp (h • Q) x y) -
          ((if x ∈ B then (1 : ℝ) else 0) + h * ∑ y ∈ B, Q x y)))
        =o[𝓝[>] (0 : ℝ)] id := by
    exact (((exp_smul_sum_filter_isLittleO Q x B).mono nhdsWithin_le_nhds).const_mul_left
      (Pμ.real {ω | ω ⟨t, ht⟩ = x}))
  have hcomb := (Asymptotics.IsLittleO.sum (fun x (_ : x ∈ A) ↦ hterm x)).const_mul_left P_A⁻¹
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hmax : max h 0 = h := max_eq_left hh.le
  have hle : (⟨t, ht⟩ : Set.Ici t₀) ≤
      ⟨t + max h 0, ht.trans (le_add_of_nonneg_right (le_max_right h 0))⟩ := by
    change t ≤ t + max h 0
    exact le_add_of_nonneg_right (le_max_right h 0)
  rw [markovPathLaw_cond_eval_set ha ht₀ ν₀ hle hA]
  have hleR : t ≤ t + h := le_add_of_nonneg_right hh.le
  simp only [hmax] at hle ⊢
  simp only [markovEvolution_const hQ (ht₀.trans ht) hleR, add_sub_cancel_left]
  simp only [Finset.sum_apply]
  change P_A⁻¹ * ∑ x ∈ A, Pμ.real {ω | ω ⟨t, ht⟩ = x} *
      (∑ y ∈ B, NormedSpace.exp (h • Q) x y -
        ((if x ∈ B then 1 else 0) + h * ∑ y ∈ B, Q x y)) = _
  have hpull :
      (∑ x ∈ A, Pμ.real {ω | ω ⟨t, ht⟩ = x} * (h * ∑ y ∈ B, Q x y)) =
        h * ∑ x ∈ A, Pμ.real {ω | ω ⟨t, ht⟩ = x} * ∑ y ∈ B, Q x y := by
    simp only [mul_left_comm _ h, ← Finset.mul_sum]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hpull,
    div_eq_inv_mul]
  ring

/-- **Disjoint-fiber small-`Δt` conditional transition expansion**: if `Disjoint A B` and every
state `x ∈ A` has uniform aggregate exit rate `∑ y ∈ B, Q x y = q` into `B`, then
`ℙ[ω (t + h) ∈ B | ω t ∈ A] = q * h + o(h)` as `h → 0+`. -/
theorem markovPathLaw_cond_eval_disjoint_const_isLittleO {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] {t : ℝ} (ht : t₀ ≤ t) {A B : Finset S}
    (hdisj : Disjoint A B)
    (hA : 0 < (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A})
    {q : ℝ} (hq : ∀ x ∈ A, ∑ y ∈ B, Q x y = q) :
    (fun h : ℝ ↦ ((markovPathLaw (fun _ ↦ Q) t₀ ν₀)[
        {ω | ω ⟨t + max h 0, ht.trans (le_add_of_nonneg_right (le_max_right h 0))⟩ ∈ B} |
        {ω | ω ⟨t, ht⟩ ∈ A}]).toReal - h * q) =o[𝓝[>] (0 : ℝ)] id := by
  have _ := isProbabilityMeasure_markovPathLaw (isLocallyIntegrableGenerator_const hQ) ht₀ ν₀
  have hsumA : ∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} =
      (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A} := by
    have hdec : {ω : ∀ _ : Set.Ici t₀, S | ω ⟨t, ht⟩ ∈ A} =
        ⋃ x ∈ A, {ω | ω ⟨t, ht⟩ = x} := by
      ext ω; simp
    have hd : Set.PairwiseDisjoint (A : Set S) fun x ↦ {ω : ∀ _ : Set.Ici t₀, S | ω ⟨t, ht⟩ = x} :=
      fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hdec, measureReal_biUnion_finset hd (fun x _ ↦ measurableSet_eval_eq ⟨t, ht⟩ x)]
  refine (markovPathLaw_cond_eval_set_const_isLittleO hQ ht₀ ν₀ ht (B := B) hA).congr'
    (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  have h0 : ∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} *
      (if x ∈ B then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp [Finset.disjoint_left.mp hdisj hx]
  have h1 : ∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} *
      ∑ y ∈ B, Q x y =
      (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A} * q := by
    calc ∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} *
          ∑ y ∈ B, Q x y
        = ∑ x ∈ A, (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ = x} * q :=
          Finset.sum_congr rfl fun x hx ↦ by rw [hq x hx]
      _ = (markovPathLaw (fun _ ↦ Q) t₀ ν₀).real {ω | ω ⟨t, ht⟩ ∈ A} * q := by
          rw [← Finset.sum_mul, hsumA]
  dsimp only
  rw [h0, zero_div, zero_add, h1, mul_div_cancel_left₀ _ hA.ne']

end HomogeneousPathAsymptotics

/-! ### 4. Two-state symmetric flip-chain examples -/

section FlipChainExamples

/-- For the symmetric two-state flip generator `flipGeneratorFinTwo` started at `0 : Fin 2` at
time `0`, `ℙ[ω (t + h) = 1 | ω t = 0] = h + o(h)` as `h → 0+`. -/
theorem markovPathLaw_flipGeneratorFinTwo_cond_isLittleO {t : ℝ} (ht : 0 ≤ t) :
    (fun h : ℝ ↦ ((markovPathLaw (fun _ ↦ flipGeneratorFinTwo) 0 (Measure.dirac (0 : Fin 2)))[
        {ω | ω ⟨t + max h 0, ht.trans (le_add_of_nonneg_right (le_max_right h 0))⟩ = 1} |
        {ω | ω ⟨t, ht⟩ = 0}]).toReal - h) =o[𝓝[>] (0 : ℝ)] id := by
  have hQ := isMarkovGenerator_flipGeneratorFinTwo
  have hx := markovPathLaw_eval_singleton_dirac_pos hQ le_rfl (0 : Fin 2) ⟨t, ht⟩
  have h := markovPathLaw_cond_eval_const_isLittleO hQ le_rfl (Measure.dirac (0 : Fin 2)) ht hx 1
  simpa [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), flipGeneratorFinTwo_apply] using h

/-- Changing the generator from `0` to `flipGeneratorFinTwo` strictly changes the conditional
transition probability at `(t = 0, h = 1)` from `0` to `(1 - e⁻²) / 2 ≠ 0`. -/
theorem not_markovPathLaw_cond_eval_const_zero_flip :
    ((markovPathLaw (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (Measure.dirac (0 : Fin 2)))[
        {ω | ω ⟨1, zero_le_one⟩ = 1} | {ω | ω ⟨0, le_rfl⟩ = 0}]).toReal ≠
      ((markovPathLaw (fun _ ↦ flipGeneratorFinTwo) 0 (Measure.dirac (0 : Fin 2)))[
        {ω | ω ⟨1, zero_le_one⟩ = 1} | {ω | ω ⟨0, le_rfl⟩ = 0}]).toReal := by
  have hQ0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsMarkovGenerator := isMarkovGenerator_zero
  have hQf := isMarkovGenerator_flipGeneratorFinTwo
  have hx0 := markovPathLaw_eval_singleton_dirac_pos hQ0 le_rfl (0 : Fin 2) ⟨0, le_rfl⟩
  have hxf := markovPathLaw_eval_singleton_dirac_pos hQf le_rfl (0 : Fin 2) ⟨0, le_rfl⟩
  rw [markovPathLaw_cond_eval (isLocallyIntegrableGenerator_const hQ0) le_rfl (Measure.dirac 0)
      (show (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ≤ ⟨1, zero_le_one⟩ from zero_le_one) hx0 1,
    markovPathLaw_cond_eval (isLocallyIntegrableGenerator_const hQf) le_rfl (Measure.dirac 0)
      (show (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ≤ ⟨1, zero_le_one⟩ from zero_le_one) hxf 1,
    markovEvolution_const hQ0 le_rfl zero_le_one,
    markovEvolution_const hQf le_rfl zero_le_one,
    sub_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    exp_smul_flipGeneratorFinTwo_apply]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end FlipChainExamples

end Matrix
