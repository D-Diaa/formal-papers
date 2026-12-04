module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.Concentration.LevelSetRounding

import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Probability.Concentration.DependentRoundingChernoff

/-!
# Dubhashi–Ranjan Negative Association and Set-Coverage Applications

This module defines Joag-Dev–Proschan (1983) negative association
(`PaperLib.ProbabilityTheory.IsNegAssociated`), establishes Dubhashi–Ranjan (1998) negative
association for Srinivasan's level-set dependent pair-rounding distribution
`PaperLib.ProbabilityTheory.levelSetRoundPMF`, derives weighted variance subadditivity, and
specializes to set-coverage element indicators (`PaperLib.ProbabilityTheory.covIndicator`).

## Main definitions

* `PaperLib.ProbabilityTheory.IsNegAssociated`: Joag-Dev–Proschan negative association of a family
  of random variables on a measure space.
* `PaperLib.ProbabilityTheory.covIndicator`: set-coverage indicator
  `if ∃ i ∈ S, b i = true then 1 else 0`.

## Main results

* `PaperLib.ProbabilityTheory.IsNegAssociated.comp_monotone_coord`,
  `PaperLib.ProbabilityTheory.IsNegAssociated.comp_disjoint_monotone`,
  `PaperLib.ProbabilityTheory.IsNegAssociated.variance_finsetSum_le_sum_variance`: closure of
  negative association under disjoint monotone aggregation and variance subadditivity.
* `PaperLib.ProbabilityTheory.integral_mul_levelSetRoundPMF_le`,
  `PaperLib.ProbabilityTheory.integral_mul_levelSetRoundPMF_le_of_antitone`,
  `PaperLib.ProbabilityTheory.covariance_levelSetRoundPMF_nonpos`: Dubhashi–Ranjan disjoint
  monotone and antitone expectation sub-multiplicativity and nonpositive covariance.
* `PaperLib.ProbabilityTheory.isNegAssociated_eval_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.isNegAssociated_ite_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.variance_sum_mul_ite_levelSetRoundPMF_le`: negative association of
  Boolean and indicator coordinates and weighted variance subadditivity.
* `PaperLib.ProbabilityTheory.one_sub_prod_le_integral_covIndicator`,
  `PaperLib.ProbabilityTheory.one_sub_exp_neg_sum_le_integral_covIndicator`,
  `PaperLib.ProbabilityTheory.integral_covIndicator_mul_le`,
  `PaperLib.ProbabilityTheory.covariance_covIndicator_nonpos`,
  `PaperLib.ProbabilityTheory.isNegAssociated_covIndicator_of_pairwise_disjoint`,
  `PaperLib.ProbabilityTheory.exists_strict_neg_covariance_covIndicator`: set-coverage expectation
  lower bounds, disjoint negative covariance, block negative association, and strict negative
  covariance at `m = 2`.

## References

* K. Joag-Dev and F. Proschan, *Negative association of random variables, with applications*,
  Annals of Statistics 11(1):286–295, 1983, doi:10.1214/aos/1176346079.
* D. Dubhashi and D. Ranjan, *Balls and bins: a study in negative dependence*, Random Structures
  & Algorithms 13(2):99–124, 1998,
  doi:10.1002/(SICI)1098-2418(199809)13:2<99::AID-RSA1>3.0.CO;2-M.
* A. Srinivasan, *Distributions on level-sets with applications to approximation algorithms*,
  Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science (FOCS), 2001,
  pp. 588–597, doi:10.1109/SFCS.2001.959935.

## Tags

negative association, dependent rounding, covariance, variance subadditivity, set coverage
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### Joag-Dev–Proschan negative association and basic closure properties -/

section NegAssociated

/-- **Joag-Dev–Proschan Negative Association**: a family of random variables `X : ι → Ω → α` is
negatively associated under `μ` if for every pair of disjoint finite index sets `A, B : Finset ι`
and every pair of coordinatewise nondecreasing measurable functions `f : (A → α) → ℝ` and
`g : (B → α) → ℝ` whose compositions with `X` lie in `L²(μ)`,
`cov[fun ω ↦ f (fun i ↦ X i ω), fun ω ↦ g (fun j ↦ X j ω); μ] ≤ 0`. -/
@[expose] def IsNegAssociated {Ω ι α : Type*} [MeasurableSpace Ω] [Preorder α]
    [MeasurableSpace α] (X : ι → Ω → α) (μ : Measure Ω) : Prop :=
  ∀ (A B : Finset ι), Disjoint A B →
    ∀ (f : (A → α) → ℝ) (g : (B → α) → ℝ),
      Monotone f → Monotone g → Measurable f → Measurable g →
      MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ →
      MemLp (fun ω ↦ g (fun j ↦ X j ω)) 2 μ →
      cov[fun ω ↦ f (fun i ↦ X i ω), fun ω ↦ g (fun j ↦ X j ω); μ] ≤ 0

/-- Equivalence unfolding `IsNegAssociated`. -/
theorem isNegAssociated_iff {Ω ι α : Type*} [MeasurableSpace Ω] [Preorder α]
    [MeasurableSpace α] {X : ι → Ω → α} {μ : Measure Ω} :
    IsNegAssociated X μ ↔
      ∀ (A B : Finset ι), Disjoint A B →
        ∀ (f : (A → α) → ℝ) (g : (B → α) → ℝ),
          Monotone f → Monotone g → Measurable f → Measurable g →
          MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ →
          MemLp (fun ω ↦ g (fun j ↦ X j ω)) 2 μ →
          cov[fun ω ↦ f (fun i ↦ X i ω), fun ω ↦ g (fun j ↦ X j ω); μ] ≤ 0 := Iff.rfl

/-- Closure of `IsNegAssociated` under almost-everywhere equality of each coordinate. -/
theorem IsNegAssociated.congr {Ω ι α : Type*} [MeasurableSpace Ω] [Preorder α]
    [MeasurableSpace α] {X Y : ι → Ω → α} {μ : Measure Ω}
    (hX : IsNegAssociated X μ) (hXY : ∀ i, X i =ᵐ[μ] Y i) : IsNegAssociated Y μ := by
  intro A B hAB f g hf hg hmf hmg hY1 hY2
  have hA : (fun ω ↦ f (fun i : A ↦ X i ω)) =ᵐ[μ] (fun ω ↦ f (fun i : A ↦ Y i ω)) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : A, X i ω = Y i ω := ae_all_iff.mpr fun i ↦ hXY i
    exact hall.mono fun ω hω ↦ congrArg f (funext hω)
  have hB : (fun ω ↦ g (fun j : B ↦ X j ω)) =ᵐ[μ] (fun ω ↦ g (fun j : B ↦ Y j ω)) := by
    have hall : ∀ᵐ ω ∂μ, ∀ j : B, X j ω = Y j ω := ae_all_iff.mpr fun j ↦ hXY j
    exact hall.mono fun ω hω ↦ congrArg g (funext hω)
  have hintA : ∫ ω, f (fun i : A ↦ X i ω) ∂μ = ∫ ω, f (fun i : A ↦ Y i ω) ∂μ :=
    integral_congr_ae hA
  have hintB : ∫ ω, g (fun j : B ↦ X j ω) ∂μ = ∫ ω, g (fun j : B ↦ Y j ω) ∂μ :=
    integral_congr_ae hB
  have hcov_eq : cov[fun ω ↦ f (fun i : A ↦ X i ω), fun ω ↦ g (fun j : B ↦ X j ω); μ] =
      cov[fun ω ↦ f (fun i : A ↦ Y i ω), fun ω ↦ g (fun j : B ↦ Y j ω); μ] := by
    simp only [ProbabilityTheory.covariance, hintA, hintB]
    exact integral_congr_ae
      ((hA.sub Filter.EventuallyEq.rfl).mul (hB.sub Filter.EventuallyEq.rfl))
  rw [← hcov_eq]
  exact hX A B hAB f g hf hg hmf hmg (hY1.ae_eq hA.symm) (hY2.ae_eq hB.symm)

/-- Closure of `IsNegAssociated` under coordinatewise monotone measurable transformations. -/
theorem IsNegAssociated.comp_monotone_coord {Ω ι α β : Type*} [MeasurableSpace Ω]
    [Preorder α] [MeasurableSpace α] [Preorder β] [MeasurableSpace β]
    {X : ι → Ω → α} {μ : Measure Ω} (hX : IsNegAssociated X μ)
    (φ : ι → α → β) (hφ_mono : ∀ i, Monotone (φ i)) (hφ_meas : ∀ i, Measurable (φ i)) :
    IsNegAssociated (fun i ω ↦ φ i (X i ω)) μ := by
  intro A B hAB f g hf hg hmf hmg h1 h2
  let f' : (A → α) → ℝ := fun x ↦ f (fun i ↦ φ i (x i))
  let g' : (B → α) → ℝ := fun y ↦ g (fun j ↦ φ j (y j))
  have hf'_mono : Monotone f' := fun x y hxy ↦ hf fun i ↦ hφ_mono i (hxy i)
  have hg'_mono : Monotone g' := fun x y hxy ↦ hg fun j ↦ hφ_mono j (hxy j)
  have hf'_meas : Measurable f' :=
    hmf.comp (measurable_pi_iff.mpr fun i ↦ (hφ_meas i).comp (measurable_pi_apply i))
  have hg'_meas : Measurable g' :=
    hmg.comp (measurable_pi_iff.mpr fun j ↦ (hφ_meas j).comp (measurable_pi_apply j))
  exact hX A B hAB f' g' hf'_mono hg'_mono hf'_meas hg'_meas h1 h2

/-- Closure of `IsNegAssociated` for real random variables under multiplication by nonnegative
weights. -/
theorem IsNegAssociated.const_mul_of_nonneg {Ω ι : Type*} [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {μ : Measure Ω} (hX : IsNegAssociated X μ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : IsNegAssociated (fun i ω ↦ w i * X i ω) μ :=
  hX.comp_monotone_coord (fun i x ↦ w i * x)
    (fun i _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (hw i))
    (fun _ ↦ measurable_const.mul measurable_id)

/-- Closure of `IsNegAssociated` under monotone measurable aggregation on pairwise-disjoint
coordinate blocks. -/
theorem IsNegAssociated.comp_disjoint_monotone {Ω ι κ α β : Type*} [MeasurableSpace Ω]
    [Preorder α] [MeasurableSpace α] [Preorder β] [MeasurableSpace β]
    {X : ι → Ω → α} {μ : Measure Ω} (hX : IsNegAssociated X μ)
    {S : κ → Finset ι} (hS : Pairwise (Disjoint on S))
    (blockFn : ∀ k, (S k → α) → β)
    (hmono : ∀ k, Monotone (blockFn k)) (hmeas : ∀ k, Measurable (blockFn k)) :
    IsNegAssociated (fun k ω ↦ blockFn k (fun i ↦ X i ω)) μ := by
  classical
  intro A B hAB f g hf hg hmf hmg h1 h2
  let A' : Finset ι := A.biUnion S
  let B' : Finset ι := B.biUnion S
  have hA'B' : Disjoint A' B' := by
    rw [Finset.disjoint_biUnion_left]
    intro a ha
    rw [Finset.disjoint_biUnion_right]
    intro b hb
    exact hS (fun hab ↦ Finset.disjoint_left.mp hAB ha (hab ▸ hb))
  let liftA : (A' → α) → (A → β) := fun x k ↦
    blockFn k (fun i ↦ x ⟨i.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, i.2⟩⟩)
  let liftB : (B' → α) → (B → β) := fun y k ↦
    blockFn k (fun j ↦ y ⟨j.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, j.2⟩⟩)
  have hliftA_mono : Monotone liftA := fun x y hxy k ↦ hmono k fun i ↦ hxy _
  have hliftB_mono : Monotone liftB := fun x y hxy k ↦ hmono k fun j ↦ hxy _
  have hliftA_meas : Measurable liftA :=
    measurable_pi_iff.mpr fun k ↦
      (hmeas k).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  have hliftB_meas : Measurable liftB :=
    measurable_pi_iff.mpr fun k ↦
      (hmeas k).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  exact hX A' B' hA'B' (f ∘ liftA) (g ∘ liftB)
    (hf.comp hliftA_mono) (hg.comp hliftB_mono)
    (hmf.comp hliftA_meas) (hmg.comp hliftB_meas) h1 h2

private lemma variance_add_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    Var[fun ω ↦ Y ω + Z ω; μ] = Var[Y; μ] + Var[Z; μ] + 2 * cov[Y, Z; μ] := by
  have hYZ : MemLp (fun ω ↦ Y ω + Z ω) 2 μ := hY.add hZ
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    (hY.integrable_mul hY).congr (Filter.Eventually.of_forall fun ω ↦ (sq (Y ω)).symm)
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    (hZ.integrable_mul hZ).congr (Filter.Eventually.of_forall fun ω ↦ (sq (Z ω)).symm)
  have hYZ1 : Integrable (fun ω ↦ Y ω * Z ω) μ := hY.integrable_mul hZ
  have h2YZ1 : Integrable (fun ω ↦ 2 * (Y ω * Z ω)) μ := hYZ1.const_mul 2
  have hZ2_add : Integrable (fun ω ↦ Z ω ^ 2 + 2 * (Y ω * Z ω)) μ := hZ2.add h2YZ1
  rw [variance_eq_sub hYZ, variance_eq_sub hY, variance_eq_sub hZ, covariance_eq_sub hY hZ]
  simp only [Pi.pow_apply, Pi.mul_apply]
  have hsq : (fun ω ↦ (Y ω + Z ω) ^ 2) = fun ω ↦ Y ω ^ 2 + (Z ω ^ 2 + 2 * (Y ω * Z ω)) := by
    ext ω; ring
  rw [hsq, integral_add hY2 hZ2_add, integral_add hZ2 h2YZ1, integral_const_mul,
    integral_add hY1 hZ1]
  ring

/-- **Variance Subadditivity for Negatively Associated Random Variables**: if `X : ι → Ω → ℝ` is
negatively associated under a probability measure `μ` and `X i ∈ L²(μ)` for all `i ∈ s`, then
`Var[∑ i ∈ s, X i; μ] ≤ ∑ i ∈ s, Var[X i; μ]`. -/
theorem IsNegAssociated.variance_finsetSum_le_sum_variance {Ω ι : Type*} [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsNegAssociated X μ) {s : Finset ι} (hmem : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, X i ω; μ] ≤ ∑ i ∈ s, Var[X i; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Var[(0 : Ω → ℝ); μ] ≤ 0
    rw [variance_zero]
  | @insert j t hjt ih =>
    have hj : MemLp (X j) 2 μ := hmem j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, MemLp (X i) 2 μ := fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi)
    have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ t, X i ω) 2 μ := by
      clear ih hmem hX hj hjt
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (MemLp.zero : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 μ)
      | @insert a u hau ihu =>
        have ha : MemLp (X a) 2 μ := ht a (Finset.mem_insert_self a u)
        have hu : ∀ i ∈ u, MemLp (X i) 2 μ := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        have heq : (fun ω ↦ ∑ i ∈ insert a u, X i ω) = fun ω ↦ X a ω + ∑ i ∈ u, X i ω := by
          ext ω; exact Finset.sum_insert hau
        rw [heq]; exact ha.add (ihu hu)
    have hstep_eq : (fun ω ↦ ∑ i ∈ insert j t, X i ω) =
        fun ω ↦ X j ω + ∑ i ∈ t, X i ω := by
      ext ω; exact Finset.sum_insert hjt
    rw [hstep_eq, variance_add_eq hj hsum_mem, Finset.sum_insert hjt]
    have hdisj : Disjoint ({j} : Finset ι) t := Finset.disjoint_singleton_left.mpr hjt
    let f : (({j} : Finset ι) → ℝ) → ℝ := fun x ↦ x ⟨j, Finset.mem_singleton_self j⟩
    let g : (t → ℝ) → ℝ := fun y ↦ ∑ i : t, y i
    have hf_mono : Monotone f := fun _ _ hxy ↦ hxy _
    have hg_mono : Monotone g := fun _ _ hxy ↦ Finset.sum_le_sum fun i _ ↦ hxy i
    have hf_meas : Measurable f := measurable_pi_apply _
    have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hfg_eq : (fun ω ↦ g (fun i : t ↦ X i ω)) = fun ω ↦ ∑ i ∈ t, X i ω := by
      ext ω; exact Finset.sum_attach t (fun i ↦ X i ω)
    have hcov : cov[X j, fun ω ↦ ∑ i ∈ t, X i ω; μ] ≤ 0 := by
      rw [← hfg_eq]
      exact hX {j} t hdisj f g hf_mono hg_mono hf_meas hg_meas hj (hfg_eq.symm ▸ hsum_mem)
    linarith [ih ht]

end NegAssociated

/-! ### Branch coupling helpers and Dubhashi–Ranjan negative association -/

section DubhashiRanjan

private def pullSetPos {m : ℕ} (high : Bool) (A : Finset (Fin (m + 2))) : Finset (Fin (m + 1)) :=
  (if (if high then (1 : Fin (m + 2)) ∈ A else (0 : Fin (m + 2)) ∈ A) then {0} else ∅) ∪
    (Finset.univ.filter fun k : Fin m ↦ k.succ.succ ∈ A).map ⟨Fin.succ, Fin.succ_injective _⟩

private def pullSetNeg {m : ℕ} (high : Bool) (A : Finset (Fin (m + 2))) : Finset (Fin (m + 1)) :=
  (if (if high then (0 : Fin (m + 2)) ∈ A else (1 : Fin (m + 2)) ∈ A) then {0} else ∅) ∪
    (Finset.univ.filter fun k : Fin m ↦ k.succ.succ ∈ A).map ⟨Fin.succ, Fin.succ_injective _⟩

private lemma zero_mem_pullSetPos {m : ℕ} (high : Bool) (A : Finset (Fin (m + 2))) :
    (0 : Fin (m + 1)) ∈ pullSetPos high A ↔
      (if high then (1 : Fin (m + 2)) ∈ A else (0 : Fin (m + 2)) ∈ A) := by
  by_cases h : if high then (1 : Fin (m + 2)) ∈ A else (0 : Fin (m + 2)) ∈ A <;>
    simp [pullSetPos, h]

private lemma succ_mem_pullSetPos {m : ℕ} (high : Bool) (A : Finset (Fin (m + 2))) (k : Fin m) :
    k.succ ∈ pullSetPos high A ↔ k.succ.succ ∈ A := by
  have h0 : k.succ ∉ (if (if high then (1 : Fin (m + 2)) ∈ A else (0 : Fin (m + 2)) ∈ A)
      then ({0} : Finset (Fin (m + 1))) else ∅) := by
    split_ifs <;> simp [Fin.succ_ne_zero]
  simp [pullSetPos, h0]

private lemma zero_mem_pullSetNeg {m : ℕ} (high : Bool) (A : Finset (Fin (m + 2))) :
    (0 : Fin (m + 1)) ∈ pullSetNeg high A ↔
      (if high then (0 : Fin (m + 2)) ∈ A else (1 : Fin (m + 2)) ∈ A) := by
  by_cases h : if high then (0 : Fin (m + 2)) ∈ A else (1 : Fin (m + 2)) ∈ A <;>
    simp [pullSetNeg, h]

private lemma succ_mem_pullSetNeg {m : ℕ} (high : Bool) (A : Finset (Fin (m + 2))) (k : Fin m) :
    k.succ ∈ pullSetNeg high A ↔ k.succ.succ ∈ A := by
  have h0 : k.succ ∉ (if (if high then (0 : Fin (m + 2)) ∈ A else (1 : Fin (m + 2)) ∈ A)
      then ({0} : Finset (Fin (m + 1))) else ∅) := by
    split_ifs <;> simp [Fin.succ_ne_zero]
  simp [pullSetNeg, h0]

private lemma mono_comp_seeSawLiftPos {m : ℕ} (high : Bool) {A : Finset (Fin (m + 2))}
    {f : (Fin (m + 2) → Bool) → ℝ}
    (hf : ∀ ⦃x y : Fin (m + 2) → Bool⦄, (∀ i ∈ A, x i ≤ y i) → f x ≤ f y) :
    ∀ ⦃z₁ z₂ : Fin (m + 1) → Bool⦄,
      (∀ j ∈ pullSetPos high A, z₁ j ≤ z₂ j) →
        f (seeSawLiftPos high z₁) ≤ f (seeSawLiftPos high z₂) := by
  intro z₁ z₂ hz
  refine hf (Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k hk ↦ ?_) j))
  · intro h0
    cases high
    · simpa using hz 0 ((zero_mem_pullSetPos false A).mpr h0)
    · simp
  · intro h1
    change seeSawLiftPos high z₁ 1 ≤ seeSawLiftPos high z₂ 1
    cases high
    · simp
    · simpa using hz 0 ((zero_mem_pullSetPos true A).mpr h1)
  · simpa using hz k.succ ((succ_mem_pullSetPos high A k).mpr hk)

private lemma mono_comp_seeSawLiftNeg {m : ℕ} (high : Bool) {A : Finset (Fin (m + 2))}
    {f : (Fin (m + 2) → Bool) → ℝ}
    (hf : ∀ ⦃x y : Fin (m + 2) → Bool⦄, (∀ i ∈ A, x i ≤ y i) → f x ≤ f y) :
    ∀ ⦃z₁ z₂ : Fin (m + 1) → Bool⦄,
      (∀ j ∈ pullSetNeg high A, z₁ j ≤ z₂ j) →
        f (seeSawLiftNeg high z₁) ≤ f (seeSawLiftNeg high z₂) := by
  intro z₁ z₂ hz
  refine hf (Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k hk ↦ ?_) j))
  · intro h0
    cases high
    · simp
    · simpa using hz 0 ((zero_mem_pullSetNeg true A).mpr h0)
  · intro h1
    change seeSawLiftNeg high z₁ 1 ≤ seeSawLiftNeg high z₂ 1
    cases high
    · simpa using hz 0 ((zero_mem_pullSetNeg false A).mpr h1)
    · simp
  · simpa using hz k.succ ((succ_mem_pullSetNeg high A k).mpr hk)

private lemma disjoint_pullSetPos {m : ℕ} (high : Bool) {A B : Finset (Fin (m + 2))}
    (hAB : Disjoint A B) :
    Disjoint (pullSetPos high A) (pullSetPos high B) := by
  refine Finset.disjoint_left.mpr (Fin.cases ?_ fun k hkA hkB ↦ ?_)
  · rw [zero_mem_pullSetPos, zero_mem_pullSetPos]
    cases high <;> exact fun hA hB ↦ Finset.disjoint_left.mp hAB hA hB
  · rw [succ_mem_pullSetPos] at hkA hkB
    exact Finset.disjoint_left.mp hAB hkA hkB

private lemma disjoint_pullSetNeg {m : ℕ} (high : Bool) {A B : Finset (Fin (m + 2))}
    (hAB : Disjoint A B) :
    Disjoint (pullSetNeg high A) (pullSetNeg high B) := by
  refine Finset.disjoint_left.mpr (Fin.cases ?_ fun k hkA hkB ↦ ?_)
  · rw [zero_mem_pullSetNeg, zero_mem_pullSetNeg]
    cases high <;> exact fun hA hB ↦ Finset.disjoint_left.mp hAB hA hB
  · rw [succ_mem_pullSetNeg] at hkA hkB
    exact Finset.disjoint_left.mp hAB hkA hkB

private lemma integral_liftNeg_le_liftPos_of_one_notMem {m : ℕ} (high : Bool)
    (μ : Measure (Fin (m + 1) → Bool)) [IsFiniteMeasure μ] {S : Finset (Fin (m + 2))}
    (h1 : (1 : Fin (m + 2)) ∉ S) {h : (Fin (m + 2) → Bool) → ℝ}
    (hh : ∀ ⦃x y : Fin (m + 2) → Bool⦄, (∀ i ∈ S, x i ≤ y i) → h x ≤ h y) :
    (∫ z, h (seeSawLiftNeg high z) ∂μ) ≤ ∫ z, h (seeSawLiftPos high z) ∂μ := by
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ hh ?_
  refine Fin.cases (fun _ ↦ seeSawLiftNeg_zero_le_seeSawLiftPos_zero high z)
    (fun j ↦ Fin.cases (fun hmem ↦ absurd hmem h1) (fun _ _ ↦ by simp) j)

private lemma integral_liftPos_le_liftNeg_of_zero_notMem {m : ℕ} (high : Bool)
    (μ : Measure (Fin (m + 1) → Bool)) [IsFiniteMeasure μ] {S : Finset (Fin (m + 2))}
    (h0 : (0 : Fin (m + 2)) ∉ S) {h : (Fin (m + 2) → Bool) → ℝ}
    (hh : ∀ ⦃x y : Fin (m + 2) → Bool⦄, (∀ i ∈ S, x i ≤ y i) → h x ≤ h y) :
    (∫ z, h (seeSawLiftPos high z) ∂μ) ≤ ∫ z, h (seeSawLiftNeg high z) ∂μ := by
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ hh ?_
  refine Fin.cases (fun hmem ↦ absurd hmem h0)
    (fun j ↦ Fin.cases (fun _ ↦ seeSawLiftPos_one_le_seeSawLiftNeg_one high z)
      (fun _ _ ↦ by simp) j)

/-- **Dubhashi–Ranjan negative association of `levelSetRoundPMF`**: for any disjoint subsets
`A, B : Finset (Fin m)` and any functions `f, g : (Fin m → Bool) → ℝ` coordinatewise nondecreasing
on `A` and `B` respectively (`(∀ i ∈ A, x i ≤ y i) → f x ≤ f y` and
`(∀ j ∈ B, x j ≤ y j) → g x ≤ g y`),
`∫ b, f b * g b ∂(levelSetRoundPMF p hp).toMeasure ≤
  (∫ b, f b ∂(levelSetRoundPMF p hp).toMeasure) * (∫ b, g b ∂(levelSetRoundPMF p hp).toMeasure)`. -/
theorem integral_mul_levelSetRoundPMF_le :
    ∀ {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
      {A B : Finset (Fin m)} (_hAB : Disjoint A B)
      {f g : (Fin m → Bool) → ℝ}
      (_hf : ∀ ⦃x y : Fin m → Bool⦄, (∀ i ∈ A, x i ≤ y i) → f x ≤ f y)
      (_hg : ∀ ⦃x y : Fin m → Bool⦄, (∀ j ∈ B, x j ≤ y j) → g x ≤ g y),
      (∫ b, f b * g b ∂(levelSetRoundPMF p hp).toMeasure) ≤
        (∫ b, f b ∂(levelSetRoundPMF p hp).toMeasure) *
          (∫ b, g b ∂(levelSetRoundPMF p hp).toMeasure)
  | 0, p, hp, _, _, _, _, _, _, _ => by
      simp [PMF.toMeasure_pure]
  | 1, p, hp, A, B, hAB, f, g, hf, hg => by
      rw [integral_levelSetRoundPMF_one, integral_levelSetRoundPMF_one,
        integral_levelSetRoundPMF_one]
      by_cases h0A : (0 : Fin 1) ∈ A
      · have h0B : (0 : Fin 1) ∉ B := Finset.disjoint_left.mp hAB h0A
        have hg_eq : g (fun _ ↦ true) = g (fun _ ↦ false) :=
          le_antisymm (hg fun i hi ↦ absurd (Fin.eq_zero i ▸ hi) h0B)
            (hg fun i hi ↦ absurd (Fin.eq_zero i ▸ hi) h0B)
        rw [hg_eq]
        exact le_of_eq (by ring)
      · have hf_eq : f (fun _ ↦ true) = f (fun _ ↦ false) :=
          le_antisymm (hf fun i hi ↦ absurd (Fin.eq_zero i ▸ hi) h0A)
            (hf fun i hi ↦ absurd (Fin.eq_zero i ▸ hi) h0A)
        rw [hf_eq]
        exact le_of_eq (by ring)
  | m + 2, p, hp, A, B, hAB, f, g, hf, hg => by
      rw [integral_levelSetRoundPMF_succ_succ, integral_levelSetRoundPMF_succ_succ,
        integral_levelSetRoundPMF_succ_succ]
      set α := seeSawWeight (p 0) (p 1)
      have hα : α ∈ Set.Icc 0 1 := seeSawWeight_mem_Icc (hp 0) (hp 1)
      set high := decide (1 < p 0 + p 1)
      set μ' := (levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure
      set Mpos := ∫ z, f (seeSawLiftPos high z) ∂μ'
      set Mneg := ∫ z, f (seeSawLiftNeg high z) ∂μ'
      set Npos := ∫ z, g (seeSawLiftPos high z) ∂μ'
      set Nneg := ∫ z, g (seeSawLiftNeg high z) ∂μ'
      have ih_pos : (∫ z, f (seeSawLiftPos high z) * g (seeSawLiftPos high z) ∂μ') ≤
          Mpos * Npos :=
        integral_mul_levelSetRoundPMF_le (seeSawVec p) (seeSawVec_mem_Icc hp)
          (disjoint_pullSetPos high hAB) (mono_comp_seeSawLiftPos high hf)
          (mono_comp_seeSawLiftPos high hg)
      have ih_neg : (∫ z, f (seeSawLiftNeg high z) * g (seeSawLiftNeg high z) ∂μ') ≤
          Mneg * Nneg :=
        integral_mul_levelSetRoundPMF_le (seeSawVec p) (seeSawVec_mem_Icc hp)
          (disjoint_pullSetNeg high hAB) (mono_comp_seeSawLiftNeg high hf)
          (mono_comp_seeSawLiftNeg high hg)
      have hcross : (Mpos - Mneg) * (Npos - Nneg) ≤ 0 := by
        by_cases h0A : (0 : Fin (m + 2)) ∈ A
        · have h0B : (0 : Fin (m + 2)) ∉ B := Finset.disjoint_left.mp hAB h0A
          have hN : Npos ≤ Nneg := integral_liftPos_le_liftNeg_of_zero_notMem high μ' h0B hg
          by_cases h1A : (1 : Fin (m + 2)) ∈ A
          · have h1B : (1 : Fin (m + 2)) ∉ B := Finset.disjoint_left.mp hAB h1A
            have hN' : Nneg ≤ Npos := integral_liftNeg_le_liftPos_of_one_notMem high μ' h1B hg
            have : Npos - Nneg = 0 := by linarith
            rw [this, mul_zero]
          · have hM : Mneg ≤ Mpos := integral_liftNeg_le_liftPos_of_one_notMem high μ' h1A hf
            exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hM) (sub_nonpos.mpr hN)
        · have hM : Mpos ≤ Mneg := integral_liftPos_le_liftNeg_of_zero_notMem high μ' h0A hf
          by_cases h1A : (1 : Fin (m + 2)) ∈ A
          · have h1B : (1 : Fin (m + 2)) ∉ B := Finset.disjoint_left.mp hAB h1A
            have hN : Nneg ≤ Npos := integral_liftNeg_le_liftPos_of_one_notMem high μ' h1B hg
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM) (sub_nonneg.mpr hN)
          · have hM' : Mneg ≤ Mpos := integral_liftNeg_le_liftPos_of_one_notMem high μ' h1A hf
            have : Mpos - Mneg = 0 := by linarith
            rw [this, zero_mul]
      have hstep1 : α * (∫ z, f (seeSawLiftPos high z) * g (seeSawLiftPos high z) ∂μ') +
          (1 - α) * (∫ z, f (seeSawLiftNeg high z) * g (seeSawLiftNeg high z) ∂μ') ≤
          α * (Mpos * Npos) + (1 - α) * (Mneg * Nneg) :=
        add_le_add (mul_le_mul_of_nonneg_left ih_pos hα.1)
          (mul_le_mul_of_nonneg_left ih_neg (sub_nonneg.mpr hα.2))
      have halg : (α * Mpos + (1 - α) * Mneg) * (α * Npos + (1 - α) * Nneg) -
          (α * (Mpos * Npos) + (1 - α) * (Mneg * Nneg)) =
          -(α * (1 - α) * ((Mpos - Mneg) * (Npos - Nneg))) := by
        ring
      have hprod_le : α * (1 - α) * ((Mpos - Mneg) * (Npos - Nneg)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.1 (sub_nonneg.mpr hα.2)) hcross
      linarith

/-- Antitone counterpart of `integral_mul_levelSetRoundPMF_le`: if `f` and `g` are coordinatewise
nonincreasing on disjoint `A, B : Finset (Fin m)`, then `∫ f * g ≤ (∫ f) * (∫ g)`. -/
theorem integral_mul_levelSetRoundPMF_le_of_antitone {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {A B : Finset (Fin m)} (hAB : Disjoint A B)
    {f g : (Fin m → Bool) → ℝ}
    (hf : ∀ ⦃x y : Fin m → Bool⦄, (∀ i ∈ A, x i ≤ y i) → f y ≤ f x)
    (hg : ∀ ⦃x y : Fin m → Bool⦄, (∀ j ∈ B, x j ≤ y j) → g y ≤ g x) :
    (∫ b, f b * g b ∂(levelSetRoundPMF p hp).toMeasure) ≤
      (∫ b, f b ∂(levelSetRoundPMF p hp).toMeasure) *
        (∫ b, g b ∂(levelSetRoundPMF p hp).toMeasure) := by
  have h := integral_mul_levelSetRoundPMF_le p hp hAB
    (f := fun b ↦ -f b) (g := fun b ↦ -g b)
    (fun _ _ hxy ↦ neg_le_neg (hf hxy)) (fun _ _ hxy ↦ neg_le_neg (hg hxy))
  simpa [integral_neg] using h

/-- Covariance form of Dubhashi–Ranjan negative association for disjoint coordinate-monotone
functions under `(levelSetRoundPMF p hp).toMeasure`. -/
theorem covariance_levelSetRoundPMF_nonpos {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {A B : Finset (Fin m)} (hAB : Disjoint A B)
    {f g : (Fin m → Bool) → ℝ}
    (hf : ∀ ⦃x y : Fin m → Bool⦄, (∀ i ∈ A, x i ≤ y i) → f x ≤ f y)
    (hg : ∀ ⦃x y : Fin m → Bool⦄, (∀ j ∈ B, x j ≤ y j) → g x ≤ g y) :
    cov[f, g; (levelSetRoundPMF p hp).toMeasure] ≤ 0 := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply]
  linarith [integral_mul_levelSetRoundPMF_le p hp hAB hf hg]

/-- **Joag-Dev–Proschan negative association of Boolean coordinates**: the coordinate family
`(i, b) ↦ b i` on `Fin m → Bool` is negatively associated (`IsNegAssociated`) under
`(levelSetRoundPMF p hp).toMeasure`. -/
theorem isNegAssociated_eval_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    IsNegAssociated (fun (i : Fin m) (b : Fin m → Bool) ↦ b i)
      (levelSetRoundPMF p hp).toMeasure := by
  rw [isNegAssociated_iff]
  intro A B hAB f g hf hg _ _ _ _
  exact covariance_levelSetRoundPMF_nonpos p hp hAB
    (fun _ _ hxy ↦ hf fun i ↦ hxy i.1 i.2)
    (fun _ _ hxy ↦ hg fun j ↦ hxy j.1 j.2)

/-- **Joag-Dev–Proschan negative association of `{0, 1}` indicators**: the real indicator family
`(i, b) ↦ if b i then (1 : ℝ) else 0` is negatively associated under
`(levelSetRoundPMF p hp).toMeasure`. -/
theorem isNegAssociated_ite_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    IsNegAssociated (fun (i : Fin m) (b : Fin m → Bool) ↦ if b i then (1 : ℝ) else 0)
      (levelSetRoundPMF p hp).toMeasure := by
  refine (isNegAssociated_eval_levelSetRoundPMF p hp).comp_monotone_coord
    (fun _ x ↦ if x then (1 : ℝ) else 0) (fun _ x y hxy ↦ ?_) (fun _ ↦ Measurable.of_discrete)
  cases x <;> cases y
  · exact le_rfl
  · exact zero_le_one
  · exact absurd hxy (by decide)
  · exact le_rfl

/-- **Weighted variance subadditivity under `levelSetRoundPMF`**: for nonnegative weights
`w : Fin m → ℝ`,
`Var[∑ i, w i * (if b i then 1 else 0); (levelSetRoundPMF p hp).toMeasure] ≤
  ∑ i, w i ^ 2 * p i * (1 - p i)`. -/
theorem variance_sum_mul_ite_levelSetRoundPMF_le {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Var[fun b : Fin m → Bool ↦ ∑ i, w i * if b i then (1 : ℝ) else 0;
        (levelSetRoundPMF p hp).toMeasure] ≤
      ∑ i, w i ^ 2 * p i * (1 - p i) := by
  have hNA := (isNegAssociated_ite_levelSetRoundPMF p hp).const_mul_of_nonneg hw
  refine (hNA.variance_finsetSum_le_sum_variance (s := Finset.univ)
    (fun _ _ ↦ MemLp.of_discrete)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set μ := (levelSetRoundPMF p hp).toMeasure
  rw [variance_const_mul (w i) _, variance_eq_sub MemLp.of_discrete]
  simp only [Pi.pow_apply]
  have hsq : ∀ b : Fin m → Bool,
      (if b i then (1 : ℝ) else 0) ^ 2 = if b i then (1 : ℝ) else 0 := fun b ↦ by
    cases b i <;> simp
  simp_rw [hsq]
  rw [integral_ite_levelSetRoundPMF]
  ring

end DubhashiRanjan

/-! ### Set-coverage element indicators -/

section SetCoverage

/-- **Set-coverage element indicator**: `covIndicator S b` equals `1` if at least one index
`i ∈ S` satisfies `b i = true`, and `0` otherwise. -/
@[expose] def covIndicator {m : ℕ} (S : Finset (Fin m)) (b : Fin m → Bool) : ℝ :=
  if ∃ i ∈ S, b i = true then 1 else 0

/-- The empty set has zero coverage indicator. -/
@[simp, grind =]
theorem covIndicator_empty {m : ℕ} (b : Fin m → Bool) :
    covIndicator ∅ b = 0 := by
  simp [covIndicator]

/-- Coverage indicator of a singleton `{i}` equals `1` if `b i = true` and `0` otherwise. -/
@[simp, grind =]
theorem covIndicator_singleton {m : ℕ} (i : Fin m) (b : Fin m → Bool) :
    covIndicator {i} b = if b i then 1 else 0 := by
  simp [covIndicator]

/-- `covIndicator S b = 1` whenever at least one index in `S` is `true`. -/
theorem covIndicator_eq_one_of_exists {m : ℕ} {S : Finset (Fin m)} {b : Fin m → Bool}
    (h : ∃ i ∈ S, b i = true) : covIndicator S b = 1 := by
  simp [covIndicator, h]

/-- `covIndicator S b = 0` whenever every index in `S` is `false`. -/
theorem covIndicator_eq_zero_of_forall {m : ℕ} {S : Finset (Fin m)} {b : Fin m → Bool}
    (h : ∀ i ∈ S, b i = false) : covIndicator S b = 0 := by
  rw [covIndicator]
  split_ifs with hex
  · rcases hex with ⟨i, hi, hbi⟩; rw [h i hi] at hbi; cases hbi
  · rfl

/-- Pointwise union bound for `covIndicator`: `covIndicator S b ≤ ∑ i ∈ S, if b i then 1 else 0`. -/
theorem covIndicator_le_sum_ite {m : ℕ} (S : Finset (Fin m)) (b : Fin m → Bool) :
    covIndicator S b ≤ ∑ i ∈ S, if b i then (1 : ℝ) else 0 := by
  rw [covIndicator]
  split_ifs with hex
  · rcases hex with ⟨j, hjS, hbj⟩
    have hnn : ∀ i ∈ S, 0 ≤ if b i then (1 : ℝ) else 0 := fun i _ ↦ by
      cases b i <;> norm_num
    exact (show (1 : ℝ) = if b j then 1 else 0 by simp [hbj]).trans_le
      (Finset.single_le_sum hnn hjS)
  · exact Finset.sum_nonneg fun i _ ↦ by cases b i <;> norm_num

/-- Every value of `covIndicator S b` lies in `[0, 1]`. -/
theorem covIndicator_mem_Icc {m : ℕ} (S : Finset (Fin m)) (b : Fin m → Bool) :
    covIndicator S b ∈ Set.Icc 0 1 := by
  rw [covIndicator]
  split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- `covIndicator S` is coordinatewise nondecreasing on `S`. -/
theorem covIndicator_mono_on {m : ℕ} (S : Finset (Fin m)) {x y : Fin m → Bool}
    (hxy : ∀ i ∈ S, x i ≤ y i) :
    covIndicator S x ≤ covIndicator S y := by
  rw [covIndicator, covIndicator]
  split_ifs with hx hy
  · exact le_rfl
  · rcases hx with ⟨i, hi, hxi⟩
    have hyi : y i = true := by
      have hle := hxy i hi
      cases hy : y i
      · rw [hxi, hy] at hle; exact absurd hle (by decide)
      · rfl
    exact absurd ⟨i, hi, hyi⟩ hy
  · exact zero_le_one
  · exact le_rfl

/-- **Exact-product coverage expectation lower bound**: for every `S : Finset (Fin m)`,
`1 - ∏ i ∈ S, (1 - p i) ≤ ∫ b, covIndicator S b ∂(levelSetRoundPMF p hp).toMeasure`. -/
theorem one_sub_prod_le_integral_covIndicator {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (S : Finset (Fin m)) :
    1 - (∏ i ∈ S, (1 - p i)) ≤
      ∫ b, covIndicator S b ∂(levelSetRoundPMF p hp).toMeasure := by
  set μ := (levelSetRoundPMF p hp).toMeasure
  have hpoint : ∀ b : Fin m → Bool,
      covIndicator S b + (if ∀ i ∈ S, b i = false then (1 : ℝ) else 0) = 1 := fun b ↦ by
    rw [covIndicator]
    by_cases hex : ∃ i ∈ S, b i = true
    · rcases hex with ⟨i, hi, hbi⟩
      have hnall : ¬∀ j ∈ S, b j = false := fun hall ↦ by simp [hall i hi] at hbi
      have hex' : ∃ i ∈ S, b i = true := ⟨i, hi, hbi⟩
      simp [hex', hnall]
    · simp [hex]
  have hsum : (∫ b, covIndicator S b ∂μ) +
      (∫ b, (if ∀ i ∈ S, b i = false then (1 : ℝ) else 0) ∂μ) = 1 := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    simp_rw [hpoint]
    simp [μ]
  have hmiss : (∫ b, (if ∀ i ∈ S, b i = false then (1 : ℝ) else 0) ∂μ) ≤
      ∏ i ∈ S, (1 - p i) := by
    rw [← measureReal_levelSetRoundPMF_eq_integral]
    exact measureReal_forall_false_levelSetRoundPMF_le_prod p hp S
  linarith

/-- **Exponential `(1 - e^{-∑ p})` coverage expectation lower bound**: for every
`S : Finset (Fin m)`,
`1 - exp (-∑ i ∈ S, p i) ≤ ∫ b, covIndicator S b ∂(levelSetRoundPMF p hp).toMeasure`. -/
theorem one_sub_exp_neg_sum_le_integral_covIndicator {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (S : Finset (Fin m)) :
    1 - Real.exp (-∑ i ∈ S, p i) ≤
      ∫ b, covIndicator S b ∂(levelSetRoundPMF p hp).toMeasure := by
  refine (sub_le_sub_left ?_ 1).trans (one_sub_prod_le_integral_covIndicator p hp S)
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hp i).2)
    (fun i _ ↦ by linarith [Real.add_one_le_exp (-p i)])

/-- **Sub-multiplicativity of disjoint set-coverage expectations**: whenever `Disjoint S₁ S₂`,
`∫ b, covIndicator S₁ b * covIndicator S₂ b ∂(levelSetRoundPMF p hp).toMeasure ≤
  (∫ b, covIndicator S₁ b ∂...) * (∫ b, covIndicator S₂ b ∂...)`. -/
theorem integral_covIndicator_mul_le {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {S₁ S₂ : Finset (Fin m)} (hdisj : Disjoint S₁ S₂) :
    (∫ b, covIndicator S₁ b * covIndicator S₂ b ∂(levelSetRoundPMF p hp).toMeasure) ≤
      (∫ b, covIndicator S₁ b ∂(levelSetRoundPMF p hp).toMeasure) *
        (∫ b, covIndicator S₂ b ∂(levelSetRoundPMF p hp).toMeasure) :=
  integral_mul_levelSetRoundPMF_le p hp hdisj
    (fun _ _ hxy ↦ covIndicator_mono_on S₁ hxy)
    (fun _ _ hxy ↦ covIndicator_mono_on S₂ hxy)

/-- **Nonpositive covariance of disjoint set-coverage indicators**: whenever `Disjoint S₁ S₂`,
`cov[covIndicator S₁, covIndicator S₂; (levelSetRoundPMF p hp).toMeasure] ≤ 0`. -/
theorem covariance_covIndicator_nonpos {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {S₁ S₂ : Finset (Fin m)} (hdisj : Disjoint S₁ S₂) :
    cov[covIndicator S₁, covIndicator S₂; (levelSetRoundPMF p hp).toMeasure] ≤ 0 :=
  covariance_levelSetRoundPMF_nonpos p hp hdisj
    (fun _ _ hxy ↦ covIndicator_mono_on S₁ hxy)
    (fun _ _ hxy ↦ covIndicator_mono_on S₂ hxy)

/-- **Block negative association of pairwise-disjoint set-coverage indicators**: for any pairwise
disjoint family `S : κ → Finset (Fin m)`, the coverage indicators `k ↦ covIndicator (S k)` form a
negatively associated family under `(levelSetRoundPMF p hp).toMeasure`. -/
theorem isNegAssociated_covIndicator_of_pairwise_disjoint {m : ℕ} {κ : Type*} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {S : κ → Finset (Fin m)} (hS : Pairwise (Disjoint on S)) :
    IsNegAssociated (fun k (b : Fin m → Bool) ↦ covIndicator (S k) b)
      (levelSetRoundPMF p hp).toMeasure := by
  classical
  let blockFn (k : κ) (x : (i : S k) → Bool) : ℝ :=
    if ∃ i : S k, x i = true then 1 else 0
  have hmono : ∀ k, Monotone (blockFn k) := fun k x y hxy ↦ by
    dsimp [blockFn]
    split_ifs with hx hy
    · exact le_rfl
    · rcases hx with ⟨i, hxi⟩
      have hyi : y i = true := by
        have hle := hxy i
        cases hy : y i
        · rw [hxi, hy] at hle; exact absurd (hle.trans_lt Bool.false_lt_true) (lt_irrefl _)
        · rfl
      exact absurd ⟨i, hyi⟩ hy
    · exact zero_le_one
    · exact le_rfl
  refine ((isNegAssociated_eval_levelSetRoundPMF p hp).comp_disjoint_monotone hS blockFn hmono
    (fun _ ↦ Measurable.of_discrete)).congr fun k ↦ Filter.Eventually.of_forall fun b ↦ ?_
  dsimp [blockFn]
  rw [covIndicator]
  congr 1
  exact propext ⟨fun ⟨i, hbi⟩ ↦ ⟨i.1, i.2, hbi⟩, fun ⟨i, hi, hbi⟩ ↦ ⟨⟨i, hi⟩, hbi⟩⟩

/-- **Strict negative-covariance coverage benchmark**: at `m = 2`, `p = (1/2, 1/2)`, `S₁ = {0}`,
and `S₂ = {1}`, `Disjoint S₁ S₂` holds and
`cov[covIndicator S₁, covIndicator S₂; (levelSetRoundPMF p hp).toMeasure] = -1 / 4 < 0`. -/
theorem exists_strict_neg_covariance_covIndicator :
    ∃ (p : Fin 2 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (S₁ S₂ : Finset (Fin 2)),
      Disjoint S₁ S₂ ∧
      cov[covIndicator S₁, covIndicator S₂; (levelSetRoundPMF p hp).toMeasure] = -1 / 4 ∧
      cov[covIndicator S₁, covIndicator S₂; (levelSetRoundPMF p hp).toMeasure] < 0 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : ∀ i, p i ∈ Set.Icc 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hsum : ∑ i, p i = ((1 : ℕ) : ℝ) := by rw [Fin.sum_univ_two]; norm_num [p]
  let S₁ : Finset (Fin 2) := {0}
  let S₂ : Finset (Fin 2) := {1}
  have hdisj : Disjoint S₁ S₂ := by decide
  set μ := (levelSetRoundPMF p hp).toMeasure
  have hc1 : covIndicator S₁ = fun b : Fin 2 → Bool ↦ if b 0 then (1 : ℝ) else 0 := by
    ext b; simp [covIndicator, S₁]
  have hc2 : covIndicator S₂ = fun b : Fin 2 → Bool ↦ if b 1 then (1 : ℝ) else 0 := by
    ext b; simp [covIndicator, S₂]
  have hmul_eq : (fun b : Fin 2 → Bool ↦ covIndicator S₁ b * covIndicator S₂ b) =
      fun b ↦ if b 0 = true ∧ b 1 = true then (1 : ℝ) else 0 := by
    ext b; rw [hc1, hc2]; cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp [hb0, hb1]
  have hint_prod : ∫ b, covIndicator S₁ b * covIndicator S₂ b ∂μ = 0 := by
    simp_rw [hmul_eq]
    rw [← measureReal_levelSetRoundPMF_eq_integral]
    have hsub : {b : Fin 2 → Bool | b 0 = true ∧ b 1 = true} ⊆
        {b : Fin 2 → Bool | (Finset.univ.filter fun i ↦ b i = true).card = 1}ᶜ := by
      rintro b ⟨hb0, hb1⟩ hcard
      simp only [Set.mem_ofPred_eq] at hcard
      have h2 : (Finset.univ.filter fun i : Fin 2 ↦ b i = true) = Finset.univ := by
        ext i; fin_cases i <;> simp [hb0, hb1]
      rw [h2, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have h0 : μ {b : Fin 2 → Bool | (Finset.univ.filter fun i ↦ b i = true).card = 1}ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]
      exact measure_card_filter_eq_one_of_sum_eq_levelSetRoundPMF hp hsum
    rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
  have hcov : cov[covIndicator S₁, covIndicator S₂; μ] = -1 / 4 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    simp only [Pi.mul_apply]
    rw [hint_prod, hc1, hc2, integral_ite_levelSetRoundPMF, integral_ite_levelSetRoundPMF]
    norm_num [p]
  exact ⟨p, hp, S₁, S₂, hdisj, hcov, by rw [hcov]; norm_num⟩

end SetCoverage

end PaperLib.ProbabilityTheory
