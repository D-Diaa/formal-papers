module

public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
public import PaperLib.Probability.Control.AbsorbingMDP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of MDP Policy Iteration and the Simplex Method

This module formalizes the classical correspondence between positional policies of a finite
absorbing Markov Decision Process and basic feasible dictionaries of its primal occupation-measure
Linear Program ([Puterman1994], [Hansen2012], [FearnleySavani2015]), using the simplex
dictionaries and Bland / Dantzig pivoting rules of `CslibFrontier.Algorithms.Lean.Simplex`.

## Main definitions

* `PaperLib.Optimization.LinearProgramming.NonSink`: non-sink states of a `AbsorbingMDP`.
* `PaperLib.Optimization.LinearProgramming.ActionVar`: state-action variables
  `Σ s : NonSink M, A s`.
* `PaperLib.Optimization.LinearProgramming.mdpMatrix`,
  `PaperLib.Optimization.LinearProgramming.mdpRhs`,
  `PaperLib.Optimization.LinearProgramming.mdpObj`: the primal MDP LP `(J - P)ᵀ x = e`, `x ≥ 0`,
  `max cᵀ x`.
* `PaperLib.Optimization.LinearProgramming.policyDictionary`: the simplex dictionary associated
  with a proper positional policy `π`.

## Main results

* `PaperLib.Optimization.LinearProgramming.policyDictionary_represents`: `policyDictionary M π`
  represents the primal MDP LP.
* `PaperLib.Optimization.LinearProgramming.policyDictionary_feasible`: `policyDictionary M π` is
  strictly feasible (`1 ≤ rhs i` for all basic `i`).
* `PaperLib.Optimization.LinearProgramming.policyDictionary_pivot_eq`: switching an improving
  action `a` at non-sink state `s` is the unique minimum-ratio pivot of `policyDictionary M π`
  and yields `policyDictionary M (Function.update π s a)`.
* `PaperLib.Optimization.LinearProgramming.blandStep_policyDictionary`: Bland's rule on
  `policyDictionary M π` chooses the smallest improving `(s, a)` and pivots to the updated policy.
* `PaperLib.Optimization.LinearProgramming.dantzigStep_policyDictionary`: Dantzig's rule on
  `policyDictionary M π` chooses the `(s, a)` maximizing `appeal π s a - val π s` and pivots to
  the updated policy.

## References

* M. L. Puterman, *Markov Decision Processes*, Wiley, 1994, ISBN 978-0-471-61977-2.
* T. D. Hansen, *Worst-Case Analysis of Strategy Iteration and the Simplex Method*, PhD thesis,
  Aarhus University, 2012.
* J. Fearnley and R. Savani, *The Complexity of the Simplex Method*, STOC 2015, pp. 201–208,
  doi:10.1145/2746539.2746558.
-/

public section

namespace PaperLib.Optimization.LinearProgramming

open Cslib.Algorithms.Lean.Simplex
open Matrix
open PaperLib.Probability.Control

universe u v w

section Uniqueness

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A dictionary is normalized if all entries outside its basic/nonbasic index ranges are zero. -/
def DictionaryNormalized (D : Dictionary ι K) : Prop :=
  (∀ i, i ∉ D.basis → D.rhs i = 0) ∧
    (∀ i j, (i ∉ D.basis ∨ j ∈ D.basis) → D.coeff i j = 0) ∧
    (∀ j, j ∈ D.basis → D.objCoeff j = 0)

omit [Fintype ι] in
theorem dictionaryNormalized_pivot (D : Dictionary ι K) (r s : ι) :
    DictionaryNormalized (D.pivot r s) := by
  refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Dictionary.mem_pivot_basis] at hi
    push Not at hi
    simp only [Dictionary.pivot]
    split_ifs <;> simp_all
  · rcases hij with hi | hj
    · rw [Dictionary.mem_pivot_basis] at hi
      push Not at hi
      simp only [Dictionary.pivot]
      split_ifs <;> simp_all
    · rw [Dictionary.mem_pivot_basis] at hj
      simp only [Dictionary.pivot]
      split_ifs; simp_all
  · rw [Dictionary.mem_pivot_basis] at hj
    simp only [Dictionary.pivot]
    split_ifs; simp_all

/-- Two normalized dictionaries with the same basis representing the same LP are identical. -/
theorem dictionary_eq_of_represents {m : Type*} [Fintype m]
    {D₁ D₂ : Dictionary ι K} {A : Matrix m ι K} {b : m → K} {c : ι → K}
    (hB : D₁.basis = D₂.basis) (h₁ : D₁.Represents A b c) (h₂ : D₂.Represents A b c)
    (hn₁ : DictionaryNormalized D₁) (hn₂ : DictionaryNormalized D₂) : D₁ = D₂ := by
  have heq : D₁.Equivalent D₂ :=
    ⟨fun x ↦ (h₁.isSolution_iff x).trans (h₂.isSolution_iff x).symm,
     fun x hx ↦ (h₁.value_eq x ((h₁.isSolution_iff x).mp hx)).trans
       (h₂.value_eq x ((h₁.isSolution_iff x).mp hx)).symm⟩
  have hsol : D₁.basicSolution = D₂.basicSolution :=
    (D₂.eq_basicSolution_of_isSolution ((heq.isSolution_iff _).mp D₁.isSolution_basicSolution)
      (fun j hj ↦ D₁.basicSolution_of_notMem (hB ▸ hj)))
  have hrhs : D₁.rhs = D₂.rhs := by
    ext i
    by_cases hi : i ∈ D₁.basis
    · have h1 := D₁.basicSolution_of_mem hi
      have h2 := D₂.basicSolution_of_mem (hB ▸ hi)
      rw [hsol] at h1
      exact h1.symm.trans h2
    · rw [hn₁.1 i hi, hn₂.1 i (hB ▸ hi)]
  have hobjConst : D₁.objConst = D₂.objConst := by
    rw [← D₁.value_basicSolution, ← D₂.value_basicSolution, ← hsol]
    exact heq.value_eq _ D₁.isSolution_basicSolution
  have hray_sol : ∀ j, j ∉ D₁.basis → D₂.IsSolution (D₁.basicSolution + (1 : K) • D₁.ray j) :=
    fun j hj ↦ (heq.isSolution_iff _).mp
      (D₁.isSolution_add_smul_ray hj D₁.isSolution_basicSolution 1)
  have hcoeff : D₁.coeff = D₂.coeff := by
    ext i j
    by_cases hij : i ∉ D₁.basis ∨ j ∈ D₁.basis
    · rw [hn₁.2.1 i j hij, hn₂.2.1 i j (hB ▸ hij)]
    · push Not at hij
      obtain ⟨hi, hj⟩ := hij
      have hrow := hray_sol j hj i (hB ▸ hi)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        D₁.basicSolution_of_mem hi, D₁.ray_of_mem hi hj] at hrow
      have hsum : ∑ k ∈ D₂.basisᶜ, D₂.coeff i k * (D₁.basicSolution k + D₁.ray j k) =
          D₂.coeff i j := by
        rw [Finset.sum_eq_single j]
        · rw [D₁.basicSolution_of_notMem hj, D₁.ray_self, zero_add, mul_one]
        · intro k hk hkj
          have hk1 : k ∉ D₁.basis := hB ▸ Finset.mem_compl.mp hk
          rw [D₁.basicSolution_of_notMem hk1, D₁.ray_of_notMem hk1 hkj, add_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_compl.mpr (hB ▸ hj)) hmem
      rw [hsum, ← hrhs] at hrow
      exact add_left_cancel hrow
  have hobjCoeff : D₁.objCoeff = D₂.objCoeff := by
    ext j
    by_cases hj : j ∈ D₁.basis
    · rw [hn₁.2.2 j hj, hn₂.2.2 j (hB ▸ hj)]
    · have hval := heq.value_eq _ (D₁.isSolution_add_smul_ray hj D₁.isSolution_basicSolution 1)
      rw [D₁.value_add_smul_ray hj, D₁.value_basicSolution, one_mul] at hval
      have hval2 : D₂.value (D₁.basicSolution + (1 : K) • D₁.ray j) =
          D₂.objConst + D₂.objCoeff j := by
        rw [Dictionary.value]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [D₁.basicSolution_of_notMem hj, D₁.ray_self]
        · intro k hk hkj
          have hk1 : k ∉ D₁.basis := hB ▸ Finset.mem_compl.mp hk
          simp [D₁.basicSolution_of_notMem hk1, D₁.ray_of_notMem hk1 hkj]
        · intro hmem
          exact absurd (Finset.mem_compl.mpr (hB ▸ hj)) hmem
      rw [hval2, hobjConst] at hval
      exact add_left_cancel hval
  ext
  · rw [hB]
  · rw [hrhs]
  · rw [hcoeff]
  · exact hobjConst
  · rw [hobjCoeff]

end Uniqueness

section MdpLP

variable {S : Type u} {A : S → Type v} {K : Type w}
  [Fintype S] [DecidableEq S] [∀ s, DecidableEq (A s)]
  [Field K] [LinearOrder K]

/-- The subtype of non-sink states of a finite MDP `M`. -/
abbrev NonSink (M : AbsorbingMDP S A K) : Type u := { s : S // s ∉ M.sinks }

/-- The state-action variables `Σ s : NonSink M, A s` of the primal MDP linear program. -/
abbrev ActionVar (M : AbsorbingMDP S A K) : Type (max u v) := Σ s : NonSink M, A s.1

/-- The constraint matrix `(J - P)ᵀ` of the primal occupation-measure LP of `M`. -/
def mdpMatrix (M : AbsorbingMDP S A K) : Matrix (NonSink M) (ActionVar M) K :=
  Matrix.of fun u x ↦ (if u = x.1 then 1 else 0) - M.prob x.1.1 x.2 u.1

/-- The all-ones right-hand side `e` of the primal occupation-measure LP. -/
def mdpRhs (M : AbsorbingMDP S A K) : NonSink M → K := fun _ ↦ 1

/-- The reward objective vector `c` of the primal occupation-measure LP. -/
def mdpObj (M : AbsorbingMDP S A K) : ActionVar M → K := fun x ↦ M.reward x.1.1 x.2

/-- The basis of `ActionVar M` corresponding to positional policy `π`. -/
def policyBasis (M : AbsorbingMDP S A K) (π : AbsorbingMDP.Policy S A) : Finset (ActionVar M) :=
  Finset.univ.image fun s : NonSink M ↦ ⟨s, π s.1⟩

@[simp]
theorem mem_policyBasis_iff {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    {x : ActionVar M} :
    x ∈ policyBasis M π ↔ x.2 = π x.1.1 := by
  simp only [policyBasis, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩; rfl
  · intro h
    refine ⟨x.1, ?_⟩
    cases x
    simp_all

/-- The simplex dictionary corresponding to a proper positional policy `π`. -/
noncomputable def policyDictionary (M : AbsorbingMDP S A K) (π : AbsorbingMDP.Policy S A) :
    Dictionary (ActionVar M) K where
  basis := policyBasis M π
  rhs x :=
    if x.2 = π x.1.1 then ∑ v : NonSink M, (1 - M.transitionMatrix π)⁻¹ v.1 x.1.1 else 0
  coeff x y :=
    if x.2 = π x.1.1 ∧ y.2 ≠ π y.1.1 then
      (∑ w : NonSink M, (1 - M.transitionMatrix π)⁻¹ w.1 x.1.1 * M.prob y.1.1 y.2 w.1) -
        (1 - M.transitionMatrix π)⁻¹ y.1.1 x.1.1
    else 0
  objConst := ∑ s : NonSink M, M.val π s.1
  objCoeff y := if y.2 = π y.1.1 then 0 else M.appeal π y.1.1 y.2 - M.val π y.1.1

@[simp]
theorem policyDictionary_basis (M : AbsorbingMDP S A K) (π : AbsorbingMDP.Policy S A) :
    (policyDictionary M π).basis = policyBasis M π := by
  dsimp only [policyDictionary]

@[simp]
theorem policyDictionary_objConst (M : AbsorbingMDP S A K) (π : AbsorbingMDP.Policy S A) :
    (policyDictionary M π).objConst = ∑ s : NonSink M, M.val π s.1 := by
  dsimp only [policyDictionary]

@[simp]
theorem policyDictionary_rhs_of_notMem {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    {x : ActionVar M} (hx : x ∉ policyBasis M π) :
    (policyDictionary M π).rhs x = 0 := by
  dsimp only [policyDictionary]
  exact ite_eq_right (mt mem_policyBasis_iff.mpr hx)

@[simp]
theorem policyDictionary_objCoeff_of_mem {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    {y : ActionVar M} (hy : y ∈ policyBasis M π) :
    (policyDictionary M π).objCoeff y = 0 := by
  dsimp only [policyDictionary]
  exact ite_eq_left (mem_policyBasis_iff.mp hy)

@[simp]
theorem policyDictionary_objCoeff_of_notMem {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    {y : ActionVar M} (hy : y ∉ policyBasis M π) :
    (policyDictionary M π).objCoeff y = M.appeal π y.1.1 y.2 - M.val π y.1.1 := by
  dsimp only [policyDictionary]
  exact ite_eq_right (mt mem_policyBasis_iff.mpr hy)

theorem policyDictionary_normalized (M : AbsorbingMDP S A K) (π : AbsorbingMDP.Policy S A) :
    DictionaryNormalized (policyDictionary M π) := by
  refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp only [policyDictionary]
    exact ite_eq_right (mt mem_policyBasis_iff.mpr hi)
  · rcases hij with hi | hj
    · have hi' : i.2 ≠ π i.1.1 := mt mem_policyBasis_iff.mpr hi
      simp [policyDictionary, hi']
    · have hj' : j.2 = π j.1.1 := mem_policyBasis_iff.mp hj
      simp [policyDictionary, hj']
  · simp [policyDictionary, mem_policyBasis_iff.mp hj]

section OrderedMdpLP

variable [IsStrictOrderedRing K]

omit [∀ s, DecidableEq (A s)] [IsStrictOrderedRing K] in
/-- Summing a function vanishing on sinks over `NonSink M` equals summing over `S`. -/
private theorem sum_nonSink_eq_sum (M : AbsorbingMDP S A K) (f : S → K)
    (hf : ∀ s ∈ M.sinks, f s = 0) :
    ∑ w : NonSink M, f w.1 = ∑ w : S, f w := by
  have hsub : ∑ w : NonSink M, f w.1 = ∑ w ∈ Finset.univ.filter (· ∉ M.sinks), f w :=
    (Finset.sum_subtype (Finset.univ.filter (· ∉ M.sinks)) (p := (· ∉ M.sinks)) (by simp) f).symm
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
  exact hf w hw

omit [∀ s, DecidableEq (A s)] in
/-- Helper identity: the non-sink block of `(1 - P_π)⁻¹` inverts the non-sink block of `1 - P_π`. -/
private theorem sum_nonSink_one_sub_mul_inv {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    (hπ : M.IsProper π) (u v : NonSink M) :
    ∑ w : NonSink M, (1 - M.transitionMatrix π) u.1 w.1 *
        (1 - M.transitionMatrix π)⁻¹ w.1 v.1 = if u = v then 1 else 0 := by
  have h := congr_fun (congr_fun hπ.mul_inv_one_sub u.1) v.1
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hsub : (if u = v then (1 : K) else 0) = if u.1 = v.1 then 1 else 0 := by
    simp [Subtype.ext_iff]
  rw [hsub, ← h]
  exact sum_nonSink_eq_sum M
    (fun w ↦ (1 - M.transitionMatrix π) u.1 w * (1 - M.transitionMatrix π)⁻¹ w v.1)
    fun w hw ↦ by
      have hne : w ≠ v.1 := fun heq ↦ v.2 (heq ▸ hw)
      rw [hπ.inv_one_sub_sink hw v.1, ite_eq_right hne, mul_zero]

omit [∀ s, DecidableEq (A s)] in
/-- Helper identity: left-inverse on non-sink states. -/
private theorem sum_nonSink_inv_mul_one_sub {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    (hπ : M.IsProper π) (u v : NonSink M) :
    ∑ w : NonSink M, (1 - M.transitionMatrix π)⁻¹ u.1 w.1 *
        (1 - M.transitionMatrix π) w.1 v.1 = if u = v then 1 else 0 := by
  have h := congr_fun (congr_fun hπ.inv_one_sub_mul u.1) v.1
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hsub : (if u = v then (1 : K) else 0) = if u.1 = v.1 then 1 else 0 := by
    simp [Subtype.ext_iff]
  rw [hsub, ← h]
  exact sum_nonSink_eq_sum M
    (fun w ↦ (1 - M.transitionMatrix π)⁻¹ u.1 w * (1 - M.transitionMatrix π) w v.1)
    fun w hw ↦ by
      have hne : w ≠ v.1 := fun heq ↦ v.2 (heq ▸ hw)
      simp only [Matrix.sub_apply, Matrix.one_apply, AbsorbingMDP.transitionMatrix_sink M π hw,
        sub_zero, ite_eq_right hne, mul_zero]

/-- Every basic variable of `policyDictionary M π` has `rhs ≥ 1 > 0`, so `policyDictionary M π`
is strictly feasible. -/
theorem one_le_policyDictionary_rhs {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    (hπ : M.IsProper π) {x : ActionVar M} (hx : x ∈ (policyDictionary M π).basis) :
    1 ≤ (policyDictionary M π).rhs x := by
  have hx' : x.2 = π x.1.1 := mem_policyBasis_iff.mp hx
  simp only [policyDictionary, hx', ↓reduceIte]
  calc (1 : K) ≤ (1 - M.transitionMatrix π)⁻¹ x.1.1 x.1.1 := hπ.one_le_inv_one_sub_diag x.1.1
    _ ≤ ∑ v : NonSink M, (1 - M.transitionMatrix π)⁻¹ v.1 x.1.1 :=
        Finset.single_le_sum (fun v _ ↦ hπ.inv_one_sub_nonneg v.1 x.1.1) (Finset.mem_univ x.1)

theorem policyDictionary_feasible {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    (hπ : M.IsProper π) : (policyDictionary M π).Feasible :=
  fun _ hx ↦ le_trans zero_le_one (one_le_policyDictionary_rhs hπ hx)

section FiniteActions

variable [∀ s, Fintype (A s)]

omit [IsStrictOrderedRing K] in
/-- Splitting a sum over `ActionVar M` into basic (`policyBasis`) and nonbasic variables. -/
private theorem sum_actionVar_split (M : AbsorbingMDP S A K) (π : AbsorbingMDP.Policy S A)
    (f : ActionVar M → K) :
    ∑ x : ActionVar M, f x =
      (∑ s : NonSink M, f ⟨s, π s.1⟩) + ∑ y ∈ (policyBasis M π)ᶜ, f y := by
  rw [← Finset.sum_add_sum_compl (policyBasis M π) f]
  congr 1
  rw [policyBasis, Finset.sum_image]
  intro s _ t _ hst
  exact congr_arg Sigma.fst hst

/-- **`policyDictionary M π` represents the primal MDP linear program** `(J - P)ᵀ x = e`,
`max cᵀ x`. -/
theorem policyDictionary_represents {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    (hπ : M.IsProper π) :
    (policyDictionary M π).Represents (mdpMatrix M) (mdpRhs M) (mdpObj M) := by
  set Q := (1 - M.transitionMatrix π)⁻¹
  constructor
  · intro x
    constructor
    · intro hx
      ext u
      have hrow : ∀ s : NonSink M,
          x ⟨s, π s.1⟩ =
            (∑ v : NonSink M, Q v.1 s.1) +
            ∑ y ∈ (policyBasis M π)ᶜ,
              ((∑ w : NonSink M, Q w.1 s.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 s.1) * x y := by
        intro s
        have hs := hx ⟨s, π s.1⟩ (mem_policyBasis_iff.mpr rfl)
        simp only [policyDictionary, ↓reduceIte] at hs
        dsimp only [Q]
        rw [hs]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' : y.2 ≠ π y.1.1 := mt mem_policyBasis_iff.mpr (Finset.mem_compl.mp hy)
        simp only [hy', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hmul : (mdpMatrix M *ᵥ x) u =
          (∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 * x ⟨s, π s.1⟩) +
          ∑ y ∈ (policyBasis M π)ᶜ, mdpMatrix M u y * x y := by
        change ∑ y : ActionVar M, mdpMatrix M u y * x y = _
        rw [sum_actionVar_split]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [mdpMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
          AbsorbingMDP.transitionMatrix_apply]
        have heq : (u = s) ↔ (s.1 = u.1) := by
          rw [Subtype.ext_iff]; exact eq_comm
        simp [heq]
      rw [hmul]
      simp_rw [hrow]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hterm1 : ∑ s : NonSink M, ∑ v : NonSink M,
          (1 - M.transitionMatrix π) s.1 u.1 * (Q v.1 s.1) = 1 := by
        rw [Finset.sum_comm]
        have hinner : ∀ v : NonSink M,
            ∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 * Q v.1 s.1 =
              if v = u then 1 else 0 := by
          intro v
          simpa [mul_comm] using sum_nonSink_inv_mul_one_sub hπ v u
        simp_rw [hinner]
        simp
      have hterm2 : ∀ y ∈ (policyBasis M π)ᶜ,
          (∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 *
            (((∑ w : NonSink M, Q w.1 s.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 s.1) * x y)) +
          mdpMatrix M u y * x y = 0 := by
        intro y _
        have hA : ∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 *
            ((∑ w : NonSink M, Q w.1 s.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 s.1) =
            M.prob y.1.1 y.2 u.1 - (if u = y.1 then 1 else 0) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          have h1 : ∑ s : NonSink M, ∑ w : NonSink M,
              (1 - M.transitionMatrix π) s.1 u.1 * (Q w.1 s.1 * M.prob y.1.1 y.2 w.1) =
              M.prob y.1.1 y.2 u.1 := by
            rw [Finset.sum_comm]
            have h1' : ∀ w : NonSink M, ∑ s : NonSink M,
                (1 - M.transitionMatrix π) s.1 u.1 * (Q w.1 s.1 * M.prob y.1.1 y.2 w.1) =
                (if w = u then 1 else 0) * M.prob y.1.1 y.2 w.1 := by
              intro w
              have := sum_nonSink_inv_mul_one_sub hπ w u
              calc ∑ s : NonSink M,
                    (1 - M.transitionMatrix π) s.1 u.1 * (Q w.1 s.1 * M.prob y.1.1 y.2 w.1)
                  = (∑ s : NonSink M, Q w.1 s.1 * (1 - M.transitionMatrix π) s.1 u.1) *
                      M.prob y.1.1 y.2 w.1 := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun s _ ↦ by ring
                _ = (if w = u then 1 else 0) * M.prob y.1.1 y.2 w.1 := by rw [this]
            simp_rw [h1']
            simp
          have h2 : ∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 * Q y.1.1 s.1 =
              if u = y.1 then 1 else 0 := by
            have := sum_nonSink_inv_mul_one_sub hπ y.1 u
            simpa [mul_comm, eq_comm] using this
          rw [h1, h2]
        have hfactor : ∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 *
            (((∑ w : NonSink M, Q w.1 s.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 s.1) * x y) =
            (∑ s : NonSink M, (1 - M.transitionMatrix π) s.1 u.1 *
              ((∑ w : NonSink M, Q w.1 s.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 s.1)) * x y := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hfactor, hA]
        simp only [mdpMatrix, Matrix.of_apply]
        ring
      have hswap : (∑ s : NonSink M, ∑ y ∈ (policyBasis M π)ᶜ,
            (1 - M.transitionMatrix π) s.1 u.1 *
              (((∑ w : NonSink M, Q w.1 s.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 s.1) * x y)) +
          ∑ y ∈ (policyBasis M π)ᶜ, mdpMatrix M u y * x y = 0 := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero hterm2
      rw [hterm1, add_assoc, hswap, add_zero]
      rfl
    · intro hAx i hi
      have hi' : i.2 = π i.1.1 := mem_policyBasis_iff.mp hi
      have hsum_eq : ∑ u : NonSink M, Q u.1 i.1.1 * (mdpMatrix M *ᵥ x) u =
          ∑ u : NonSink M, Q u.1 i.1.1 * mdpRhs M u := by rw [hAx]
      have hLHS : ∑ u : NonSink M, Q u.1 i.1.1 * (mdpMatrix M *ᵥ x) u =
          x i - ∑ y ∈ (policyBasis M π)ᶜ,
            ((∑ w : NonSink M, Q w.1 i.1.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 i.1.1) * x y := by
        have h1 : ∑ u : NonSink M, Q u.1 i.1.1 * (mdpMatrix M *ᵥ x) u =
            ∑ y : ActionVar M, (∑ u : NonSink M, Q u.1 i.1.1 * mdpMatrix M u y) * x y := by
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [h1, sum_actionVar_split M π]
        have hbas : ∑ s : NonSink M,
            (∑ u : NonSink M, Q u.1 i.1.1 * mdpMatrix M u ⟨s, π s.1⟩) * x ⟨s, π s.1⟩ = x i := by
          have hcoef : ∀ s : NonSink M,
              ∑ u : NonSink M, Q u.1 i.1.1 * mdpMatrix M u ⟨s, π s.1⟩ =
                if s = i.1 then 1 else 0 := by
            intro s
            have := sum_nonSink_one_sub_mul_inv hπ s i.1
            have hstep : ∀ u : NonSink M, Q u.1 i.1.1 * mdpMatrix M u ⟨s, π s.1⟩ =
                (1 - M.transitionMatrix π) s.1 u.1 * Q u.1 i.1.1 := by
              intro u
              simp only [mdpMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
                AbsorbingMDP.transitionMatrix_apply]
              have heq : (u = s) ↔ (s.1 = u.1) := by rw [Subtype.ext_iff]; exact eq_comm
              simp only [heq]
              ring
            simp_rw [hstep]
            exact this
          simp_rw [hcoef]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          cases i with
          | mk s a =>
            dsimp only at hi'
            subst hi'
            rfl
        have hnonbas : ∀ y ∈ (policyBasis M π)ᶜ,
            ∑ u : NonSink M, Q u.1 i.1.1 * mdpMatrix M u y =
              -(∑ w : NonSink M, Q w.1 i.1.1 * M.prob y.1.1 y.2 w.1 - Q y.1.1 i.1.1) := by
          intro y _
          simp only [mdpMatrix, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
          have hfirst : ∑ u : NonSink M, Q u.1 i.1.1 * (if u = y.1 then 1 else 0) =
              Q y.1.1 i.1.1 := by
            simp
          rw [hfirst]
          ring
        rw [hbas]
        have hneg : ∑ y ∈ (policyBasis M π)ᶜ,
            (∑ u : NonSink M, Q u.1 i.1.1 * mdpMatrix M u y) * x y =
            -(∑ y ∈ (policyBasis M π)ᶜ,
              ((∑ w : NonSink M, Q w.1 i.1.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 i.1.1) * x y) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [hnonbas y hy]
          ring
        rw [hneg]
        ring
      rw [hLHS] at hsum_eq
      have hRHS : ∑ u : NonSink M, Q u.1 i.1.1 * mdpRhs M u =
          ∑ v : NonSink M, Q v.1 i.1.1 := by
        simp [mdpRhs]
      rw [hRHS] at hsum_eq
      simp only [policyDictionary, hi', true_and, ↓reduceIte]
      have hcongr : ∑ y ∈ (policyBasis M π)ᶜ,
          (if y.2 ≠ π y.1.1 then
            (∑ w : NonSink M, Q w.1 i.1.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 i.1.1
           else 0) * x y =
          ∑ y ∈ (policyBasis M π)ᶜ,
            ((∑ w : NonSink M, Q w.1 i.1.1 * M.prob y.1.1 y.2 w.1) - Q y.1.1 i.1.1) * x y := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' : y.2 ≠ π y.1.1 := mt mem_policyBasis_iff.mpr (Finset.mem_compl.mp hy)
        simp [hy']
      dsimp only [Q] at hcongr hsum_eq
      rw [hcongr]
      linarith
  · intro x hAx
    have hval_dot : ∑ u : NonSink M, M.val π u.1 * (mdpMatrix M *ᵥ x) u =
        ∑ u : NonSink M, M.val π u.1 * mdpRhs M u := by rw [hAx]
    have hRHS : ∑ u : NonSink M, M.val π u.1 * mdpRhs M u = ∑ u : NonSink M, M.val π u.1 := by
      simp [mdpRhs]
    have hLHS : ∑ u : NonSink M, M.val π u.1 * (mdpMatrix M *ᵥ x) u =
        ∑ y : ActionVar M, (M.val π y.1.1 - ∑ u : S, M.prob y.1.1 y.2 u * M.val π u) * x y := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      simp only [mdpMatrix, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ u : NonSink M, M.val π u.1 * (if u = y.1 then 1 else 0) = M.val π y.1.1 := by
        simp
      have h2 : ∑ u : NonSink M, M.val π u.1 * M.prob y.1.1 y.2 u.1 =
          ∑ u : S, M.prob y.1.1 y.2 u * M.val π u := by
        simp_rw [mul_comm (M.val π _) (M.prob _ _ _)]
        exact sum_nonSink_eq_sum M (fun u ↦ M.prob y.1.1 y.2 u * M.val π u)
          fun u hu ↦ by rw [hπ.val_sink hu, mul_zero]
      rw [h1, h2]
    rw [hLHS, hRHS] at hval_dot
    rw [Dictionary.value, policyDictionary]
    dsimp only
    have hsplit : mdpObj M ⬝ᵥ x =
        (∑ u : NonSink M, M.val π u.1) +
        ∑ y : ActionVar M, (M.appeal π y.1.1 y.2 - M.val π y.1.1) * x y := by
      rw [← hval_dot]
      change (∑ y : ActionVar M, M.reward y.1.1 y.2 * x y) = _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [AbsorbingMDP.appeal_eq]
      ring
    rw [hsplit, sum_actionVar_split M π (fun y ↦ (M.appeal π y.1.1 y.2 - M.val π y.1.1) * x y)]
    have hzero : ∑ s : NonSink M, (M.appeal π s.1 (π s.1) - M.val π s.1) * x ⟨s, π s.1⟩ = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hπ.appeal_self s.1, sub_self, zero_mul]
    rw [hzero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' : y.2 ≠ π y.1.1 := mt mem_policyBasis_iff.mpr (Finset.mem_compl.mp hy)
    simp [hy']

omit [∀ s, Fintype (A s)] in
/-- **Unique leaving variable and exact pivot equivalence**: switching a single non-sink state `s`
from `π s` to `a` (`a ≠ π s`) produces a strictly negative pivot entry at `⟨s, π s⟩`, makes
`⟨s, π s⟩` the unique minimum-ratio leaving variable, and yields
`policyDictionary M (update π s a)`. -/
theorem policyDictionary_pivot_spec [∀ s, Finite (A s)]
    {M : AbsorbingMDP S A K} {π : AbsorbingMDP.Policy S A}
    (hπ : M.IsProper π) (s : NonSink M) (a : A s.1) (ha : a ≠ π s.1)
    (hπ' : M.IsProper (Function.update π s.1 a)) :
    let D := policyDictionary M π
    let r : ActionVar M := ⟨s, π s.1⟩
    let c : ActionVar M := ⟨s, a⟩
    D.coeff r c < 0 ∧
      (∀ i ∈ D.basis, i ≠ r → D.coeff i c < 0 → D.ratio c r < D.ratio c i) ∧
      D.pivot r c = policyDictionary M (Function.update π s.1 a) := by
  let _ : ∀ t, Fintype (A t) := fun t ↦ Fintype.ofFinite (A t)
  set π' := Function.update π s.1 a
  set D := policyDictionary M π
  set D' := policyDictionary M π'
  set r : ActionVar M := ⟨s, π s.1⟩
  set c : ActionVar M := ⟨s, a⟩
  have hr : r ∈ D.basis := mem_policyBasis_iff.mpr rfl
  have hc : c ∉ D.basis := mt mem_policyBasis_iff.mp ha
  have hrep : D.Represents (mdpMatrix M) (mdpRhs M) (mdpObj M) := policyDictionary_represents hπ
  have hrep' : D'.Represents (mdpMatrix M) (mdpRhs M) (mdpObj M) :=
    policyDictionary_represents hπ'
  have hsol' : D.IsSolution D'.basicSolution :=
    (hrep.isSolution_iff _).mpr hrep'.mulVec_basicSolution
  have hc_mem' : c ∈ D'.basis := by
    dsimp only [D', policyDictionary]
    exact mem_policyBasis_iff.mpr (by simp [π', c])
  set t : K := D'.basicSolution c
  have ht_pos : 0 < t := by
    rw [show t = D'.rhs c from D'.basicSolution_of_mem hc_mem']
    exact lt_of_lt_of_le zero_lt_one (one_le_policyDictionary_rhs hπ' hc_mem')
  have hray_eq : D'.basicSolution = D.basicSolution + t • D.ray c := by
    have hsol_ray : D.IsSolution (D.basicSolution + t • D.ray c) :=
      D.isSolution_add_smul_ray hc D.isSolution_basicSolution t
    ext i
    by_cases hi : i ∈ D.basis
    · rw [hsol' i hi, hsol_ray i hi]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ D.basis := Finset.mem_compl.mp hj
      by_cases hjc : j = c
      · subst hjc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.basicSolution_of_notMem hc,
          D.ray_self, mul_one, zero_add, t]
      · have hj_not' : j ∉ D'.basis := by
          intro hmem
          have hj_eq : j.2 = π' j.1.1 := mem_policyBasis_iff.mp hmem
          by_cases hjs : j.1 = s
          · apply hjc
            cases j with
            | mk u b =>
              dsimp only at hjs hj_eq
              subst hjs
              simp only [π', Function.update_self] at hj_eq
              subst hj_eq
              rfl
          · apply hj_not
            dsimp only [D, policyDictionary]
            rw [mem_policyBasis_iff, hj_eq]
            simp [π', Subtype.ext_iff.not.mp hjs]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D'.basicSolution_of_notMem hj_not',
          D.basicSolution_of_notMem hj_not, D.ray_of_notMem hj_not hjc, mul_zero, add_zero]
    · by_cases hic : i = c
      · subst hic
        simp [D.basicSolution_of_notMem hc, D.ray_self, t]
      · have hi_not' : i ∉ D'.basis := by
          intro hmem
          have hi_eq : i.2 = π' i.1.1 := mem_policyBasis_iff.mp hmem
          by_cases his : i.1 = s
          · apply hic
            cases i with
            | mk u b =>
              dsimp only at his hi_eq
              subst his
              simp only [π', Function.update_self] at hi_eq
              subst hi_eq
              rfl
          · apply hi
            dsimp only [D, policyDictionary]
            rw [mem_policyBasis_iff, hi_eq]
            simp [π', Subtype.ext_iff.not.mp his]
        simp [D'.basicSolution_of_notMem hi_not', D.basicSolution_of_notMem hi,
          D.ray_of_notMem hi hic]
  have hr_not' : r ∉ D'.basis := by
    intro hmem
    have := mem_policyBasis_iff.mp hmem
    simp [r, π'] at this
    exact ha this.symm
  have hrow_r : D.rhs r + t * D.coeff r c = 0 := by
    have := congr_fun hray_eq r
    rw [D'.basicSolution_of_notMem hr_not', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      D.basicSolution_of_mem hr, D.ray_of_mem hr hc] at this
    exact this.symm
  have hrhs_r_pos : 0 < D.rhs r :=
    lt_of_lt_of_le zero_lt_one (one_le_policyDictionary_rhs hπ hr)
  have hcoeff_neg : D.coeff r c < 0 := by
    nlinarith
  have hratio_r : D.ratio c r = t := by
    rw [Dictionary.ratio, div_eq_iff (neg_pos.mpr hcoeff_neg).ne']
    linarith
  have hmin : ∀ i ∈ D.basis, i ≠ r → D.coeff i c < 0 → D.ratio c r < D.ratio c i := by
    intro i hi hir hneg
    have hi' : i ∈ D'.basis := by
      have hi_eq : i.2 = π i.1.1 := mem_policyBasis_iff.mp hi
      have his : i.1 ≠ s := by
        intro hEq
        apply hir
        cases i with
        | mk u b =>
          dsimp only at hEq hi_eq
          subst hEq
          subst hi_eq
          rfl
      dsimp only [D', policyDictionary]
      rw [mem_policyBasis_iff, hi_eq]
      simp [π', Subtype.ext_iff.not.mp his]
    have hrow_i : 0 < D.rhs i + t * D.coeff i c := by
      have := congr_fun hray_eq i
      rw [D'.basicSolution_of_mem hi', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        D.basicSolution_of_mem hi, D.ray_of_mem hi hc] at this
      have hi_pos : 0 < D'.rhs i :=
        lt_of_lt_of_le zero_lt_one (one_le_policyDictionary_rhs hπ' hi')
      linarith
    rw [hratio_r, Dictionary.ratio, lt_div_iff₀ (neg_pos.mpr hneg)]
    linarith
  have hbasis_eq : (D.pivot r c).basis = D'.basis := by
    ext x
    dsimp only [D, D', policyDictionary]
    rw [Dictionary.mem_pivot_basis, mem_policyBasis_iff, mem_policyBasis_iff]
    cases x with
    | mk u b =>
      dsimp only [r, c, π']
      by_cases hus : u = s
      · subst hus
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Function.update_self]
        constructor
        · rintro (rfl | ⟨hEq, hne⟩)
          · rfl
          · exact absurd (show (⟨u, b⟩ : ActionVar M) = ⟨u, π u.1⟩ by rw [hEq]) hne
        · rintro rfl; exact .inl rfl
      · have hus' : u.1 ≠ s.1 := Subtype.ext_iff.not.mp hus
        simp only [Sigma.mk.injEq, hus, false_and, false_or, ne_eq, not_false_eq_true, and_true,
          Function.update_of_ne hus']
  have hpivot_eq : D.pivot r c = D' :=
    dictionary_eq_of_represents hbasis_eq
      (hrep.of_equivalent (D.equivalent_pivot hr hc hcoeff_neg.ne))
      hrep' (dictionaryNormalized_pivot D r c) (policyDictionary_normalized M π')
  exact ⟨hcoeff_neg, hmin, hpivot_eq⟩

section StepEquivalence

/-- **Bland's pivoting rule on `policyDictionary M π`**: if `π` is proper and every single-state
switch from `π` is proper, then `blandStep` on `policyDictionary M π` stops at `.optimal` iff
`π` is locally optimal, and otherwise pivots on the smallest improving `(s, a)` to produce
`policyDictionary M (Function.update π s a)`. -/
theorem blandStep_policyDictionary {M : AbsorbingMDP S A K}
    {π : AbsorbingMDP.Policy S A} (hπ : M.IsProper π) [LinearOrder (ActionVar M)]
    (hnext : ∀ (s : NonSink M) (a : A s.1), M.IsProper (Function.update π s.1 a)) :
    let D := policyDictionary M π
    (D.blandStep = .optimal ↔ M.IsLocallyOptimal π) ∧
      ∀ (s : NonSink M) (a : A s.1),
        (D.blandStep = .pivot ⟨s, π s.1⟩ ⟨s, a⟩ ↔
          M.val π s.1 < M.appeal π s.1 a ∧
          ∀ (t : NonSink M) (b : A t.1),
            M.val π t.1 < M.appeal π t.1 b → (⟨s, a⟩ : ActionVar M) ≤ ⟨t, b⟩) ∧
        (D.blandStep = .pivot ⟨s, π s.1⟩ ⟨s, a⟩ →
          D.pivot ⟨s, π s.1⟩ ⟨s, a⟩ = policyDictionary M (Function.update π s.1 a)) := by
  set D := policyDictionary M π
  have hobj : ∀ y : ActionVar M, y ∉ D.basis →
      D.objCoeff y = M.appeal π y.1.1 y.2 - M.val π y.1.1 := by
    intro y hy
    dsimp only [D, policyDictionary]
    exact ite_eq_right (mt mem_policyBasis_iff.mpr hy)
  constructor
  · rw [D.blandStep_eq_optimal_iff, D.blandEntering_eq_none_iff, AbsorbingMDP.isLocallyOptimal_iff]
    constructor
    · intro h s
      rw [AbsorbingMDP.switchable_iff]
      rintro ⟨hs_ns, a, ha⟩
      have hne : a ≠ π s := by
        intro heq; subst heq; rw [hπ.appeal_self] at ha; exact lt_irrefl _ ha
      have hmem : (⟨⟨s, hs_ns⟩, a⟩ : ActionVar M) ∉ D.basis :=
        mt mem_policyBasis_iff.mp hne
      have := h _ hmem
      rw [hobj _ hmem] at this
      linarith
    · intro h y hy
      rw [hobj y hy]
      by_contra hlt
      push Not at hlt
      exact h y.1.1 ((AbsorbingMDP.switchable_iff M π y.1.1).mpr ⟨y.1.2, y.2, by linarith⟩)
  · intro s a
    constructor
    · constructor
      · intro hpiv
        obtain ⟨hent, _⟩ := D.blandStep_eq_pivot_iff.mp hpiv
        obtain ⟨hc, hpos, hmin⟩ := D.blandEntering_eq_some_iff.mp hent
        rw [hobj _ hc] at hpos
        refine ⟨by linarith, fun t b htb ↦ ?_⟩
        have htb_ne : b ≠ π t.1 := by
          intro heq; subst heq; rw [hπ.appeal_self] at htb; exact lt_irrefl _ htb
        have htb_mem : (⟨t, b⟩ : ActionVar M) ∉ D.basis := mt mem_policyBasis_iff.mp htb_ne
        exact hmin _ htb_mem (by rw [hobj _ htb_mem]; linarith)
      · rintro ⟨himp, hmin⟩
        have ha : a ≠ π s.1 := by
          intro heq; subst heq; rw [hπ.appeal_self] at himp; exact lt_irrefl _ himp
        have hc : (⟨s, a⟩ : ActionVar M) ∉ D.basis := mt mem_policyBasis_iff.mp ha
        have hent : D.blandEntering = some ⟨s, a⟩ := by
          rw [D.blandEntering_eq_some_iff]
          refine ⟨hc, by rw [hobj _ hc]; linarith, fun y hy hpos ↦ ?_⟩
          rw [hobj y hy] at hpos
          exact hmin y.1 y.2 (by linarith)
        obtain ⟨hneg, hrat, _⟩ := policyDictionary_pivot_spec hπ s a ha (hnext s a)
        have hleav : D.blandLeaving ⟨s, a⟩ = some ⟨s, π s.1⟩ := by
          rw [D.blandLeaving_eq_some_iff]
          refine ⟨mem_policyBasis_iff.mpr rfl, hneg, ?_, ?_⟩
          · intro i hi hci
            by_cases hir : i = ⟨s, π s.1⟩
            · subst hir; exact le_rfl
            · exact (hrat i hi hir hci).le
          · intro i hi hci heq
            by_cases hir : i = ⟨s, π s.1⟩
            · subst hir; exact le_rfl
            · exact absurd heq (hrat i hi hir hci).ne'
        exact D.blandStep_eq_pivot_iff.mpr ⟨hent, hleav⟩
    · intro hpiv
      obtain ⟨hent, _⟩ := D.blandStep_eq_pivot_iff.mp hpiv
      obtain ⟨hc, _, _⟩ := D.blandEntering_eq_some_iff.mp hent
      have ha : a ≠ π s.1 := by
        dsimp only [D, policyDictionary] at hc
        exact fun heq ↦ hc (mem_policyBasis_iff.mpr heq)
      exact (policyDictionary_pivot_spec hπ s a ha (hnext s a)).2.2

/-- **Dantzig's pivoting rule on `policyDictionary M π`**: if `π` is proper and every single-state
switch from `π` is proper, then `dantzigStep` on `policyDictionary M π` stops at `.optimal` iff
`π` is locally optimal, and otherwise pivots on the improving `(s, a)` maximizing
`appeal π s a - val π s` (smallest in case of ties) to produce
`policyDictionary M (Function.update π s a)`. -/
theorem dantzigStep_policyDictionary {M : AbsorbingMDP S A K}
    {π : AbsorbingMDP.Policy S A} (hπ : M.IsProper π) [LinearOrder (ActionVar M)]
    (hnext : ∀ (s : NonSink M) (a : A s.1), M.IsProper (Function.update π s.1 a)) :
    let D := policyDictionary M π
    (D.dantzigStep = .optimal ↔ M.IsLocallyOptimal π) ∧
      ∀ (s : NonSink M) (a : A s.1),
        (D.dantzigStep = .pivot ⟨s, π s.1⟩ ⟨s, a⟩ ↔
          M.val π s.1 < M.appeal π s.1 a ∧
          (∀ (t : NonSink M) (b : A t.1),
            M.appeal π t.1 b - M.val π t.1 ≤ M.appeal π s.1 a - M.val π s.1) ∧
          (∀ (t : NonSink M) (b : A t.1),
            M.appeal π t.1 b - M.val π t.1 = M.appeal π s.1 a - M.val π s.1 →
              (⟨s, a⟩ : ActionVar M) ≤ ⟨t, b⟩)) ∧
        (D.dantzigStep = .pivot ⟨s, π s.1⟩ ⟨s, a⟩ →
          D.pivot ⟨s, π s.1⟩ ⟨s, a⟩ = policyDictionary M (Function.update π s.1 a)) := by
  set D := policyDictionary M π
  have hobj : ∀ y : ActionVar M, y ∉ D.basis →
      D.objCoeff y = M.appeal π y.1.1 y.2 - M.val π y.1.1 := by
    intro y hy
    dsimp only [D, policyDictionary]
    exact ite_eq_right (mt mem_policyBasis_iff.mpr hy)
  constructor
  · rw [D.dantzigStep_eq_optimal_iff, D.dantzigEntering_eq_none_iff,
      AbsorbingMDP.isLocallyOptimal_iff]
    constructor
    · intro h s
      rw [AbsorbingMDP.switchable_iff]
      rintro ⟨hs_ns, a, ha⟩
      have hne : a ≠ π s := by
        intro heq; subst heq; rw [hπ.appeal_self] at ha; exact lt_irrefl _ ha
      have hmem : (⟨⟨s, hs_ns⟩, a⟩ : ActionVar M) ∉ D.basis :=
        mt mem_policyBasis_iff.mp hne
      have := h _ hmem
      rw [hobj _ hmem] at this
      linarith
    · intro h y hy
      rw [hobj y hy]
      by_contra hlt
      push Not at hlt
      exact h y.1.1 ((AbsorbingMDP.switchable_iff M π y.1.1).mpr ⟨y.1.2, y.2, by linarith⟩)
  · intro s a
    constructor
    · constructor
      · intro hpiv
        obtain ⟨hent, _⟩ := D.dantzigStep_eq_pivot_iff.mp hpiv
        obtain ⟨hc, hpos, hmax, htie⟩ := D.dantzigEntering_eq_some_iff.mp hent
        rw [hobj _ hc] at hpos
        refine ⟨by linarith, fun t b ↦ ?_, fun t b heq ↦ ?_⟩
        · by_cases htb : b = π t.1
          · subst htb; rw [hπ.appeal_self, sub_self]; linarith
          · have hmem : (⟨t, b⟩ : ActionVar M) ∉ D.basis := mt mem_policyBasis_iff.mp htb
            have := hmax _ hmem
            rwa [hobj _ hmem, hobj _ hc] at this
        · have htb : b ≠ π t.1 := by
            intro hEq; subst hEq; rw [hπ.appeal_self, sub_self] at heq; linarith
          have hmem : (⟨t, b⟩ : ActionVar M) ∉ D.basis := mt mem_policyBasis_iff.mp htb
          exact htie _ hmem (by rw [hobj _ hmem, hobj _ hc, heq])
      · rintro ⟨himp, hmax, htie⟩
        have ha : a ≠ π s.1 := by
          intro heq; subst heq; rw [hπ.appeal_self] at himp; exact lt_irrefl _ himp
        have hc : (⟨s, a⟩ : ActionVar M) ∉ D.basis := mt mem_policyBasis_iff.mp ha
        have hent : D.dantzigEntering = some ⟨s, a⟩ := by
          rw [D.dantzigEntering_eq_some_iff]
          refine ⟨hc, by rw [hobj _ hc]; linarith,
            fun y hy ↦ by rw [hobj y hy, hobj _ hc]; exact hmax y.1 y.2,
            fun y hy heq ↦ htie y.1 y.2 (by rwa [hobj y hy, hobj _ hc] at heq)⟩
        obtain ⟨hneg, hrat, _⟩ := policyDictionary_pivot_spec hπ s a ha (hnext s a)
        have hleav : D.blandLeaving ⟨s, a⟩ = some ⟨s, π s.1⟩ := by
          rw [D.blandLeaving_eq_some_iff]
          refine ⟨mem_policyBasis_iff.mpr rfl, hneg, ?_, ?_⟩
          · intro i hi hci
            by_cases hir : i = ⟨s, π s.1⟩
            · subst hir; exact le_rfl
            · exact (hrat i hi hir hci).le
          · intro i hi hci heq
            by_cases hir : i = ⟨s, π s.1⟩
            · subst hir; exact le_rfl
            · exact absurd heq (hrat i hi hir hci).ne'
        exact D.dantzigStep_eq_pivot_iff.mpr ⟨hent, hleav⟩
    · intro hpiv
      obtain ⟨hent, _⟩ := D.dantzigStep_eq_pivot_iff.mp hpiv
      obtain ⟨hc, _, _, _⟩ := D.dantzigEntering_eq_some_iff.mp hent
      have ha : a ≠ π s.1 := by
        dsimp only [D, policyDictionary] at hc
        exact fun heq ↦ hc (mem_policyBasis_iff.mpr heq)
      exact (policyDictionary_pivot_spec hπ s a ha (hnext s a)).2.2

end StepEquivalence

end FiniteActions

end OrderedMdpLP

end MdpLP

end PaperLib.Optimization.LinearProgramming
