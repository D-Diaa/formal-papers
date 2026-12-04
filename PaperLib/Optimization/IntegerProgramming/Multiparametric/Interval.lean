module

public import PaperLib.Optimization.IntegerProgramming.Multiparametric.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Objective-Space Multiparametric Reduction

Objective-space elimination for multiparametric 0--1 combinatorial optimization when the parameter
domain is an interval box `Ω = Set.Icc L U` (`L, U : ι → ℝ`, `L ≤ U`), formalized under standard
Lean axioms:

1. **Adversarial cost vector (`PaperLib.Optimization.worstCost`)**:
   `c⁺(x)_j = L_j x_j + U_j (1 - x_j)`, endpoint evaluations at `0` and `1`, interval-box
   containment `worstCost L U x ∈ Set.Icc L U`, and the binary dot-product identity
   `worstCost L U x ⬝ᵥ x = L ⬝ᵥ x`.
2. **Interval parameter optimality characterization
   (`PaperLib.Optimization.exists_isCombOptimal_Icc_iff_worstCost`)**: for binary `X ⊆ {0, 1}^ι`,
   `L ≤ U`, and `x ∈ X`, there exists `c ∈ Set.Icc L U` making `x` optimal for `P(c)` if and only
   if `x` is optimal for `P(worstCost L U x)`.
3. **Reduced separation problem `Q⁺(S)` (`PaperLib.Optimization.mpSepPlusObj`,
   `PaperLib.Optimization.IsMpSepPlusOptimal`, `PaperLib.Optimization.mpSepPlusVal`)**:
   objective-free separation over `X` alone and exact equivalence with `Q(S)` on `Ω = Set.Icc L U`
   whenever `S ⊆ [0, 1]^ι` (`PaperLib.Optimization.mpSepObj_le_mpSepPlusObj`,
   `PaperLib.Optimization.mpSepPlusVal_eq_mpSepVal_Icc`,
   `PaperLib.Optimization.IsMpSepOptimal.to_isMpSepPlusOptimal`,
   `PaperLib.Optimization.IsMpSepPlusOptimal.worstCost_isMpSepOptimal`).
4. **Pure `0-1` ILP reformulation of `Q⁺(S)` (`PaperLib.Optimization.mpSepPlusCoeff`,
   `PaperLib.Optimization.IsMpSepPlusMILPFeasible`, `PaperLib.Optimization.mpSepPlusMILPObj`,
   `PaperLib.Optimization.IsMpSepPlusMILPOptimal`, `PaperLib.Optimization.mpSepPlusMILPVal`)**:
   exact affine identity `worstCost L U x ⬝ᵥ y = U ⬝ᵥ y - mpSepPlusCoeff L U y ⬝ᵥ x`, feasible
   upper bound, canonical lifting, exact optimality equivalence
   (`PaperLib.Optimization.isMpSepPlusMILPOptimal_iff`), and supremum value equality
   (`PaperLib.Optimization.mpSepPlusMILPVal_eq_mpSepPlusVal`).

Internal `private` witnesses on `Fin 2` verify positive and negative instances of `worstCost`,
`IsMpSepPlusOptimal`, `IsMpSepPlusMILPFeasible`, and `IsMpSepPlusMILPOptimal`.

## Main definitions

- `PaperLib.Optimization.worstCost`: adversarial cost vector `L j * x j + U j * (1 - x j)`.
- `PaperLib.Optimization.mpSepPlusObj`, `PaperLib.Optimization.IsMpSepPlusOptimal`,
  `PaperLib.Optimization.mpSepPlusVal`: reduced interval separation problem `Q⁺(S)` objective,
  optimality predicate, and optimal value.
- `PaperLib.Optimization.mpSepPlusCoeff`, `PaperLib.Optimization.IsMpSepPlusMILPFeasible`,
  `PaperLib.Optimization.mpSepPlusMILPObj`, `PaperLib.Optimization.IsMpSepPlusMILPOptimal`,
  `PaperLib.Optimization.mpSepPlusMILPVal`: pure `0-1` ILP reformulation of `Q⁺(S)`.

## Main results

- `PaperLib.Optimization.worstCost_eq_L_of_eq_one`,
  `PaperLib.Optimization.worstCost_eq_U_of_eq_zero`,
  `PaperLib.Optimization.worstCost_mem_Icc_of_isBinary`,
  `PaperLib.Optimization.worstCost_dotProduct_self_of_isBinary`: endpoint, box-containment, and
  dot-product properties of `worstCost`.
- `PaperLib.Optimization.exists_isCombOptimal_Icc_iff_worstCost`: interval parameter optimality
  characterization over `Set.Icc L U`.
- `PaperLib.Optimization.IsMpSepPlusOptimal.mpSepPlusObj_eq_mpSepPlusVal`,
  `PaperLib.Optimization.mpSepObj_worstCost_eq_mpSepPlusObj`,
  `PaperLib.Optimization.mpSepObj_le_mpSepPlusObj`,
  `PaperLib.Optimization.mpSepPlusVal_eq_mpSepVal_Icc`,
  `PaperLib.Optimization.IsMpSepOptimal.to_isMpSepPlusOptimal`,
  `PaperLib.Optimization.IsMpSepPlusOptimal.worstCost_isMpSepOptimal`: exact equivalence between
  `Q(S)` on `Set.Icc L U` and `Q⁺(S)`.
- `PaperLib.Optimization.worstCost_dotProduct_eq`,
  `PaperLib.Optimization.IsMpSepPlusMILPFeasible.le_worstCost_dotProduct`,
  `PaperLib.Optimization.IsMpSepPlusMILPFeasible.obj_le_mpSepPlusObj`,
  `PaperLib.Optimization.isMpSepPlusMILPFeasible_canonical`,
  `PaperLib.Optimization.isMpSepPlusMILPOptimal_iff`,
  `PaperLib.Optimization.mpSepPlusMILPVal_eq_mpSepPlusVal`: exact pure `0-1` ILP reformulation of
  `Q⁺(S)`.

## References

- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI: 10.1002/9781118627372.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  DOI: 10.1007/978-3-319-11008-0.
- A. Crema, "An algorithm for the multiparametric 0--1-integer linear programming problem relative
  to the objective function", *European Journal of Operational Research*, 2000,
  DOI: 10.1016/s0377-2217(99)00193-9.
- A. Crema, "The multiparametric 0--1-integer linear programming problem: A unified approach",
  *European Journal of Operational Research*, 2002, DOI: 10.1016/s0377-2217(01)00163-1.
- M. Ehrgott, J. Ide, and A. Schöbel, "Minmax robustness for multi-objective optimization
  problems", *European Journal of Operational Research*, 2014, DOI: 10.1016/j.ejor.2014.03.013.
-/

public section

open Optimization (IsBinary isBinary_iff)

namespace PaperLib.Optimization

/-! ### Adversarial cost vector -/

section WorstCost

/-- Adversarial cost vector `c⁺(x)` associated with lower and upper cost bounds `L, U : ι → ℝ`
and vector `x : ι → ℝ`, defined coordinatewise by `L j * x j + U j * (1 - x j)`. -/
def worstCost {ι : Type*} (L U x : ι → ℝ) (j : ι) : ℝ :=
  L j * x j + U j * (1 - x j)

lemma worstCost_def {ι : Type*} (L U x : ι → ℝ) :
    worstCost L U x = fun j ↦ L j * x j + U j * (1 - x j) := by rfl

@[grind =]
lemma worstCost_apply {ι : Type*} (L U x : ι → ℝ) (j : ι) :
    worstCost L U x j = L j * x j + U j * (1 - x j) := by rfl

/-- At a coordinate with `x j = 1`, `worstCost L U x j` evaluates to the lower bound `L j`. -/
theorem worstCost_eq_L_of_eq_one {ι : Type*} {L U x : ι → ℝ} {j : ι} (hx : x j = 1) :
    worstCost L U x j = L j := by
  simp [worstCost_apply, hx]

/-- At a coordinate with `x j = 0`, `worstCost L U x j` evaluates to the upper bound `U j`. -/
theorem worstCost_eq_U_of_eq_zero {ι : Type*} {L U x : ι → ℝ} {j : ι} (hx : x j = 0) :
    worstCost L U x j = U j := by
  simp [worstCost_apply, hx]

/-- Whenever `L ≤ U` and `x` is binary coordinatewise, `worstCost L U x` lies in `Set.Icc L U`. -/
theorem worstCost_mem_Icc_of_isBinary {ι : Type*} {L U x : ι → ℝ} (hLU : L ≤ U)
    (hx : ∀ j, IsBinary (x j)) :
    worstCost L U x ∈ Set.Icc L U := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    rcases (isBinary_iff (x j)).mp (hx j) with hx0 | hx1
  · simpa [worstCost_apply, hx0] using hLU j
  · simp [worstCost_apply, hx1]
  · simp [worstCost_apply, hx0]
  · simpa [worstCost_apply, hx1] using hLU j

/-- Whenever `x` is binary coordinatewise over a finite index type `ι`,
`worstCost L U x ⬝ᵥ x = L ⬝ᵥ x`. -/
theorem worstCost_dotProduct_self_of_isBinary {ι : Type*} [Fintype ι] {L U x : ι → ℝ}
    (hx : ∀ j, IsBinary (x j)) :
    worstCost L U x ⬝ᵥ x = L ⬝ᵥ x := by
  simp only [dotProduct, worstCost_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (isBinary_iff (x j)).mp (hx j) with hx0 | hx1
  · simp [hx0]
  · simp [hx1]

end WorstCost

/-! ### Interval parameter optimality characterization -/

section IntervalOptimal

private lemma mul_sub_le_worstCost_mul_sub {L U c x y : ℝ} (hcL : L ≤ c) (hcU : c ≤ U)
    (hx : IsBinary x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    c * (y - x) ≤ (L * x + U * (1 - x)) * (y - x) := by
  rcases (isBinary_iff x).mp hx with rfl | rfl
  · simp only [mul_zero, sub_zero, mul_one, zero_add]
    exact mul_le_mul_of_nonneg_right hcU hy0
  · simp only [mul_one, sub_self, mul_zero, add_zero]
    exact mul_le_mul_of_nonpos_right hcL (sub_nonpos.mpr hy1)

private lemma dotProduct_sub_le_worstCost {ι : Type*} [Fintype ι] {L U c x y : ι → ℝ}
    (hc : c ∈ Set.Icc L U) (hx : ∀ j, IsBinary (x j)) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    c ⬝ᵥ y - c ⬝ᵥ x ≤ worstCost L U x ⬝ᵥ y - worstCost L U x ⬝ᵥ x := by
  simp only [dotProduct, worstCost_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_le_sum fun j _ ↦
    mul_sub_le_worstCost_mul_sub (hc.1 j) (hc.2 j) (hx j) (hy j).1 (hy j).2

/-- Interval parameter optimality characterization: for binary `X ⊆ {0, 1}^ι`, `L ≤ U`, and
`x ∈ X`, there exists `c ∈ Set.Icc L U` such that `x` is optimal for `P(c)` on `X` if and only if
`x` is optimal for `P(worstCost L U x)` on `X`. -/
theorem exists_isCombOptimal_Icc_iff_worstCost {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}
    {L U x : ι → ℝ} (hLU : L ≤ U) (hX : IsBinarySet X) (hx : x ∈ X) :
    (∃ c ∈ Set.Icc L U, IsCombOptimal X c x) ↔ IsCombOptimal X (worstCost L U x) x := by
  constructor
  · rintro ⟨c, hc, hopt⟩
    refine (isCombOptimal_iff _ _ _).mpr ⟨hx, fun x' hx' ↦ ?_⟩
    have hdot := dotProduct_sub_le_worstCost hc (hX.isBinary hx)
      fun j ↦ (hX.isBinary hx' j).mem_Icc
    have hle := hopt.le_dotProduct hx'
    linarith
  · intro hopt
    exact ⟨worstCost L U x, worstCost_mem_Icc_of_isBinary hLU (hX.isBinary hx), hopt⟩

end IntervalOptimal

/-! ### Reduced separation problem `Q⁺(S)` and equivalence with `Q(S)` -/

section ReducedSeparation

variable {ι : Type*} [Fintype ι]

/-- Reduced interval separation objective
`mpSepPlusObj L U S hS x = S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) - L ⬝ᵥ x` over `x ∈ X`. -/
def mpSepPlusObj (L U : ι → ℝ) (S : Finset (ι → ℝ)) (hS : S.Nonempty) (x : ι → ℝ) : ℝ :=
  S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) - L ⬝ᵥ x

lemma mpSepPlusObj_def (L U : ι → ℝ) (S : Finset (ι → ℝ)) (hS : S.Nonempty) (x : ι → ℝ) :
    mpSepPlusObj L U S hS x = S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) - L ⬝ᵥ x := by rfl

/-- Optimality predicate for the reduced interval separation problem `Q⁺(S)` over `X`. -/
def IsMpSepPlusOptimal (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ)) (hS : S.Nonempty)
    (x : ι → ℝ) : Prop :=
  x ∈ X ∧ ∀ x' ∈ X, mpSepPlusObj L U S hS x' ≤ mpSepPlusObj L U S hS x

lemma isMpSepPlusOptimal_def (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (hS : S.Nonempty) (x : ι → ℝ) :
    IsMpSepPlusOptimal X L U S hS x =
      (x ∈ X ∧ ∀ x' ∈ X, mpSepPlusObj L U S hS x' ≤ mpSepPlusObj L U S hS x) := by rfl

@[grind =]
lemma isMpSepPlusOptimal_iff (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (hS : S.Nonempty) (x : ι → ℝ) :
    IsMpSepPlusOptimal X L U S hS x ↔
      x ∈ X ∧ ∀ x' ∈ X, mpSepPlusObj L U S hS x' ≤ mpSepPlusObj L U S hS x := Iff.rfl

/-- An optimal vector for `Q⁺(S)` over `X` belongs to `X`. -/
theorem IsMpSepPlusOptimal.mem {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    {hS : S.Nonempty} {x : ι → ℝ} (h : IsMpSepPlusOptimal X L U S hS x) : x ∈ X := h.1

/-- Maximality inequality for an optimal vector `x` of `Q⁺(S)` over `X`. -/
theorem IsMpSepPlusOptimal.le {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    {hS : S.Nonempty} {x : ι → ℝ} (h : IsMpSepPlusOptimal X L U S hS x) {x' : ι → ℝ}
    (hx' : x' ∈ X) : mpSepPlusObj L U S hS x' ≤ mpSepPlusObj L U S hS x := h.2 x' hx'

/-- Optimal objective value `v(Q⁺(S)) = sSup {mpSepPlusObj L U S hS x | x ∈ X}`. -/
noncomputable def mpSepPlusVal (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (hS : S.Nonempty) : ℝ :=
  sSup {v | ∃ x ∈ X, mpSepPlusObj L U S hS x = v}

lemma mpSepPlusVal_def (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (hS : S.Nonempty) :
    mpSepPlusVal X L U S hS = sSup {v | ∃ x ∈ X, mpSepPlusObj L U S hS x = v} := by rfl

/-- Any optimal solution `x` for `Q⁺(S)` attains `mpSepPlusVal X L U S hS`. -/
theorem IsMpSepPlusOptimal.mpSepPlusObj_eq_mpSepPlusVal {X : Set (ι → ℝ)} {L U : ι → ℝ}
    {S : Finset (ι → ℝ)} {hS : S.Nonempty} {x : ι → ℝ}
    (h : IsMpSepPlusOptimal X L U S hS x) :
    mpSepPlusObj L U S hS x = mpSepPlusVal X L U S hS := by
  have hgreat : IsGreatest {v | ∃ x' ∈ X, mpSepPlusObj L U S hS x' = v}
      (mpSepPlusObj L U S hS x) := by
    refine ⟨⟨x, h.mem, rfl⟩, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    exact h.le hx'
  exact hgreat.csSup_eq.symm

/-- For any coordinatewise binary vector `x`, `mpSepObj S hS (worstCost L U x) x` equals
`mpSepPlusObj L U S hS x`. -/
theorem mpSepObj_worstCost_eq_mpSepPlusObj (L U : ι → ℝ) {S : Finset (ι → ℝ)} (hS : S.Nonempty)
    {x : ι → ℝ} (hx : ∀ j, IsBinary (x j)) :
    mpSepObj S hS (worstCost L U x) x = mpSepPlusObj L U S hS x := by
  rw [mpSepObj_def, mpSepPlusObj_def, worstCost_dotProduct_self_of_isBinary hx]

/-- Separation upper bound on box domains: for `c ∈ Set.Icc L U`, binary `x`, and `S ⊆ [0, 1]^ι`,
`mpSepObj S hS c x ≤ mpSepObj S hS (worstCost L U x) x = mpSepPlusObj L U S hS x`. -/
theorem mpSepObj_le_mpSepPlusObj {L U c x : ι → ℝ} {S : Finset (ι → ℝ)} (hS : S.Nonempty)
    (hc : c ∈ Set.Icc L U) (hx : ∀ j, IsBinary (x j))
    (hS01 : ∀ y ∈ S, ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    mpSepObj S hS c x ≤ mpSepObj S hS (worstCost L U x) x ∧
      mpSepObj S hS (worstCost L U x) x = mpSepPlusObj L U S hS x := by
  refine ⟨?_, mpSepObj_worstCost_eq_mpSepPlusObj L U hS hx⟩
  rw [mpSepObj_def, mpSepObj_def]
  have hinf : S.inf' hS (fun y ↦ c ⬝ᵥ y) - c ⬝ᵥ x + worstCost L U x ⬝ᵥ x ≤
      S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) := by
    refine Finset.le_inf' hS _ fun y hy ↦ ?_
    have hdot := dotProduct_sub_le_worstCost hc hx (hS01 y hy)
    have hle := Finset.inf'_le (fun z ↦ c ⬝ᵥ z) hy
    linarith
  linarith

private lemma sSup_eq_of_subset_of_forall_le {A B : Set ℝ} (hAB : A ⊆ B)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) : sSup A = sSup B := by
  by_cases hAne : A.Nonempty
  · have hBne : B.Nonempty := hAne.mono hAB
    by_cases hAbdd : BddAbove A
    · have hBbdd : BddAbove B := by
        obtain ⟨M, hM⟩ := hAbdd
        refine ⟨M, fun b hb ↦ ?_⟩
        obtain ⟨a, haA, hba⟩ := hBA b hb
        exact hba.trans (hM haA)
      refine le_antisymm (csSup_le_csSup hBbdd hAne hAB) (csSup_le hBne fun b hb ↦ ?_)
      obtain ⟨a, haA, hba⟩ := hBA b hb
      exact hba.trans (le_csSup hAbdd haA)
    · have hBnbdd : ¬ BddAbove B := fun hBbdd ↦ hAbdd (hBbdd.mono hAB)
      rw [Real.sSup_of_not_bddAbove hAbdd, Real.sSup_of_not_bddAbove hBnbdd]
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨b, hb⟩ ↦ by
      obtain ⟨a, haA, _⟩ := hBA b hb
      exact hAne ⟨a, haA⟩
    rw [hAempty, hBempty]

/-- Equality of optimal separation values `v(Q⁺(S)) = v(Q(S))` on the interval box
`Ω = Set.Icc L U` for binary `X` and `S ⊆ [0, 1]^ι`. -/
theorem mpSepPlusVal_eq_mpSepVal_Icc {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) (hLU : L ≤ U) (hX : IsBinarySet X)
    (hS01 : ∀ y ∈ S, ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    mpSepPlusVal X L U S hS = mpSepVal X (Set.Icc L U) S hS := by
  let A : Set ℝ := {v | ∃ x ∈ X, mpSepPlusObj L U S hS x = v}
  let B : Set ℝ := {v | ∃ c ∈ Set.Icc L U, ∃ x ∈ X, mpSepObj S hS c x = v}
  have hAB : A ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨worstCost L U x, worstCost_mem_Icc_of_isBinary hLU (hX.isBinary hx), x, hx,
      mpSepObj_worstCost_eq_mpSepPlusObj L U hS (hX.isBinary hx)⟩
  have hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a := by
    rintro _ ⟨c, hc, x, hx, rfl⟩
    have hle := mpSepObj_le_mpSepPlusObj hS hc (hX.isBinary hx) hS01
    exact ⟨mpSepPlusObj L U S hS x, ⟨x, hx, rfl⟩, hle.1.trans_eq hle.2⟩
  rw [mpSepPlusVal_def, mpSepVal_def]
  exact sSup_eq_of_subset_of_forall_le hAB hBA

/-- If `(c, x)` is optimal for `Q(S)` on `Ω = Set.Icc L U`, `X` is binary, and `S ⊆ [0, 1]^ι`,
then `x` is optimal for `Q⁺(S)`. -/
theorem IsMpSepOptimal.to_isMpSepPlusOptimal {X : Set (ι → ℝ)} {L U : ι → ℝ}
    {S : Finset (ι → ℝ)} {hS : S.Nonempty} {c x : ι → ℝ}
    (hopt : IsMpSepOptimal X (Set.Icc L U) S hS c x) (hX : IsBinarySet X)
    (hS01 : ∀ y ∈ S, ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    IsMpSepPlusOptimal X L U S hS x := by
  have hLU : L ≤ U := hopt.mem_domain.1.trans hopt.mem_domain.2
  refine (isMpSepPlusOptimal_iff _ _ _ _ _ _).mpr ⟨hopt.mem_feasible, fun x' hx' ↦ ?_⟩
  have h1 : mpSepPlusObj L U S hS x' = mpSepObj S hS (worstCost L U x') x' :=
    (mpSepObj_worstCost_eq_mpSepPlusObj L U hS (hX.isBinary hx')).symm
  have h2 : mpSepObj S hS (worstCost L U x') x' ≤ mpSepObj S hS c x :=
    hopt.le (worstCost_mem_Icc_of_isBinary hLU (hX.isBinary hx')) hx'
  have h3 := mpSepObj_le_mpSepPlusObj hS hopt.mem_domain (hX.isBinary hopt.mem_feasible) hS01
  linarith

/-- If `x` is optimal for `Q⁺(S)`, `L ≤ U`, `X` is binary, and `S ⊆ [0, 1]^ι`, then
`(worstCost L U x, x)` is optimal for `Q(S)` on `Ω = Set.Icc L U`. -/
theorem IsMpSepPlusOptimal.worstCost_isMpSepOptimal {X : Set (ι → ℝ)} {L U : ι → ℝ}
    {S : Finset (ι → ℝ)} {hS : S.Nonempty} {x : ι → ℝ}
    (hopt : IsMpSepPlusOptimal X L U S hS x) (hLU : L ≤ U) (hX : IsBinarySet X)
    (hS01 : ∀ y ∈ S, ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    IsMpSepOptimal X (Set.Icc L U) S hS (worstCost L U x) x := by
  refine (isMpSepOptimal_iff _ _ _ _ _ _).mpr
    ⟨worstCost_mem_Icc_of_isBinary hLU (hX.isBinary hopt.mem), hopt.mem, fun c' hc' x' hx' ↦ ?_⟩
  have h1 := mpSepObj_le_mpSepPlusObj hS hc' (hX.isBinary hx') hS01
  have h2 : mpSepPlusObj L U S hS x' ≤ mpSepPlusObj L U S hS x := hopt.le hx'
  have h3 : mpSepObj S hS (worstCost L U x) x = mpSepPlusObj L U S hS x :=
    mpSepObj_worstCost_eq_mpSepPlusObj L U hS (hX.isBinary hopt.mem)
  linarith

end ReducedSeparation

/-! ### Pure `0-1` ILP reformulation of `Q⁺(S)` -/

section PureILP

/-- Linearization coefficient vector `f^y` with coordinates `(U j - L j) * y j`. -/
def mpSepPlusCoeff {ι : Type*} (L U y : ι → ℝ) (j : ι) : ℝ :=
  (U j - L j) * y j

lemma mpSepPlusCoeff_def {ι : Type*} (L U y : ι → ℝ) :
    mpSepPlusCoeff L U y = fun j ↦ (U j - L j) * y j := by rfl

@[grind =]
lemma mpSepPlusCoeff_apply {ι : Type*} (L U y : ι → ℝ) (j : ι) :
    mpSepPlusCoeff L U y j = (U j - L j) * y j := by rfl

variable {ι : Type*} [Fintype ι]

/-- Exact affine identity `worstCost L U x ⬝ᵥ y = U ⬝ᵥ y - mpSepPlusCoeff L U y ⬝ᵥ x`. -/
theorem worstCost_dotProduct_eq (L U x y : ι → ℝ) :
    worstCost L U x ⬝ᵥ y = U ⬝ᵥ y - mpSepPlusCoeff L U y ⬝ᵥ x := by
  simp only [dotProduct, worstCost_apply, mpSepPlusCoeff_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Feasibility predicate for the pure `0-1` ILP reformulation of `Q⁺(S)`: `x ∈ X` and
`σ + mpSepPlusCoeff L U y ⬝ᵥ x ≤ U ⬝ᵥ y` for all `y ∈ S`. -/
def IsMpSepPlusMILPFeasible (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (x : ι → ℝ) (σ : ℝ) : Prop :=
  x ∈ X ∧ ∀ y ∈ S, σ + mpSepPlusCoeff L U y ⬝ᵥ x ≤ U ⬝ᵥ y

lemma isMpSepPlusMILPFeasible_def (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (x : ι → ℝ) (σ : ℝ) :
    IsMpSepPlusMILPFeasible X L U S x σ =
      (x ∈ X ∧ ∀ y ∈ S, σ + mpSepPlusCoeff L U y ⬝ᵥ x ≤ U ⬝ᵥ y) := by rfl

@[grind =]
lemma isMpSepPlusMILPFeasible_iff (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (x : ι → ℝ) (σ : ℝ) :
    IsMpSepPlusMILPFeasible X L U S x σ ↔
      x ∈ X ∧ ∀ y ∈ S, σ + mpSepPlusCoeff L U y ⬝ᵥ x ≤ U ⬝ᵥ y := Iff.rfl

/-- Decision vector `x` of a pure `0-1` ILP-feasible pair lies in `X`. -/
theorem IsMpSepPlusMILPFeasible.mem {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    {x : ι → ℝ} {σ : ℝ} (h : IsMpSepPlusMILPFeasible X L U S x σ) : x ∈ X := h.1

/-- Linearized epigraph constraint `σ + mpSepPlusCoeff L U y ⬝ᵥ x ≤ U ⬝ᵥ y` for `y ∈ S`. -/
theorem IsMpSepPlusMILPFeasible.le {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    {x : ι → ℝ} {σ : ℝ} (h : IsMpSepPlusMILPFeasible X L U S x σ) {y : ι → ℝ} (hy : y ∈ S) :
    σ + mpSepPlusCoeff L U y ⬝ᵥ x ≤ U ⬝ᵥ y := h.2 y hy

/-- Equivalent epigraph bound `σ ≤ worstCost L U x ⬝ᵥ y` for `y ∈ S` in a feasible pair. -/
theorem IsMpSepPlusMILPFeasible.le_worstCost_dotProduct {X : Set (ι → ℝ)} {L U : ι → ℝ}
    {S : Finset (ι → ℝ)} {x : ι → ℝ} {σ : ℝ} (h : IsMpSepPlusMILPFeasible X L U S x σ)
    {y : ι → ℝ} (hy : y ∈ S) : σ ≤ worstCost L U x ⬝ᵥ y := by
  rw [worstCost_dotProduct_eq]
  linarith [h.le hy]

/-- Objective function `σ - L ⬝ᵥ x` of the pure `0-1` ILP reformulation of `Q⁺(S)`. -/
def mpSepPlusMILPObj (L x : ι → ℝ) (σ : ℝ) : ℝ := σ - L ⬝ᵥ x

lemma mpSepPlusMILPObj_def (L x : ι → ℝ) (σ : ℝ) :
    mpSepPlusMILPObj L x σ = σ - L ⬝ᵥ x := by rfl

/-- Optimality predicate for the pure `0-1` ILP reformulation of `Q⁺(S)`. -/
def IsMpSepPlusMILPOptimal (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (x : ι → ℝ) (σ : ℝ) : Prop :=
  IsMpSepPlusMILPFeasible X L U S x σ ∧
    ∀ x' σ', IsMpSepPlusMILPFeasible X L U S x' σ' →
      mpSepPlusMILPObj L x' σ' ≤ mpSepPlusMILPObj L x σ

lemma isMpSepPlusMILPOptimal_def (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ))
    (x : ι → ℝ) (σ : ℝ) :
    IsMpSepPlusMILPOptimal X L U S x σ =
      (IsMpSepPlusMILPFeasible X L U S x σ ∧
        ∀ x' σ', IsMpSepPlusMILPFeasible X L U S x' σ' →
          mpSepPlusMILPObj L x' σ' ≤ mpSepPlusMILPObj L x σ) := by rfl

@[grind =]
lemma isMpSepPlusMILPOptimal_iff_feas_and_le (X : Set (ι → ℝ)) (L U : ι → ℝ)
    (S : Finset (ι → ℝ)) (x : ι → ℝ) (σ : ℝ) :
    IsMpSepPlusMILPOptimal X L U S x σ ↔
      IsMpSepPlusMILPFeasible X L U S x σ ∧
        ∀ x' σ', IsMpSepPlusMILPFeasible X L U S x' σ' →
          mpSepPlusMILPObj L x' σ' ≤ mpSepPlusMILPObj L x σ := Iff.rfl

/-- Any pure `0-1` ILP-optimal pair `(x, σ)` is feasible. -/
theorem IsMpSepPlusMILPOptimal.to_isMpSepPlusMILPFeasible {X : Set (ι → ℝ)} {L U : ι → ℝ}
    {S : Finset (ι → ℝ)} {x : ι → ℝ} {σ : ℝ} (h : IsMpSepPlusMILPOptimal X L U S x σ) :
    IsMpSepPlusMILPFeasible X L U S x σ := h.1

/-- Feasible upper bound: every pure `0-1` ILP-feasible pair `(x, σ)` satisfies
`mpSepPlusMILPObj L x σ ≤ mpSepPlusObj L U S hS x`. -/
theorem IsMpSepPlusMILPFeasible.obj_le_mpSepPlusObj {X : Set (ι → ℝ)} {L U : ι → ℝ}
    {S : Finset (ι → ℝ)} (hS : S.Nonempty) {x : ι → ℝ} {σ : ℝ}
    (hfeas : IsMpSepPlusMILPFeasible X L U S x σ) :
    mpSepPlusMILPObj L x σ ≤ mpSepPlusObj L U S hS x := by
  have hσ : σ ≤ S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) :=
    Finset.le_inf' hS _ fun y hy ↦ hfeas.le_worstCost_dotProduct hy
  rw [mpSepPlusMILPObj_def, mpSepPlusObj_def]
  linarith

/-- Canonical lifting of `x ∈ X` into pure `0-1` ILP feasibility with
`σ := S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y)`. -/
theorem isMpSepPlusMILPFeasible_canonical {X : Set (ι → ℝ)} (L U : ι → ℝ) {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) {x : ι → ℝ} (hx : x ∈ X) :
    IsMpSepPlusMILPFeasible X L U S x (S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y)) := by
  refine (isMpSepPlusMILPFeasible_iff _ _ _ _ _ _).mpr ⟨hx, fun y hy ↦ ?_⟩
  have hle : S.inf' hS (fun z ↦ worstCost L U x ⬝ᵥ z) ≤ worstCost L U x ⬝ᵥ y :=
    Finset.inf'_le (fun z ↦ worstCost L U x ⬝ᵥ z) hy
  rw [worstCost_dotProduct_eq] at hle
  linarith

/-- Exact optimality characterization for the pure `0-1` ILP reformulation of `Q⁺(S)`. -/
theorem isMpSepPlusMILPOptimal_iff {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) {x : ι → ℝ} {σ : ℝ} :
    IsMpSepPlusMILPOptimal X L U S x σ ↔
      IsMpSepPlusOptimal X L U S hS x ∧
        σ = S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) := by
  constructor
  · intro hopt
    have hfeas := hopt.to_isMpSepPlusMILPFeasible
    have hcanon := isMpSepPlusMILPFeasible_canonical L U hS hfeas.mem
    have hle1 := hfeas.obj_le_mpSepPlusObj hS
    have hle2 := hopt.2 _ _ hcanon
    rw [mpSepPlusMILPObj_def, mpSepPlusObj_def] at hle1
    rw [mpSepPlusMILPObj_def, mpSepPlusMILPObj_def] at hle2
    have hσeq : σ = S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y) := by linarith
    refine ⟨(isMpSepPlusOptimal_iff _ _ _ _ _ _).mpr ⟨hfeas.mem, fun x' hx' ↦ ?_⟩, hσeq⟩
    have hopt' := hopt.2 _ _ (isMpSepPlusMILPFeasible_canonical L U hS hx')
    rw [mpSepPlusMILPObj_def, mpSepPlusMILPObj_def] at hopt'
    rw [mpSepPlusObj_def, mpSepPlusObj_def]
    linarith
  · rintro ⟨hsep, hσ⟩
    have hfeas : IsMpSepPlusMILPFeasible X L U S x σ := by
      rw [hσ]
      exact isMpSepPlusMILPFeasible_canonical L U hS hsep.mem
    refine (isMpSepPlusMILPOptimal_iff_feas_and_le _ _ _ _ _ _).mpr
      ⟨hfeas, fun x' σ' hfeas' ↦ ?_⟩
    have h1 := hfeas'.obj_le_mpSepPlusObj hS
    have h2 := hsep.le hfeas'.mem
    have hobj : mpSepPlusObj L U S hS x = mpSepPlusMILPObj L x σ := by
      rw [mpSepPlusObj_def, mpSepPlusMILPObj_def, hσ]
    linarith

/-- Supremum objective value of the pure `0-1` ILP reformulation of `Q⁺(S)`. -/
noncomputable def mpSepPlusMILPVal (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ)) : ℝ :=
  sSup {v | ∃ x σ, IsMpSepPlusMILPFeasible X L U S x σ ∧ mpSepPlusMILPObj L x σ = v}

lemma mpSepPlusMILPVal_def (X : Set (ι → ℝ)) (L U : ι → ℝ) (S : Finset (ι → ℝ)) :
    mpSepPlusMILPVal X L U S =
      sSup {v | ∃ x σ, IsMpSepPlusMILPFeasible X L U S x σ ∧ mpSepPlusMILPObj L x σ = v} := by rfl

/-- Exact equality of supremum objective values between the pure `0-1` ILP reformulation and
`Q⁺(S)`. -/
theorem mpSepPlusMILPVal_eq_mpSepPlusVal {X : Set (ι → ℝ)} {L U : ι → ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) :
    mpSepPlusMILPVal X L U S = mpSepPlusVal X L U S hS := by
  let A : Set ℝ := {v | ∃ x ∈ X, mpSepPlusObj L U S hS x = v}
  let B : Set ℝ :=
    {v | ∃ x σ, IsMpSepPlusMILPFeasible X L U S x σ ∧ mpSepPlusMILPObj L x σ = v}
  have hAB : A ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, S.inf' hS (fun y ↦ worstCost L U x ⬝ᵥ y),
      isMpSepPlusMILPFeasible_canonical L U hS hx, rfl⟩
  have hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a := by
    rintro _ ⟨x, σ, hfeas, rfl⟩
    exact ⟨mpSepPlusObj L U S hS x, ⟨x, hfeas.mem, rfl⟩, hfeas.obj_le_mpSepPlusObj hS⟩
  rw [mpSepPlusMILPVal_def, mpSepPlusVal_def]
  exact (sSup_eq_of_subset_of_forall_le hAB hBA).symm

end PureILP

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma isBinarySet_fin2_basis :
    IsBinarySet ({![(1 : ℝ), 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  refine (isBinarySet_iff _).mpr fun x hx j ↦ ?_
  rcases hx with rfl | rfl <;> fin_cases j <;> simp [isBinary_iff]

private lemma isBinarySet_fin2_basis_and_one :
    IsBinarySet ({![(1 : ℝ), 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := by
  refine (isBinarySet_iff _).mpr fun x hx j ↦ ?_
  rcases hx with rfl | rfl | rfl <;> fin_cases j <;> simp [isBinary_iff]

private lemma isBinary_fin2_e01 :
    (∀ j : Fin 2, IsBinary ((![(0 : ℝ), 1]) j)) := fun j ↦ by
  fin_cases j <;> simp [isBinary_iff]

/-- Positive and negative `Fin 2` witnesses for `worstCost` and
`exists_isCombOptimal_Icc_iff_worstCost` on `L = ![1, 1]`, `U = ![3, 3]`. -/
private theorem fin2_worstCost_witnesses :
    let L : Fin 2 → ℝ := ![1, 1]
    let U : Fin 2 → ℝ := ![3, 3]
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let X' : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![1, 1]}
    worstCost L U ![0, 1] = ![3, 1] ∧
      worstCost L U ![0, 1] ∈ Set.Icc L U ∧
      worstCost L U ![0, 1] ⬝ᵥ ![0, 1] = L ⬝ᵥ ![0, 1] ∧
      (∃ c ∈ Set.Icc L U, IsCombOptimal X c ![1, 0]) ∧
      worstCost L U ![2, 0] ∉ Set.Icc L U ∧
      worstCost L U ![1 / 2, 1 / 2] ⬝ᵥ ![1 / 2, 1 / 2] ≠ L ⬝ᵥ ![1 / 2, 1 / 2] ∧
      ¬ (∃ c ∈ Set.Icc L U, IsCombOptimal X' c ![1, 1]) := by
  intro L U X X'
  have hLU : L ≤ U := fun j ↦ by fin_cases j <;> norm_num [L, U]
  have hwc01 : worstCost L U ![0, 1] = ![3, 1] := by
    ext j
    fin_cases j <;> simp only [worstCost_apply, L, U] <;> norm_num
  have hwc10 : IsCombOptimal X (worstCost L U ![1, 0]) ![1, 0] := by
    refine (isCombOptimal_iff _ _ _).mpr ⟨by simp [X], fun x' hx' ↦ ?_⟩
    rcases hx' with rfl | rfl <;>
      simp only [dotProduct, Fin.sum_univ_two, worstCost_apply, L, U, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      norm_num
  have hcomb10 : ∃ c ∈ Set.Icc L U, IsCombOptimal X c ![1, 0] :=
    (exists_isCombOptimal_Icc_iff_worstCost hLU isBinarySet_fin2_basis (by simp)).mpr hwc10
  refine ⟨hwc01, worstCost_mem_Icc_of_isBinary hLU isBinary_fin2_e01,
    worstCost_dotProduct_self_of_isBinary isBinary_fin2_e01, hcomb10, ?_, ?_, ?_⟩
  · intro hmem
    have h0 : L 0 ≤ worstCost L U ![2, 0] 0 := hmem.1 0
    simp only [worstCost_apply, L, U, Matrix.cons_val_zero] at h0
    norm_num at h0
  · simp only [dotProduct, Fin.sum_univ_two, worstCost_apply, L, U, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · rw [exists_isCombOptimal_Icc_iff_worstCost hLU isBinarySet_fin2_basis_and_one (by simp)]
    intro hopt
    have hle := hopt.le_dotProduct (x' := ![1, 0]) (by simp)
    simp only [dotProduct, Fin.sum_univ_two, worstCost_apply, L, U, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle
    norm_num at hle

/-- Positive and negative `Fin 2` witnesses for `IsMpSepPlusOptimal` over `X = {![1, 0], ![0, 1]}`,
`L = ![1, 1]`, `U = ![3, 3]`, and `S = {![1, 0]}`. -/
private theorem fin2_isMpSepPlusOptimal_witnesses :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let L : Fin 2 → ℝ := ![1, 1]
    let U : Fin 2 → ℝ := ![3, 3]
    let hS : ({![(1 : ℝ), 0]} : Finset (Fin 2 → ℝ)).Nonempty := Finset.singleton_nonempty _
    mpSepPlusObj L U {![1, 0]} hS ![0, 1] = 2 ∧
      IsMpSepPlusOptimal X L U {![1, 0]} hS ![0, 1] ∧
      IsMpSepOptimal X (Set.Icc L U) {![1, 0]} hS ![3, 1] ![0, 1] ∧
      ¬ IsMpSepPlusOptimal X L U {![1, 0]} hS ![1, 0] ∧
      ¬ IsMpSepPlusOptimal X L U {![1, 0]} hS ![1, 1] := by
  intro X L U hS
  have hobj01 : mpSepPlusObj L U {![1, 0]} hS ![0, 1] = 2 := by
    simp only [mpSepPlusObj_def, Finset.inf'_singleton, dotProduct, Fin.sum_univ_two,
      worstCost_apply, L, U, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hoptPlus : IsMpSepPlusOptimal X L U {![1, 0]} hS ![0, 1] := by
    refine (isMpSepPlusOptimal_iff _ _ _ _ _ _).mpr ⟨by simp [X], fun x' hx' ↦ ?_⟩
    rcases hx' with rfl | rfl <;>
      simp only [mpSepPlusObj_def, Finset.inf'_singleton, dotProduct, Fin.sum_univ_two,
        worstCost_apply, L, U, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hLU : L ≤ U := fun j ↦ by fin_cases j <;> norm_num [L, U]
  have hS01 : ∀ y ∈ ({![(1 : ℝ), 0]} : Finset (Fin 2 → ℝ)), ∀ j : Fin 2,
      y j ∈ Set.Icc (0 : ℝ) 1 := by
    intro y hy j
    rw [Finset.mem_singleton] at hy
    subst hy
    fin_cases j <;> simp
  have hoptQ : IsMpSepOptimal X (Set.Icc L U) {![1, 0]} hS ![3, 1] ![0, 1] := by
    have hwc : worstCost L U ![0, 1] = ![3, 1] := fin2_worstCost_witnesses.1
    rw [← hwc]
    exact hoptPlus.worstCost_isMpSepOptimal hLU isBinarySet_fin2_basis hS01
  refine ⟨hobj01, hoptPlus, hoptQ, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := h.le (x' := ![0, 1]) (by simp [X])
    simp only [mpSepPlusObj_def, Finset.inf'_singleton, dotProduct, Fin.sum_univ_two,
      worstCost_apply, L, U, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  · rcases h.mem with h0 | h1
    · have h01 := congrFun h0 1; norm_num at h01
    · have h10 := congrFun h1 0; norm_num at h10

/-- Positive and negative `Fin 2` witnesses for `IsMpSepPlusMILPFeasible` and
`IsMpSepPlusMILPOptimal` over `X = {![1, 0], ![0, 1]}`, `L = ![1, 1]`, `U = ![3, 3]`, and
`S = {![1, 0]}`. -/
private theorem fin2_isMpSepPlusMILPFeasible_witnesses :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let L : Fin 2 → ℝ := ![1, 1]
    let U : Fin 2 → ℝ := ![3, 3]
    IsMpSepPlusMILPFeasible X L U {![1, 0]} ![0, 1] 3 ∧
      IsMpSepPlusMILPOptimal X L U {![1, 0]} ![0, 1] 3 ∧
      ¬ IsMpSepPlusMILPFeasible X L U {![1, 0]} ![0, 1] 4 ∧
      ¬ IsMpSepPlusMILPFeasible X L U {![1, 0]} ![1, 0] 2 ∧
      ¬ IsMpSepPlusMILPFeasible X L U {![1, 0]} ![1, 1] 0 ∧
      ¬ IsMpSepPlusMILPOptimal X L U {![1, 0]} ![0, 1] 2 := by
  intro X L U
  have hS : ({![(1 : ℝ), 0]} : Finset (Fin 2 → ℝ)).Nonempty := Finset.singleton_nonempty _
  have hopt : IsMpSepPlusMILPOptimal X L U {![1, 0]} ![0, 1] 3 := by
    rw [isMpSepPlusMILPOptimal_iff hS]
    refine ⟨fin2_isMpSepPlusOptimal_witnesses.2.1, ?_⟩
    simp only [Finset.inf'_singleton, dotProduct, Fin.sum_univ_two, worstCost_apply, L, U,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hopt.to_isMpSepPlusMILPFeasible, hopt, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := h.le (y := ![1, 0]) (by simp)
    simp only [dotProduct, Fin.sum_univ_two, mpSepPlusCoeff_apply, L, U, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle
    norm_num at hle
  · have hle := h.le (y := ![1, 0]) (by simp)
    simp only [dotProduct, Fin.sum_univ_two, mpSepPlusCoeff_apply, L, U, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle
    norm_num at hle
  · rcases h.mem with h0 | h1
    · have h01 := congrFun h0 1; norm_num at h01
    · have h10 := congrFun h1 0; norm_num at h10
  · rw [isMpSepPlusMILPOptimal_iff hS] at h
    have hσ := h.2
    simp only [Finset.inf'_singleton, dotProduct, Fin.sum_univ_two, worstCost_apply, L, U,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hσ
    norm_num at hσ

end Witnesses

end PaperLib.Optimization
