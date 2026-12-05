module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Multiparametric 0--1 Combinatorial Optimization and Algorithm A-$Q$

Foundational theory of Crema's separation-based multiparametric 0--1 combinatorial optimization
framework over finite index types `ι`, formalized under standard Lean axioms:

1. **Binary vector sets (`PaperLib.Optimization.IsBinarySet`)**: `X ⊆ {0, 1}^ι`, finiteness
   (`PaperLib.Optimization.finite_of_isBinarySet`), and cardinality bound `2 ^ Fintype.card ι`
   (`PaperLib.Optimization.card_le_two_pow_of_forall_isBinary`).
2. **Combinatorial minimization (`PaperLib.Optimization.IsCombOptimal`,
   `PaperLib.Optimization.combOptVal`)**: parameterized problems `P(c) : min_{x ∈ X} c ⬝ᵥ x`,
   attainment, lower bounds, and existence for nonempty finite and binary sets.
3. **`(ε, Ω)`-optimal multiparametric solutions (`PaperLib.Optimization.IsEpsOMPS`)**: finite
   nonempty portfolios `S ⊆ X` within additive optimality gap `ε` across `Ω`, and `Finset.inf'`
   characterization (`PaperLib.Optimization.isEpsOMPS_iff_inf'_sub_le`).
4. **Separation problem `Q(S)` and Algorithm `A-Q`**: `PaperLib.Optimization.mpSepObj`,
   `PaperLib.Optimization.IsMpSepOptimal`, `PaperLib.Optimization.mpSepVal`, separation upper
   bounds, optimality of `x*` for `P(c*)`, non-membership `x* ∉ S`, existence on compact `Ω` and
   finite `X`, recursive solver `PaperLib.Optimization.aqIter` / `PaperLib.Optimization.aqSolve`,
   and step-relation termination `PaperLib.Optimization.isEpsOMPS_of_aqStep_terminates`.
5. **Exact Big-$M$ MILP linearization of `Q(S)`**:
   `PaperLib.Optimization.IsMpSepMILPFeasible`, `PaperLib.Optimization.mpSepMILPObj`,
   `PaperLib.Optimization.IsMpSepMILPOptimal`, feasible upper bound
   `PaperLib.Optimization.IsMpSepMILPFeasible.obj_le_mpSepObj`, exact optimality equivalence
   `PaperLib.Optimization.isMpSepMILPOptimal_iff`, and supremum equality
   `PaperLib.Optimization.mpSepMILPVal_eq_mpSepVal`.

Internal `private` witnesses on `Fin 2` verify positive and negative instances of `IsCombOptimal`,
`IsEpsOMPS`, `IsMpSepOptimal`, and `IsMpSepMILPFeasible`.

## Main definitions

- `PaperLib.Optimization.IsBinarySet`: predicate `X ⊆ {0, 1}^ι`.
- `PaperLib.Optimization.IsCombOptimal`, `PaperLib.Optimization.combOptVal`: optimality and
  optimal objective value for `P(c)`.
- `PaperLib.Optimization.IsEpsOMPS`: `(ε, Ω)`-optimal multiparametric solutions (`(ε, Ω)`-omps).
- `PaperLib.Optimization.mpSepObj`, `PaperLib.Optimization.IsMpSepOptimal`,
  `PaperLib.Optimization.mpSepVal`: separation problem `Q(S)` objective, optimality, and value.
- `PaperLib.Optimization.aqIter`, `PaperLib.Optimization.aqSolve`,
  `PaperLib.Optimization.IsAqStep`: recursive Algorithm `A-Q` and its step transition relation.
- `PaperLib.Optimization.IsMpSepMILPFeasible`, `PaperLib.Optimization.mpSepMILPObj`,
  `PaperLib.Optimization.IsMpSepMILPOptimal`, `PaperLib.Optimization.mpSepMILPVal`: Big-$M$ MILP
  linearization of `Q(S)`.

## Main results

- `PaperLib.Optimization.finite_of_isBinarySet`,
  `PaperLib.Optimization.card_le_two_pow_of_forall_isBinary`,
  `PaperLib.Optimization.exists_isCombOptimal_of_finite`,
  `PaperLib.Optimization.IsBinarySet.exists_isCombOptimal`: finiteness, `2 ^ Fintype.card ι`
  cardinality bound, and attainment of optima for `P(c)`.
- `PaperLib.Optimization.isEpsOMPS_iff_inf'_sub_le`: `Finset.inf'` characterization of `IsEpsOMPS`.
- `PaperLib.Optimization.isEpsOMPS_of_forall_mpSepObj_le`,
  `PaperLib.Optimization.isEpsOMPS_of_mpSepVal_le`,
  `PaperLib.Optimization.IsMpSepOptimal.isCombOptimal`,
  `PaperLib.Optimization.IsMpSepOptimal.notMem_of_lt`,
  `PaperLib.Optimization.exists_isMpSepOptimal_of_isCompact`: separation bounds, optimality of
  `x*` for `P(c*)`, strict-separation non-membership, and existence on compact `Ω`.
- `PaperLib.Optimization.aqSolve_isEpsOMPS`, `PaperLib.Optimization.aqSolve_card_le`,
  `PaperLib.Optimization.aqSolve_card_le_two_pow`,
  `PaperLib.Optimization.isEpsOMPS_of_aqStep_terminates`: correctness and finite termination of
  Algorithm `A-Q`.
- `PaperLib.Optimization.IsMpSepMILPFeasible.obj_le_mpSepObj`,
  `PaperLib.Optimization.isMpSepMILPOptimal_iff`,
  `PaperLib.Optimization.mpSepMILPVal_eq_mpSepVal`: exact equivalence between the Big-$M$ MILP
  linearization and `Q(S)`.

## References

- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI: 10.1002/9781118627372.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  DOI: 10.1007/978-3-319-11008-0.
- J. P. Evans and R. E. Steuer, "A revised simplex method for linear multiple objective programs",
  *Mathematical Programming*, 1973, DOI: 10.1007/bf01580111.
- M. Ehrgott, J. Ide, and A. Schöbel, "Minmax robustness for multi-objective optimization
  problems", *European Journal of Operational Research*, 2014, DOI: 10.1016/j.ejor.2014.03.013.
- A. Crema (2000), DOI: 10.1016/s0377-2217(99)00193-9.
- A. Crema (2002), DOI: 10.1016/s0377-2217(01)00163-1.
-/

public section

open Optimization (IsBinary isBinary_iff)

namespace PaperLib.Optimization

/-! ### Binary vector sets -/

section BinaryVec

/-- A set `X ⊆ ι → ℝ` is a *binary vector set* (`X ⊆ {0, 1}^ι`) if every coordinate of every
`x ∈ X` satisfies `IsBinary (x j)`. -/
def IsBinarySet {ι : Type*} (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ j, IsBinary (x j)

lemma isBinarySet_def {ι : Type*} (X : Set (ι → ℝ)) :
    IsBinarySet X = (∀ x ∈ X, ∀ j, IsBinary (x j)) := by rfl

@[grind =]
lemma isBinarySet_iff {ι : Type*} (X : Set (ι → ℝ)) :
    IsBinarySet X ↔ ∀ x ∈ X, ∀ j, IsBinary (x j) := Iff.rfl

/-- Every coordinate of a vector in a binary vector set is binary. -/
theorem IsBinarySet.isBinary {ι : Type*} {X : Set (ι → ℝ)} (hX : IsBinarySet X)
    {x : ι → ℝ} (hx : x ∈ X) (j : ι) : IsBinary (x j) := hX x hx j

/-- Subsets of binary vector sets are binary vector sets. -/
theorem IsBinarySet.subset {ι : Type*} {X Y : Set (ι → ℝ)} (hY : IsBinarySet Y)
    (hXY : X ⊆ Y) : IsBinarySet X := fun x hx ↦ hY x (hXY hx)

/-- Over a finite index type `ι`, every binary vector set `X ⊆ ι → ℝ` is finite. -/
theorem finite_of_isBinarySet {ι : Type*} [Finite ι] {X : Set (ι → ℝ)} (hX : IsBinarySet X) :
    X.Finite := by
  have hsub : X ⊆ Set.univ.pi fun _ : ι ↦ ({0, 1} : Set ℝ) := fun x hx j _ ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (isBinary_iff (x j)).mp (hX x hx j)
  exact Set.Finite.subset (Set.Finite.pi fun _ ↦ (Set.finite_singleton 1).insert 0) hsub

/-- Over a finite index type `ι`, any finset `S : Finset (ι → ℝ)` of binary vectors has
cardinality at most `2 ^ Fintype.card ι`. -/
theorem card_le_two_pow_of_forall_isBinary {ι : Type*} [Fintype ι] {S : Finset (ι → ℝ)}
    (hS : ∀ x ∈ S, ∀ j, IsBinary (x j)) : S.card ≤ 2 ^ Fintype.card ι := by
  classical
  let φ : (ι → ℝ) → (ι → Bool) := fun x j ↦ decide (x j = 1)
  have hinj : Set.InjOn φ ↑S := by
    intro x hx y hy hxy
    ext j
    have hxj : φ x j = φ y j := congrFun hxy j
    rcases (isBinary_iff (x j)).mp (hS x hx j) with hx0 | hx1 <;>
      rcases (isBinary_iff (y j)).mp (hS y hy j) with hy0 | hy1
    · rw [hx0, hy0]
    · simp [φ, hx0, hy1] at hxj
    · simp [φ, hx1, hy0] at hxj
    · rw [hx1, hy1]
  simpa [Fintype.card_pi, Fintype.card_bool] using
    Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj

end BinaryVec

/-! ### Combinatorial minimization problems -/

section CombOptimal

variable {ι : Type*} [Fintype ι]

/-- `x` is optimal for the combinatorial minimization problem `P(c)` over `X` if `x ∈ X` and
`c ⬝ᵥ x ≤ c ⬝ᵥ x'` for every `x' ∈ X`. -/
def IsCombOptimal (X : Set (ι → ℝ)) (c x : ι → ℝ) : Prop :=
  x ∈ X ∧ ∀ x' ∈ X, c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isCombOptimal_def (X : Set (ι → ℝ)) (c x : ι → ℝ) :
    IsCombOptimal X c x = (x ∈ X ∧ ∀ x' ∈ X, c ⬝ᵥ x ≤ c ⬝ᵥ x') := by rfl

@[grind =]
lemma isCombOptimal_iff (X : Set (ι → ℝ)) (c x : ι → ℝ) :
    IsCombOptimal X c x ↔ x ∈ X ∧ ∀ x' ∈ X, c ⬝ᵥ x ≤ c ⬝ᵥ x' := Iff.rfl

/-- An optimal vector for `P(c)` on `X` belongs to `X`. -/
theorem IsCombOptimal.mem {X : Set (ι → ℝ)} {c x : ι → ℝ} (hx : IsCombOptimal X c x) :
    x ∈ X := hx.1

/-- An optimal vector for `P(c)` on `X` minimizes `c ⬝ᵥ ·` over `X`. -/
theorem IsCombOptimal.le_dotProduct {X : Set (ι → ℝ)} {c x : ι → ℝ} (hx : IsCombOptimal X c x)
    {x' : ι → ℝ} (hx' : x' ∈ X) : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

/-- Optimal objective value `v(P(c)) = sInf ((c ⬝ᵥ ·) '' X)` of the combinatorial minimization
problem `P(c)` over `X`. -/
noncomputable def combOptVal (X : Set (ι → ℝ)) (c : ι → ℝ) : ℝ := sInf ((c ⬝ᵥ ·) '' X)

lemma combOptVal_def (X : Set (ι → ℝ)) (c : ι → ℝ) :
    combOptVal X c = sInf ((c ⬝ᵥ ·) '' X) := by rfl

/-- Any optimal solution `x` for `P(c)` on `X` attains `combOptVal X c`. -/
theorem IsCombOptimal.dotProduct_eq_combOptVal {X : Set (ι → ℝ)} {c x : ι → ℝ}
    (hx : IsCombOptimal X c x) :
    c ⬝ᵥ x = combOptVal X c := by
  have hleast : IsLeast ((c ⬝ᵥ ·) '' X) (c ⬝ᵥ x) := by
    refine ⟨⟨x, hx.mem, rfl⟩, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    exact hx.le_dotProduct hx'
  exact hleast.csInf_eq.symm

/-- Lower bound `combOptVal X c ≤ c ⬝ᵥ x` for `x ∈ X` whenever `(c ⬝ᵥ ·) '' X` is bounded
below. -/
theorem combOptVal_le_of_mem {X : Set (ι → ℝ)} {c : ι → ℝ}
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' X)) {x : ι → ℝ} (hx : x ∈ X) :
    combOptVal X c ≤ c ⬝ᵥ x := csInf_le hbdd ⟨x, hx, rfl⟩

/-- Lower bound `combOptVal X c ≤ c ⬝ᵥ x` for finite `X`. -/
theorem combOptVal_le_of_finite {X : Set (ι → ℝ)} (hfin : X.Finite) (c : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ X) : combOptVal X c ≤ c ⬝ᵥ x :=
  combOptVal_le_of_mem (hfin.image (c ⬝ᵥ ·)).bddBelow hx

/-- Every finite nonempty set `X ⊆ ι → ℝ` admits an optimal solution for `P(c)`. -/
theorem exists_isCombOptimal_of_finite {X : Set (ι → ℝ)} (hfin : X.Finite) (hne : X.Nonempty)
    (c : ι → ℝ) :
    ∃ x, IsCombOptimal X c x := by
  classical
  let Xf := hfin.toFinset
  have hXf : Xf.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨x, hxXf, hmin⟩ := Finset.exists_min_image Xf (c ⬝ᵥ ·) hXf
  exact ⟨x, hfin.mem_toFinset.mp hxXf, fun x' hx' ↦ hmin x' (hfin.mem_toFinset.mpr hx')⟩

/-- Every nonempty binary vector set `X ⊆ {0, 1}^ι` admits an optimal solution for `P(c)`. -/
theorem IsBinarySet.exists_isCombOptimal {X : Set (ι → ℝ)} (hbin : IsBinarySet X)
    (hne : X.Nonempty) (c : ι → ℝ) :
    ∃ x, IsCombOptimal X c x :=
  exists_isCombOptimal_of_finite (finite_of_isBinarySet hbin) hne c

end CombOptimal

/-! ### `(ε, Ω)`-optimal multiparametric solutions -/

section EpsOMPS

variable {ι : Type*} [Fintype ι]

/-- A finite nonempty portfolio `S : Finset (ι → ℝ)` is an *(ε, Ω)-optimal multiparametric
solution* (`(ε, Ω)`-omps) for `(X, Ω)` if `S ⊆ X` and for every `c ∈ Ω` there exists `x ∈ S`
with `c ⬝ᵥ x - combOptVal X c ≤ ε`. -/
def IsEpsOMPS (X Ω : Set (ι → ℝ)) (ε : ℝ) (S : Finset (ι → ℝ)) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, x ∈ X) ∧ ∀ c ∈ Ω, ∃ x ∈ S, c ⬝ᵥ x - combOptVal X c ≤ ε

lemma isEpsOMPS_def (X Ω : Set (ι → ℝ)) (ε : ℝ) (S : Finset (ι → ℝ)) :
    IsEpsOMPS X Ω ε S =
      (S.Nonempty ∧ (∀ x ∈ S, x ∈ X) ∧ ∀ c ∈ Ω, ∃ x ∈ S, c ⬝ᵥ x - combOptVal X c ≤ ε) := by rfl

@[grind =]
lemma isEpsOMPS_iff (X Ω : Set (ι → ℝ)) (ε : ℝ) (S : Finset (ι → ℝ)) :
    IsEpsOMPS X Ω ε S ↔
      S.Nonempty ∧ (∀ x ∈ S, x ∈ X) ∧ ∀ c ∈ Ω, ∃ x ∈ S, c ⬝ᵥ x - combOptVal X c ≤ ε := Iff.rfl

/-- An `(ε, Ω)`-omps `S` is nonempty. -/
theorem IsEpsOMPS.nonempty {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (h : IsEpsOMPS X Ω ε S) : S.Nonempty := h.1

/-- Every vector in an `(ε, Ω)`-omps for `(X, Ω)` belongs to `X`. -/
theorem IsEpsOMPS.mem_feasible {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (h : IsEpsOMPS X Ω ε S) {x : ι → ℝ} (hx : x ∈ S) : x ∈ X := h.2.1 x hx

/-- Equivalence between `IsEpsOMPS` and the `Finset.inf'` optimality-gap inequality
`S.inf' hS (fun x ↦ c ⬝ᵥ x) - combOptVal X c ≤ ε` across `c ∈ Ω`. -/
theorem isEpsOMPS_iff_inf'_sub_le {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) :
    IsEpsOMPS X Ω ε S ↔
      (∀ x ∈ S, x ∈ X) ∧ ∀ c ∈ Ω, S.inf' hS (fun x ↦ c ⬝ᵥ x) - combOptVal X c ≤ ε := by
  refine ⟨fun ⟨_, hSX, hgap⟩ ↦ ⟨hSX, fun c hc ↦ ?_⟩, fun ⟨hSX, hgap⟩ ↦ ⟨hS, hSX, fun c hc ↦ ?_⟩⟩
  · obtain ⟨x, hxS, hxle⟩ := hgap c hc
    exact (sub_le_sub_right (Finset.inf'_le (fun y ↦ c ⬝ᵥ y) hxS) (combOptVal X c)).trans hxle
  · obtain ⟨x, hxS, hxeq⟩ := Finset.exists_mem_eq_inf' hS (fun y ↦ c ⬝ᵥ y)
    refine ⟨x, hxS, ?_⟩
    rw [← hxeq]
    exact hgap c hc

/-- `Finset.inf'` optimality-gap bound for an `(ε, Ω)`-omps. -/
theorem IsEpsOMPS.inf'_sub_le {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (h : IsEpsOMPS X Ω ε S) {c : ι → ℝ} (hc : c ∈ Ω) :
    S.inf' h.nonempty (fun x ↦ c ⬝ᵥ x) - combOptVal X c ≤ ε :=
  ((isEpsOMPS_iff_inf'_sub_le h.nonempty).mp h).2 c hc

/-- Monotonicity of `IsEpsOMPS` with respect to the additive tolerance `ε`. -/
theorem IsEpsOMPS.mono_eps {X Ω : Set (ι → ℝ)} {ε₁ ε₂ : ℝ} {S : Finset (ι → ℝ)}
    (h : IsEpsOMPS X Ω ε₁ S) (hε : ε₁ ≤ ε₂) : IsEpsOMPS X Ω ε₂ S :=
  ⟨h.1, h.2.1, fun c hc ↦ let ⟨x, hxS, hxle⟩ := h.2.2 c hc; ⟨x, hxS, hxle.trans hε⟩⟩

/-- Enlarging an `(ε, Ω)`-omps within `X` preserves `IsEpsOMPS`. -/
theorem IsEpsOMPS.mono_finset {X Ω : Set (ι → ℝ)} {ε : ℝ} {S₁ S₂ : Finset (ι → ℝ)}
    (h : IsEpsOMPS X Ω ε S₁) (hsub : S₁ ⊆ S₂) (hS₂X : ∀ x ∈ S₂, x ∈ X) :
    IsEpsOMPS X Ω ε S₂ :=
  ⟨h.1.mono hsub, hS₂X, fun c hc ↦ let ⟨x, hx1, hxle⟩ := h.2.2 c hc; ⟨x, hsub hx1, hxle⟩⟩

end EpsOMPS

/-! ### Separation problem `Q(S)` and Algorithm `A-Q` -/

section SeparationAndAQ

variable {ι : Type*} [Fintype ι]

/-- Separation objective `mpSepObj S hS c x = S.inf' hS (fun y ↦ c ⬝ᵥ y) - c ⬝ᵥ x` measuring the
regret of portfolio `S` against `x` at parameter `c`. -/
def mpSepObj (S : Finset (ι → ℝ)) (hS : S.Nonempty) (c x : ι → ℝ) : ℝ :=
  S.inf' hS (fun y ↦ c ⬝ᵥ y) - c ⬝ᵥ x

lemma mpSepObj_def (S : Finset (ι → ℝ)) (hS : S.Nonempty) (c x : ι → ℝ) :
    mpSepObj S hS c x = S.inf' hS (fun y ↦ c ⬝ᵥ y) - c ⬝ᵥ x := by rfl

/-- Whenever `x ∈ S`, the separation objective `mpSepObj S hS c x` is nonpositive. -/
theorem mpSepObj_le_zero_of_mem {S : Finset (ι → ℝ)} (hS : S.Nonempty) {c x : ι → ℝ}
    (hx : x ∈ S) : mpSepObj S hS c x ≤ 0 :=
  sub_nonpos.mpr (Finset.inf'_le (fun y ↦ c ⬝ᵥ y) hx)

/-- Strict separation `ε < mpSepObj S hS c x` with `0 ≤ ε` forces `x ∉ S`. -/
theorem notMem_of_lt_mpSepObj {S : Finset (ι → ℝ)} {hS : S.Nonempty} {c x : ι → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hlt : ε < mpSepObj S hS c x) : x ∉ S :=
  fun hxS ↦ not_le.mpr (hε.trans_lt hlt) (mpSepObj_le_zero_of_mem hS hxS)

/-- Optimality of `(c, x)` for the separation problem `Q(S)` on `(X, Ω)`. -/
def IsMpSepOptimal (X Ω : Set (ι → ℝ)) (S : Finset (ι → ℝ)) (hS : S.Nonempty)
    (c x : ι → ℝ) : Prop :=
  c ∈ Ω ∧ x ∈ X ∧ ∀ c' ∈ Ω, ∀ x' ∈ X, mpSepObj S hS c' x' ≤ mpSepObj S hS c x

lemma isMpSepOptimal_def (X Ω : Set (ι → ℝ)) (S : Finset (ι → ℝ)) (hS : S.Nonempty)
    (c x : ι → ℝ) :
    IsMpSepOptimal X Ω S hS c x =
      (c ∈ Ω ∧ x ∈ X ∧ ∀ c' ∈ Ω, ∀ x' ∈ X, mpSepObj S hS c' x' ≤ mpSepObj S hS c x) := by rfl

@[grind =]
lemma isMpSepOptimal_iff (X Ω : Set (ι → ℝ)) (S : Finset (ι → ℝ)) (hS : S.Nonempty)
    (c x : ι → ℝ) :
    IsMpSepOptimal X Ω S hS c x ↔
      c ∈ Ω ∧ x ∈ X ∧ ∀ c' ∈ Ω, ∀ x' ∈ X, mpSepObj S hS c' x' ≤ mpSepObj S hS c x := Iff.rfl

/-- An optimal pair `(c, x)` for `Q(S)` has `c ∈ Ω`. -/
theorem IsMpSepOptimal.mem_domain {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)} {hS : S.Nonempty}
    {c x : ι → ℝ} (h : IsMpSepOptimal X Ω S hS c x) : c ∈ Ω := h.1

/-- An optimal pair `(c, x)` for `Q(S)` has `x ∈ X`. -/
theorem IsMpSepOptimal.mem_feasible {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)} {hS : S.Nonempty}
    {c x : ι → ℝ} (h : IsMpSepOptimal X Ω S hS c x) : x ∈ X := h.2.1

/-- Maximality inequality for an optimal solution `(c, x)` of `Q(S)`. -/
theorem IsMpSepOptimal.le {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)} {hS : S.Nonempty}
    {c x : ι → ℝ} (h : IsMpSepOptimal X Ω S hS c x) {c' x' : ι → ℝ} (hc' : c' ∈ Ω)
    (hx' : x' ∈ X) : mpSepObj S hS c' x' ≤ mpSepObj S hS c x := h.2.2 c' hc' x' hx'

/-- Optimal separation value `v(Q(S)) = sSup {mpSepObj S hS c x | c ∈ Ω, x ∈ X}`. -/
noncomputable def mpSepVal (X Ω : Set (ι → ℝ)) (S : Finset (ι → ℝ)) (hS : S.Nonempty) : ℝ :=
  sSup {v | ∃ c ∈ Ω, ∃ x ∈ X, mpSepObj S hS c x = v}

lemma mpSepVal_def (X Ω : Set (ι → ℝ)) (S : Finset (ι → ℝ)) (hS : S.Nonempty) :
    mpSepVal X Ω S hS = sSup {v | ∃ c ∈ Ω, ∃ x ∈ X, mpSepObj S hS c x = v} := by rfl

/-- Any optimal pair `(c, x)` for `Q(S)` attains `mpSepVal X Ω S hS`. -/
theorem IsMpSepOptimal.mpSepObj_eq_mpSepVal {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)}
    {hS : S.Nonempty} {c x : ι → ℝ} (h : IsMpSepOptimal X Ω S hS c x) :
    mpSepObj S hS c x = mpSepVal X Ω S hS := by
  have hgreat : IsGreatest {v | ∃ c' ∈ Ω, ∃ x' ∈ X, mpSepObj S hS c' x' = v}
      (mpSepObj S hS c x) := by
    refine ⟨⟨c, h.mem_domain, x, h.mem_feasible, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', x', hx', rfl⟩
    exact h.le hc' hx'
  exact hgreat.csSup_eq.symm

private lemma continuous_mpSepObj (S : Finset (ι → ℝ)) (hS : S.Nonempty) (x : ι → ℝ) :
    Continuous (fun c ↦ mpSepObj S hS c x) := by
  classical
  have hdot : ∀ y : ι → ℝ, Continuous (fun c : ι → ℝ ↦ c ⬝ᵥ y) := fun y ↦
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const
  have hinf : Continuous (fun c : ι → ℝ ↦ S.inf' hS (fun y ↦ c ⬝ᵥ y)) := by
    induction S using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hS)
    | @insert a s has ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hdot a
      · have heq : (fun c : ι → ℝ ↦ (insert a s).inf' hS (fun y ↦ c ⬝ᵥ y)) =
            fun c : ι → ℝ ↦ min (c ⬝ᵥ a) (s.inf' hs (fun y ↦ c ⬝ᵥ y)) := by
          ext c
          exact Finset.inf'_insert (H := hs) (f := fun y ↦ c ⬝ᵥ y) (b := a)
        rw [heq]
        exact (hdot a).min (ih hs)
  exact hinf.sub (hdot x)

/-- Whenever `Ω` is compact and nonempty, `X` is finite and nonempty, and `S` is nonempty, the
separation problem `Q(S)` admits an optimal pair `(c, x) ∈ Ω × X`. -/
theorem exists_isMpSepOptimal_of_isCompact {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)}
    (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty) (hXfin : X.Finite) (hXne : X.Nonempty)
    (hS : S.Nonempty) :
    ∃ c x, IsMpSepOptimal X Ω S hS c x := by
  classical
  have hc_ex : ∀ x : ι → ℝ, ∃ c ∈ Ω, ∀ c' ∈ Ω, mpSepObj S hS c' x ≤ mpSepObj S hS c x :=
    fun x ↦ hΩcomp.exists_isMaxOn hΩne (continuous_mpSepObj S hS x).continuousOn
  choose c_of hc_mem hc_max using hc_ex
  let Xf := hXfin.toFinset
  have hXf : Xf.Nonempty := hXfin.toFinset_nonempty.mpr hXne
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    Finset.exists_max_image Xf (fun x ↦ mpSepObj S hS (c_of x) x) hXf
  refine ⟨c_of xStar, xStar, hc_mem xStar, hXfin.mem_toFinset.mp hxStar_mem,
    fun c' hc' x' hx' ↦ ?_⟩
  exact (hc_max x' c' hc').trans (hxStar_max x' (hXfin.mem_toFinset.mpr hx'))

/-- When `Ω` is bounded and `X` is finite, the set of separation objective values of `Q(S)` is
bounded above. -/
theorem bddAbove_mpSepObj_of_isBounded {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)}
    (hΩ : Bornology.IsBounded Ω) (hXfin : X.Finite) (hS : S.Nonempty) :
    BddAbove {v | ∃ c ∈ Ω, ∃ x ∈ X, mpSepObj S hS c x = v} := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · simp
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  have hcomp : IsCompact (closure Ω) := hΩ.isCompact_closure
  obtain ⟨c, x, hopt⟩ :=
    exists_isMpSepOptimal_of_isCompact hcomp hΩne.closure hXfin hXne hS
  refine ⟨mpSepObj S hS c x, ?_⟩
  rintro _ ⟨c', hc', x', hx', rfl⟩
  exact hopt.le (subset_closure hc') hx'

/-- When `Ω` is compact and `X` is finite, the set of separation objective values of `Q(S)` is
bounded above. -/
theorem bddAbove_mpSepObj_of_isCompact {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)}
    (hΩ : IsCompact Ω) (hXfin : X.Finite) (hS : S.Nonempty) :
    BddAbove {v | ∃ c ∈ Ω, ∃ x ∈ X, mpSepObj S hS c x = v} :=
  bddAbove_mpSepObj_of_isBounded hΩ.isBounded hXfin hS

/-- Separation upper bound: if `S ⊆ X` is nonempty and `mpSepObj S hS c x ≤ ε` for all `c ∈ Ω`
and `x ∈ X`, then `S` is an `(ε, Ω)`-omps. -/
theorem isEpsOMPS_of_forall_mpSepObj_le {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X)
    (hle : ∀ c ∈ Ω, ∀ x ∈ X, mpSepObj S hS c x ≤ ε) :
    IsEpsOMPS X Ω ε S := by
  refine (isEpsOMPS_iff_inf'_sub_le hS).mpr ⟨hSX, fun c hc ↦ ?_⟩
  have hXne : ((c ⬝ᵥ ·) '' X).Nonempty :=
    ⟨c ⬝ᵥ hS.choose, hS.choose, hSX _ hS.choose_spec, rfl⟩
  have hlow : S.inf' hS (fun y ↦ c ⬝ᵥ y) - ε ∈ lowerBounds ((c ⬝ᵥ ·) '' X) := by
    rintro _ ⟨x, hx, rfl⟩
    have hsep := hle c hc x hx
    rw [mpSepObj_def] at hsep
    linarith
  have hcsInf : S.inf' hS (fun y ↦ c ⬝ᵥ y) - ε ≤ combOptVal X c := le_csInf hXne hlow
  linarith

/-- If `S ⊆ X` is nonempty, the separation values of `Q(S)` are bounded above, and
`mpSepVal X Ω S hS ≤ ε`, then `S` is an `(ε, Ω)`-omps. -/
theorem isEpsOMPS_of_mpSepVal_le {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X)
    (hbdd : BddAbove {v | ∃ c ∈ Ω, ∃ x ∈ X, mpSepObj S hS c x = v})
    (hle : mpSepVal X Ω S hS ≤ ε) :
    IsEpsOMPS X Ω ε S := by
  rw [mpSepVal_def] at hle
  exact isEpsOMPS_of_forall_mpSepObj_le hS hSX fun c hc x hx ↦
    (le_csSup hbdd ⟨c, hc, x, hx, rfl⟩).trans hle

/-- If `S ⊆ X` is nonempty, `Ω` is compact, `X` is finite, and `mpSepVal X Ω S hS ≤ ε`, then
`S` is an `(ε, Ω)`-omps. -/
theorem isEpsOMPS_of_isCompact_of_mpSepVal_le {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    (hΩ : IsCompact Ω) (hXfin : X.Finite) (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X)
    (hle : mpSepVal X Ω S hS ≤ ε) :
    IsEpsOMPS X Ω ε S :=
  isEpsOMPS_of_mpSepVal_le hS hSX (bddAbove_mpSepObj_of_isCompact hΩ hXfin hS) hle

/-- If `(c, x)` is optimal for `Q(S)` and `mpSepObj S hS c x ≤ ε`, then `S` is an
`(ε, Ω)`-omps. -/
theorem isEpsOMPS_of_isMpSepOptimal_le {X Ω : Set (ι → ℝ)} {ε : ℝ} {S : Finset (ι → ℝ)}
    {hS : S.Nonempty} (hSX : ∀ x ∈ S, x ∈ X) {c x : ι → ℝ}
    (hopt : IsMpSepOptimal X Ω S hS c x) (hle : mpSepObj S hS c x ≤ ε) :
    IsEpsOMPS X Ω ε S :=
  isEpsOMPS_of_forall_mpSepObj_le hS hSX fun _ hc' _ hx' ↦ (hopt.le hc' hx').trans hle

/-- If `(c, x)` is optimal for `Q(S)`, then `x` is optimal for `P(c)` on `X`. -/
theorem IsMpSepOptimal.isCombOptimal {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)}
    {hS : S.Nonempty} {c x : ι → ℝ} (hopt : IsMpSepOptimal X Ω S hS c x) :
    IsCombOptimal X c x := by
  refine ⟨hopt.mem_feasible, fun x' hx' ↦ ?_⟩
  have hle := hopt.le hopt.mem_domain hx'
  rw [mpSepObj_def, mpSepObj_def] at hle
  linarith

/-- If `(c, x)` is optimal for `Q(S)` with `0 ≤ ε < mpSepVal X Ω S hS`, then `x ∉ S`. -/
theorem IsMpSepOptimal.notMem_of_lt {X Ω : Set (ι → ℝ)} {S : Finset (ι → ℝ)}
    {hS : S.Nonempty} {c x : ι → ℝ} (hopt : IsMpSepOptimal X Ω S hS c x)
    {ε : ℝ} (hε : 0 ≤ ε) (hlt : ε < mpSepVal X Ω S hS) : x ∉ S :=
  notMem_of_lt_mpSepObj hε (hopt.mpSepObj_eq_mpSepVal.symm ▸ hlt)

/-- Recursive inner loop of Algorithm `A-Q` starting from a nonempty portfolio `S ⊆ X`. -/
noncomputable def aqIter {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (ι → ℝ)) (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X) : Finset (ι → ℝ) :=
  let _ := Classical.propDecidable
  let opt := exists_isMpSepOptimal_of_isCompact hΩcomp hΩne (finite_of_isBinarySet hXbin) hXne hS
  let c := opt.choose
  let x := opt.choose_spec.choose
  let hopt : IsMpSepOptimal X Ω S hS c x := opt.choose_spec.choose_spec
  if hle : mpSepObj S hS c x ≤ ε then S
  else
    let hxnot : x ∉ S := notMem_of_lt_mpSepObj hε (lt_of_not_ge hle)
    let S' := S.cons x hxnot
    have hS' : S'.Nonempty := Finset.cons_nonempty hxnot
    have hS'X : ∀ y ∈ S', y ∈ X := fun y hy ↦ by
      rcases Finset.mem_cons.mp hy with rfl | hyS
      · exact hopt.mem_feasible
      · exact hSX y hyS
    aqIter hΩcomp hΩne hXbin hXne hε S' hS' hS'X
termination_by 2 ^ Fintype.card ι - S.card
decreasing_by
  change 2 ^ Fintype.card ι - S'.card < 2 ^ Fintype.card ι - S.card
  have hS'_card : S'.card ≤ 2 ^ Fintype.card ι :=
    card_le_two_pow_of_forall_isBinary fun y hy ↦ hXbin y (hS'X y hy)
  have hS_lt : S.card < S'.card := by
    rw [Finset.card_cons]
    exact Nat.lt_succ_self _
  omega

/-- Every vector in the output of `aqIter` belongs to `X`. -/
theorem aqIter_mem_feasible {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (ι → ℝ)) (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X) :
    ∀ x ∈ aqIter hΩcomp hΩne hXbin hXne hε S hS hSX, x ∈ X := by
  fun_induction aqIter hΩcomp hΩne hXbin hXne hε S hS hSX with
  | case1 _ _ hSX _ _ _ _ _ => exact hSX
  | case2 _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The output of `aqIter` contains the initial portfolio `S`. -/
theorem subset_aqIter {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (ι → ℝ)) (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X) :
    S ⊆ aqIter hΩcomp hΩne hXbin hXne hε S hS hSX := by
  fun_induction aqIter hΩcomp hΩne hXbin hXne hε S hS hSX with
  | case1 _ _ _ _ _ _ _ _ => exact Finset.Subset.rfl
  | case2 _ _ _ _ _ _ _ _ hxnot _ _ _ ih =>
    exact (Finset.subset_cons hxnot).trans ih

/-- The output of `aqIter` is an `(ε, Ω)`-omps for `(X, Ω)`. -/
theorem aqIter_isEpsOMPS {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (ι → ℝ)) (hS : S.Nonempty) (hSX : ∀ x ∈ S, x ∈ X) :
    IsEpsOMPS X Ω ε (aqIter hΩcomp hΩne hXbin hXne hε S hS hSX) := by
  fun_induction aqIter hΩcomp hΩne hXbin hXne hε S hS hSX with
  | case1 _ _ hSX _ _ _ hopt hle => exact isEpsOMPS_of_isMpSepOptimal_le hSX hopt hle
  | case2 _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Full Algorithm `A-Q` initialized from a single `P(c₀)`-optimal vector `x₀ ∈ X`. -/
noncomputable def aqSolve {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) : Finset (ι → ℝ) :=
  let c₀ := hΩne.some
  let hopt₀ := hXbin.exists_isCombOptimal hXne c₀
  let x₀ := hopt₀.choose
  aqIter hΩcomp hΩne hXbin hXne hε {x₀} (Finset.singleton_nonempty x₀) fun y hy ↦ by
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact hopt₀.choose_spec.mem

/-- Correctness of Algorithm `A-Q`: `aqSolve` returns an `(ε, Ω)`-omps for `(X, Ω)`. -/
theorem aqSolve_isEpsOMPS {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsOMPS X Ω ε (aqSolve hΩcomp hΩne hXbin hXne hε) :=
  aqIter_isEpsOMPS hΩcomp hΩne hXbin hXne hε _ _ _

/-- Every vector returned by `aqSolve` belongs to `X`. -/
theorem aqSolve_mem_feasible {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ x ∈ aqSolve hΩcomp hΩne hXbin hXne hε, x ∈ X :=
  aqIter_mem_feasible hΩcomp hΩne hXbin hXne hε _ _ _

/-- Cardinality bound for Algorithm `A-Q`: the output of `aqSolve` has at most
`(finite_of_isBinarySet hXbin).toFinset.card` elements. -/
theorem aqSolve_card_le {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    (aqSolve hΩcomp hΩne hXbin hXne hε).card ≤ (finite_of_isBinarySet hXbin).toFinset.card := by
  refine Finset.card_le_card fun x hx ↦ ?_
  exact (finite_of_isBinarySet hXbin).mem_toFinset.mpr
    (aqSolve_mem_feasible hΩcomp hΩne hXbin hXne hε x hx)

/-- Cardinality bound for Algorithm `A-Q` in terms of the ambient binary cube:
`(aqSolve ...).card ≤ 2 ^ Fintype.card ι`. -/
theorem aqSolve_card_le_two_pow {X Ω : Set (ι → ℝ)} (hΩcomp : IsCompact Ω) (hΩne : Ω.Nonempty)
    (hXbin : IsBinarySet X) (hXne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    (aqSolve hΩcomp hΩne hXbin hXne hε).card ≤ 2 ^ Fintype.card ι :=
  card_le_two_pow_of_forall_isBinary fun x hx ↦
    hXbin x (aqSolve_mem_feasible hΩcomp hΩne hXbin hXne hε x hx)

/-- Single step transition relation of Algorithm `A-Q` under an arbitrary optimal separation
selection `(c, x)` for `Q(S)`. -/
def IsAqStep (X Ω : Set (ι → ℝ)) (ε : ℝ) (S S' : Finset (ι → ℝ)) : Prop :=
  ∃ (hS : S.Nonempty) (c x : ι → ℝ),
    IsMpSepOptimal X Ω S hS c x ∧
      ((mpSepObj S hS c x ≤ ε ∧ S' = S) ∨
        (ε < mpSepObj S hS c x ∧ ∀ y, y ∈ S' ↔ y = x ∨ y ∈ S))

private lemma aqStep_preserves_feasible {X Ω : Set (ι → ℝ)} {ε : ℝ}
    {S S' : Finset (ι → ℝ)} (hSX : ∀ y ∈ S, y ∈ X) (hstep : IsAqStep X Ω ε S S') :
    S'.Nonempty ∧ ∀ y ∈ S', y ∈ X := by
  rcases hstep with ⟨hS, c, x, hopt, ⟨_, rfl⟩ | ⟨_, hmem⟩⟩
  · exact ⟨hS, hSX⟩
  · refine ⟨?_, fun y hy ↦ ?_⟩
    · obtain ⟨y₀, hy₀⟩ := hS
      exact ⟨y₀, (hmem y₀).mpr (Or.inr hy₀)⟩
    · rcases (hmem y).mp hy with rfl | hyS
      · exact hopt.mem_feasible
      · exact hSX y hyS

private lemma aqStep_of_isEpsOMPS {X Ω : Set (ι → ℝ)} {ε : ℝ} {S S' : Finset (ι → ℝ)}
    (hXfin : X.Finite) (homps : IsEpsOMPS X Ω ε S) (hstep : IsAqStep X Ω ε S S') :
    S' = S := by
  rcases hstep with ⟨hS, c, x, hopt, ⟨_, rfl⟩ | ⟨hlt, _⟩⟩
  · rfl
  · have hinf := homps.inf'_sub_le hopt.mem_domain
    have hlow := combOptVal_le_of_finite hXfin c hopt.mem_feasible
    have hle : mpSepObj S hS c x ≤ ε := by
      rw [mpSepObj_def]
      linarith
    exact False.elim ((not_le.mpr hlt) hle)

private lemma aqStep_card_succ_of_not_isEpsOMPS {X Ω : Set (ι → ℝ)} {ε : ℝ}
    {S S' : Finset (ι → ℝ)} (hε : 0 ≤ ε) (hSX : ∀ y ∈ S, y ∈ X)
    (hnot : ¬ IsEpsOMPS X Ω ε S) (hstep : IsAqStep X Ω ε S S') :
    S'.card = S.card + 1 := by
  rcases hstep with ⟨hS, c, x, hopt, ⟨hle, _⟩ | ⟨hlt, hmem⟩⟩
  · exact False.elim (hnot (isEpsOMPS_of_isMpSepOptimal_le hSX hopt hle))
  · have hxnot : x ∉ S := notMem_of_lt_mpSepObj hε hlt
    have hcons : S' = S.cons x hxnot := by
      ext y
      rw [hmem y, Finset.mem_cons]
    rw [hcons, Finset.card_cons]

/-- Finite termination and correctness of Algorithm `A-Q` for arbitrary optimal step selections:
any sequence `S : ℕ → Finset (ι → ℝ)` generated by `IsAqStep` from a nonempty `S 0 ⊆ X`
stabilizes at an `(ε, Ω)`-omps within `(finite_of_isBinarySet hXbin).toFinset.card - (S 0).card`
steps (at most `2 ^ Fintype.card ι - (S 0).card` steps). -/
theorem isEpsOMPS_of_aqStep_terminates {X Ω : Set (ι → ℝ)} (hXbin : IsBinarySet X)
    {ε : ℝ} (hε : 0 ≤ ε) {S : ℕ → Finset (ι → ℝ)}
    (hS₀ : (S 0).Nonempty) (hS₀X : ∀ x ∈ S 0, x ∈ X)
    (hstep : ∀ k, IsAqStep X Ω ε (S k) (S (k + 1))) :
    ∃ k ≤ (finite_of_isBinarySet hXbin).toFinset.card - (S 0).card,
      IsEpsOMPS X Ω ε (S k) ∧
        (S k).card ≤ (finite_of_isBinarySet hXbin).toFinset.card ∧
        ∀ m, k ≤ m → S m = S k := by
  have hXfin : X.Finite := finite_of_isBinarySet hXbin
  let M : ℕ := hXfin.toFinset.card
  have hinv : ∀ k, (S k).Nonempty ∧ ∀ x ∈ S k, x ∈ X := by
    intro k
    induction k with
    | zero => exact ⟨hS₀, hS₀X⟩
    | succ k ih => exact aqStep_preserves_feasible ih.2 (hstep k)
  have hcard_le : ∀ k, (S k).card ≤ M := fun k ↦
    Finset.card_le_card fun x hx ↦ hXfin.mem_toFinset.mpr ((hinv k).2 x hx)
  have hstab : ∀ k m, k ≤ m → IsEpsOMPS X Ω ε (S k) → S m = S k := by
    intro k m hkm hk
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0; rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · have ihm := ih (Nat.lt_succ_iff.mp hlt)
        rw [aqStep_of_isEpsOMPS hXfin (ihm ▸ hk) (hstep m), ihm]
  have hnot_card : ∀ k, ¬ IsEpsOMPS X Ω ε (S k) → (S k).card = (S 0).card + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hnot
      have hnot_k : ¬ IsEpsOMPS X Ω ε (S k) := fun hk ↦
        hnot (hstab k (k + 1) (Nat.le_succ k) hk ▸ hk)
      rw [aqStep_card_succ_of_not_isEpsOMPS hε (hinv k).2 hnot_k (hstep k), ih hnot_k, add_assoc]
  let N : ℕ := M - (S 0).card
  have hSN : IsEpsOMPS X Ω ε (S N) := by
    by_contra hnot
    have hEq := hnot_card N hnot
    have hsucc := aqStep_card_succ_of_not_isEpsOMPS hε (hinv N).2 hnot (hstep N)
    have hle0 := hcard_le 0
    have hleN1 := hcard_le (N + 1)
    omega
  exact ⟨N, le_rfl, hSN, hcard_le N, fun m hm ↦ hstab N m hm hSN⟩

end SeparationAndAQ

/-! ### Big-$M$ MILP linearization of `Q(S)` -/

section MilpLinearization

variable {ι : Type*} [Fintype ι]

/-- Feasibility predicate for the Big-$M$ MILP linearization of `Q(S)` with upper cost bounds
`U : ι → ℝ`, binary variables `x ∈ X`, auxiliary variables `w : ι → ℝ`, and epigraph scalar
`σ : ℝ`. -/
def IsMpSepMILPFeasible (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ))
    (c x w : ι → ℝ) (σ : ℝ) : Prop :=
  c ∈ Ω ∧ x ∈ X ∧ (∀ j, 0 ≤ w j) ∧ (∀ y ∈ S, σ ≤ c ⬝ᵥ y) ∧
    ∀ j, c j - U j * (1 - x j) ≤ w j

lemma isMpSepMILPFeasible_def (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ))
    (c x w : ι → ℝ) (σ : ℝ) :
    IsMpSepMILPFeasible X Ω U S c x w σ =
      (c ∈ Ω ∧ x ∈ X ∧ (∀ j, 0 ≤ w j) ∧ (∀ y ∈ S, σ ≤ c ⬝ᵥ y) ∧
        ∀ j, c j - U j * (1 - x j) ≤ w j) := by rfl

@[grind =]
lemma isMpSepMILPFeasible_iff (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ))
    (c x w : ι → ℝ) (σ : ℝ) :
    IsMpSepMILPFeasible X Ω U S c x w σ ↔
      c ∈ Ω ∧ x ∈ X ∧ (∀ j, 0 ≤ w j) ∧ (∀ y ∈ S, σ ≤ c ⬝ᵥ y) ∧
        ∀ j, c j - U j * (1 - x j) ≤ w j := Iff.rfl

/-- Parameter vector `c` of a MILP-feasible tuple lies in `Ω`. -/
theorem IsMpSepMILPFeasible.mem_domain {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    {c x w : ι → ℝ} {σ : ℝ} (h : IsMpSepMILPFeasible X Ω U S c x w σ) : c ∈ Ω := h.1

/-- Decision vector `x` of a MILP-feasible tuple lies in `X`. -/
theorem IsMpSepMILPFeasible.mem_feasible {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    {c x w : ι → ℝ} {σ : ℝ} (h : IsMpSepMILPFeasible X Ω U S c x w σ) : x ∈ X := h.2.1

/-- Nonnegativity of `w` in a MILP-feasible tuple. -/
theorem IsMpSepMILPFeasible.w_nonneg {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    {c x w : ι → ℝ} {σ : ℝ} (h : IsMpSepMILPFeasible X Ω U S c x w σ) (j : ι) :
    0 ≤ w j := h.2.2.1 j

/-- Epigraph constraint `σ ≤ c ⬝ᵥ y` for every `y ∈ S` in a MILP-feasible tuple. -/
theorem IsMpSepMILPFeasible.le_dotProduct {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    {c x w : ι → ℝ} {σ : ℝ} (h : IsMpSepMILPFeasible X Ω U S c x w σ) {y : ι → ℝ}
    (hy : y ∈ S) : σ ≤ c ⬝ᵥ y := h.2.2.2.1 y hy

/-- Big-$M$ constraint `c j - U j * (1 - x j) ≤ w j` in a MILP-feasible tuple. -/
theorem IsMpSepMILPFeasible.bigM_le {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    {c x w : ι → ℝ} {σ : ℝ} (h : IsMpSepMILPFeasible X Ω U S c x w σ) (j : ι) :
    c j - U j * (1 - x j) ≤ w j := h.2.2.2.2 j

/-- Objective function `σ - ∑ j, w j` of the Big-$M$ MILP linearization of `Q(S)`. -/
def mpSepMILPObj (w : ι → ℝ) (σ : ℝ) : ℝ := σ - ∑ j, w j

lemma mpSepMILPObj_def (w : ι → ℝ) (σ : ℝ) : mpSepMILPObj w σ = σ - ∑ j, w j := by rfl

/-- Optimality predicate for the Big-$M$ MILP linearization of `Q(S)`. -/
def IsMpSepMILPOptimal (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ))
    (c x w : ι → ℝ) (σ : ℝ) : Prop :=
  IsMpSepMILPFeasible X Ω U S c x w σ ∧
    ∀ c' x' w' σ', IsMpSepMILPFeasible X Ω U S c' x' w' σ' →
      mpSepMILPObj w' σ' ≤ mpSepMILPObj w σ

lemma isMpSepMILPOptimal_def (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ))
    (c x w : ι → ℝ) (σ : ℝ) :
    IsMpSepMILPOptimal X Ω U S c x w σ =
      (IsMpSepMILPFeasible X Ω U S c x w σ ∧
        ∀ c' x' w' σ', IsMpSepMILPFeasible X Ω U S c' x' w' σ' →
          mpSepMILPObj w' σ' ≤ mpSepMILPObj w σ) := by rfl

@[grind =]
lemma isMpSepMILPOptimal_iff_feas_and_le (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ))
    (c x w : ι → ℝ) (σ : ℝ) :
    IsMpSepMILPOptimal X Ω U S c x w σ ↔
      IsMpSepMILPFeasible X Ω U S c x w σ ∧
        ∀ c' x' w' σ', IsMpSepMILPFeasible X Ω U S c' x' w' σ' →
          mpSepMILPObj w' σ' ≤ mpSepMILPObj w σ := Iff.rfl

/-- Any MILP-optimal tuple is MILP-feasible. -/
theorem IsMpSepMILPOptimal.to_isMpSepMILPFeasible {X Ω : Set (ι → ℝ)} {U : ι → ℝ}
    {S : Finset (ι → ℝ)} {c x w : ι → ℝ} {σ : ℝ}
    (h : IsMpSepMILPOptimal X Ω U S c x w σ) : IsMpSepMILPFeasible X Ω U S c x w σ := h.1

/-- Coordinatewise lower bound `c j * x j ≤ w j` for any MILP-feasible tuple over binary `X`. -/
theorem IsMpSepMILPFeasible.mul_le_w {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    {c x w : ι → ℝ} {σ : ℝ} (hfeas : IsMpSepMILPFeasible X Ω U S c x w σ)
    (hX : IsBinarySet X) (j : ι) :
    c j * x j ≤ w j := by
  rcases (isBinary_iff (x j)).mp (hX.isBinary hfeas.mem_feasible j) with hx0 | hx1
  · simpa [hx0] using hfeas.w_nonneg j
  · have hbm := hfeas.bigM_le j
    simpa [hx1] using hbm

/-- Feasible upper bound: for binary `X`, every MILP-feasible tuple satisfies
`mpSepMILPObj w σ ≤ mpSepObj S hS c x`. -/
theorem IsMpSepMILPFeasible.obj_le_mpSepObj {X Ω : Set (ι → ℝ)} {U : ι → ℝ}
    {S : Finset (ι → ℝ)} (hS : S.Nonempty) {c x w : ι → ℝ} {σ : ℝ}
    (hfeas : IsMpSepMILPFeasible X Ω U S c x w σ) (hX : IsBinarySet X) :
    mpSepMILPObj w σ ≤ mpSepObj S hS c x := by
  have hσ : σ ≤ S.inf' hS (fun y ↦ c ⬝ᵥ y) := Finset.le_inf' hS _ fun y hy ↦ hfeas.le_dotProduct hy
  have hsum : c ⬝ᵥ x ≤ ∑ j, w j := by
    rw [dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ hfeas.mul_le_w hX j
  rw [mpSepMILPObj_def, mpSepObj_def]
  linarith

/-- Canonical lifting of `(c, x) ∈ Ω × X` into MILP feasibility by setting `w j := c j * x j`
and `σ := S.inf' hS (fun y ↦ c ⬝ᵥ y)`. -/
theorem isMpSepMILPFeasible_canonical {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) (hX : IsBinarySet X) (hU : ∀ c ∈ Ω, ∀ j, 0 ≤ c j ∧ c j ≤ U j)
    {c x : ι → ℝ} (hc : c ∈ Ω) (hx : x ∈ X) :
    IsMpSepMILPFeasible X Ω U S c x (fun j ↦ c j * x j) (S.inf' hS (fun y ↦ c ⬝ᵥ y)) := by
  refine ⟨hc, hx, fun j ↦ ?_, fun y hy ↦ Finset.inf'_le (fun z ↦ c ⬝ᵥ z) hy, fun j ↦ ?_⟩
  · exact mul_nonneg (hU c hc j).1 (hX.isBinary hx j).nonneg
  · dsimp only
    rcases (isBinary_iff (x j)).mp (hX.isBinary hx j) with hx0 | hx1
    · rw [hx0, sub_zero, mul_one, mul_zero, sub_nonpos]
      exact (hU c hc j).2
    · rw [hx1, sub_self, mul_zero, sub_zero, mul_one]

/-- Exact optimality equivalence between the Big-$M$ MILP linearization and `Q(S)`. -/
theorem isMpSepMILPOptimal_iff {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) (hX : IsBinarySet X) (hU : ∀ c ∈ Ω, ∀ j, 0 ≤ c j ∧ c j ≤ U j)
    {c x w : ι → ℝ} {σ : ℝ} :
    IsMpSepMILPOptimal X Ω U S c x w σ ↔
      IsMpSepOptimal X Ω S hS c x ∧
        (∀ j, w j = c j * x j) ∧
        σ = S.inf' hS (fun y ↦ c ⬝ᵥ y) := by
  constructor
  · intro hopt
    have hfeas := hopt.to_isMpSepMILPFeasible
    have hcanon := isMpSepMILPFeasible_canonical hS hX hU hfeas.mem_domain hfeas.mem_feasible
    have hle1 : mpSepMILPObj w σ ≤ mpSepObj S hS c x := hfeas.obj_le_mpSepObj hS hX
    have hle2 : mpSepObj S hS c x ≤ mpSepMILPObj w σ := by
      have h := hopt.2 _ _ _ _ hcanon
      simpa [mpSepMILPObj_def, mpSepObj_def, dotProduct] using h
    have heq : mpSepMILPObj w σ = mpSepObj S hS c x := le_antisymm hle1 hle2
    have hσle : σ ≤ S.inf' hS (fun y ↦ c ⬝ᵥ y) :=
      Finset.le_inf' hS _ fun y hy ↦ hfeas.le_dotProduct hy
    have hcxle : ∀ j, c j * x j ≤ w j := fun j ↦ hfeas.mul_le_w hX j
    have hsumle : ∑ j, c j * x j ≤ ∑ j, w j := Finset.sum_le_sum fun j _ ↦ hcxle j
    rw [mpSepMILPObj_def, mpSepObj_def, dotProduct] at heq
    have hσeq : σ = S.inf' hS (fun y ↦ c ⬝ᵥ y) := by linarith
    have hsumeq : ∑ j, c j * x j = ∑ j, w j := by linarith
    have hweq : ∀ j, w j = c j * x j := fun j ↦
      ((Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hcxle i)).mp hsumeq j (Finset.mem_univ j)).symm
    refine ⟨⟨hfeas.mem_domain, hfeas.mem_feasible, fun c' hc' x' hx' ↦ ?_⟩, hweq, hσeq⟩
    have hcanon' := isMpSepMILPFeasible_canonical hS hX hU hc' hx'
    have hopt' := hopt.2 _ _ _ _ hcanon'
    rw [mpSepMILPObj_def, mpSepMILPObj_def] at hopt'
    rw [mpSepObj_def, mpSepObj_def, dotProduct, dotProduct]
    linarith [show ∑ j, c' j * x' j = ∑ j, (fun j ↦ c' j * x' j) j from rfl,
      show ∑ j, w j = ∑ j, c j * x j from hsumeq.symm]
  · rintro ⟨hsep, hw, hσ⟩
    have hwfn : w = fun j ↦ c j * x j := funext hw
    have hfeas : IsMpSepMILPFeasible X Ω U S c x w σ := by
      rw [hwfn, hσ]
      exact isMpSepMILPFeasible_canonical hS hX hU hsep.mem_domain hsep.mem_feasible
    refine ⟨hfeas, fun c' x' w' σ' hfeas' ↦ ?_⟩
    have h1 := hfeas'.obj_le_mpSepObj hS hX
    have h2 := hsep.le hfeas'.mem_domain hfeas'.mem_feasible
    have hobj : mpSepObj S hS c x = mpSepMILPObj w σ := by
      rw [mpSepObj_def, mpSepMILPObj_def, hwfn, hσ, dotProduct]
    linarith

/-- Supremum objective value of the Big-$M$ MILP linearization of `Q(S)`. -/
noncomputable def mpSepMILPVal (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ)) : ℝ :=
  sSup {v | ∃ c x w σ, IsMpSepMILPFeasible X Ω U S c x w σ ∧ mpSepMILPObj w σ = v}

lemma mpSepMILPVal_def (X Ω : Set (ι → ℝ)) (U : ι → ℝ) (S : Finset (ι → ℝ)) :
    mpSepMILPVal X Ω U S =
      sSup {v | ∃ c x w σ, IsMpSepMILPFeasible X Ω U S c x w σ ∧ mpSepMILPObj w σ = v} := by rfl

/-- Exact equality of supremum objective values between the Big-$M$ MILP linearization and
`Q(S)`. -/
theorem mpSepMILPVal_eq_mpSepVal {X Ω : Set (ι → ℝ)} {U : ι → ℝ} {S : Finset (ι → ℝ)}
    (hS : S.Nonempty) (hX : IsBinarySet X) (hU : ∀ c ∈ Ω, ∀ j, 0 ≤ c j ∧ c j ≤ U j) :
    mpSepMILPVal X Ω U S = mpSepVal X Ω S hS := by
  let A : Set ℝ := {v | ∃ c ∈ Ω, ∃ x ∈ X, mpSepObj S hS c x = v}
  let B : Set ℝ := {v | ∃ c x w σ, IsMpSepMILPFeasible X Ω U S c x w σ ∧ mpSepMILPObj w σ = v}
  have hAB : A ⊆ B := by
    rintro _ ⟨c, hc, x, hx, rfl⟩
    refine ⟨c, x, fun j ↦ c j * x j, S.inf' hS (fun y ↦ c ⬝ᵥ y),
      isMpSepMILPFeasible_canonical hS hX hU hc hx, ?_⟩
    simp [mpSepMILPObj_def, mpSepObj_def, dotProduct]
  have hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a := by
    rintro _ ⟨c, x, w, σ, hfeas, rfl⟩
    exact ⟨mpSepObj S hS c x, ⟨c, hfeas.mem_domain, x, hfeas.mem_feasible, rfl⟩,
      hfeas.obj_le_mpSepObj hS hX⟩
  change sSup B = sSup A
  by_cases hAne : A.Nonempty
  · have hBne : B.Nonempty := hAne.mono hAB
    by_cases hAbdd : BddAbove A
    · have hBbdd : BddAbove B := by
        obtain ⟨M, hM⟩ := hAbdd
        refine ⟨M, fun b hb ↦ ?_⟩
        obtain ⟨a, haA, hba⟩ := hBA b hb
        exact hba.trans (hM haA)
      refine le_antisymm ?_ (csSup_le_csSup hBbdd hAne hAB)
      refine csSup_le hBne fun b hb ↦ ?_
      obtain ⟨a, haA, hba⟩ := hBA b hb
      exact hba.trans (le_csSup hAbdd haA)
    · have hBnbdd : ¬ BddAbove B := fun hBbdd ↦ hAbdd (hBbdd.mono hAB)
      rw [Real.sSup_of_not_bddAbove hBnbdd, Real.sSup_of_not_bddAbove hAbdd]
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨b, hb⟩ ↦ by
      obtain ⟨a, haA, _⟩ := hBA b hb
      exact hAne ⟨a, haA⟩
    rw [hAempty, hBempty]

end MilpLinearization

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma isBinarySet_fin2_basis :
    IsBinarySet ({![(1 : ℝ), 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  intro x hx j
  rcases hx with rfl | rfl <;> fin_cases j <;> simp [isBinary_iff]

private lemma isCombOptimal_fin2_e0 {c : Fin 2 → ℝ} (h : c 0 ≤ c 1) :
    IsCombOptimal ({![(1 : ℝ), 0], ![0, 1]} : Set (Fin 2 → ℝ)) c ![1, 0] :=
  ⟨by simp, fun _ hx' ↦ by
    rcases hx' with rfl | rfl <;>
      simp [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h]⟩

private lemma isCombOptimal_fin2_e1 {c : Fin 2 → ℝ} (h : c 1 ≤ c 0) :
    IsCombOptimal ({![(1 : ℝ), 0], ![0, 1]} : Set (Fin 2 → ℝ)) c ![0, 1] :=
  ⟨by simp, fun _ hx' ↦ by
    rcases hx' with rfl | rfl <;>
      simp [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h]⟩

/-- Positive and negative `Fin 2` witnesses for `IsCombOptimal` on `X = {![1, 0], ![0, 1]}`. -/
private theorem fin2_isCombOptimal_witnesses :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    IsCombOptimal X ![1, 2] ![1, 0] ∧
      ¬ IsCombOptimal X ![1, 2] ![0, 1] ∧
      ¬ IsCombOptimal X ![1, 2] ![1, 1] := by
  intro X
  refine ⟨isCombOptimal_fin2_e0 (by norm_num), ?_, ?_⟩
  · intro h
    have hle := h.le_dotProduct (x' := ![1, 0]) (by simp [X])
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  · intro h
    rcases h.mem with h0 | h1
    · have h01 := congrFun h0 1; norm_num at h01
    · have h10 := congrFun h1 0; norm_num at h10

/-- Positive and negative `Fin 2` witnesses for `IsEpsOMPS` over `Ω = [1, 3]^2`. -/
private theorem fin2_isEpsOMPS_witnesses :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let Ω : Set (Fin 2 → ℝ) := {c | 1 ≤ c 0 ∧ c 0 ≤ 3 ∧ 1 ≤ c 1 ∧ c 1 ≤ 3}
    IsEpsOMPS X Ω 0 {![1, 0], ![0, 1]} ∧
      IsEpsOMPS X Ω 2 {![1, 0]} ∧
      ¬ IsEpsOMPS X Ω (1 / 2) {![1, 0]} := by
  intro X Ω
  refine ⟨⟨by simp, fun x hx ↦ ?_, fun c _ ↦ ?_⟩, ⟨by simp, fun x hx ↦ ?_, fun c hc ↦ ?_⟩, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [X]
  · rcases le_total (c 0) (c 1) with hc01 | hc10
    · refine ⟨![1, 0], by simp, ?_⟩
      rw [← (isCombOptimal_fin2_e0 hc01).dotProduct_eq_combOptVal]; norm_num
    · refine ⟨![0, 1], by simp, ?_⟩
      rw [← (isCombOptimal_fin2_e1 hc10).dotProduct_eq_combOptVal]; norm_num
  · simp only [Finset.mem_singleton] at hx; rw [hx]; simp [X]
  · refine ⟨![1, 0], by simp, ?_⟩
    rcases le_total (c 0) (c 1) with hc01 | hc10
    · rw [← (isCombOptimal_fin2_e0 hc01).dotProduct_eq_combOptVal]; norm_num
    · rw [← (isCombOptimal_fin2_e1 hc10).dotProduct_eq_combOptVal]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero, zero_add]
      rcases hc with ⟨_, hc0u, hc1l, _⟩
      linarith
  · intro h
    obtain ⟨x, hxS, hgap⟩ := h.2.2 ![3, 1] ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    simp only [Finset.mem_singleton] at hxS
    subst hxS
    rw [← (isCombOptimal_fin2_e1 (c := ![3, 1]) (by norm_num)).dotProduct_eq_combOptVal] at hgap
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hgap
    norm_num at hgap

/-- Positive and negative `Fin 2` witnesses for `IsMpSepOptimal` for `S = {![1, 0]}`. -/
private theorem fin2_isMpSepOptimal_witnesses :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let Ω : Set (Fin 2 → ℝ) := {c | 1 ≤ c 0 ∧ c 0 ≤ 3 ∧ 1 ≤ c 1 ∧ c 1 ≤ 3}
    let hS : ({![(1 : ℝ), 0]} : Finset (Fin 2 → ℝ)).Nonempty := Finset.singleton_nonempty _
    IsMpSepOptimal X Ω {![1, 0]} hS ![3, 1] ![0, 1] ∧
      ¬ IsMpSepOptimal X Ω {![1, 0]} hS ![1, 2] ![1, 0] := by
  intro X Ω hS
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by simp [X], ?_⟩, ?_⟩
  · intro c' hc' x' hx'
    rcases hc' with ⟨_, hc'0u, hc'1l, _⟩
    rcases hx' with rfl | rfl <;>
      simp only [mpSepObj_def, Finset.inf'_singleton, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] <;>
      linarith
  · intro h
    have hle := h.le (c' := ![3, 1]) (x' := ![0, 1])
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by simp [X])
    simp only [mpSepObj_def, Finset.inf'_singleton, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle

/-- Positive and negative `Fin 2` witnesses for `IsMpSepMILPFeasible` and optimality for
`S = {![1, 0]}` with upper bound `U = ![3, 3]`. -/
private theorem fin2_isMpSepMILPFeasible_witnesses :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let Ω : Set (Fin 2 → ℝ) := {c | 1 ≤ c 0 ∧ c 0 ≤ 3 ∧ 1 ≤ c 1 ∧ c 1 ≤ 3}
    IsMpSepMILPFeasible X Ω ![3, 3] {![1, 0]} ![3, 1] ![0, 1] ![0, 1] 3 ∧
      IsMpSepMILPOptimal X Ω ![3, 3] {![1, 0]} ![3, 1] ![0, 1] ![0, 1] 3 ∧
      ¬ IsMpSepMILPFeasible X Ω ![3, 3] {![1, 0]} ![3, 1] ![0, 1] ![0, 0] 3 ∧
      ¬ IsMpSepMILPFeasible X Ω ![3, 3] {![1, 0]} ![3, 1] ![0, 1] ![0, 1] 4 := by
  intro X Ω
  have hS : ({![(1 : ℝ), 0]} : Finset (Fin 2 → ℝ)).Nonempty := Finset.singleton_nonempty _
  have hU : ∀ c ∈ Ω, ∀ j : Fin 2, 0 ≤ c j ∧ c j ≤ ![3, 3] j := by
    rintro c ⟨h0l, h0u, h1l, h1u⟩ j
    fin_cases j
    · exact ⟨by change 0 ≤ c 0; linarith, by change c 0 ≤ 3; linarith⟩
    · exact ⟨by change 0 ≤ c 1; linarith, by change c 1 ≤ 3; linarith⟩
  have hopt : IsMpSepMILPOptimal X Ω ![3, 3] {![1, 0]} ![3, 1] ![0, 1] ![0, 1] 3 := by
    rw [isMpSepMILPOptimal_iff hS isBinarySet_fin2_basis hU]
    refine ⟨fin2_isMpSepOptimal_witnesses.1, fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    simp only [Finset.inf'_singleton, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  refine ⟨hopt.to_isMpSepMILPFeasible, hopt, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hbm := h.bigM_le 1; norm_num at hbm
  · have hdot := h.le_dotProduct (y := ![1, 0]) (by simp)
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
    norm_num at hdot

end Witnesses

end PaperLib.Optimization
