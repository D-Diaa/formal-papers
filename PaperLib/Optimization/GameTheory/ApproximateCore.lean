module

public import PaperLib.Optimization.GameTheory.Cooperative
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import PaperLib.Optimization.GameTheory.CooperativeCore

/-!
# Multiplicative Approximate Cores of Cooperative Games

This module develops the theory of the multiplicative `α`-approximate core `approxCore` of a
transferable-utility (TU) cooperative game `v : CooperativeGame ι` over a finite player set `ι`,
under standard Lean axioms:

- **Definition and characterization**: `approxCore v α` consists of all nonnegative payoff
  allocations `x : ι → ℝ` whose aggregate payoff is budget-balanced (`∑ i, x i ≤ v Finset.univ`)
  and that guarantee every coalition `S` at least `α * v S` (`approxCore_def`,
  `mem_approxCore_iff`).
- **Comparison with Gillies' core and monotonicity**: `v.approxCore 1 ⊆ v.core` unconditionally
  (`approxCore_one_subset_core`), with equality `v.approxCore 1 = v.core` whenever singleton worths
  are nonnegative (`approxCore_one_eq_core_of_singletons_nonneg`) and in particular for nonnegative
  games (`approxCore_one_eq_core_of_nonneg`). For nonnegative games, `v.approxCore α` is antitone
  in `α` (`approxCore_antitone_of_nonneg`), and balancedness guarantees nonemptiness for all
  `α ≤ 1` (`approxCore_nonempty_of_isBalanced`).
- **Secession bounds and balanced-weight inequality**: for `α > 0`, any `x ∈ v.approxCore α`
  caps the coalitional secession ratio `v S / (∑ i ∈ S, x i)` at `1 / α`
  (`secession_bound_of_mem_approxCore`, `secession_ratio_le_of_mem_approxCore`), and every balanced
  weight collection `w` satisfies `α * ∑ T, w T * v T ≤ v Finset.univ`
  (`balanced_bound_of_mem_approxCore`).
- **Convexity and compactness**: `v.approxCore α` is convex (`convex_approxCore`), closed
  (`isClosed_approxCore`), contained in the coordinate box `∏ i, [0, max 0 (v Finset.univ)]`
  (`approxCore_subset_pi_Icc`), and compact (`isCompact_approxCore`).
- **Three-player simple majority witness**: for the three-player majority game
  `threePlayerMajorityCoop` on `Fin 3`, the exact core is empty
  (`core_threePlayerMajorityCoop_eq_empty`), the uniform allocation `i ↦ 1 / 3` belongs to the
  `2 / 3`-approximate core (`uniform_mem_approxCore_threePlayerMajorityCoop`), and
  `threePlayerMajorityCoop.approxCore α = ∅` for every `α > 2 / 3`
  (`approxCore_threePlayerMajorityCoop_eq_empty_of_two_thirds_lt`,
  `nonempty_approxCore_threePlayerMajorityCoop_iff`).

## Main declarations

- `GameTheory.CooperativeGame.approxCore`, `GameTheory.CooperativeGame.approxCore_def`,
  `GameTheory.CooperativeGame.mem_approxCore_iff`: multiplicative `α`-approximate core.
- `GameTheory.CooperativeGame.approxCore_one_subset_core`,
  `GameTheory.CooperativeGame.approxCore_one_eq_core_of_singletons_nonneg`,
  `GameTheory.CooperativeGame.approxCore_one_eq_core_of_nonneg`,
  `GameTheory.CooperativeGame.approxCore_antitone_of_nonneg`,
  `GameTheory.CooperativeGame.approxCore_nonempty_of_isBalanced`: relation to Gillies' core and
  parameter monotonicity.
- `GameTheory.CooperativeGame.secession_bound_of_mem_approxCore`,
  `GameTheory.CooperativeGame.secession_ratio_le_of_mem_approxCore`,
  `GameTheory.CooperativeGame.balanced_bound_of_mem_approxCore`: secession guarantees and
  approximate Bondareva–Shapley inequality.
- `GameTheory.CooperativeGame.convex_approxCore`,
  `GameTheory.CooperativeGame.isClosed_approxCore`,
  `GameTheory.CooperativeGame.approxCore_subset_pi_Icc`,
  `GameTheory.CooperativeGame.isCompact_approxCore`: convexity, closedness, and compactness.
- `GameTheory.CooperativeGame.threePlayerMajorityCoop`,
  `GameTheory.CooperativeGame.core_threePlayerMajorityCoop_eq_empty`,
  `GameTheory.CooperativeGame.uniform_mem_approxCore_threePlayerMajorityCoop`,
  `GameTheory.CooperativeGame.approxCore_threePlayerMajorityCoop_eq_empty_of_two_thirds_lt`,
  `GameTheory.CooperativeGame.nonempty_approxCore_threePlayerMajorityCoop_iff`: sharp `2 / 3`
  threshold witness on the three-player majority game.
-/

public section

open scoped BigOperators

namespace GameTheory

namespace CooperativeGame

section ApproximateCore

variable {ι : Type*} [Fintype ι]

/-- The multiplicative `α`-approximate core of a TU cooperative game `v`, consisting of all
nonnegative payoff vectors `x : ι → ℝ` with total payoff at most `v Finset.univ` such that every
coalition `S` receives at least `α * v S`. -/
def approxCore (v : CooperativeGame ι) (α : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i : ι, 0 ≤ x i) ∧ ∑ i : ι, x i ≤ v Finset.univ ∧
    ∀ S : Finset ι, α * v S ≤ ∑ i ∈ S, x i}

/-- Definitional unfolding of `approxCore`. -/
theorem approxCore_def (v : CooperativeGame ι) (α : ℝ) :
    v.approxCore α =
      {x | (∀ i : ι, 0 ≤ x i) ∧ ∑ i : ι, x i ≤ v Finset.univ ∧
        ∀ S : Finset ι, α * v S ≤ ∑ i ∈ S, x i} := by
  rfl

/-- Membership characterization for the multiplicative `α`-approximate core `v.approxCore α`. -/
@[simp, grind =]
theorem mem_approxCore_iff {v : CooperativeGame ι} {α : ℝ} {x : ι → ℝ} :
    x ∈ v.approxCore α ↔
      (∀ i : ι, 0 ≤ x i) ∧ ∑ i : ι, x i ≤ v Finset.univ ∧
        ∀ S : Finset ι, α * v S ≤ ∑ i ∈ S, x i :=
  Iff.rfl

/-- Every element of the `1`-approximate core belongs to Gillies' exact core `v.core`. -/
theorem approxCore_one_subset_core (v : CooperativeGame ι) : v.approxCore 1 ⊆ v.core := by
  intro x hx
  rw [mem_approxCore_iff] at hx
  rw [mem_core_iff]
  rcases hx with ⟨_, hsum_le, hcoal⟩
  have hcoal' : ∀ T : Finset ι, v T ≤ ∑ i ∈ T, x i := fun T ↦ by
    have hT := hcoal T
    rwa [one_mul] at hT
  exact ⟨le_antisymm hsum_le (hcoal' Finset.univ), hcoal'⟩

/-- When all singleton coalitions have nonnegative worth, the `1`-approximate core coincides with
Gillies' exact core. -/
theorem approxCore_one_eq_core_of_singletons_nonneg {v : CooperativeGame ι}
    (hsingle : ∀ i : ι, 0 ≤ v {i}) : v.approxCore 1 = v.core := by
  apply Set.Subset.antisymm (approxCore_one_subset_core v)
  intro x hx
  rw [mem_core_iff] at hx
  rw [mem_approxCore_iff]
  refine ⟨fun i ↦ ?_, hx.1.le, fun S ↦ ?_⟩
  · have hi : v {i} ≤ ∑ j ∈ ({i} : Finset ι), x j := hx.2 {i}
    simp only [Finset.sum_singleton] at hi
    exact (hsingle i).trans hi
  · rw [one_mul]
    exact hx.2 S

/-- For any cooperative game with nonnegative coalition worths, `v.approxCore 1 = v.core`. -/
theorem approxCore_one_eq_core_of_nonneg {v : CooperativeGame ι}
    (hv : ∀ S : Finset ι, 0 ≤ v S) : v.approxCore 1 = v.core :=
  approxCore_one_eq_core_of_singletons_nonneg fun i ↦ hv {i}

/-- For a nonnegative cooperative game, `v.approxCore α` shrinks as the approximation factor `α`
increases (`α ≤ β → v.approxCore β ⊆ v.approxCore α`). -/
theorem approxCore_antitone_of_nonneg {v : CooperativeGame ι}
    (hv : ∀ S : Finset ι, 0 ≤ v S) {α β : ℝ} (hαβ : α ≤ β) :
    v.approxCore β ⊆ v.approxCore α := by
  intro x hx
  rw [mem_approxCore_iff] at hx ⊢
  refine ⟨hx.1, hx.2.1, fun S ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hαβ (hv S)).trans (hx.2.2 S)

/-- Every balanced nonnegative cooperative game has a nonempty `α`-approximate core for all
`α ≤ 1`. -/
theorem approxCore_nonempty_of_isBalanced [DecidableEq ι] {v : CooperativeGame ι}
    (hv : ∀ S : Finset ι, 0 ≤ v S) (hbal : v.IsBalanced) {α : ℝ} (hα : α ≤ 1) :
    (v.approxCore α).Nonempty := by
  obtain ⟨x, hx⟩ := (core_nonempty_iff_isBalanced v).mpr hbal
  rw [← approxCore_one_eq_core_of_nonneg hv] at hx
  exact ⟨x, approxCore_antitone_of_nonneg hv hα hx⟩

/-- Secession worth upper bound: for `α > 0` and `x ∈ v.approxCore α`, every coalition `S` has
worth at most `(1 / α) * ∑ i ∈ S, x i`. -/
theorem secession_bound_of_mem_approxCore {v : CooperativeGame ι} {α : ℝ} {x : ι → ℝ}
    (hα : 0 < α) (hx : x ∈ v.approxCore α) (S : Finset ι) :
    v S ≤ (1 / α) * ∑ i ∈ S, x i := by
  have hS : α * v S ≤ ∑ i ∈ S, x i := (mem_approxCore_iff.mp hx).2.2 S
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' hα).mpr hS

/-- Secession ratio bound: for `α > 0` and `x ∈ v.approxCore α`, any coalition `S` receiving
strictly positive total payoff has worth-to-payoff ratio at most `1 / α`. -/
theorem secession_ratio_le_of_mem_approxCore {v : CooperativeGame ι} {α : ℝ} {x : ι → ℝ}
    {S : Finset ι} (hα : 0 < α) (hx : x ∈ v.approxCore α) (hS : 0 < ∑ i ∈ S, x i) :
    v S / (∑ i ∈ S, x i) ≤ 1 / α := by
  have hS_bound : α * v S ≤ ∑ i ∈ S, x i := (mem_approxCore_iff.mp hx).2.2 S
  rw [div_le_div_iff₀ hS hα]
  linarith

/-- Approximate Bondareva–Shapley inequality: if `v.approxCore α` is nonempty, then every balanced
weight collection `w` satisfies `α * ∑ T, w T * v T ≤ v Finset.univ`. -/
theorem balanced_bound_of_mem_approxCore [DecidableEq ι] {v : CooperativeGame ι} {α : ℝ}
    {x : ι → ℝ} (hx : x ∈ v.approxCore α) {w : Finset ι → ℝ} (hw : IsBalancedWeights w) :
    α * ∑ T : Finset ι, w T * v T ≤ v Finset.univ := by
  rw [mem_approxCore_iff] at hx
  rw [isBalancedWeights_iff] at hw
  calc
    α * ∑ T : Finset ι, w T * v T
        = ∑ T : Finset ι, w T * (α * v T) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ by ring
    _ ≤ ∑ T : Finset ι, w T * ∑ i ∈ T, x i :=
            Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left (hx.2.2 T) (hw.1 T)
    _ = ∑ T : Finset ι, ∑ i : ι, (if i ∈ T then w T else 0) * x i := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.mul_sum]
            have hite :
                ∑ i : ι, (if i ∈ T then w T else 0) * x i =
                  ∑ i : ι, if i ∈ T then w T * x i else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> ring
            rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i : ι, (∑ T : Finset ι, (if i ∈ T then w T else 0)) * x i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
    _ = ∑ i : ι, x i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hw.2 i, one_mul]
    _ ≤ v Finset.univ := hx.2.1

/-- The `α`-approximate core `v.approxCore α` is a convex subset of `ι → ℝ`. -/
theorem convex_approxCore (v : CooperativeGame ι) (α : ℝ) : Convex ℝ (v.approxCore α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_approxCore_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_, fun S ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * ∑ i : ι, x i + b * ∑ i : ι, y i
          ≤ a * v Finset.univ + b * v Finset.univ :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
              (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = (a + b) * v Finset.univ := by ring
      _ = v Finset.univ := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      α * v S = (a + b) * (α * v S) := by rw [hab, one_mul]
      _ = a * (α * v S) + b * (α * v S) := by ring
      _ ≤ a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 S) ha)
              (mul_le_mul_of_nonneg_left (hy.2.2 S) hb)

omit [Fintype ι] in
private lemma continuous_sum_subset (S : Finset ι) :
    Continuous (fun x : ι → ℝ ↦ ∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ))
  | @insert a s ha ih =>
    exact ((continuous_apply a).add ih).congr fun x ↦ by
      change x a + ∑ i ∈ s, x i = ∑ i ∈ insert a s, x i
      exact (Finset.sum_insert (f := fun i ↦ x i) ha).symm

/-- The `α`-approximate core `v.approxCore α` is a closed subset of `ι → ℝ`. -/
theorem isClosed_approxCore (v : CooperativeGame ι) (α : ℝ) : IsClosed (v.approxCore α) := by
  have hnonneg : IsClosed (⋂ i : ι, {x : ι → ℝ | 0 ≤ x i}) :=
    isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have heff : IsClosed {x : ι → ℝ | ∑ i : ι, x i ≤ v Finset.univ} :=
    isClosed_le (continuous_sum_subset Finset.univ) continuous_const
  have hcoal : IsClosed (⋂ S : Finset ι, {x : ι → ℝ | α * v S ≤ ∑ i ∈ S, x i}) :=
    isClosed_iInter fun S ↦ isClosed_le continuous_const (continuous_sum_subset S)
  have heq : v.approxCore α =
      (⋂ i : ι, {x : ι → ℝ | 0 ≤ x i}) ∩
        ({x : ι → ℝ | ∑ i : ι, x i ≤ v Finset.univ} ∩
          ⋂ S : Finset ι, {x : ι → ℝ | α * v S ≤ ∑ i ∈ S, x i}) := by
    ext x
    simp [mem_approxCore_iff]
  rw [heq]
  exact hnonneg.inter (heff.inter hcoal)

/-- Every allocation in `v.approxCore α` lies in the compact coordinate box
`∏ i, [0, max 0 (v Finset.univ)]`. -/
theorem approxCore_subset_pi_Icc (v : CooperativeGame ι) (α : ℝ) :
    v.approxCore α ⊆ Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) (max 0 (v Finset.univ)) := by
  intro x hx i _
  rw [mem_approxCore_iff] at hx
  refine ⟨hx.1 i, ?_⟩
  have hle : x i ≤ ∑ j : ι, x j :=
    Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
  exact (hle.trans hx.2.1).trans (le_max_right 0 (v Finset.univ))

/-- The `α`-approximate core `v.approxCore α` is a compact subset of `ι → ℝ`. -/
theorem isCompact_approxCore (v : CooperativeGame ι) (α : ℝ) : IsCompact (v.approxCore α) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_approxCore v α) (approxCore_subset_pi_Icc v α)

end ApproximateCore

/-! ### Three-player simple majority witness -/

section MajorityWitness

/-- The three-player simple majority cooperative game on `Fin 3`, assigning worth `1` to
coalitions of size at least `2` and `0` otherwise. -/
def threePlayerMajorityCoop : CooperativeGame (Fin 3) where
  val := _root_.CooperativeGame.majorityGame3
  val_empty :=
    _root_.CooperativeGame.isGrounded_iff.mp _root_.CooperativeGame.isGrounded_majorityGame3

/-- Evaluation of `threePlayerMajorityCoop` on a coalition `S : Finset (Fin 3)`. -/
@[simp]
theorem threePlayerMajorityCoop_apply (S : Finset (Fin 3)) :
    threePlayerMajorityCoop S = if 2 ≤ S.card then 1 else 0 :=
  _root_.CooperativeGame.majorityGame3_def S

/-- Every coalition has nonnegative worth in `threePlayerMajorityCoop`. -/
theorem threePlayerMajorityCoop_nonneg (S : Finset (Fin 3)) :
    0 ≤ threePlayerMajorityCoop S := by
  rw [threePlayerMajorityCoop_apply]
  split_ifs <;> norm_num

/-- The exact core of `threePlayerMajorityCoop` is empty. -/
theorem core_threePlayerMajorityCoop_eq_empty : threePlayerMajorityCoop.core = ∅ := by
  have heq :
      threePlayerMajorityCoop.core =
        _root_.CooperativeGame.coreSet _root_.CooperativeGame.majorityGame3 := by
    ext x
    rw [mem_core_iff, _root_.CooperativeGame.mem_coreSet_iff_forall_finset]
    rfl
  rw [heq]
  exact _root_.CooperativeGame.coreSet_majorityGame3_eq_empty

/-- The equal split `(1 / 3, 1 / 3, 1 / 3)` belongs to the `(2 / 3)`-approximate core of
`threePlayerMajorityCoop`. -/
theorem uniform_mem_approxCore_threePlayerMajorityCoop :
    (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∈ threePlayerMajorityCoop.approxCore (2 / 3) := by
  rw [mem_approxCore_iff]
  refine ⟨fun _ ↦ by norm_num, ?_, fun S ↦ ?_⟩
  · have huniv : threePlayerMajorityCoop Finset.univ = 1 := by
      simp [threePlayerMajorityCoop_apply]
    rw [Fin.sum_univ_three, huniv]
    norm_num
  · rw [threePlayerMajorityCoop_apply, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hcard
    · have hcard_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
      linarith
    · rw [mul_zero]
      positivity

/-- For every `α > 2 / 3`, the `α`-approximate core of `threePlayerMajorityCoop` is empty. -/
theorem approxCore_threePlayerMajorityCoop_eq_empty_of_two_thirds_lt {α : ℝ} (hα : 2 / 3 < α) :
    threePlayerMajorityCoop.approxCore α = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_approxCore_iff] at hx
  rcases hx with ⟨_, heff, hcoal⟩
  have huniv : threePlayerMajorityCoop Finset.univ = 1 := by
    simp [threePlayerMajorityCoop_apply]
  rw [Fin.sum_univ_three, huniv] at heff
  have h01 := hcoal {0, 1}
  have h02 := hcoal {0, 2}
  have h12 := hcoal {1, 2}
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hs01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), x i = x 0 + x 1 :=
    Finset.sum_pair (by decide)
  have hs02 : ∑ i ∈ ({0, 2} : Finset (Fin 3)), x i = x 0 + x 2 :=
    Finset.sum_pair (by decide)
  have hs12 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), x i = x 1 + x 2 :=
    Finset.sum_pair (by decide)
  simp only [threePlayerMajorityCoop_apply, hc01, le_rfl, ↓reduceIte, mul_one, hs01] at h01
  simp only [threePlayerMajorityCoop_apply, hc02, le_rfl, ↓reduceIte, mul_one, hs02] at h02
  simp only [threePlayerMajorityCoop_apply, hc12, le_rfl, ↓reduceIte, mul_one, hs12] at h12
  linarith

/-- Exact threshold characterization: the `α`-approximate core of `threePlayerMajorityCoop` is
nonempty if and only if `α ≤ 2 / 3`. -/
theorem nonempty_approxCore_threePlayerMajorityCoop_iff {α : ℝ} :
    (threePlayerMajorityCoop.approxCore α).Nonempty ↔ α ≤ 2 / 3 := by
  constructor
  · intro hne
    by_contra hlt
    push Not at hlt
    rw [approxCore_threePlayerMajorityCoop_eq_empty_of_two_thirds_lt hlt] at hne
    exact Set.not_nonempty_empty hne
  · intro hle
    exact ⟨fun _ ↦ (1 / 3 : ℝ),
      approxCore_antitone_of_nonneg threePlayerMajorityCoop_nonneg hle
        uniform_mem_approxCore_threePlayerMajorityCoop⟩

end MajorityWitness

end CooperativeGame

end GameTheory
