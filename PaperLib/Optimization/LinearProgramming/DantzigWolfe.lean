module

public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Dantzig–Wolfe Convex-Combination Master Programs and Delayed Column Generation

Foundational theory for Dantzig–Wolfe convex-combination master linear programs, pricing reduced
costs, weak and unconditional strong duality, restricted master column generation, Lagrangian
pricing upper bounds, finite termination, and exact decomposition of separable multi-agent pricing
subproblems inside `namespace LinearProgramming`:

1. **Convex-combination master problem**: simplex weights (`IsSimplexWeight`), master objective
   (`masterObj`), aggregated linking-constraint usage (`masterUsage`), master primal feasibility
   and optimality (`IsDWMasterFeasible`, `IsDWMasterOptimal`), convexity of the feasible set, and
   exact identification of binary simplex weights with single-column selection (`Pi.single`).
2. **Dantzig–Wolfe dual, reduced cost, and duality**: dual objective (`dwDualObj`), maximization
   reduced cost (`dwReducedCost`), dual feasibility and optimality (`IsDWDualFeasible`,
   `IsDWDualOptimal`), exact duality-gap identity (`dwDualObj_sub_masterObj_eq`), weak duality
   (`dw_weak_duality`), complementary slackness (`dw_complementary_slackness_iff`), automatic dual
   feasibility on nonempty finite column pools (`exists_isDWDualFeasible_of_nonempty`), and
   unconditional strong duality over any linearly ordered field `K` via slack-variable reduction to
   `LinearProgramming.StrongDuality`.
3. **Restricted master problem and delayed column generation**: restricted feasibility and
   optimality on a column subset `S : Finset Q` (`IsDWRestrictedFeasible`,
   `IsDWRestrictedOptimal`), monotonicity under column insertion, pricing optimality certification
   (`isDWMasterOptimal_of_restricted_pricing`), Lagrangian upper bound from maximal reduced cost
   (`dw_lagrangian_upper_bound`), and strict pool-size growth / finite-iteration bound whenever a
   positive-reduced-cost column is priced out.
4. **Separable multi-agent pricing decomposition**: exact reduction of the global pricing objective
   and reduced cost over a product of local agent plan spaces to independent per-agent subproblems.
5. **Nontrivial `Fin 2` / `Fin 3` witnesses**: positive and negative witnesses for master
   feasibility, dual feasibility, pricing termination, and strict improvement via column generation.

## Main declarations

- `LinearProgramming.IsSimplexWeight`, `LinearProgramming.masterObj`,
  `LinearProgramming.masterUsage`, `LinearProgramming.IsDWMasterFeasible`,
  `LinearProgramming.IsDWMasterOptimal`, `LinearProgramming.existsUnique_eq_single_of_binary`,
  `LinearProgramming.le_masterObj_of_isDWMasterOptimal_of_single`.
- `LinearProgramming.dwDualObj`, `LinearProgramming.dwReducedCost`,
  `LinearProgramming.IsDWDualFeasible`, `LinearProgramming.IsDWDualOptimal`,
  `LinearProgramming.dwDualObj_sub_masterObj_eq`, `LinearProgramming.dw_weak_duality`,
  `LinearProgramming.dw_complementary_slackness_iff`,
  `LinearProgramming.isDWMasterOptimal_of_complementary_slackness`,
  `LinearProgramming.isDWDualOptimal_of_complementary_slackness`,
  `LinearProgramming.exists_isDWDualFeasible_of_nonempty`,
  `LinearProgramming.exists_isDWDualOptimal_of_isDWMasterOptimal`,
  `LinearProgramming.exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible`,
  `LinearProgramming.isDWMasterOptimal_iff_exists_isDWDualFeasible_eq`.
- `LinearProgramming.IsDWRestrictedFeasible`, `LinearProgramming.IsDWRestrictedOptimal`,
  `LinearProgramming.IsDWRestrictedFeasible.mono`,
  `LinearProgramming.isDWMasterOptimal_of_restricted_pricing`,
  `LinearProgramming.isDWDualOptimal_of_restricted_pricing`,
  `LinearProgramming.dw_lagrangian_upper_bound`,
  `LinearProgramming.not_mem_of_pos_dwReducedCost`,
  `LinearProgramming.card_insert_of_pos_dwReducedCost`,
  `LinearProgramming.columnGeneration_steps_le_card_sub`.
- `LinearProgramming.dwSeparableSubproblemObj`,
  `LinearProgramming.dwReducedCost_separable_eq`,
  `LinearProgramming.forall_dwReducedCost_le_of_local_max`,
  `LinearProgramming.exists_separable_pricing_maximizer`.
- `LinearProgramming.exists_isDWMasterOptimal_and_columnGeneration_witness_fin3`.
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### 1. Simplex weights and Dantzig–Wolfe master problem -/

section SimplexAndMaster
variable {m Q K : Type*} [Fintype Q]

section SemiringDefs
variable [CommSemiring K]

/-- Objective value `∑ q, z q * val q` of a convex-combination master LP weight vector `z`. -/
def masterObj (val : Q → K) (z : Q → K) : K :=
  ∑ q, z q * val q

lemma masterObj_def (val : Q → K) (z : Q → K) :
    masterObj val z = ∑ q, z q * val q := rfl

@[simp, grind =] lemma masterObj_apply (val : Q → K) (z : Q → K) :
    masterObj val z = ∑ q, z q * val q := rfl

/-- Evaluating the master objective at a single-column vertex `Pi.single q₀ 1` recovers `val q₀`. -/
theorem masterObj_single [DecidableEq Q] (val : Q → K) (q₀ : Q) :
    masterObj val (Pi.single q₀ (1 : K)) = val q₀ := by
  simp [Pi.single_apply]

/-- Aggregated linking-constraint usage `∑ q, z q * res q i` for constraint `i : m`. -/
def masterUsage (res : Q → m → K) (z : Q → K) (i : m) : K :=
  ∑ q, z q * res q i

lemma masterUsage_def (res : Q → m → K) (z : Q → K) (i : m) :
    masterUsage res z i = ∑ q, z q * res q i := rfl

@[simp, grind =] lemma masterUsage_apply (res : Q → m → K) (z : Q → K) (i : m) :
    masterUsage res z i = ∑ q, z q * res q i := rfl

/-- Evaluating linking-constraint usage at `Pi.single q₀ 1` recovers `res q₀ i`. -/
theorem masterUsage_single [DecidableEq Q] (res : Q → m → K) (q₀ : Q) (i : m) :
    masterUsage res (Pi.single q₀ (1 : K)) i = res q₀ i := by
  simp [Pi.single_apply]

end SemiringDefs

section SemiringOrder
variable [CommSemiring K] [PartialOrder K]

/-- A vector `z : Q → K` is a simplex weight if every coordinate is nonnegative and
`∑ q, z q = 1`. -/
def IsSimplexWeight (z : Q → K) : Prop :=
  (∀ q, 0 ≤ z q) ∧ ∑ q, z q = 1

lemma isSimplexWeight_def (z : Q → K) :
    IsSimplexWeight z = ((∀ q, 0 ≤ z q) ∧ ∑ q, z q = 1) := rfl

@[simp, grind =] lemma isSimplexWeight_iff {z : Q → K} :
    IsSimplexWeight z ↔ (∀ q, 0 ≤ z q) ∧ ∑ q, z q = 1 := .rfl

/-- Coordinatewise nonnegativity of a simplex weight. -/
theorem IsSimplexWeight.nonneg {z : Q → K} (hz : IsSimplexWeight z) (q : Q) : 0 ≤ z q := hz.1 q

/-- Unit-sum normalization of a simplex weight. -/
theorem IsSimplexWeight.sum_eq_one {z : Q → K} (hz : IsSimplexWeight z) : ∑ q, z q = 1 := hz.2

/-- Every coordinate of a simplex weight over an ordered commutative semiring is at most `1`. -/
theorem IsSimplexWeight.le_one [IsOrderedAddMonoid K] {z : Q → K}
    (hz : IsSimplexWeight z) (q : Q) : z q ≤ 1 := by
  calc z q ≤ ∑ q', z q' := Finset.single_le_sum (fun q' _ ↦ hz.nonneg q') (Finset.mem_univ q)
    _ = 1 := hz.sum_eq_one

/-- Standard vertex weight `Pi.single q₀ 1` is a simplex weight. -/
theorem isSimplexWeight_single [DecidableEq Q] [ZeroLEOneClass K] (q₀ : Q) :
    IsSimplexWeight (Pi.single q₀ (1 : K)) := by
  refine ⟨fun q ↦ ?_, by simp⟩
  by_cases hq : q = q₀
  · subst hq; simp
  · simp [Pi.single_eq_of_ne hq]

/-- Primal feasibility of `z : Q → K` for the Dantzig–Wolfe convex-combination master LP:
`z` is a simplex weight and satisfies `masterUsage res z i ≤ rhs i` for every constraint `i`. -/
def IsDWMasterFeasible (res : Q → m → K) (rhs : m → K) (z : Q → K) : Prop :=
  IsSimplexWeight z ∧ ∀ i, masterUsage res z i ≤ rhs i

lemma isDWMasterFeasible_def (res : Q → m → K) (rhs : m → K) (z : Q → K) :
    IsDWMasterFeasible res rhs z =
      (IsSimplexWeight z ∧ ∀ i, masterUsage res z i ≤ rhs i) := rfl

@[simp, grind =] lemma isDWMasterFeasible_iff {res : Q → m → K} {rhs : m → K} {z : Q → K} :
    IsDWMasterFeasible res rhs z ↔
      IsSimplexWeight z ∧ ∀ i, masterUsage res z i ≤ rhs i := .rfl

/-- A Dantzig–Wolfe master feasible weight vector is a simplex weight. -/
theorem IsDWMasterFeasible.isSimplexWeight {res : Q → m → K} {rhs : m → K} {z : Q → K}
    (hz : IsDWMasterFeasible res rhs z) : IsSimplexWeight z := hz.1

/-- A Dantzig–Wolfe master feasible weight vector satisfies every linking inequality. -/
theorem IsDWMasterFeasible.usage_le {res : Q → m → K} {rhs : m → K} {z : Q → K}
    (hz : IsDWMasterFeasible res rhs z) (i : m) : masterUsage res z i ≤ rhs i := hz.2 i

/-- Single-column feasibility characterization: `Pi.single q₀ 1` is master feasible iff column
`q₀` satisfies all linking constraints `res q₀ i ≤ rhs i`. -/
theorem isDWMasterFeasible_single_iff [DecidableEq Q] [ZeroLEOneClass K]
    (res : Q → m → K) (rhs : m → K) (q₀ : Q) :
    IsDWMasterFeasible res rhs (Pi.single q₀ (1 : K)) ↔ ∀ i, res q₀ i ≤ rhs i := by
  rw [isDWMasterFeasible_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨isSimplexWeight_single q₀, fun i ↦ ?_⟩⟩
  · have hi := h.2 i
    rwa [masterUsage_single] at hi
  · rw [masterUsage_single]
    exact h i

/-- Primal optimality for the maximization Dantzig–Wolfe master LP. -/
def IsDWMasterOptimal (val : Q → K) (res : Q → m → K) (rhs : m → K) (z : Q → K) : Prop :=
  IsDWMasterFeasible res rhs z ∧
    ∀ z', IsDWMasterFeasible res rhs z' → masterObj val z' ≤ masterObj val z

lemma isDWMasterOptimal_def (val : Q → K) (res : Q → m → K) (rhs : m → K) (z : Q → K) :
    IsDWMasterOptimal val res rhs z =
      (IsDWMasterFeasible res rhs z ∧
        ∀ z', IsDWMasterFeasible res rhs z' → masterObj val z' ≤ masterObj val z) := rfl

@[simp, grind =] lemma isDWMasterOptimal_iff {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z : Q → K} :
    IsDWMasterOptimal val res rhs z ↔
      IsDWMasterFeasible res rhs z ∧
        ∀ z', IsDWMasterFeasible res rhs z' → masterObj val z' ≤ masterObj val z := .rfl

/-- A master optimal weight vector is master feasible. -/
theorem IsDWMasterOptimal.isDWMasterFeasible {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z : Q → K} (hz : IsDWMasterOptimal val res rhs z) : IsDWMasterFeasible res rhs z := hz.1

/-- Every master feasible weight vector attains objective value at most the optimal master value. -/
theorem IsDWMasterOptimal.masterObj_le {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z z' : Q → K} (hz : IsDWMasterOptimal val res rhs z)
    (hz' : IsDWMasterFeasible res rhs z') : masterObj val z' ≤ masterObj val z := hz.2 z' hz'

/-- **LP relaxation bound over integer column selection**: any single column `q₀` satisfying the
linking constraints has objective value at most the optimal relaxed master value. -/
theorem le_masterObj_of_isDWMasterOptimal_of_single [ZeroLEOneClass K]
    {val : Q → K} {res : Q → m → K} {rhs : m → K} {z : Q → K} {q₀ : Q}
    (hz : IsDWMasterOptimal val res rhs z) (hq₀ : ∀ i, res q₀ i ≤ rhs i) :
    val q₀ ≤ masterObj val z := by
  classical
  have hfe : IsDWMasterFeasible res rhs (Pi.single q₀ (1 : K)) :=
    (isDWMasterFeasible_single_iff res rhs q₀).mpr hq₀
  have hle := hz.masterObj_le hfe
  rwa [masterObj_single] at hle

end SemiringOrder

section ConvexityAndBinary
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any binary simplex weight (`z q ∈ {0, 1}` with `∑ q, z q = 1`) equals `Pi.single q₀ 1` for a
unique column `q₀ : Q`. -/
theorem existsUnique_eq_single_of_binary [DecidableEq Q] {z : Q → K}
    (hbin : ∀ q, z q = 0 ∨ z q = 1) (hsum : ∑ q, z q = 1) :
    ∃! q₀ : Q, z = Pi.single q₀ (1 : K) := by
  have hnonneg : ∀ q, 0 ≤ z q := fun q ↦ by
    rcases hbin q with h0 | h1
    · simp [h0]
    · simp [h1]
  have hex : ∃ q₀ : Q, z q₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ q : Q, z q = 0 := fun q ↦ (hbin q).resolve_right (hnone q)
    have hzero : (∑ q : Q, z q) = 0 := Finset.sum_eq_zero fun q _ ↦ hall0 q
    rw [hzero] at hsum
    exact zero_ne_one hsum
  obtain ⟨q₀, hq₀⟩ := hex
  refine ⟨q₀, ?_, ?_⟩
  · funext q
    by_cases hq : q = q₀
    · subst hq; simp [hq₀]
    · simp only [Pi.single_eq_of_ne hq]
      by_contra hne0
      have hq1 : z q = 1 := (hbin q).resolve_left hne0
      have htwo : (2 : K) ≤ ∑ r : Q, z r := by
        have hsub : ({q₀, q} : Finset Q) ⊆ Finset.univ := Finset.subset_univ _
        calc (2 : K) = z q₀ + z q := by rw [hq₀, hq1]; norm_num
          _ = ∑ r ∈ ({q₀, q} : Finset Q), z r := by
                rw [Finset.sum_pair (Ne.symm hq)]
          _ ≤ ∑ r : Q, z r :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hnonneg r
      rw [hsum] at htwo
      linarith
  · intro q₁ hq₁
    by_contra hne
    have h1 := congrFun hq₁ q₀
    rw [hq₀, Pi.single_eq_of_ne (Ne.symm hne)] at h1
    exact one_ne_zero h1

/-- Convexity of the Dantzig–Wolfe master feasible set over `ℝ`. -/
theorem convex_isDWMasterFeasible (res : Q → m → ℝ) (rhs : m → ℝ) :
    Convex ℝ {z : Q → ℝ | IsDWMasterFeasible res rhs z} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isDWMasterFeasible_iff, isSimplexWeight_iff] at hz₁ hz₂ ⊢
  refine ⟨⟨fun q ↦ add_nonneg (mul_nonneg ha (hz₁.1.1 q)) (mul_nonneg hb (hz₂.1.1 q)), ?_⟩,
    fun i ↦ ?_⟩
  · calc ∑ q, (a • z₁ + b • z₂) q
        = a * (∑ q, z₁ q) + b * (∑ q, z₂ q) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 := by rw [hz₁.1.2, hz₂.1.2]; linarith
  · calc masterUsage res (a • z₁ + b • z₂) i
        = a * masterUsage res z₁ i + b * masterUsage res z₂ i := by
          simp only [masterUsage_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ a * rhs i + b * rhs i :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁.2 i) ha)
            (mul_le_mul_of_nonneg_left (hz₂.2 i) hb)
      _ = rhs i := by rw [← add_mul, hab, one_mul]

end ConvexityAndBinary
end SimplexAndMaster

/-! ### 2. Dantzig–Wolfe dual, reduced cost, weak duality, and strong duality -/

section DWDuality
variable {m Q K : Type*} [Fintype m]

section DualDefs
variable [CommRing K]

/-- Dual objective `(∑ i, lam i * rhs i) + mu` for the Dantzig–Wolfe master LP. -/
def dwDualObj (rhs : m → K) (lam : m → K) (mu : K) : K :=
  (∑ i, lam i * rhs i) + mu

lemma dwDualObj_def (rhs : m → K) (lam : m → K) (mu : K) :
    dwDualObj rhs lam mu = (∑ i, lam i * rhs i) + mu := rfl

@[simp, grind =] lemma dwDualObj_apply (rhs : m → K) (lam : m → K) (mu : K) :
    dwDualObj rhs lam mu = (∑ i, lam i * rhs i) + mu := rfl

/-- Maximization reduced cost `val q - (∑ i, lam i * res q i) - mu` of column `q` with respect to
linking dual multipliers `lam : m → K` and convexity multiplier `mu : K`. Positive reduced cost
indicates a column that can improve the maximization master LP; nonpositivity for all `q`
characterizes dual feasibility. -/
def dwReducedCost (val : Q → K) (res : Q → m → K) (lam : m → K) (mu : K) (q : Q) : K :=
  val q - (∑ i, lam i * res q i) - mu

lemma dwReducedCost_def (val : Q → K) (res : Q → m → K) (lam : m → K) (mu : K) (q : Q) :
    dwReducedCost val res lam mu q = val q - (∑ i, lam i * res q i) - mu := rfl

@[simp, grind =] lemma dwReducedCost_apply (val : Q → K) (res : Q → m → K)
    (lam : m → K) (mu : K) (q : Q) :
    dwReducedCost val res lam mu q = val q - (∑ i, lam i * res q i) - mu := rfl

section DualOrder
variable [PartialOrder K]

/-- Dual feasibility for the Dantzig–Wolfe master LP: `0 ≤ lam i` for all linking constraints `i`
and `dwReducedCost val res lam mu q ≤ 0` for all columns `q`. -/
def IsDWDualFeasible (val : Q → K) (res : Q → m → K) (lam : m → K) (mu : K) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∀ q, dwReducedCost val res lam mu q ≤ 0

lemma isDWDualFeasible_def (val : Q → K) (res : Q → m → K) (lam : m → K) (mu : K) :
    IsDWDualFeasible val res lam mu =
      ((∀ i, 0 ≤ lam i) ∧ ∀ q, dwReducedCost val res lam mu q ≤ 0) := rfl

@[simp, grind =] lemma isDWDualFeasible_iff {val : Q → K} {res : Q → m → K}
    {lam : m → K} {mu : K} :
    IsDWDualFeasible val res lam mu ↔
      (∀ i, 0 ≤ lam i) ∧ ∀ q, dwReducedCost val res lam mu q ≤ 0 := .rfl

/-- Nonnegativity of linking multipliers for a dual feasible pair. -/
theorem IsDWDualFeasible.lam_nonneg {val : Q → K} {res : Q → m → K} {lam : m → K} {mu : K}
    (h : IsDWDualFeasible val res lam mu) (i : m) : 0 ≤ lam i := h.1 i

/-- Nonpositivity of reduced costs for a dual feasible pair. -/
theorem IsDWDualFeasible.reducedCost_nonpos {val : Q → K} {res : Q → m → K} {lam : m → K} {mu : K}
    (h : IsDWDualFeasible val res lam mu) (q : Q) : dwReducedCost val res lam mu q ≤ 0 := h.2 q

/-- Dual optimality for the Dantzig–Wolfe master LP. -/
def IsDWDualOptimal (val : Q → K) (res : Q → m → K) (rhs : m → K)
    (lam : m → K) (mu : K) : Prop :=
  IsDWDualFeasible val res lam mu ∧
    ∀ lam' mu', IsDWDualFeasible val res lam' mu' → dwDualObj rhs lam mu ≤ dwDualObj rhs lam' mu'

lemma isDWDualOptimal_def (val : Q → K) (res : Q → m → K) (rhs : m → K)
    (lam : m → K) (mu : K) :
    IsDWDualOptimal val res rhs lam mu =
      (IsDWDualFeasible val res lam mu ∧
        ∀ lam' mu', IsDWDualFeasible val res lam' mu' →
          dwDualObj rhs lam mu ≤ dwDualObj rhs lam' mu') := rfl

@[simp, grind =] lemma isDWDualOptimal_iff {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {lam : m → K} {mu : K} :
    IsDWDualOptimal val res rhs lam mu ↔
      IsDWDualFeasible val res lam mu ∧
        ∀ lam' mu', IsDWDualFeasible val res lam' mu' →
          dwDualObj rhs lam mu ≤ dwDualObj rhs lam' mu' := .rfl

/-- A dual optimal pair is dual feasible. -/
theorem IsDWDualOptimal.isDWDualFeasible {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {lam : m → K} {mu : K} (h : IsDWDualOptimal val res rhs lam mu) :
    IsDWDualFeasible val res lam mu := h.1

/-- A dual optimal pair minimizes `dwDualObj` over all dual feasible pairs. -/
theorem IsDWDualOptimal.le_dwDualObj {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {lam lam' : m → K} {mu mu' : K} (h : IsDWDualOptimal val res rhs lam mu)
    (h' : IsDWDualFeasible val res lam' mu') : dwDualObj rhs lam mu ≤ dwDualObj rhs lam' mu' :=
  h.2 lam' mu' h'

end DualOrder

section GapAndWeakDuality
variable [Fintype Q]

/-- **Exact Dantzig–Wolfe duality-gap identity**: for any simplex-normalized weight vector
`∑ q, z q = 1` and any dual pair `(lam, mu)`,
`dwDualObj rhs lam mu - masterObj val z =
  (∑ i, lam i * (rhs i - masterUsage res z i)) + ∑ q, z q * (-dwReducedCost val res lam mu q)`. -/
theorem dwDualObj_sub_masterObj_eq (val : Q → K) (res : Q → m → K) (rhs : m → K)
    {z : Q → K} (hsum : ∑ q, z q = 1) (lam : m → K) (mu : K) :
    dwDualObj rhs lam mu - masterObj val z =
      (∑ i, lam i * (rhs i - masterUsage res z i)) +
        ∑ q, z q * (-dwReducedCost val res lam mu q) := by
  have hcomm : ∑ i : m, lam i * masterUsage res z i =
      ∑ q : Q, z q * ∑ i : m, lam i * res q i := by
    simp only [masterUsage_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h1 : ∑ i : m, lam i * (rhs i - masterUsage res z i) =
      (∑ i : m, lam i * rhs i) - ∑ i : m, lam i * masterUsage res z i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ q : Q, z q * (-dwReducedCost val res lam mu q) =
      (∑ q : Q, z q * ∑ i : m, lam i * res q i) + mu - masterObj val z := by
    have hpt : ∀ q : Q, z q * (-dwReducedCost val res lam mu q) =
        (z q * (∑ i : m, lam i * res q i) + z q * mu) - z q * val q := fun q ↦ by
      simp only [dwReducedCost_def]; ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
      one_mul, masterObj_def]
  rw [h1, h2, hcomm, dwDualObj_def]
  ring

variable [PartialOrder K] [IsOrderedRing K]

/-- **Dantzig–Wolfe weak duality**: for every master primal feasible `z` and dual feasible
`(lam, mu)`, `masterObj val z ≤ dwDualObj rhs lam mu`. -/
theorem dw_weak_duality {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z : Q → K} {lam : m → K} {mu : K}
    (hz : IsDWMasterFeasible res rhs z) (hd : IsDWDualFeasible val res lam mu) :
    masterObj val z ≤ dwDualObj rhs lam mu := by
  have hgap := dwDualObj_sub_masterObj_eq val res rhs hz.isSimplexWeight.sum_eq_one lam mu
  have h1 : 0 ≤ ∑ i, lam i * (rhs i - masterUsage res z i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.lam_nonneg i) (sub_nonneg.mpr (hz.usage_le i))
  have h2 : 0 ≤ ∑ q, z q * (-dwReducedCost val res lam mu q) :=
    Finset.sum_nonneg fun q _ ↦
      mul_nonneg (hz.isSimplexWeight.nonneg q) (neg_nonneg.mpr (hd.reducedCost_nonpos q))
  exact sub_nonneg.mp (hgap ▸ add_nonneg h1 h2)

/-- **Dantzig–Wolfe complementary slackness characterization**: for primal feasible `z` and dual
feasible `(lam, mu)`, zero duality gap `masterObj val z = dwDualObj rhs lam mu` holds iff every
linking constraint and every column satisfy complementary slackness. -/
theorem dw_complementary_slackness_iff {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z : Q → K} {lam : m → K} {mu : K}
    (hz : IsDWMasterFeasible res rhs z) (hd : IsDWDualFeasible val res lam mu) :
    masterObj val z = dwDualObj rhs lam mu ↔
      (∀ i, lam i * (rhs i - masterUsage res z i) = 0) ∧
        (∀ q, z q * dwReducedCost val res lam mu q = 0) := by
  have hgap := dwDualObj_sub_masterObj_eq val res rhs hz.isSimplexWeight.sum_eq_one lam mu
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ lam i * (rhs i - masterUsage res z i) := fun i _ ↦
    mul_nonneg (hd.lam_nonneg i) (sub_nonneg.mpr (hz.usage_le i))
  have h2 : ∀ q ∈ Finset.univ, 0 ≤ z q * (-dwReducedCost val res lam mu q) := fun q _ ↦
    mul_nonneg (hz.isSimplexWeight.nonneg q) (neg_nonneg.mpr (hd.reducedCost_nonpos q))
  have hsum1 : 0 ≤ ∑ i : m, lam i * (rhs i - masterUsage res z i) := Finset.sum_nonneg h1
  have hsum2 : 0 ≤ ∑ q : Q, z q * (-dwReducedCost val res lam mu q) := Finset.sum_nonneg h2
  rw [eq_comm, ← sub_eq_zero, hgap, add_eq_zero_iff_of_nonneg hsum1 hsum2,
    Finset.sum_eq_zero_iff_of_nonneg h1, Finset.sum_eq_zero_iff_of_nonneg h2]
  refine and_congr (by simp) ⟨fun h q ↦ ?_, fun h q _ ↦ ?_⟩
  · have hq := h q (Finset.mem_univ q)
    rwa [mul_neg, neg_eq_zero] at hq
  · rw [mul_neg, neg_eq_zero]
    exact h q

/-- Complementary slackness certifies primal optimality of `z` in the Dantzig–Wolfe master LP. -/
theorem isDWMasterOptimal_of_complementary_slackness {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z : Q → K} {lam : m → K} {mu : K}
    (hz : IsDWMasterFeasible res rhs z) (hd : IsDWDualFeasible val res lam mu)
    (hlam : ∀ i, lam i * (rhs i - masterUsage res z i) = 0)
    (hrc : ∀ q, z q * dwReducedCost val res lam mu q = 0) :
    IsDWMasterOptimal val res rhs z := by
  have hEq := (dw_complementary_slackness_iff hz hd).mpr ⟨hlam, hrc⟩
  exact ⟨hz, fun _ hz' ↦ (dw_weak_duality hz' hd).trans_eq hEq.symm⟩

/-- Complementary slackness certifies dual optimality of `(lam, mu)` in the Dantzig–Wolfe master
LP. -/
theorem isDWDualOptimal_of_complementary_slackness {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z : Q → K} {lam : m → K} {mu : K}
    (hz : IsDWMasterFeasible res rhs z) (hd : IsDWDualFeasible val res lam mu)
    (hlam : ∀ i, lam i * (rhs i - masterUsage res z i) = 0)
    (hrc : ∀ q, z q * dwReducedCost val res lam mu q = 0) :
    IsDWDualOptimal val res rhs lam mu := by
  have hEq := (dw_complementary_slackness_iff hz hd).mpr ⟨hlam, hrc⟩
  exact ⟨hd, fun _ _ hd' ↦ hEq.symm.trans_le (dw_weak_duality hz hd')⟩

end GapAndWeakDuality
end DualDefs

section DualFeasibilityFinite
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On any nonempty finite column pool `Q`, the Dantzig–Wolfe dual is automatically feasible
(taking `lam = 0` and `mu = max_q val q`). -/
theorem exists_isDWDualFeasible_of_nonempty [Finite Q] [Nonempty Q] (val : Q → K)
    (res : Q → m → K) :
    ∃ lam : m → K, ∃ mu : K, IsDWDualFeasible val res lam mu := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let mu : K := Finset.univ.sup' Finset.univ_nonempty val
  refine ⟨0, mu, fun _ ↦ le_rfl, fun q ↦ ?_⟩
  simp only [dwReducedCost_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  exact sub_nonpos.mpr (Finset.le_sup' val (Finset.mem_univ q))

end DualFeasibilityFinite

section StrongDualityField
variable [Fintype Q]

private def dwStdMatrix [CommRing K] [DecidableEq m] (res : Q → m → K) :
    Matrix (m ⊕ Unit) (Q ⊕ m) K :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, .inl q => res q i
    | .inl i, .inr j => if i = j then 1 else 0
    | .inr (), .inl _ => 1
    | .inr (), .inr _ => 0

private def dwStdRhs [CommRing K] (rhs : m → K) : m ⊕ Unit → K :=
  Sum.elim rhs (fun _ ↦ 1)

private def dwStdCost [CommRing K] (val : Q → K) : Q ⊕ m → K :=
  Sum.elim (-val) 0

private lemma dwStd_cost_dotProduct [CommRing K] (val : Q → K) (x : Q ⊕ m → K) :
    dwStdCost val ⬝ᵥ x = -masterObj val (x ∘ Sum.inl) := by
  simp only [dwStdCost, masterObj_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, neg_mul, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib, Function.comp_apply]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma dwStd_isPrimalFeasible_iff [DecidableEq m] (res : Q → m → K) (rhs : m → K)
    (x : Q ⊕ m → K) :
    IsPrimalFeasible (dwStdMatrix res) (dwStdRhs rhs) x ↔
      IsSimplexWeight (x ∘ Sum.inl) ∧
        (∀ i, x (.inr i) = rhs i - masterUsage res (x ∘ Sum.inl) i) ∧
        (∀ i, 0 ≤ x (.inr i)) := by
  rw [isPrimalFeasible_iff, isSimplexWeight_iff]
  constructor
  · rintro ⟨hAx, hx0⟩
    have hsum : ∑ q : Q, x (.inl q) = 1 := by
      have h := congrFun hAx (.inr ())
      simpa [dwStdMatrix, dwStdRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
    have hrow : ∀ i : m, x (.inr i) = rhs i - masterUsage res (x ∘ Sum.inl) i := fun i ↦ by
      have h := congrFun hAx (.inl i)
      simp only [dwStdMatrix, dwStdRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at h
      have hcomm : ∑ q : Q, res q i * x (.inl q) = masterUsage res (x ∘ Sum.inl) i := by
        simp only [masterUsage_def, Function.comp_apply]
        exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      linarith
    exact ⟨⟨fun q ↦ hx0 (.inl q), hsum⟩, hrow, fun i ↦ hx0 (.inr i)⟩
  · rintro ⟨⟨hz0, hsum⟩, hrow, hs0⟩
    refine ⟨funext fun r ↦ ?_, fun c ↦ ?_⟩
    · cases r with
      | inl i =>
        simp only [dwStdMatrix, dwStdRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Sum.elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        have hcomm : ∑ q : Q, res q i * x (.inl q) = masterUsage res (x ∘ Sum.inl) i := by
          simp only [masterUsage_def, Function.comp_apply]
          exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
        linarith [hrow i]
      | inr u =>
        cases u
        simpa [dwStdMatrix, dwStdRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hsum
    · cases c with
      | inl q => exact hz0 q
      | inr i => exact hs0 i

omit [Fintype Q] in
private lemma dwStd_isDualFeasible_iff [DecidableEq m] (val : Q → K) (res : Q → m → K)
    (y : m ⊕ Unit → K) :
    IsDualFeasible (dwStdMatrix res) (dwStdCost val) y ↔
      IsDWDualFeasible val res (fun i ↦ -y (.inl i)) (-y (.inr ())) := by
  rw [isDualFeasible_iff, isDWDualFeasible_iff]
  constructor
  · intro hy
    refine ⟨fun i ↦ ?_, fun q ↦ ?_⟩
    · have h := hy (.inr i)
      simp only [dwStdMatrix, dwStdCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inr, Pi.zero_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_mul,
        add_zero] at h
      linarith
    · have h := hy (.inl q)
      simp only [dwStdMatrix, dwStdCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Pi.neg_apply,
        one_mul] at h
      simp only [dwReducedCost_def, neg_mul, Finset.sum_neg_distrib]
      have hcomm : ∑ i : m, y (.inl i) * res q i = ∑ i : m, res q i * y (.inl i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
  · rintro ⟨hlam, hrc⟩ c
    cases c with
    | inl q =>
      have hq := hrc q
      simp only [dwReducedCost_def, neg_mul, Finset.sum_neg_distrib] at hq
      simp only [dwStdMatrix, dwStdCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Pi.neg_apply,
        one_mul]
      have hcomm : ∑ i : m, y (.inl i) * res q i = ∑ i : m, res q i * y (.inl i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
    | inr i =>
      have hi := hlam i
      simp only [dwStdMatrix, dwStdCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inr, Pi.zero_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
      linarith

private lemma dwStd_rhs_dotProduct (rhs : m → K) (y : m ⊕ Unit → K) :
    dwStdRhs rhs ⬝ᵥ y = -dwDualObj rhs (fun i ↦ -y (.inl i)) (-y (.inr ())) := by
  simp only [dwStdRhs, dwDualObj_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib]
  have hcomm : ∑ i : m, y (.inl i) * rhs i = ∑ i : m, rhs i * y (.inl i) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith

/-- **Unconditional Dantzig–Wolfe strong duality (attainment from feasibility)**: over any linearly
ordered field `K`, whenever the finite-pool master LP is primal feasible, there exist primal
optimal `z` and dual optimal `(lam, mu)` with `masterObj val z = dwDualObj rhs lam mu`. -/
theorem exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible
    {val : Q → K} {res : Q → m → K} {rhs : m → K}
    (hfeas : ∃ z, IsDWMasterFeasible res rhs z) :
    ∃ z lam mu, IsDWMasterOptimal val res rhs z ∧ IsDWDualOptimal val res rhs lam mu ∧
      masterObj val z = dwDualObj rhs lam mu := by
  classical
  obtain ⟨z₀, hz₀⟩ := hfeas
  have hne : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ q : Q, z₀ q = 0 := Finset.sum_eq_zero fun q _ ↦ (IsEmpty.false q).elim
    exact zero_ne_one (h0.symm.trans hz₀.isSimplexWeight.sum_eq_one)
  have hP : ∃ x, IsPrimalFeasible (dwStdMatrix res) (dwStdRhs rhs) x := by
    refine ⟨Sum.elim z₀ (fun i ↦ rhs i - masterUsage res z₀ i),
      (dwStd_isPrimalFeasible_iff res rhs _).mpr ?_⟩
    exact ⟨hz₀.isSimplexWeight, fun _ ↦ rfl, fun i ↦ sub_nonneg.mpr (hz₀.usage_le i)⟩
  have hD : ∃ y, IsDualFeasible (dwStdMatrix res) (dwStdCost val) y := by
    obtain ⟨lam₀, mu₀, hd₀⟩ := exists_isDWDualFeasible_of_nonempty val res
    refine ⟨Sum.elim (-lam₀) (fun _ ↦ -mu₀), (dwStd_isDualFeasible_iff val res _).mpr ?_⟩
    simpa using hd₀
  obtain ⟨xStar, yStar, hxOpt, hyOpt, hEq⟩ :=
    exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  let zStar : Q → K := xStar ∘ Sum.inl
  let lamStar : m → K := fun i ↦ -yStar (.inl i)
  let muStar : K := -yStar (.inr ())
  have hxFeas := (dwStd_isPrimalFeasible_iff res rhs xStar).mp hxOpt.isPrimalFeasible
  have hzFeas : IsDWMasterFeasible res rhs zStar :=
    ⟨hxFeas.1, fun i ↦ sub_nonneg.mp (hxFeas.2.1 i ▸ hxFeas.2.2 i)⟩
  have hdFeas : IsDWDualFeasible val res lamStar muStar :=
    (dwStd_isDualFeasible_iff val res yStar).mp hyOpt.isDualFeasible
  have hValEq : masterObj val zStar = dwDualObj rhs lamStar muStar := by
    rw [dwStd_cost_dotProduct, dwStd_rhs_dotProduct] at hEq
    exact neg_inj.mp hEq
  refine ⟨zStar, lamStar, muStar,
    ⟨hzFeas, fun _ hz' ↦ (dw_weak_duality hz' hdFeas).trans_eq hValEq.symm⟩,
    ⟨hdFeas, fun _ _ hd' ↦ hValEq.symm.trans_le (dw_weak_duality hzFeas hd')⟩,
    hValEq⟩

/-- **Dantzig–Wolfe strong duality (primal optimal to dual optimal)**: every master optimal `z`
admits a dual optimal pair `(lam, mu)` with `masterObj val z = dwDualObj rhs lam mu`. -/
theorem exists_isDWDualOptimal_of_isDWMasterOptimal
    {val : Q → K} {res : Q → m → K} {rhs : m → K} {z : Q → K}
    (hz : IsDWMasterOptimal val res rhs z) :
    ∃ lam mu, IsDWDualOptimal val res rhs lam mu ∧ masterObj val z = dwDualObj rhs lam mu := by
  obtain ⟨zStar, lam, mu, hzStar, hdOpt, hEq⟩ :=
    exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible (val := val) ⟨z, hz.isDWMasterFeasible⟩
  have hobj : masterObj val z = masterObj val zStar :=
    le_antisymm (hzStar.masterObj_le hz.isDWMasterFeasible)
      (hz.masterObj_le hzStar.isDWMasterFeasible)
  exact ⟨lam, mu, hdOpt, hobj.trans hEq⟩

/-- **Zero-gap optimality characterization for the Dantzig–Wolfe master LP**: `z` is master optimal
iff `z` is master feasible and matches some dual feasible objective value. -/
theorem isDWMasterOptimal_iff_exists_isDWDualFeasible_eq
    {val : Q → K} {res : Q → m → K} {rhs : m → K} {z : Q → K} :
    IsDWMasterOptimal val res rhs z ↔
      IsDWMasterFeasible res rhs z ∧
        ∃ lam mu, IsDWDualFeasible val res lam mu ∧ masterObj val z = dwDualObj rhs lam mu := by
  refine ⟨fun hz ↦ ?_, fun ⟨hz, lam, mu, hd, hEq⟩ ↦
    ⟨hz, fun _ hz' ↦ (dw_weak_duality hz' hd).trans_eq hEq.symm⟩⟩
  obtain ⟨lam, mu, hdOpt, hEq⟩ := exists_isDWDualOptimal_of_isDWMasterOptimal hz
  exact ⟨hz.isDWMasterFeasible, lam, mu, hdOpt.isDWDualFeasible, hEq⟩

end StrongDualityField
end DWDuality

/-! ### 3. Restricted master problem, pricing termination, and finite column generation -/

section ColumnGeneration
variable {m Q K : Type*}

section RestrictedDefs
variable [Fintype Q] [CommSemiring K] [PartialOrder K]

/-- Feasibility for the Dantzig–Wolfe restricted master problem (RMP) supported on a column subset
`S : Finset Q`. -/
def IsDWRestrictedFeasible (res : Q → m → K) (rhs : m → K) (S : Finset Q) (z : Q → K) : Prop :=
  IsDWMasterFeasible res rhs z ∧ ∀ q, q ∉ S → z q = 0

lemma isDWRestrictedFeasible_def (res : Q → m → K) (rhs : m → K) (S : Finset Q) (z : Q → K) :
    IsDWRestrictedFeasible res rhs S z =
      (IsDWMasterFeasible res rhs z ∧ ∀ q, q ∉ S → z q = 0) := rfl

@[simp, grind =] lemma isDWRestrictedFeasible_iff {res : Q → m → K} {rhs : m → K}
    {S : Finset Q} {z : Q → K} :
    IsDWRestrictedFeasible res rhs S z ↔
      IsDWMasterFeasible res rhs z ∧ ∀ q, q ∉ S → z q = 0 := .rfl

/-- Every restricted-master feasible vector is feasible for the full master LP. -/
theorem IsDWRestrictedFeasible.isDWMasterFeasible {res : Q → m → K} {rhs : m → K}
    {S : Finset Q} {z : Q → K} (hz : IsDWRestrictedFeasible res rhs S z) :
    IsDWMasterFeasible res rhs z := hz.1

/-- Restricted-master feasible vectors vanish outside `S`. -/
theorem IsDWRestrictedFeasible.eq_zero_of_notMem {res : Q → m → K} {rhs : m → K}
    {S : Finset Q} {z : Q → K} (hz : IsDWRestrictedFeasible res rhs S z)
    {q : Q} (hq : q ∉ S) : z q = 0 := hz.2 q hq

/-- Monotonicity of restricted-master feasibility under enlarging the active column pool `S`. -/
theorem IsDWRestrictedFeasible.mono {res : Q → m → K} {rhs : m → K}
    {S₁ S₂ : Finset Q} {z : Q → K} (hz : IsDWRestrictedFeasible res rhs S₁ z)
    (hsub : S₁ ⊆ S₂) : IsDWRestrictedFeasible res rhs S₂ z :=
  ⟨hz.1, fun q hq ↦ hz.2 q fun hmem ↦ hq (hsub hmem)⟩

/-- Optimality for the restricted master LP on column pool `S : Finset Q`. -/
def IsDWRestrictedOptimal (val : Q → K) (res : Q → m → K) (rhs : m → K)
    (S : Finset Q) (z : Q → K) : Prop :=
  IsDWRestrictedFeasible res rhs S z ∧
    ∀ z', IsDWRestrictedFeasible res rhs S z' → masterObj val z' ≤ masterObj val z

lemma isDWRestrictedOptimal_def (val : Q → K) (res : Q → m → K) (rhs : m → K)
    (S : Finset Q) (z : Q → K) :
    IsDWRestrictedOptimal val res rhs S z =
      (IsDWRestrictedFeasible res rhs S z ∧
        ∀ z', IsDWRestrictedFeasible res rhs S z' → masterObj val z' ≤ masterObj val z) := rfl

@[simp, grind =] lemma isDWRestrictedOptimal_iff {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {S : Finset Q} {z : Q → K} :
    IsDWRestrictedOptimal val res rhs S z ↔
      IsDWRestrictedFeasible res rhs S z ∧
        ∀ z', IsDWRestrictedFeasible res rhs S z' → masterObj val z' ≤ masterObj val z := .rfl

/-- Adding columns to the restricted master pool can only preserve or increase the optimal value. -/
theorem IsDWRestrictedOptimal.mono_obj_le {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {S₁ S₂ : Finset Q} {z₁ z₂ : Q → K}
    (hz₁ : IsDWRestrictedOptimal val res rhs S₁ z₁)
    (hz₂ : IsDWRestrictedOptimal val res rhs S₂ z₂) (hsub : S₁ ⊆ S₂) :
    masterObj val z₁ ≤ masterObj val z₂ :=
  hz₂.2 z₁ (hz₁.1.mono hsub)

end RestrictedDefs

section PricingPool
variable [Fintype m] [CommRing K] [PartialOrder K]

/-- Any column with strictly positive reduced cost against a restricted-master dual feasible pair
`(lam, mu)` (i.e., `dwReducedCost ≤ 0` on `S`) cannot already belong to `S`. -/
theorem not_mem_of_pos_dwReducedCost {val : Q → K} {res : Q → m → K}
    {S : Finset Q} {lam : m → K} {mu : K} {q : Q}
    (hS : ∀ q' ∈ S, dwReducedCost val res lam mu q' ≤ 0)
    (hq : 0 < dwReducedCost val res lam mu q) : q ∉ S :=
  fun hmem ↦ not_lt_of_ge (hS q hmem) hq

/-- Inserting a positively priced column strictly increases the cardinality of the active column
pool by `1`. -/
theorem card_insert_of_pos_dwReducedCost [DecidableEq Q] {val : Q → K} {res : Q → m → K}
    {S : Finset Q} {lam : m → K} {mu : K} {q : Q}
    (hS : ∀ q' ∈ S, dwReducedCost val res lam mu q' ≤ 0)
    (hq : 0 < dwReducedCost val res lam mu q) :
    (insert q S).card = S.card + 1 :=
  Finset.card_insert_of_notMem (not_mem_of_pos_dwReducedCost hS hq)

end PricingPool

section PricingAndTermination
variable [Fintype m] [Fintype Q] [CommRing K] [PartialOrder K] [IsOrderedRing K]

/-- **Lagrangian upper bound during column generation**: for any master feasible `z'` and any
nonnegative linking multipliers `lam` with scalar `mu`, if every column has reduced cost at most
`r`, then `masterObj val z' ≤ dwDualObj rhs lam mu + r`. -/
theorem dw_lagrangian_upper_bound {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {z' : Q → K} {lam : m → K} {mu r : K}
    (hz' : IsDWMasterFeasible res rhs z') (hlam : ∀ i, 0 ≤ lam i)
    (hrc : ∀ q, dwReducedCost val res lam mu q ≤ r) :
    masterObj val z' ≤ dwDualObj rhs lam mu + r := by
  have hd : IsDWDualFeasible val res lam (mu + r) := by
    refine ⟨hlam, fun q ↦ ?_⟩
    have hq := hrc q
    simp only [dwReducedCost_def] at hq ⊢
    calc val q - (∑ i, lam i * res q i) - (mu + r)
        = (val q - (∑ i, lam i * res q i) - mu) - r := by ring
      _ ≤ 0 := sub_nonpos.mpr hq
  have hw := dw_weak_duality hz' hd
  simpa [dwDualObj_def, add_assoc] using hw

/-- **Dantzig–Wolfe pricing optimality criterion (primal)**: if `z` is feasible for the restricted
master on `S` and `(lam, mu)` achieves `dwDualObj rhs lam mu = masterObj val z` with `lam ≥ 0` and
nonpositive reduced cost across the full column universe `Q`, then `z` is globally optimal for the
full master LP. -/
theorem isDWMasterOptimal_of_restricted_pricing {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {S : Finset Q} {z : Q → K} {lam : m → K} {mu : K}
    (hz : IsDWRestrictedFeasible res rhs S z)
    (hlam : ∀ i, 0 ≤ lam i) (hgap : dwDualObj rhs lam mu = masterObj val z)
    (hpricing : ∀ q : Q, dwReducedCost val res lam mu q ≤ 0) :
    IsDWMasterOptimal val res rhs z :=
  ⟨hz.isDWMasterFeasible, fun _ hz' ↦ (dw_weak_duality hz' ⟨hlam, hpricing⟩).trans_eq hgap⟩

/-- **Dantzig–Wolfe pricing optimality criterion (dual)**: under the hypotheses of
`isDWMasterOptimal_of_restricted_pricing`, `(lam, mu)` is globally dual optimal for the full master
LP. -/
theorem isDWDualOptimal_of_restricted_pricing {val : Q → K} {res : Q → m → K} {rhs : m → K}
    {S : Finset Q} {z : Q → K} {lam : m → K} {mu : K}
    (hz : IsDWRestrictedFeasible res rhs S z)
    (hlam : ∀ i, 0 ≤ lam i) (hgap : dwDualObj rhs lam mu = masterObj val z)
    (hpricing : ∀ q : Q, dwReducedCost val res lam mu q ≤ 0) :
    IsDWDualOptimal val res rhs lam mu :=
  ⟨⟨hlam, hpricing⟩, fun _ _ hd' ↦ hgap.trans_le (dw_weak_duality hz.isDWMasterFeasible hd')⟩

end PricingAndTermination

/-- **Finite termination bound for delayed column generation**: any chain of column pools
`S 0, S 1, ..., S k` where each transition strictly enlarges the pool (as produced by inserting a
column with strictly positive reduced cost) has length `k ≤ Fintype.card Q - (S 0).card`. -/
theorem columnGeneration_steps_le_card_sub [Fintype Q] (S : ℕ → Finset Q) {k : ℕ}
    (hstep : ∀ t < k, (S t).card + 1 ≤ (S (t + 1)).card) :
    k ≤ Fintype.card Q - (S 0).card := by
  have hgrow : ∀ t ≤ k, (S 0).card + t ≤ (S t).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hstep t ht
      omega
  have hle : (S 0).card + k ≤ Fintype.card Q := (hgrow k le_rfl).trans (Finset.card_le_univ (S k))
  omega

end ColumnGeneration

/-! ### 4. Separable multi-agent pricing decomposition -/

section SeparablePricing
variable {α m K : Type*} {P : α → Type*} [Fintype m] [CommRing K]

/-- Local per-agent pricing subproblem objective
`valLoc a p - ∑ i, lam i * resLoc a p i` for agent `a : α` and local plan `p : P a`. -/
def dwSeparableSubproblemObj (valLoc : ∀ a, P a → K) (resLoc : ∀ a, P a → m → K)
    (lam : m → K) (a : α) (p : P a) : K :=
  valLoc a p - ∑ i, lam i * resLoc a p i

lemma dwSeparableSubproblemObj_def (valLoc : ∀ a, P a → K) (resLoc : ∀ a, P a → m → K)
    (lam : m → K) (a : α) (p : P a) :
    dwSeparableSubproblemObj valLoc resLoc lam a p =
      valLoc a p - ∑ i, lam i * resLoc a p i := rfl

@[simp, grind =] lemma dwSeparableSubproblemObj_apply (valLoc : ∀ a, P a → K)
    (resLoc : ∀ a, P a → m → K) (lam : m → K) (a : α) (p : P a) :
    dwSeparableSubproblemObj valLoc resLoc lam a p =
      valLoc a p - ∑ i, lam i * resLoc a p i := rfl

variable [Fintype α]

/-- **Exact separable pricing decomposition**: when the global column objective and linking
resource usage decompose additively across agents `a : α`, the global reduced cost of a joint plan
`p : ∀ a, P a` equals `(∑ a, dwSeparableSubproblemObj valLoc resLoc lam a (p a)) - mu`. -/
theorem dwReducedCost_separable_eq
    (valLoc : ∀ a, P a → K) (resLoc : ∀ a, P a → m → K) (lam : m → K) (mu : K) (p : ∀ a, P a) :
    dwReducedCost (fun q : ∀ a, P a ↦ ∑ a, valLoc a (q a))
        (fun q i ↦ ∑ a, resLoc a (q a) i) lam mu p =
      (∑ a, dwSeparableSubproblemObj valLoc resLoc lam a (p a)) - mu := by
  simp only [dwReducedCost_def, dwSeparableSubproblemObj_def, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- If each local plan `pStar a` maximizes agent `a`'s pricing subproblem objective, then the
assembled joint plan `pStar` maximizes the global reduced cost across all joint plans. -/
theorem forall_dwReducedCost_le_of_local_max [PartialOrder K] [IsOrderedAddMonoid K]
    {valLoc : ∀ a, P a → K} {resLoc : ∀ a, P a → m → K} {lam : m → K} {mu : K}
    {pStar : ∀ a, P a}
    (hloc : ∀ a (q : P a),
      dwSeparableSubproblemObj valLoc resLoc lam a q ≤
        dwSeparableSubproblemObj valLoc resLoc lam a (pStar a))
    (p : ∀ a, P a) :
    dwReducedCost (fun q : ∀ a, P a ↦ ∑ a, valLoc a (q a))
        (fun q i ↦ ∑ a, resLoc a (q a) i) lam mu p ≤
      dwReducedCost (fun q : ∀ a, P a ↦ ∑ a, valLoc a (q a))
        (fun q i ↦ ∑ a, resLoc a (q a) i) lam mu pStar := by
  rw [dwReducedCost_separable_eq, dwReducedCost_separable_eq]
  exact sub_le_sub_right (Finset.sum_le_sum fun a _ ↦ hloc a (p a)) mu

/-- On nonempty finite local plan spaces `P a` over a linearly ordered ring `K`, solving each
independent per-agent pricing subproblem yields a global reduced-cost maximizer. -/
theorem exists_separable_pricing_maximizer [LinearOrder K] [IsOrderedAddMonoid K]
    [∀ a, Finite (P a)] [∀ a, Nonempty (P a)]
    (valLoc : ∀ a, P a → K) (resLoc : ∀ a, P a → m → K) (lam : m → K) (mu : K) :
    ∃ pStar : ∀ a, P a, ∀ p : ∀ a, P a,
      dwReducedCost (fun q : ∀ a, P a ↦ ∑ a, valLoc a (q a))
          (fun q i ↦ ∑ a, resLoc a (q a) i) lam mu p ≤
        dwReducedCost (fun q : ∀ a, P a ↦ ∑ a, valLoc a (q a))
          (fun q i ↦ ∑ a, resLoc a (q a) i) lam mu pStar := by
  have hex : ∀ a : α, ∃ pa : P a, ∀ q : P a,
      dwSeparableSubproblemObj valLoc resLoc lam a q ≤
        dwSeparableSubproblemObj valLoc resLoc lam a pa := fun a ↦ by
    have : Fintype (P a) := Fintype.ofFinite (P a)
    obtain ⟨pa, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (dwSeparableSubproblemObj valLoc resLoc lam a) Finset.univ_nonempty
    exact ⟨pa, fun q ↦ hmax q (Finset.mem_univ q)⟩
  choose pStar hpStar using hex
  exact ⟨pStar, forall_dwReducedCost_le_of_local_max hpStar⟩

end SeparablePricing

/-! ### 5. Nontrivial finite-dimensional witnesses -/

section Witnesses

/-- Concrete `Fin 3`-column, `Fin 1`-constraint witness demonstrating:
1. Positive and negative master-feasibility instances,
2. A suboptimal restricted master on `{0, 1}` whose dual prices column `2` with strictly positive
   reduced cost (forcing `2 ∉ {0, 1}`), and
3. Global primal and dual optimality after inserting column `2`, attaining objective value `3` with
   fractional convex combination `(0, 1/2, 1/2)` strictly beating every feasible integer column. -/
theorem exists_isDWMasterOptimal_and_columnGeneration_witness_fin3 :
    let val : Fin 3 → ℝ := ![0, 2, 4]
    let res : Fin 3 → Fin 1 → ℝ := fun q _ ↦ (![0, 1, 3] : Fin 3 → ℝ) q
    let rhs : Fin 1 → ℝ := ![2]
    let S₀ : Finset (Fin 3) := {0, 1}
    let z₀ : Fin 3 → ℝ := ![0, 1, 0]
    let zStar : Fin 3 → ℝ := ![0, (1 : ℝ) / 2, (1 : ℝ) / 2]
    let lamStar : Fin 1 → ℝ := ![1]
    let muStar : ℝ := 1
    IsDWRestrictedOptimal val res rhs S₀ z₀ ∧
      ¬ IsDWMasterFeasible res rhs (Pi.single (2 : Fin 3) 1) ∧
      0 < dwReducedCost val res (fun _ ↦ 0) 2 2 ∧
      IsDWMasterOptimal val res rhs zStar ∧
      IsDWDualOptimal val res rhs lamStar muStar ∧
      masterObj val z₀ < masterObj val zStar := by
  intro val res rhs S₀ z₀ zStar lamStar muStar
  have hz₀Feas : IsDWRestrictedFeasible res rhs S₀ z₀ := by
    refine ⟨⟨⟨fun q ↦ by fin_cases q <;> norm_num [z₀], ?_⟩, fun i ↦ ?_⟩, fun q hq ↦ ?_⟩
    · simp [Fin.sum_univ_three, z₀]
    · fin_cases i; simp [Fin.sum_univ_three, res, rhs, z₀]
    · fin_cases q <;> simp [S₀, z₀] at hq ⊢
  have hz₀Opt : IsDWRestrictedOptimal val res rhs S₀ z₀ := by
    refine ⟨hz₀Feas, fun z' hz' ↦ ?_⟩
    have hz'2 : z' 2 = 0 := hz'.eq_zero_of_notMem (by decide)
    have hsum : z' 0 + z' 1 = 1 := by
      have h := hz'.isDWMasterFeasible.isSimplexWeight.sum_eq_one
      simp only [Fin.sum_univ_three, hz'2, add_zero] at h
      exact h
    have h0 : 0 ≤ z' 0 := hz'.isDWMasterFeasible.isSimplexWeight.nonneg 0
    have h1 : 0 ≤ z' 1 := hz'.isDWMasterFeasible.isSimplexWeight.nonneg 1
    simp only [masterObj_def, Fin.sum_univ_three, val, z₀, hz'2]
    norm_num
    linarith
  have hnotFeas2 : ¬ IsDWMasterFeasible res rhs (Pi.single (2 : Fin 3) 1) := by
    rw [isDWMasterFeasible_single_iff]
    intro h
    have h0 := h 0
    norm_num [res, rhs] at h0
  have hrcPos : 0 < dwReducedCost val res (fun _ ↦ 0) 2 2 := by
    simp only [dwReducedCost_def, val, res]
    norm_num
  have hzStarFeas : IsDWMasterFeasible res rhs zStar := by
    refine ⟨⟨fun q ↦ by fin_cases q <;> norm_num [zStar], ?_⟩, fun i ↦ ?_⟩
    · simp only [Fin.sum_univ_three, zStar]; norm_num
    · fin_cases i; simp only [masterUsage_def, Fin.sum_univ_three, res, rhs, zStar]; norm_num
  have hdStarFeas : IsDWDualFeasible val res lamStar muStar := by
    refine ⟨fun i ↦ by fin_cases i; norm_num [lamStar], fun q ↦ ?_⟩
    fin_cases q <;> simp [val, res, lamStar, muStar] <;> norm_num
  have hGapEq : masterObj val zStar = dwDualObj rhs lamStar muStar := by
    simp only [masterObj_def, dwDualObj_def, Fin.sum_univ_three, Fin.sum_univ_one, val, rhs,
      zStar, lamStar, muStar]
    norm_num
  have hzStarOpt : IsDWMasterOptimal val res rhs zStar :=
    ⟨hzStarFeas, fun _ hz' ↦ (dw_weak_duality hz' hdStarFeas).trans_eq hGapEq.symm⟩
  have hdStarOpt : IsDWDualOptimal val res rhs lamStar muStar :=
    ⟨hdStarFeas, fun _ _ hd' ↦ hGapEq.symm.trans_le (dw_weak_duality hzStarFeas hd')⟩
  have hStrict : masterObj val z₀ < masterObj val zStar := by
    simp only [masterObj_def, Fin.sum_univ_three, val, z₀, zStar]
    norm_num
  exact ⟨hz₀Opt, hnotFeas2, hrcPos, hzStarOpt, hdStarOpt, hStrict⟩

end Witnesses

end LinearProgramming
