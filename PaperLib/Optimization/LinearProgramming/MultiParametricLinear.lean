module

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.ContinuousOn

/-!
# Right-Hand-Side Multi-Parametric Linear Programming

Foundational theory of right-hand-side multi-parametric linear programming ($\mathrm{MPLP}$) over
finite-dimensional spaces:
$$\min_{y \in K^n} \; a \cdot y \qquad \text{subject to} \qquad A y \le b + F \theta
  \qquad (\theta \in \Theta \subseteq K^p).$$

1. **Primal–dual formulation, convexity, and weak duality**: primal feasible set
   `PaperLib.Optimization.mplpFeasible`, dual feasible set
   `PaperLib.Optimization.mplpDualFeasible`, primal optimality predicate
   `PaperLib.Optimization.IsMplpOptimal`, optimal solution set `PaperLib.Optimization.mplpOptSet`
   (with convexity `PaperLib.Optimization.convex_mplpFeasible`,
   `PaperLib.Optimization.convex_mplpOptSet`, and joint `(θ, y)` convex combination closure
   `PaperLib.Optimization.smul_add_smul_mem_mplpFeasible`), weak duality
   `PaperLib.Optimization.mplp_weak_duality`, and complementary slackness
   `PaperLib.Optimization.mplp_complementary_slackness_iff`.
2. **Real optimal value and strong dual attainment**: real-valued infimal objective
   `PaperLib.Optimization.mplpOptVal`, attainment identity
   `PaperLib.Optimization.IsMplpOptimal.dotProduct_eq_mplpOptVal`, unconditional dual optimal
   multiplier existence `PaperLib.Optimization.exists_mplpDualOptimal_of_isMplpOptimal`, and joint
   primal–dual attainment from feasibility and boundedness below
   (`PaperLib.Optimization.exists_isMplpOptimal_of_feasible_bddBelow`,
   `PaperLib.Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow`), bridged directly to
   `LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal` and
   `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow` via `-A`
   and `-(b + F *ᵥ θ)`.
3. **Optimal active/inactive constraint partition and critical regions**: optimal active
   constraint set `PaperLib.Optimization.mplpActiveSet`, optimal inactive constraint set
   `PaperLib.Optimization.mplpInactiveSet`, disjointness
   `PaperLib.Optimization.mplpActiveSet_disjoint_inactiveSet`, exhaustive union
   `PaperLib.Optimization.mplpActiveSet_union_inactiveSet`, critical regions
   `PaperLib.Optimization.mplpCriticalRegion`, finite partition theorems
   `PaperLib.Optimization.pairwise_disjoint_mplpCriticalRegion` and
   `PaperLib.Optimization.iUnion_mplpCriticalRegion_eq`, and convexity under strict complementarity
   `PaperLib.Optimization.convex_mplpCriticalRegion_of_strictComp`.
4. **Convexity and piecewise-affine representation of the optimal value function**: global
   convexity `PaperLib.Optimization.convexOn_mplpOptVal`, global affine lower-bounding and exact
   critical-region affinity `PaperLib.Optimization.exists_affineMap_eqOn_mplpCriticalRegion` via
   shared dual optimal multipliers, finite pointwise affine-supremum representation
   `PaperLib.Optimization.exists_finset_affineMap_sup'_eq_mplpOptVal`, and continuity
   `PaperLib.Optimization.continuousOn_mplpOptVal`.

## Main declarations

- `PaperLib.Optimization.mplpFeasible`, `PaperLib.Optimization.mplpFeasible_def`,
  `PaperLib.Optimization.mem_mplpFeasible_iff`, `PaperLib.Optimization.convex_mplpFeasible`,
  `PaperLib.Optimization.smul_add_smul_mem_mplpFeasible`.
- `PaperLib.Optimization.mplpDualFeasible`, `PaperLib.Optimization.mplpDualFeasible_def`,
  `PaperLib.Optimization.mem_mplpDualFeasible_iff`, `PaperLib.Optimization.mplp_weak_duality`,
  `PaperLib.Optimization.mplp_complementary_slackness_iff`.
- `PaperLib.Optimization.IsMplpOptimal`, `PaperLib.Optimization.isMplpOptimal_def`,
  `PaperLib.Optimization.isMplpOptimal_iff`, `PaperLib.Optimization.mplpOptSet`,
  `PaperLib.Optimization.mplpOptSet_def`, `PaperLib.Optimization.mem_mplpOptSet_iff`,
  `PaperLib.Optimization.convex_mplpOptSet`.
- `PaperLib.Optimization.mplpOptVal`, `PaperLib.Optimization.mplpOptVal_def`,
  `PaperLib.Optimization.mplpOptVal_le_of_mem`,
  `PaperLib.Optimization.IsMplpOptimal.dotProduct_eq_mplpOptVal`,
  `PaperLib.Optimization.exists_mplpDualOptimal_of_isMplpOptimal`,
  `PaperLib.Optimization.exists_isMplpOptimal_of_feasible_bddBelow`,
  `PaperLib.Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow`.
- `PaperLib.Optimization.mplpActiveSet`, `PaperLib.Optimization.mplpActiveSet_def`,
  `PaperLib.Optimization.mem_mplpActiveSet_iff`, `PaperLib.Optimization.mplpInactiveSet`,
  `PaperLib.Optimization.mplpInactiveSet_def`, `PaperLib.Optimization.mem_mplpInactiveSet_iff`,
  `PaperLib.Optimization.mplpActiveSet_disjoint_inactiveSet`,
  `PaperLib.Optimization.mplpActiveSet_union_inactiveSet`,
  `PaperLib.Optimization.mplpCriticalRegion`, `PaperLib.Optimization.mplpCriticalRegion_def`,
  `PaperLib.Optimization.mem_mplpCriticalRegion_iff`,
  `PaperLib.Optimization.pairwise_disjoint_mplpCriticalRegion`,
  `PaperLib.Optimization.iUnion_mplpCriticalRegion_eq`,
  `PaperLib.Optimization.convex_mplpCriticalRegion_of_strictComp`,
  `PaperLib.Optimization.convex_mplpCriticalRegion_of_strictComp_real`.
- `PaperLib.Optimization.convexOn_mplpOptVal`,
  `PaperLib.Optimization.exists_affineMap_eqOn_mplpCriticalRegion`,
  `PaperLib.Optimization.exists_finset_affineMap_sup'_eq_mplpOptVal`,
  `PaperLib.Optimization.continuousOn_mplpOptVal`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Primal–Dual Formulation, Convexity, and Weak Duality -/

section MplpPrimalDual

section OrderedSemiring
variable {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]

/-- Primal feasible set `{y | A *ᵥ y ≤ b + F *ᵥ θ}` of a right-hand-side multi-parametric
linear program at parameter `θ`. -/
@[expose] def mplpFeasible (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Set (Fin n → K) :=
  {y | A *ᵥ y ≤ b + F *ᵥ θ}

lemma mplpFeasible_def (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpFeasible A b F θ = {y | A *ᵥ y ≤ b + F *ᵥ θ} := rfl

@[simp, grind =]
lemma mem_mplpFeasible_iff {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K} :
    y ∈ mplpFeasible A b F θ ↔ A *ᵥ y ≤ b + F *ᵥ θ := .rfl

/-- Primal optimality predicate for a right-hand-side multi-parametric linear program at
parameter `θ`: `y` is primal feasible and minimizes `a ⬝ᵥ y` over `mplpFeasible A b F θ`. -/
@[expose] def IsMplpOptimal (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) (y : Fin n → K) : Prop :=
  y ∈ mplpFeasible A b F θ ∧ ∀ y' ∈ mplpFeasible A b F θ, a ⬝ᵥ y ≤ a ⬝ᵥ y'

lemma isMplpOptimal_def (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) (y : Fin n → K) :
    IsMplpOptimal a A b F θ y =
      (y ∈ mplpFeasible A b F θ ∧ ∀ y' ∈ mplpFeasible A b F θ, a ⬝ᵥ y ≤ a ⬝ᵥ y') := rfl

lemma isMplpOptimal_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K} :
    IsMplpOptimal a A b F θ y ↔
      y ∈ mplpFeasible A b F θ ∧ ∀ y' ∈ mplpFeasible A b F θ, a ⬝ᵥ y ≤ a ⬝ᵥ y' := .rfl

/-- An MPLP optimal vector belongs to the primal feasible set. -/
theorem IsMplpOptimal.mem_mplpFeasible {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K}
    (hy : IsMplpOptimal a A b F θ y) : y ∈ mplpFeasible A b F θ := hy.1

/-- An MPLP optimal vector achieves objective value at most that of any feasible vector. -/
theorem IsMplpOptimal.dotProduct_le {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y y' : Fin n → K}
    (hy : IsMplpOptimal a A b F θ y) (hy' : y' ∈ mplpFeasible A b F θ) :
    a ⬝ᵥ y ≤ a ⬝ᵥ y' := hy.2 y' hy'

/-- Any two MPLP optimal vectors at the same parameter achieve the same objective value. -/
theorem IsMplpOptimal.dotProduct_eq {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y₁ y₂ : Fin n → K}
    (hy₁ : IsMplpOptimal a A b F θ y₁) (hy₂ : IsMplpOptimal a A b F θ y₂) :
    a ⬝ᵥ y₁ = a ⬝ᵥ y₂ :=
  le_antisymm (hy₁.dotProduct_le hy₂.mem_mplpFeasible) (hy₂.dotProduct_le hy₁.mem_mplpFeasible)

/-- Optimal primal solution set `{y | IsMplpOptimal a A b F θ y}` at parameter `θ`. -/
@[expose] def mplpOptSet (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Set (Fin n → K) :=
  {y | IsMplpOptimal a A b F θ y}

lemma mplpOptSet_def (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpOptSet a A b F θ = {y | IsMplpOptimal a A b F θ y} := rfl

@[simp, grind =]
lemma mem_mplpOptSet_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K} :
    y ∈ mplpOptSet a A b F θ ↔ IsMplpOptimal a A b F θ y := .rfl

end OrderedSemiring

section OrderedSemiringConvex
variable {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K] [IsOrderedRing K]

/-- Joint `(θ, y)` convex combination closure of `mplpFeasible`. -/
theorem smul_add_smul_mem_mplpFeasible {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ₁ θ₂ : Fin p → K} {y₁ y₂ : Fin n → K} {c₁ c₂ : K}
    (hy₁ : y₁ ∈ mplpFeasible A b F θ₁) (hy₂ : y₂ ∈ mplpFeasible A b F θ₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1) :
    c₁ • y₁ + c₂ • y₂ ∈ mplpFeasible A b F (c₁ • θ₁ + c₂ • θ₂) := by
  intro j
  rw [mem_mplpFeasible_iff] at hy₁ hy₂
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : c₁ * (A *ᵥ y₁) j ≤ c₁ * (b j + (F *ᵥ θ₁) j) :=
    mul_le_mul_of_nonneg_left (hy₁ j) hc₁
  have h2 : c₂ * (A *ᵥ y₂) j ≤ c₂ * (b j + (F *ᵥ θ₂) j) :=
    mul_le_mul_of_nonneg_left (hy₂ j) hc₂
  calc c₁ * (A *ᵥ y₁) j + c₂ * (A *ᵥ y₂) j
      ≤ c₁ * (b j + (F *ᵥ θ₁) j) + c₂ * (b j + (F *ᵥ θ₂) j) := add_le_add h1 h2
    _ = (c₁ + c₂) * b j + (c₁ * (F *ᵥ θ₁) j + c₂ * (F *ᵥ θ₂) j) := by ring
    _ = b j + (c₁ * (F *ᵥ θ₁) j + c₂ * (F *ᵥ θ₂) j) := by rw [hc, one_mul]

/-- The primal feasible set `mplpFeasible A b F θ` is convex for every parameter `θ`. -/
theorem convex_mplpFeasible (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    Convex K (mplpFeasible A b F θ) := by
  rw [convex_iff_add_mem]
  intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc
  have hθ : c₁ • θ + c₂ • θ = θ := by
    rw [← add_smul, hc, one_smul]
  simpa only [hθ] using smul_add_smul_mem_mplpFeasible hy₁ hy₂ hc₁ hc₂ hc

/-- The optimal primal solution set `mplpOptSet a A b F θ` is convex for every parameter `θ`. -/
theorem convex_mplpOptSet (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    Convex K (mplpOptSet a A b F θ) := by
  rw [convex_iff_add_mem]
  intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc
  rw [mem_mplpOptSet_iff] at hy₁ hy₂ ⊢
  refine ⟨convex_mplpFeasible A b F θ hy₁.mem_mplpFeasible hy₂.mem_mplpFeasible hc₁ hc₂ hc,
    fun y' hy' ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc c₁ * (a ⬝ᵥ y₁) + c₂ * (a ⬝ᵥ y₂)
      ≤ c₁ * (a ⬝ᵥ y') + c₂ * (a ⬝ᵥ y') :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.dotProduct_le hy') hc₁)
          (mul_le_mul_of_nonneg_left (hy₂.dotProduct_le hy') hc₂)
    _ = (c₁ + c₂) * (a ⬝ᵥ y') := (add_mul c₁ c₂ _).symm
    _ = a ⬝ᵥ y' := by rw [hc, one_mul]

end OrderedSemiringConvex

section OrderedCommRing
variable {m n : ℕ} {K : Type*} [CommRing K] [PartialOrder K]

/-- Dual feasible set `{μ | 0 ≤ μ ∧ Aᵀ *ᵥ μ = -a}` of a right-hand-side multi-parametric
linear program (independent of the right-hand-side parameter `θ`). -/
@[expose] def mplpDualFeasible (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) : Set (Fin m → K) :=
  {μ | 0 ≤ μ ∧ Aᵀ *ᵥ μ = -a}

lemma mplpDualFeasible_def (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) :
    mplpDualFeasible a A = {μ | 0 ≤ μ ∧ Aᵀ *ᵥ μ = -a} := rfl

@[simp, grind =]
lemma mem_mplpDualFeasible_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {μ : Fin m → K} :
    μ ∈ mplpDualFeasible a A ↔ 0 ≤ μ ∧ Aᵀ *ᵥ μ = -a := .rfl

/-- Bridge between `mplpDualFeasible` and unrestricted-variable inequality dual feasibility for
`(-A, a)`. -/
theorem mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {μ : Fin m → K} :
    μ ∈ mplpDualFeasible a A ↔
      LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) a μ := by
  rw [mem_mplpDualFeasible_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff,
    Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_iff_eq_neg, Pi.le_def, and_comm]
  simp only [Pi.zero_apply]

end OrderedCommRing

section OrderedRingDuality
variable {m n p : ℕ} {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]

/-- Bridge between `mplpFeasible` and unrestricted-variable inequality primal feasibility for
`(-A, -(b + F *ᵥ θ))`. -/
theorem mem_mplpFeasible_iff_isUnrestrictedIneqPrimalFeasible
    {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K} :
    y ∈ mplpFeasible A b F θ ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-(b + F *ᵥ θ)) y := by
  rw [mem_mplpFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Pi.le_def]
  refine forall_congr' fun j ↦ ?_
  rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]

/-- Bridge between `IsMplpOptimal` and unrestricted-variable inequality primal optimality for
`(-A, -(b + F *ᵥ θ), a)`. -/
theorem isMplpOptimal_iff_isUnrestrictedIneqPrimalOptimal
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K} :
    IsMplpOptimal a A b F θ y ↔
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-(b + F *ᵥ θ)) a y := by
  rw [isMplpOptimal_iff, LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff]
  simp_rw [mem_mplpFeasible_iff_isUnrestrictedIneqPrimalFeasible]

/-- **MPLP weak duality**: for any primal feasible `y ∈ mplpFeasible A b F θ` and dual feasible
`μ ∈ mplpDualFeasible a A`, `-(b + F *ᵥ θ) ⬝ᵥ μ ≤ a ⬝ᵥ y`. -/
theorem mplp_weak_duality {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K} {μ : Fin m → K}
    (hy : y ∈ mplpFeasible A b F θ) (hμ : μ ∈ mplpDualFeasible a A) :
    -(b + F *ᵥ θ) ⬝ᵥ μ ≤ a ⬝ᵥ y :=
  LinearProgramming.unrestrictedIneq_weak_duality
    (mem_mplpFeasible_iff_isUnrestrictedIneqPrimalFeasible.mp hy)
    (mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible.mp hμ)

/-- **MPLP complementary slackness characterization**: for primal feasible `y` and dual feasible
`μ`, zero duality gap `-(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y` holds if and only if
`((b + F *ᵥ θ) j - (A *ᵥ y) j) * μ j = 0` for all `j`. -/
theorem mplp_complementary_slackness_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K}
    {μ : Fin m → K} (hy : y ∈ mplpFeasible A b F θ) (hμ : μ ∈ mplpDualFeasible a A) :
    -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y ↔ ∀ j, ((b + F *ᵥ θ) j - (A *ᵥ y) j) * μ j = 0 := by
  have hcs := LinearProgramming.unrestrictedIneq_complementary_slackness_iff
    (mem_mplpFeasible_iff_isUnrestrictedIneqPrimalFeasible.mp hy)
    (mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible.mp hμ)
  rw [eq_comm]
  refine hcs.trans (forall_congr' fun j ↦ ?_)
  rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_sub_neg]

/-- Complementary slackness certifies MPLP primal optimality. -/
theorem isMplpOptimal_of_complementary_slackness {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K}
    {μ : Fin m → K} (hy : y ∈ mplpFeasible A b F θ) (hμ : μ ∈ mplpDualFeasible a A)
    (hcs : ∀ j, ((b + F *ᵥ θ) j - (A *ᵥ y) j) * μ j = 0) :
    IsMplpOptimal a A b F θ y :=
  ⟨hy, fun _ hy' ↦
    ((mplp_complementary_slackness_iff hy hμ).mpr hcs).symm.trans_le
      (mplp_weak_duality hy' hμ)⟩

end OrderedRingDuality

end MplpPrimalDual

/-! ### Real Optimal Value and Strong Dual Attainment -/

section MplpOptValue

/-- Real-valued optimal objective function
$V^*(\theta) = \inf \{a \cdot y : A y \le b + F \theta\}$ of an MPLP. -/
@[expose] noncomputable def mplpOptVal {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (θ : Fin p → ℝ) : ℝ :=
  sInf ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ)

lemma mplpOptVal_def {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (θ : Fin p → ℝ) :
    mplpOptVal a A b F θ = sInf ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ) := rfl

/-- Any dual feasible vector provides a lower bound on the primal objective image. -/
theorem bddBelow_mplpObj_of_dualFeasible {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {μ : Fin m → ℝ}
    (hμ : μ ∈ mplpDualFeasible a A) :
    BddBelow ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ) :=
  ⟨-(b + F *ᵥ θ) ⬝ᵥ μ, by rintro _ ⟨y, hy, rfl⟩; exact mplp_weak_duality hy hμ⟩

/-- Nonemptiness of `mplpOptSet a A b F θ` implies the primal objective image is bounded below. -/
theorem bddBelow_mplpObj_of_optSet_nonempty {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ}
    (hopt : (mplpOptSet a A b F θ).Nonempty) :
    BddBelow ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ) := by
  obtain ⟨y₀, hy₀⟩ := hopt
  exact ⟨a ⬝ᵥ y₀, by rintro _ ⟨y, hy, rfl⟩; exact hy₀.dotProduct_le hy⟩

/-- Every primal feasible vector has objective value at least `mplpOptVal a A b F θ` whenever the
primal objective image is bounded below. -/
theorem mplpOptVal_le_of_mem {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {y : Fin n → ℝ}
    (hbdd : BddBelow ((fun y' ↦ a ⬝ᵥ y') '' mplpFeasible A b F θ))
    (hy : y ∈ mplpFeasible A b F θ) :
    mplpOptVal a A b F θ ≤ a ⬝ᵥ y :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- Any dual feasible multiplier lower-bounds `mplpOptVal a A b F θ` when the primal is
feasible. -/
theorem le_mplpOptVal_of_dualFeasible {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {μ : Fin m → ℝ}
    (hfeas : (mplpFeasible A b F θ).Nonempty) (hμ : μ ∈ mplpDualFeasible a A) :
    -(b + F *ᵥ θ) ⬝ᵥ μ ≤ mplpOptVal a A b F θ :=
  le_csInf (hfeas.image _) (by rintro _ ⟨y, hy, rfl⟩; exact mplp_weak_duality hy hμ)

/-- Any primal optimal vector attains `a ⬝ᵥ y = mplpOptVal a A b F θ`. -/
theorem IsMplpOptimal.dotProduct_eq_mplpOptVal {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {y : Fin n → ℝ}
    (hy : IsMplpOptimal a A b F θ y) :
    a ⬝ᵥ y = mplpOptVal a A b F θ :=
  (show IsLeast ((fun y' ↦ a ⬝ᵥ y') '' mplpFeasible A b F θ) (a ⬝ᵥ y) from
    ⟨⟨y, hy.mem_mplpFeasible, rfl⟩,
      by rintro _ ⟨y', hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csInf_eq.symm

/-- **Unconditional MPLP strong duality**: over any linearly ordered field `K`, every primal
optimal vector `y` at parameter `θ` admits a dual optimal multiplier `μ ∈ mplpDualFeasible a A`
achieving zero duality gap `-(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y`. -/
theorem exists_mplpDualOptimal_of_isMplpOptimal {m n p : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K}
    (hy : IsMplpOptimal a A b F θ y) :
    ∃ μ : Fin m → K, μ ∈ mplpDualFeasible a A ∧
      (∀ μ' ∈ mplpDualFeasible a A, -(b + F *ᵥ θ) ⬝ᵥ μ' ≤ -(b + F *ᵥ θ) ⬝ᵥ μ) ∧
      -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y := by
  obtain ⟨μ, hμ, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      (isMplpOptimal_iff_isUnrestrictedIneqPrimalOptimal.mp hy)
  exact ⟨μ, mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible.mpr hμ.1,
    fun μ' hμ' ↦ hμ.2 μ' (mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible.mp hμ'), hEq⟩

/-- **Primal and dual optimal attainment from feasibility and boundedness below**: over any
linearly ordered field `K`, if the MPLP is primal feasible at parameter `θ` and its primal
objective image is bounded below, then there exist a primal optimal vector
`y ∈ mplpOptSet a A b F θ` and a zero-gap dual optimal multiplier `μ ∈ mplpDualFeasible a A`. -/
theorem exists_isMplpOptimal_of_feasible_bddBelow {m n p : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K}
    (hfeas : (mplpFeasible A b F θ).Nonempty)
    (hbdd : BddBelow ((a ⬝ᵥ ·) '' mplpFeasible A b F θ)) :
    ∃ y ∈ mplpOptSet a A b F θ, ∃ μ ∈ mplpDualFeasible a A,
      (∀ μ' ∈ mplpDualFeasible a A, -(b + F *ᵥ θ) ⬝ᵥ μ' ≤ -(b + F *ᵥ θ) ⬝ᵥ μ) ∧
      -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y := by
  have hP : ∃ y, LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-(b + F *ᵥ θ)) y := by
    obtain ⟨y, hy⟩ := hfeas
    exact ⟨y, mem_mplpFeasible_iff_isUnrestrictedIneqPrimalFeasible.mp hy⟩
  have hbdd' : BddBelow ((a ⬝ᵥ ·) ''
      {y | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-(b + F *ᵥ θ)) y}) := by
    obtain ⟨δ, hδ⟩ := hbdd
    refine ⟨δ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hδ ⟨y, mem_mplpFeasible_iff_isUnrestrictedIneqPrimalFeasible.mpr hy, rfl⟩
  obtain ⟨y, μ, hy, hμ, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd'
  exact ⟨y, isMplpOptimal_iff_isUnrestrictedIneqPrimalOptimal.mpr hy,
    μ, mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible.mpr hμ.1,
    fun μ' hμ' ↦ hμ.2 μ' (mem_mplpDualFeasible_iff_isUnrestrictedIneqDualFeasible.mp hμ'),
    hEq.symm⟩

/-- **Primal optimal set nonemptiness from feasibility and boundedness below**: over any linearly
ordered field `K`, if the MPLP is primal feasible at `θ` and its objective image is bounded below,
then `mplpOptSet a A b F θ` is nonempty. -/
theorem exists_mplpOptSet_nonempty_of_feasible_bddBelow {m n p : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K}
    (hfeas : (mplpFeasible A b F θ).Nonempty)
    (hbdd : BddBelow ((a ⬝ᵥ ·) '' mplpFeasible A b F θ)) :
    (mplpOptSet a A b F θ).Nonempty := by
  obtain ⟨y, hy, -⟩ := exists_isMplpOptimal_of_feasible_bddBelow hfeas hbdd
  exact ⟨y, hy⟩

end MplpOptValue

/-! ### Optimal Active/Inactive Constraint Partition and Critical Regions -/

section MplpCriticalRegions

section ActivePartition
variable {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]

/-- Optimal active constraint index set at parameter `θ`: indices `j` for which `(A *ᵥ y) j`
equals `(b + F *ᵥ θ) j` across every primal optimal solution `y ∈ mplpOptSet a A b F θ`.
In particular, if `mplpOptSet a A b F θ` is empty then `mplpActiveSet a A b F θ = Finset.univ`
vacuously. -/
@[expose] noncomputable def mplpActiveSet (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Finset (Fin m) :=
  @Finset.filter _ (fun j ↦ ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) j = (b + F *ᵥ θ) j)
    (Classical.decPred _) Finset.univ

lemma mplpActiveSet_def (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpActiveSet a A b F θ =
      @Finset.filter _ (fun j ↦ ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) j = (b + F *ᵥ θ) j)
        (Classical.decPred _) Finset.univ :=
  rfl

lemma mem_mplpActiveSet_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {j : Fin m} :
    j ∈ mplpActiveSet a A b F θ ↔
      ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) j = (b + F *ᵥ θ) j := by
  simp [mplpActiveSet]

/-- Optimal inactive constraint index set at parameter `θ`: indices `j` for which some primal
optimal solution `y ∈ mplpOptSet a A b F θ` satisfies `(A *ᵥ y) j < (b + F *ᵥ θ) j`. -/
@[expose] noncomputable def mplpInactiveSet (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Finset (Fin m) :=
  @Finset.filter _ (fun j ↦ ∃ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) j < (b + F *ᵥ θ) j)
    (Classical.decPred _) Finset.univ

lemma mplpInactiveSet_def (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpInactiveSet a A b F θ =
      @Finset.filter _ (fun j ↦ ∃ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) j < (b + F *ᵥ θ) j)
        (Classical.decPred _) Finset.univ :=
  rfl

lemma mem_mplpInactiveSet_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {j : Fin m} :
    j ∈ mplpInactiveSet a A b F θ ↔
      ∃ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) j < (b + F *ᵥ θ) j := by
  simp [mplpInactiveSet]

/-- The optimal active and inactive constraint sets are disjoint. -/
theorem mplpActiveSet_disjoint_inactiveSet (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    Disjoint (mplpActiveSet a A b F θ) (mplpInactiveSet a A b F θ) := by
  rw [Finset.disjoint_left]
  intro j hjA hjI
  rw [mem_mplpActiveSet_iff] at hjA
  rw [mem_mplpInactiveSet_iff] at hjI
  obtain ⟨y, hy, hlt⟩ := hjI
  exact absurd (hjA y hy) (ne_of_lt hlt)

/-- The optimal active and inactive constraint sets cover `Finset.univ`. -/
theorem mplpActiveSet_union_inactiveSet (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpActiveSet a A b F θ ∪ mplpInactiveSet a A b F θ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hj : j ∈ mplpActiveSet a A b F θ
  · exact Or.inl hj
  · refine Or.inr (mem_mplpInactiveSet_iff.mpr ?_)
    rw [mem_mplpActiveSet_iff] at hj
    push Not at hj
    obtain ⟨y, hy, hne⟩ := hj
    exact ⟨y, hy, lt_of_le_of_ne (hy.mem_mplpFeasible j) hne⟩

/-- Critical region `{θ ∈ Θ | mplpActiveSet a A b F θ = s₀}` associated with an active constraint
subset `s₀ : Finset (Fin m)`. Note that parameters `θ ∈ Θ` with empty `mplpOptSet a A b F θ`
vacuously satisfy `mplpActiveSet a A b F θ = Finset.univ` and thus fall into the `Finset.univ`
region. -/
@[expose] def mplpCriticalRegion (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) (s₀ : Finset (Fin m)) :
    Set (Fin p → K) :=
  {θ ∈ Θ | mplpActiveSet a A b F θ = s₀}

lemma mplpCriticalRegion_def (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) (s₀ : Finset (Fin m)) :
    mplpCriticalRegion a A b F Θ s₀ = {θ ∈ Θ | mplpActiveSet a A b F θ = s₀} := rfl

@[simp, grind =]
lemma mem_mplpCriticalRegion_iff {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K} {Θ : Set (Fin p → K)}
    {s₀ : Finset (Fin m)} {θ : Fin p → K} :
    θ ∈ mplpCriticalRegion a A b F Θ s₀ ↔ θ ∈ Θ ∧ mplpActiveSet a A b F θ = s₀ := .rfl

/-- Critical regions indexed by distinct active subsets `s₀ : Finset (Fin m)` are pairwise
disjoint. -/
theorem pairwise_disjoint_mplpCriticalRegion (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) :
    Pairwise (Function.onFun Disjoint (mplpCriticalRegion a A b F Θ)) := by
  intro s₁ s₂ hs
  refine Set.disjoint_left.mpr fun θ hθ₁ hθ₂ ↦ hs ?_
  rw [mem_mplpCriticalRegion_iff] at hθ₁ hθ₂
  exact hθ₁.2.symm.trans hθ₂.2

/-- The critical regions indexed by `s₀ : Finset (Fin m)` cover `Θ`. -/
theorem iUnion_mplpCriticalRegion_eq (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) :
    (⋃ s₀ : Finset (Fin m), mplpCriticalRegion a A b F Θ s₀) = Θ := by
  ext θ
  simp only [Set.mem_iUnion, mem_mplpCriticalRegion_iff]
  exact ⟨fun ⟨_, hθ, _⟩ ↦ hθ, fun hθ ↦ ⟨mplpActiveSet a A b F θ, hθ, rfl⟩⟩

end ActivePartition

private lemma neg_add_mulVec_dotProduct_comb {m p : ℕ} {K : Type*} [CommRing K]
    (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K) (μ : Fin m → K)
    (θ₁ θ₂ : Fin p → K) {c₁ c₂ : K} (hc : c₁ + c₂ = 1) :
    c₁ * (-(b + F *ᵥ θ₁) ⬝ᵥ μ) + c₂ * (-(b + F *ᵥ θ₂) ⬝ᵥ μ) =
      -(b + F *ᵥ (c₁ • θ₁ + c₂ • θ₂)) ⬝ᵥ μ := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, neg_add, neg_dotProduct,
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  calc c₁ * (-(b ⬝ᵥ μ) + -(F *ᵥ θ₁ ⬝ᵥ μ)) + c₂ * (-(b ⬝ᵥ μ) + -(F *ᵥ θ₂ ⬝ᵥ μ))
      = (c₁ + c₂) * (-(b ⬝ᵥ μ)) +
          (-(c₁ * (F *ᵥ θ₁ ⬝ᵥ μ)) + -(c₂ * (F *ᵥ θ₂ ⬝ᵥ μ))) := by ring
    _ = -(b ⬝ᵥ μ) + (-(c₁ * (F *ᵥ θ₁ ⬝ᵥ μ)) + -(c₂ * (F *ᵥ θ₂ ⬝ᵥ μ))) := by
        rw [hc, one_mul]

section StrictCompConvexity
variable {m n p : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma eq_zero_of_notMem_mplpActiveSet
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ₀ : Fin p → K} {y₀ : Fin n → K} {μ : Fin m → K}
    (hy₀ : y₀ ∈ mplpOptSet a A b F θ₀) (hμ : μ ∈ mplpDualFeasible a A)
    (hgap : -(b + F *ᵥ θ₀) ⬝ᵥ μ = a ⬝ᵥ y₀)
    {j : Fin m} (hj : j ∉ mplpActiveSet a A b F θ₀) :
    μ j = 0 := by
  rw [mem_mplpActiveSet_iff] at hj
  push Not at hj
  obtain ⟨y₀', hy₀', hne⟩ := hj
  have hgap' : -(b + F *ᵥ θ₀) ⬝ᵥ μ = a ⬝ᵥ y₀' := hgap.trans (hy₀.dotProduct_eq hy₀')
  have hcs := (mplp_complementary_slackness_iff hy₀'.mem_mplpFeasible hμ).mp hgap' j
  rcases mul_eq_zero.mp hcs with hsub | hμj
  · exact absurd (sub_eq_zero.mp hsub).symm hne
  · exact hμj

private lemma dotProduct_eq_of_mplpActiveSet_eq
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ₀ θ : Fin p → K} {y₀ y : Fin n → K} {μ : Fin m → K}
    (hy₀ : y₀ ∈ mplpOptSet a A b F θ₀) (hμ : μ ∈ mplpDualFeasible a A)
    (hgap : -(b + F *ᵥ θ₀) ⬝ᵥ μ = a ⬝ᵥ y₀)
    (hact : mplpActiveSet a A b F θ = mplpActiveSet a A b F θ₀)
    (hy : y ∈ mplpOptSet a A b F θ) :
    -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y := by
  rw [mplp_complementary_slackness_iff hy.mem_mplpFeasible hμ]
  intro j
  by_cases hj : j ∈ mplpActiveSet a A b F θ₀
  · have hjθ : j ∈ mplpActiveSet a A b F θ := hact ▸ hj
    rw [(mem_mplpActiveSet_iff.mp hjθ) y hy, sub_self, zero_mul]
  · rw [eq_zero_of_notMem_mplpActiveSet hy₀ hμ hgap hj, mul_zero]

/-- **Convexity of critical regions under strict complementarity**: if `Θ` is convex and every
parameter in `mplpCriticalRegion a A b F Θ s₀` admits a dual optimal multiplier strictly positive
on `s₀`, then `mplpCriticalRegion a A b F Θ s₀` is convex. -/
theorem convex_mplpCriticalRegion_of_strictComp
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) (s₀ : Finset (Fin m))
    (hΘ : Convex K Θ)
    (hsc : ∀ θ ∈ mplpCriticalRegion a A b F Θ s₀,
      ∃ y ∈ mplpOptSet a A b F θ, ∃ μ ∈ mplpDualFeasible a A,
        -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y ∧ ∀ j ∈ s₀, 0 < μ j) :
    Convex K (mplpCriticalRegion a A b F Θ s₀) := by
  rw [convex_iff_add_mem]
  intro θ₁ hθ₁ θ₂ hθ₂ c₁ c₂ hc₁ hc₂ hc
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rw [zero_add] at hc
    simpa [hc] using hθ₂
  rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
  · rw [add_zero] at hc
    simpa [hc] using hθ₁
  set θ := c₁ • θ₁ + c₂ • θ₂
  have hθΘ : θ ∈ Θ := hΘ hθ₁.1 hθ₂.1 hc₁ hc₂ hc
  obtain ⟨y₁, hy₁, μ, hμ, hgap₁, hpos⟩ := hsc θ₁ hθ₁
  obtain ⟨y₂, hy₂, _⟩ := hsc θ₂ hθ₂
  have hgap₂ : -(b + F *ᵥ θ₂) ⬝ᵥ μ = a ⬝ᵥ y₂ :=
    dotProduct_eq_of_mplpActiveSet_eq hy₁ hμ hgap₁ (hθ₂.2.trans hθ₁.2.symm) hy₂
  have hcomb_opt : ∀ {u₁ u₂ : Fin n → K},
      u₁ ∈ mplpOptSet a A b F θ₁ → u₂ ∈ mplpOptSet a A b F θ₂ →
      c₁ • u₁ + c₂ • u₂ ∈ mplpOptSet a A b F θ := by
    intro u₁ u₂ hu₁ hu₂
    refine ⟨smul_add_smul_mem_mplpFeasible hu₁.mem_mplpFeasible hu₂.mem_mplpFeasible hc₁ hc₂ hc,
      fun y' hy' ↦ ?_⟩
    have hval : a ⬝ᵥ (c₁ • u₁ + c₂ • u₂) = -(b + F *ᵥ θ) ⬝ᵥ μ := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hu₁.dotProduct_eq hy₁, hu₂.dotProduct_eq hy₂, ← hgap₁, ← hgap₂]
      exact neg_add_mulVec_dotProduct_comb b F μ θ₁ θ₂ hc
    exact hval.trans_le (mplp_weak_duality hy' hμ)
  have hy₀ : c₁ • y₁ + c₂ • y₂ ∈ mplpOptSet a A b F θ := hcomb_opt hy₁ hy₂
  have hgap₀ : -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ (c₁ • y₁ + c₂ • y₂) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← hgap₁, ← hgap₂]
    exact (neg_add_mulVec_dotProduct_comb b F μ θ₁ θ₂ hc).symm
  refine ⟨hθΘ, Finset.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
  · by_contra hjn
    have hjn₁ : j ∉ mplpActiveSet a A b F θ₁ := hθ₁.2 ▸ hjn
    have hjn₂ : j ∉ mplpActiveSet a A b F θ₂ := hθ₂.2 ▸ hjn
    rw [mem_mplpActiveSet_iff] at hjn₁ hjn₂
    push Not at hjn₁ hjn₂
    obtain ⟨u₁, hu₁, hne₁⟩ := hjn₁
    obtain ⟨u₂, hu₂, hne₂⟩ := hjn₂
    have hlt₁ : (A *ᵥ u₁) j < (b + F *ᵥ θ₁) j := lt_of_le_of_ne (hu₁.mem_mplpFeasible j) hne₁
    have hlt₂ : (A *ᵥ u₂) j < (b + F *ᵥ θ₂) j := lt_of_le_of_ne (hu₂.mem_mplpFeasible j) hne₂
    have hlt : (A *ᵥ (c₁ • u₁ + c₂ • u₂)) j < (b + F *ᵥ θ) j := by
      simp only [θ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc c₁ * (A *ᵥ u₁) j + c₂ * (A *ᵥ u₂) j
          < c₁ * (b j + (F *ᵥ θ₁) j) + c₂ * (b j + (F *ᵥ θ₂) j) :=
            add_lt_add (mul_lt_mul_of_pos_left hlt₁ hc₁_pos)
              (mul_lt_mul_of_pos_left hlt₂ hc₂_pos)
        _ = (c₁ + c₂) * b j + (c₁ * (F *ᵥ θ₁) j + c₂ * (F *ᵥ θ₂) j) := by ring
        _ = b j + (c₁ * (F *ᵥ θ₁) j + c₂ * (F *ᵥ θ₂) j) := by rw [hc, one_mul]
    exact absurd ((mem_mplpActiveSet_iff.mp hj) _ (hcomb_opt hu₁ hu₂)) (ne_of_lt hlt)
  · rw [mem_mplpActiveSet_iff]
    intro y hy
    have hgap : -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y := hgap₀.trans (hy₀.dotProduct_eq hy)
    have hcs := (mplp_complementary_slackness_iff hy.mem_mplpFeasible hμ).mp hgap j
    rcases mul_eq_zero.mp hcs with hsub | hμj
    · exact (sub_eq_zero.mp hsub).symm
    · exact absurd hμj (ne_of_gt (hpos j hj))

/-- Real `mplpOptVal`-phrased specialization of
`PaperLib.Optimization.convex_mplpCriticalRegion_of_strictComp`. -/
theorem convex_mplpCriticalRegion_of_strictComp_real {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (Θ : Set (Fin p → ℝ)) (s₀ : Finset (Fin m))
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty)
    (hsc : ∀ θ ∈ mplpCriticalRegion a A b F Θ s₀,
      ∃ μ ∈ mplpDualFeasible a A,
        -(b + F *ᵥ θ) ⬝ᵥ μ = mplpOptVal a A b F θ ∧ ∀ j ∈ s₀, 0 < μ j) :
    Convex ℝ (mplpCriticalRegion a A b F Θ s₀) := by
  refine convex_mplpCriticalRegion_of_strictComp a A b F Θ s₀ hΘ fun θ hθ ↦ ?_
  obtain ⟨y, hy⟩ := hopt θ hθ.1
  obtain ⟨μ, hμ, hval, hpos⟩ := hsc θ hθ
  exact ⟨y, hy, μ, hμ, hval.trans hy.dotProduct_eq_mplpOptVal.symm, hpos⟩

end StrictCompConvexity

end MplpCriticalRegions

/-! ### Convexity and Piecewise Affinity of the Optimal Value Function -/

section MplpConvexityAndPiecewiseAffinity

/-- **Convexity of the MPLP optimal value function**: if `Θ` is convex and `mplpOptSet a A b F θ`
is nonempty for all `θ ∈ Θ`, then `mplpOptVal a A b F` is convex on `Θ`. -/
theorem convexOn_mplpOptVal {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) :
    ConvexOn ℝ Θ (mplpOptVal a A b F) := by
  refine ⟨hΘ, fun θ₁ hθ₁ θ₂ hθ₂ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := hopt θ₁ hθ₁
  obtain ⟨y₂, hy₂⟩ := hopt θ₂ hθ₂
  have hθ : c₁ • θ₁ + c₂ • θ₂ ∈ Θ := hΘ hθ₁ hθ₂ hc₁ hc₂ hc
  have hbdd : BddBelow ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F (c₁ • θ₁ + c₂ • θ₂)) :=
    bddBelow_mplpObj_of_optSet_nonempty (hopt _ hθ)
  have hfeas : c₁ • y₁ + c₂ • y₂ ∈ mplpFeasible A b F (c₁ • θ₁ + c₂ • θ₂) :=
    smul_add_smul_mem_mplpFeasible hy₁.mem_mplpFeasible hy₂.mem_mplpFeasible hc₁ hc₂ hc
  calc mplpOptVal a A b F (c₁ • θ₁ + c₂ • θ₂)
      ≤ a ⬝ᵥ (c₁ • y₁ + c₂ • y₂) := mplpOptVal_le_of_mem hbdd hfeas
    _ = c₁ • mplpOptVal a A b F θ₁ + c₂ • mplpOptVal a A b F θ₂ := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
        hy₁.dotProduct_eq_mplpOptVal, hy₂.dotProduct_eq_mplpOptVal]

private def mplpDualAffineMap {m p : ℕ} (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (μ : Fin m → ℝ) : (Fin p → ℝ) →ᵃ[ℝ] ℝ where
  toFun θ := -(b + F *ᵥ θ) ⬝ᵥ μ
  linear :=
    { toFun := fun θ ↦ -(F *ᵥ θ) ⬝ᵥ μ
      map_add' := fun θ₁ θ₂ ↦ by rw [Matrix.mulVec_add, neg_add, add_dotProduct]
      map_smul' := fun r θ ↦ by
        rw [Matrix.mulVec_smul, ← smul_neg, smul_dotProduct, RingHom.id_apply] }
  map_vadd' θ₁ θ₂ := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_add, neg_dotProduct, neg_dotProduct, neg_dotProduct,
      add_dotProduct, add_dotProduct, add_dotProduct]
    ring

@[simp]
private lemma mplpDualAffineMap_apply {m p : ℕ} (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (μ : Fin m → ℝ) (θ : Fin p → ℝ) :
    mplpDualAffineMap b F μ θ = -(b + F *ᵥ θ) ⬝ᵥ μ := rfl

/-- **Affine representation on critical regions and global lower bound**: whenever
`mplpOptSet a A b F θ` is nonempty for all `θ ∈ Θ`, every critical region index
`s₀ : Finset (Fin m)` admits a global affine minorant `φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ` on `Θ` that
agrees identically with `mplpOptVal a A b F` on `mplpCriticalRegion a A b F Θ s₀`. -/
theorem exists_affineMap_eqOn_mplpCriticalRegion {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (Θ : Set (Fin p → ℝ))
    (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) (s₀ : Finset (Fin m)) :
    ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, φ θ ≤ mplpOptVal a A b F θ) ∧
      ∀ θ ∈ mplpCriticalRegion a A b F Θ s₀, mplpOptVal a A b F θ = φ θ := by
  by_cases hΘ : Θ.Nonempty
  · obtain ⟨θ₀, hθ₀, hcr⟩ : ∃ θ₀ ∈ Θ,
        ((mplpCriticalRegion a A b F Θ s₀).Nonempty → θ₀ ∈ mplpCriticalRegion a A b F Θ s₀) := by
      by_cases hne : (mplpCriticalRegion a A b F Θ s₀).Nonempty
      · obtain ⟨θ₀, hθ₀⟩ := hne
        exact ⟨θ₀, hθ₀.1, fun _ ↦ hθ₀⟩
      · obtain ⟨θ₀, hθ₀⟩ := hΘ
        exact ⟨θ₀, hθ₀, fun h ↦ absurd h hne⟩
    obtain ⟨y₀, hy₀⟩ := hopt θ₀ hθ₀
    obtain ⟨μ, hμ, _, hgap₀⟩ := exists_mplpDualOptimal_of_isMplpOptimal hy₀
    refine ⟨mplpDualAffineMap b F μ, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hopt θ hθ
      exact le_mplpOptVal_of_dualFeasible ⟨y, hy.mem_mplpFeasible⟩ hμ
    · have hθ₀cr : θ₀ ∈ mplpCriticalRegion a A b F Θ s₀ := hcr ⟨θ, hθ⟩
      obtain ⟨y, hy⟩ := hopt θ hθ.1
      have hgap := dotProduct_eq_of_mplpActiveSet_eq hy₀ hμ hgap₀ (hθ.2.trans hθ₀cr.2.symm) hy
      rw [← hy.dotProduct_eq_mplpOptVal, ← hgap, mplpDualAffineMap_apply]
  · refine ⟨0, fun θ hθ ↦ absurd ⟨θ, hθ⟩ hΘ, fun θ hθ ↦ absurd ⟨θ, hθ.1⟩ hΘ⟩

/-- **Borrelli–Bemporad–Morari finite piecewise-affine representation**: if `Θ` is nonempty and
`mplpOptSet a A b F θ` is nonempty for all `θ ∈ Θ`, then `mplpOptVal a A b F` equals the
pointwise maximum of a nonempty finite set `ℱ` of affine maps on `Θ`. -/
theorem exists_finset_affineMap_sup'_eq_mplpOptVal {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hΘ : Θ.Nonempty) (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) :
    ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, mplpOptVal a A b F θ = ℱ.sup' hℱ (fun φ ↦ φ θ) := by
  classical
  choose φ hφ using fun s₀ : Finset (Fin m) ↦
    exists_affineMap_eqOn_mplpCriticalRegion a A b F Θ hopt s₀
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  let ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ) := Finset.univ.image φ
  have hℱ : ℱ.Nonempty :=
    ⟨φ (mplpActiveSet a A b F θ₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨ℱ, hℱ, fun θ hθ ↦ le_antisymm ?_ ?_⟩
  · have hmem : φ (mplpActiveSet a A b F θ) ∈ ℱ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [(hφ (mplpActiveSet a A b F θ)).2 θ ⟨hθ, rfl⟩]
    exact Finset.le_sup' (fun ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ ψ θ) hmem
  · refine Finset.sup'_le hℱ _ fun ψ hψ ↦ ?_
    obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.mp hψ
    exact (hφ s₀).1 θ hθ

private lemma affineMap_apply_eq {p : ℕ} (φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) (θ : Fin p → ℝ) :
    φ θ = φ.linear θ + φ 0 := by
  calc φ θ = φ (θ +ᵥ (0 : Fin p → ℝ)) := by rw [vadd_eq_add, add_zero]
    _ = φ.linear θ + φ 0 := by simpa using φ.map_vadd (0 : Fin p → ℝ) θ

private lemma continuous_affineMap_fin {p : ℕ} (φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) :
    Continuous φ := by
  have hfun : (φ : (Fin p → ℝ) → ℝ) =
      fun θ ↦ (∑ i : Fin p, θ i * φ.linear (Pi.single i 1)) + φ 0 := by
    ext θ
    have hθ : θ = ∑ i : Fin p, θ i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : φ.linear θ = ∑ i : Fin p, θ i * φ.linear (Pi.single i 1) := by
      conv_lhs => rw [hθ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [affineMap_apply_eq, hlin]
  rw [hfun]
  have hsum : Continuous fun θ : Fin p → ℝ ↦
      ∑ i ∈ (Finset.univ : Finset (Fin p)), θ i * φ.linear (Pi.single i 1) := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction with
    | empty => simp [continuous_const]
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((continuous_apply i).mul continuous_const).add ih
  exact hsum.add continuous_const

private lemma continuous_finset_sup'_affineMap {p : ℕ}
    {ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)} (hℱ : ℱ.Nonempty) :
    Continuous fun θ ↦ ℱ.sup' hℱ (fun φ ↦ φ θ) := by
  induction hℱ using Finset.Nonempty.cons_induction with
  | singleton φ => simpa using continuous_affineMap_fin φ
  | cons φ s hφ hs ih =>
    have hfun : (fun θ ↦ (Finset.cons φ s hφ).sup' (Finset.cons_nonempty hφ)
        (fun ψ ↦ ψ θ)) = fun θ ↦ max (φ θ) (s.sup' hs (fun ψ ↦ ψ θ)) := by
      ext θ
      exact Finset.sup'_cons (f := fun ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ ψ θ) hs
    rw [hfun]
    exact (continuous_affineMap_fin φ).max ih

/-- **Continuity of the MPLP optimal value function**: whenever `mplpOptSet a A b F θ` is
nonempty for all `θ ∈ Θ`, `mplpOptVal a A b F` is continuous on `Θ`. -/
theorem continuousOn_mplpOptVal {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) :
    ContinuousOn (mplpOptVal a A b F) Θ := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ
  · exact continuousOn_empty _
  · obtain ⟨ℱ, hℱ, hEq⟩ := exists_finset_affineMap_sup'_eq_mplpOptVal a A b F hΘ hopt
    exact (continuous_finset_sup'_affineMap hℱ).continuousOn.congr fun θ hθ ↦ hEq θ hθ

end MplpConvexityAndPiecewiseAffinity

/-! ### Nontrivial `Fin 1 → ℝ` Witnesses -/

section MplpWitnesses

private def witnessCost : Fin 1 → ℝ := fun _ ↦ 1

private def witnessMatA : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1

private def witnessVecB : Fin 2 → ℝ := 0

private def witnessMatF : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else -1

private lemma witness_mulVec_apply (y : Fin 1 → ℝ) (i : Fin 2) :
    (witnessMatA *ᵥ y) i = -y 0 := by
  simp [witnessMatA, mulVec, dotProduct]

private lemma witness_rhs_apply (θ : Fin 1 → ℝ) (i : Fin 2) :
    witnessVecB i + (witnessMatF *ᵥ θ) i = if i = 0 then 0 else -θ 0 := by
  fin_cases i <;> simp [witnessVecB, witnessMatF, mulVec, dotProduct]

private lemma witness_isMplpOptimal (θ : Fin 1 → ℝ) :
    IsMplpOptimal witnessCost witnessMatA witnessVecB witnessMatF θ
      (fun _ ↦ max 0 (θ 0)) := by
  refine ⟨fun i ↦ ?_, fun y' hy' ↦ ?_⟩
  · fin_cases i
    · rw [Pi.add_apply, witness_mulVec_apply, witness_rhs_apply]
      simp
    · rw [Pi.add_apply, witness_mulVec_apply, witness_rhs_apply]
      simp
  · have h0 := hy' 0
    have h1 := hy' 1
    rw [Pi.add_apply, witness_mulVec_apply, witness_rhs_apply] at h0 h1
    simp only [↓reduceIte, neg_nonpos, Fin.reduceEq, neg_le_neg_iff] at h0 h1
    simp only [witnessCost, dotProduct, Fin.sum_univ_one, one_mul]
    exact max_le h0 h1

private lemma witness_mplpOptVal_eq (θ : Fin 1 → ℝ) :
    mplpOptVal witnessCost witnessMatA witnessVecB witnessMatF θ = max 0 (θ 0) := by
  rw [← (witness_isMplpOptimal θ).dotProduct_eq_mplpOptVal]
  simp [witnessCost, dotProduct]

private lemma witness_mplpOptSet_eq (θ : Fin 1 → ℝ) :
    mplpOptSet witnessCost witnessMatA witnessVecB witnessMatF θ =
      {fun _ ↦ max 0 (θ 0)} := by
  ext y
  rw [mem_mplpOptSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ funext fun j ↦ ?_, fun h ↦ h ▸ witness_isMplpOptimal θ⟩
  fin_cases j
  have hEq : witnessCost ⬝ᵥ y = witnessCost ⬝ᵥ (fun _ ↦ max 0 (θ 0)) :=
    hy.dotProduct_eq (witness_isMplpOptimal θ)
  simpa [witnessCost, dotProduct] using hEq

/-- **Two-region MPLP witness on `Fin 1 → ℝ`**: for $\min_{y} y_0$ subject to $y_0 \ge 0$ and
$y_0 \ge \theta_0$, the optimal solution set is nonempty everywhere, the optimal value equals
$\max(0, \theta_0)$, and the open half-lines $\{\theta_0 < 0\}$ and $\{0 < \theta_0\}$ appear as
distinct nonempty critical regions `mplpCriticalRegion ... {0}` and
`mplpCriticalRegion ... {1}`. -/
private theorem mplp_two_region_witness :
    ∃ (a : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (F : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ θ : Fin 1 → ℝ, (mplpOptSet a A b F θ).Nonempty) ∧
      (∀ θ : Fin 1 → ℝ, mplpOptVal a A b F θ = max 0 (θ 0)) ∧
      mplpCriticalRegion a A b F Set.univ {0} = {θ : Fin 1 → ℝ | θ 0 < 0} ∧
      mplpCriticalRegion a A b F Set.univ {1} = {θ : Fin 1 → ℝ | 0 < θ 0} ∧
      (mplpCriticalRegion a A b F Set.univ {0}).Nonempty ∧
      (mplpCriticalRegion a A b F Set.univ {1}).Nonempty := by
  refine ⟨witnessCost, witnessMatA, witnessVecB, witnessMatF,
    fun θ ↦ ⟨_, witness_isMplpOptimal θ⟩, witness_mplpOptVal_eq, ?_, ?_, ?_, ?_⟩
  · ext θ
    rw [mem_mplpCriticalRegion_iff, Set.mem_ofPred_eq, Finset.ext_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun (h : θ 0 < 0) ↦ ⟨Set.mem_univ _, fun j ↦ ?_⟩⟩
    · have h0 : (0 : Fin 2) ∈ mplpActiveSet witnessCost witnessMatA witnessVecB witnessMatF θ :=
        (h 0).mpr (Finset.mem_singleton_self 0)
      have h1 : (1 : Fin 2) ∉ mplpActiveSet witnessCost witnessMatA witnessVecB witnessMatF θ :=
        fun hm ↦ absurd ((h 1).mp hm) (by decide)
      rw [mem_mplpActiveSet_iff, witness_mplpOptSet_eq] at h0 h1
      simp only [Set.mem_singleton_iff, forall_eq, Pi.add_apply, witness_mulVec_apply,
        witness_rhs_apply, ↓reduceIte, neg_eq_zero, Fin.reduceEq, neg_inj] at h0 h1
      exact lt_of_le_of_ne (max_eq_left_iff.mp h0) fun heq ↦ h1 (heq ▸ max_self _)
    · fin_cases j
      · simp [mem_mplpActiveSet_iff, witness_mplpOptSet_eq, witness_mulVec_apply,
          witness_rhs_apply, le_of_lt h]
      · simp [mem_mplpActiveSet_iff, witness_mplpOptSet_eq, witness_mulVec_apply,
          witness_rhs_apply, not_le_of_gt h]
  · ext θ
    rw [mem_mplpCriticalRegion_iff, Set.mem_ofPred_eq, Finset.ext_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun (h : 0 < θ 0) ↦ ⟨Set.mem_univ _, fun j ↦ ?_⟩⟩
    · have h0 : (0 : Fin 2) ∉ mplpActiveSet witnessCost witnessMatA witnessVecB witnessMatF θ :=
        fun hm ↦ absurd ((h 0).mp hm) (by decide)
      have h1 : (1 : Fin 2) ∈ mplpActiveSet witnessCost witnessMatA witnessVecB witnessMatF θ :=
        (h 1).mpr (Finset.mem_singleton_self 1)
      rw [mem_mplpActiveSet_iff, witness_mplpOptSet_eq] at h0 h1
      simp only [Set.mem_singleton_iff, forall_eq, Pi.add_apply, witness_mulVec_apply,
        witness_rhs_apply, ↓reduceIte, neg_eq_zero, Fin.reduceEq, neg_inj] at h0 h1
      exact lt_of_le_of_ne (max_eq_right_iff.mp h1) fun heq ↦ h0 (heq ▸ max_self _)
    · fin_cases j
      · simp [mem_mplpActiveSet_iff, witness_mplpOptSet_eq, witness_mulVec_apply,
          witness_rhs_apply, not_le_of_gt h]
      · simp [mem_mplpActiveSet_iff, witness_mplpOptSet_eq, witness_mulVec_apply,
          witness_rhs_apply, le_of_lt h]
  · refine ⟨fun _ ↦ -1, Set.mem_univ _, Finset.ext fun j ↦ ?_⟩
    fin_cases j <;> simp [mem_mplpActiveSet_iff, witness_mplpOptSet_eq, witness_mulVec_apply,
      witness_rhs_apply]
  · refine ⟨fun _ ↦ 1, Set.mem_univ _, Finset.ext fun j ↦ ?_⟩
    fin_cases j <;> simp [mem_mplpActiveSet_iff, witness_mplpOptSet_eq, witness_mulVec_apply,
      witness_rhs_apply]

/-- **Sharpness of piecewise (non-global) affinity on `Fin 1 → ℝ`**: even when `mplpOptSet` is
nonempty everywhere (so `mplpOptVal` is convex, continuous, and a finite maximum of affine maps),
`mplpOptVal` need not agree with any single global affine map `φ : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ`. -/
private theorem mplp_not_globally_affine_witness :
    ∃ (a : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (F : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ θ : Fin 1 → ℝ, (mplpOptSet a A b F θ).Nonempty) ∧
      ¬ ∃ φ : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ, ∀ θ : Fin 1 → ℝ, mplpOptVal a A b F θ = φ θ := by
  refine ⟨witnessCost, witnessMatA, witnessVecB, witnessMatF,
    fun θ ↦ ⟨_, witness_isMplpOptimal θ⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  let θNeg : Fin 1 → ℝ := fun _ ↦ -1
  let θPos : Fin 1 → ℝ := fun _ ↦ 1
  have hmid : (0 : Fin 1 → ℝ) = (1 / 2 : ℝ) • θNeg + (1 / 2 : ℝ) • θPos := by
    ext j
    simp [θNeg, θPos]
  have h0 : φ 0 = 0 := by rw [← hφ 0, witness_mplpOptVal_eq]; norm_num
  have h1 : φ θNeg = 0 := by rw [← hφ θNeg, witness_mplpOptVal_eq]; norm_num [θNeg]
  have h2 : φ θPos = 1 := by rw [← hφ θPos, witness_mplpOptVal_eq]; norm_num [θPos]
  have haff : φ ((1 / 2 : ℝ) • θNeg + (1 / 2 : ℝ) • θPos) =
      (1 / 2 : ℝ) * φ θNeg + (1 / 2 : ℝ) * φ θPos := by
    rw [affineMap_apply_eq φ ((1 / 2 : ℝ) • θNeg + (1 / 2 : ℝ) • θPos),
      affineMap_apply_eq φ θNeg, affineMap_apply_eq φ θPos,
      map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hmid, h0, h1, h2] at haff
  norm_num at haff

/-- **Strict complementarity witness on `Fin 1 → ℝ`**: for $\min_y y_0$ subject to $y_0 \ge 0$
and $y_0 \ge \theta_0$, every critical region `mplpCriticalRegion ... Set.univ s₀` admits a dual
optimal multiplier strictly positive on `s₀`, certifying convexity of every critical region via
`PaperLib.Optimization.convex_mplpCriticalRegion_of_strictComp_real`. -/
private theorem mplp_two_region_strictComp_witness :
    ∃ (a : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (F : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ θ : Fin 1 → ℝ, (mplpOptSet a A b F θ).Nonempty) ∧
      (∀ s₀ : Finset (Fin 2), ∀ θ ∈ mplpCriticalRegion a A b F Set.univ s₀,
        ∃ μ ∈ mplpDualFeasible a A,
          -(b + F *ᵥ θ) ⬝ᵥ μ = mplpOptVal a A b F θ ∧ ∀ j ∈ s₀, 0 < μ j) ∧
      (∀ s₀ : Finset (Fin 2), Convex ℝ (mplpCriticalRegion a A b F Set.univ s₀)) := by
  have hsc : ∀ s₀ : Finset (Fin 2),
      ∀ θ ∈ mplpCriticalRegion witnessCost witnessMatA witnessVecB witnessMatF Set.univ s₀,
      ∃ μ ∈ mplpDualFeasible witnessCost witnessMatA,
        -(witnessVecB + witnessMatF *ᵥ θ) ⬝ᵥ μ =
          mplpOptVal witnessCost witnessMatA witnessVecB witnessMatF θ ∧
        ∀ j ∈ s₀, 0 < μ j := by
    intro s₀ θ hθ
    have hact : s₀ = mplpActiveSet witnessCost witnessMatA witnessVecB witnessMatF θ := hθ.2.symm
    subst hact
    rcases lt_trichotomy (θ 0) 0 with hlt | heq | hgt
    · refine ⟨![1, 0], ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩, ?_, fun j hj ↦ ?_⟩
      · ext j; fin_cases j
        simp [witnessMatA, witnessCost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [witness_mplpOptVal_eq]
        simp [witnessVecB, witnessMatF, dotProduct, Matrix.mulVec, hlt.le]
      · rw [mem_mplpActiveSet_iff, witness_mplpOptSet_eq] at hj
        have hj' := hj _ rfl
        rw [Pi.add_apply, witness_mulVec_apply, witness_rhs_apply] at hj'
        fin_cases j
        · norm_num
        · change -max 0 (θ 0) = -θ 0 at hj'
          linarith [le_max_left 0 (θ 0)]
    · refine ⟨![1 / 2, 1 / 2], ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩, ?_, fun j _ ↦ ?_⟩
      · ext j; fin_cases j
        simp [witnessMatA, witnessCost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      · rw [witness_mplpOptVal_eq]
        simp [witnessVecB, witnessMatF, dotProduct, Matrix.mulVec, heq]
      · fin_cases j <;> norm_num
    · refine ⟨![0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩, ?_, fun j hj ↦ ?_⟩
      · ext j; fin_cases j
        simp [witnessMatA, witnessCost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [witness_mplpOptVal_eq]
        simp [witnessVecB, witnessMatF, dotProduct, Matrix.mulVec, hgt.le]
      · rw [mem_mplpActiveSet_iff, witness_mplpOptSet_eq] at hj
        have hj' := hj _ rfl
        rw [Pi.add_apply, witness_mulVec_apply, witness_rhs_apply] at hj'
        fin_cases j
        · change -max 0 (θ 0) = 0 at hj'
          linarith [le_max_right 0 (θ 0)]
        · norm_num
  refine ⟨witnessCost, witnessMatA, witnessVecB, witnessMatF,
    fun θ ↦ ⟨_, witness_isMplpOptimal θ⟩, hsc, fun s₀ ↦
      convex_mplpCriticalRegion_of_strictComp_real witnessCost witnessMatA witnessVecB
        witnessMatF Set.univ s₀ convex_univ (fun θ _ ↦ ⟨_, witness_isMplpOptimal θ⟩) (hsc s₀)⟩

end MplpWitnesses

end PaperLib.Optimization
