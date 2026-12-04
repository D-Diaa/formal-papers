module

public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Dantzig–Wolfe Master Reformulation, Column Generation, and Basic Sparsity
Optimization infrastructure for block-separable programs, convexified Master Problem
(MP) and Restricted Master Problem (RMP) reformulations, reduced-cost pricing subproblems,
Lagrangian dual lower bounds, exact column-generation optimality certificates,
Bertsekas–Shapley–Folkman basic-solution sparsity, and block-independent binary fractionality
bounds over `ℝ`.

## Main declarations
- **Block-separable, Master, and RMP formulations**: `PaperLib.LinearProgramming.dwObj`,
  `PaperLib.LinearProgramming.IsDWOrigFeasible`,
  `PaperLib.LinearProgramming.IsDWHullMasterFeasible`,
  `PaperLib.LinearProgramming.IsDWOrigOptimal`,
  `PaperLib.LinearProgramming.IsDWHullMasterOptimal`,
  `PaperLib.LinearProgramming.IsDWIneqOrigFeasible`,
  `PaperLib.LinearProgramming.IsDWIneqMasterFeasible`,
  `PaperLib.LinearProgramming.IsDWIneqOrigOptimal`,
  `PaperLib.LinearProgramming.IsDWIneqMasterOptimal`, `PaperLib.LinearProgramming.dwAggregate`,
  `PaperLib.LinearProgramming.dwRMPObj`, `PaperLib.LinearProgramming.IsDWRMPFeasible`,
  `PaperLib.LinearProgramming.IsDWIneqRMPFeasible`, `PaperLib.LinearProgramming.dwRMPMatrix`,
  `PaperLib.LinearProgramming.dwRMPRhs`, `PaperLib.LinearProgramming.dwRMPCost`,
  `PaperLib.LinearProgramming.dwUncurry`, `PaperLib.LinearProgramming.dwCurry`,
  `PaperLib.LinearProgramming.IsDWRMPBasicFeasible`, `PaperLib.LinearProgramming.IsDWRMPOptimal`,
  `PaperLib.LinearProgramming.IsDWRMPDualOptimal`, `PaperLib.LinearProgramming.dwRMPConvMatrix`,
  `PaperLib.LinearProgramming.dwRMPLinkMatrix`, `PaperLib.LinearProgramming.IsDWIneqRMPOptimal`,
  `PaperLib.LinearProgramming.IsDWIneqRMPDualOptimal`.
- **Pricing, Lagrangian dual, and column generation**:
  `PaperLib.LinearProgramming.dwReducedCostVec`, `PaperLib.LinearProgramming.dwPricingVal`,
  `PaperLib.LinearProgramming.dwLagrangianDual`,
  `PaperLib.LinearProgramming.concaveOn_dwPricingVal`,
  `PaperLib.LinearProgramming.concaveOn_dwLagrangianDual`,
  `PaperLib.LinearProgramming.dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible`,
  `PaperLib.LinearProgramming.dwLagrangianDual_le_dwObj_of_isDWIneqMasterFeasible`,
  `PaperLib.LinearProgramming.sInf_dwReducedCostVec_convexHull`,
  `PaperLib.LinearProgramming.exists_isDWRMPBasicOptimal_and_isDWRMPDualOptimal`,
  `PaperLib.LinearProgramming.dwPricingVal_le_of_zero_duality_gap`,
  `PaperLib.LinearProgramming.isDWHullMasterOptimal_dwAggregate_of_pricing_ge`,
  `PaperLib.LinearProgramming.exists_neg_reducedCost_of_not_masterOptimal`.
- **Bertsekas–Shapley–Folkman sparsity & binary fractionality**:
  `PaperLib.LinearProgramming.dwActiveCols`, `PaperLib.LinearProgramming.dwMultiColBlocks`,
  `PaperLib.LinearProgramming.dwSingleColBlocks`,
  `PaperLib.LinearProgramming.card_dwMultiColBlocks_le_of_sum_le`,
  `PaperLib.LinearProgramming.existsUnique_eq_one_of_mem_dwSingleColBlocks`,
  `PaperLib.LinearProgramming.dw_rmp_basic_sparsity_of_isDWRMPBasicFeasible`,
  `PaperLib.LinearProgramming.dw_rmp_basic_sparsity_of_mem_extremePoints_ineqRMP`,
  `PaperLib.LinearProgramming.dwAggregateBin`,
  `PaperLib.LinearProgramming.card_fractionalCoords_dwAggregateBin_le`,
  `PaperLib.LinearProgramming.card_fractionalCoords_dwAggregateBin_le_of_isDWRMPBasicFeasible`,
  `PaperLib.LinearProgramming.card_fractionalCoords_dwAggregateBin_le_of_mem_extremePoints_ineqRMP`.
-/

public section

open scoped Matrix
open LinearProgramming

namespace PaperLib.LinearProgramming

/-! ### 1. Block-Separable Problem, Master Problem (MP), and Restricted Master Problem (RMP) -/

section BlockSeparableObj
variable {G : Type*} {n : G → Type*} [Fintype G] [∀ g, Fintype (n g)]

/-- Block-separable linear objective `∑ g, c g ⬝ᵥ x g`. -/
def dwObj (c x : ∀ g, n g → ℝ) : ℝ := ∑ g, c g ⬝ᵥ x g
lemma dwObj_def (c x : ∀ g, n g → ℝ) : dwObj c x = ∑ g, c g ⬝ᵥ x g := by rfl
@[simp, grind =] lemma dwObj_apply (c x : ∀ g, n g → ℝ) : dwObj c x = ∑ g, c g ⬝ᵥ x g := by rfl
/-- Evaluating `dwObj` at the zero vector yields `0`. -/
theorem dwObj_zero_right (c : ∀ g, n g → ℝ) : dwObj c 0 = 0 := by simp
/-- Evaluating `dwObj` with zero block costs yields `0`. -/
theorem dwObj_zero_left (x : ∀ g, n g → ℝ) : dwObj 0 x = 0 := by simp
/-- Right additivity of `dwObj`. -/
theorem dwObj_add_right (c x₁ x₂ : ∀ g, n g → ℝ) :
    dwObj c (x₁ + x₂) = dwObj c x₁ + dwObj c x₂ := by
  simp [dotProduct_add, Finset.sum_add_distrib]
/-- Right scalar homogeneity of `dwObj`. -/
theorem dwObj_smul_right (r : ℝ) (c x : ∀ g, n g → ℝ) :
    dwObj c (r • x) = r * dwObj c x := by
  simp [dotProduct_smul, smul_eq_mul, Finset.mul_sum]
/-- Left additivity of `dwObj`. -/
theorem dwObj_add_left (c₁ c₂ x : ∀ g, n g → ℝ) :
    dwObj (c₁ + c₂) x = dwObj c₁ x + dwObj c₂ x := by
  simp [add_dotProduct, Finset.sum_add_distrib]
/-- Left scalar homogeneity of `dwObj`. -/
theorem dwObj_smul_left (r : ℝ) (c x : ∀ g, n g → ℝ) :
    dwObj (r • c) x = r * dwObj c x := by
  simp [smul_dotProduct, smul_eq_mul, Finset.mul_sum]

end BlockSeparableObj

section OriginalAndMaster
variable {G C : Type*} {n : G → Type*} [Fintype G] [∀ g, Fintype (n g)]

/-- Equality-linking original feasibility: `x g ∈ X g` for all `g` and `∑ g, A g *ᵥ x g = a`. -/
def IsDWOrigFeasible (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  (∀ g, x g ∈ X g) ∧ ∑ g, A g *ᵥ x g = a
@[grind =] lemma isDWOrigFeasible_iff {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWOrigFeasible A a X x ↔ (∀ g, x g ∈ X g) ∧ ∑ g, A g *ᵥ x g = a := .rfl
/-- Equality-linking convexified Master Problem (MP) feasibility:
`x g ∈ convexHull ℝ (X g)` for all `g` and `∑ g, A g *ᵥ x g = a`. -/
def IsDWHullMasterFeasible (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  (∀ g, x g ∈ convexHull ℝ (X g)) ∧ ∑ g, A g *ᵥ x g = a
@[grind =] lemma isDWHullMasterFeasible_iff {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWHullMasterFeasible A a X x ↔
      (∀ g, x g ∈ convexHull ℝ (X g)) ∧ ∑ g, A g *ᵥ x g = a := .rfl
theorem IsDWHullMasterFeasible.mem_convexHull {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ}
    (hx : IsDWHullMasterFeasible A a X x) (g : G) : x g ∈ convexHull ℝ (X g) := hx.1 g
theorem IsDWHullMasterFeasible.linking_eq {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ}
    (hx : IsDWHullMasterFeasible A a X x) : ∑ g, A g *ᵥ x g = a := hx.2
/-- Every equality-linking original feasible tuple is MP-feasible. -/
theorem IsDWOrigFeasible.isDWHullMasterFeasible {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ}
    (hx : IsDWOrigFeasible A a X x) : IsDWHullMasterFeasible A a X x :=
  ⟨fun g ↦ subset_convexHull ℝ (X g) (hx.1 g), hx.2⟩
/-- Equality-linking original optimality. -/
def IsDWOrigOptimal (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  IsDWOrigFeasible A a X x ∧ ∀ x', IsDWOrigFeasible A a X x' → dwObj c x ≤ dwObj c x'
@[grind =] lemma isDWOrigOptimal_iff {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ}
    {a : C → ℝ} {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWOrigOptimal c A a X x ↔
      IsDWOrigFeasible A a X x ∧
        ∀ x', IsDWOrigFeasible A a X x' → dwObj c x ≤ dwObj c x' := .rfl
/-- Equality-linking convexified Master Problem (MP) optimality. -/
def IsDWHullMasterOptimal (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  IsDWHullMasterFeasible A a X x ∧
    ∀ x', IsDWHullMasterFeasible A a X x' → dwObj c x ≤ dwObj c x'
@[grind =] lemma isDWHullMasterOptimal_iff {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ}
    {a : C → ℝ} {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWHullMasterOptimal c A a X x ↔
      IsDWHullMasterFeasible A a X x ∧
        ∀ x', IsDWHullMasterFeasible A a X x' → dwObj c x ≤ dwObj c x' := .rfl
/-- Inequality-linking original feasibility: `x g ∈ X g` for all `g` and `a ≤ ∑ g, A g *ᵥ x g`. -/
def IsDWIneqOrigFeasible (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  (∀ g, x g ∈ X g) ∧ a ≤ ∑ g, A g *ᵥ x g
@[grind =] lemma isDWIneqOrigFeasible_iff {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWIneqOrigFeasible A a X x ↔ (∀ g, x g ∈ X g) ∧ a ≤ ∑ g, A g *ᵥ x g := .rfl
/-- Inequality-linking convexified Master Problem (MP) feasibility:
`x g ∈ convexHull ℝ (X g)` for all `g` and `a ≤ ∑ g, A g *ᵥ x g`. -/
def IsDWIneqMasterFeasible (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  (∀ g, x g ∈ convexHull ℝ (X g)) ∧ a ≤ ∑ g, A g *ᵥ x g
@[grind =] lemma isDWIneqMasterFeasible_iff {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWIneqMasterFeasible A a X x ↔
      (∀ g, x g ∈ convexHull ℝ (X g)) ∧ a ≤ ∑ g, A g *ᵥ x g := .rfl
theorem IsDWIneqMasterFeasible.mem_convexHull {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ}
    (hx : IsDWIneqMasterFeasible A a X x) (g : G) : x g ∈ convexHull ℝ (X g) := hx.1 g
theorem IsDWIneqMasterFeasible.le_linking {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ}
    (hx : IsDWIneqMasterFeasible A a X x) : a ≤ ∑ g, A g *ᵥ x g := hx.2
/-- Every inequality-linking original feasible tuple is inequality MP-feasible. -/
theorem IsDWIneqOrigFeasible.isDWIneqMasterFeasible {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ}
    (hx : IsDWIneqOrigFeasible A a X x) : IsDWIneqMasterFeasible A a X x :=
  ⟨fun g ↦ subset_convexHull ℝ (X g) (hx.1 g), hx.2⟩
/-- Inequality-linking original optimality. -/
def IsDWIneqOrigOptimal (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  IsDWIneqOrigFeasible A a X x ∧ ∀ x', IsDWIneqOrigFeasible A a X x' → dwObj c x ≤ dwObj c x'
@[grind =] lemma isDWIneqOrigOptimal_iff {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ}
    {a : C → ℝ} {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWIneqOrigOptimal c A a X x ↔
      IsDWIneqOrigFeasible A a X x ∧
        ∀ x', IsDWIneqOrigFeasible A a X x' → dwObj c x ≤ dwObj c x' := .rfl
/-- Inequality-linking convexified Master Problem (MP) optimality. -/
def IsDWIneqMasterOptimal (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) : Prop :=
  IsDWIneqMasterFeasible A a X x ∧
    ∀ x', IsDWIneqMasterFeasible A a X x' → dwObj c x ≤ dwObj c x'
@[grind =] lemma isDWIneqMasterOptimal_iff {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ}
    {a : C → ℝ} {X : ∀ g, Set (n g → ℝ)} {x : ∀ g, n g → ℝ} :
    IsDWIneqMasterOptimal c A a X x ↔
      IsDWIneqMasterFeasible A a X x ∧
        ∀ x', IsDWIneqMasterFeasible A a X x' → dwObj c x ≤ dwObj c x' := .rfl

end OriginalAndMaster

section ColumnAggregationAndRMP
variable {G C : Type*} {n I : G → Type*}

/-- Blockwise aggregated vector `∑ i, p g i • col g i` generated by column weights `p`. -/
def dwAggregate [∀ g, Fintype (I g)] (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ)
    (g : G) : n g → ℝ :=
  ∑ i, p g i • col g i
lemma dwAggregate_def [∀ g, Fintype (I g)] (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ)
    (g : G) : dwAggregate col p g = ∑ i, p g i • col g i := by rfl
@[simp, grind =] lemma dwAggregate_apply [∀ g, Fintype (I g)] (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) (g : G) (j : n g) :
    dwAggregate col p g j = ∑ i, p g i * col g i j := by simp [dwAggregate_def]
/-- Action of `A g` on an aggregated block vector `dwAggregate col p g`. -/
theorem mulVec_dwAggregate [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) (g : G) :
    A g *ᵥ dwAggregate col p g = ∑ i, p g i • (A g *ᵥ col g i) := by
  simp [dwAggregate_def, Matrix.mulVec_sum, Matrix.mulVec_smul]
/-- Block-separable objective evaluated at the aggregated vector `dwAggregate col p`. -/
theorem dwObj_dwAggregate [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) :
    dwObj c (dwAggregate col p) = ∑ g, ∑ i, p g i * (c g ⬝ᵥ col g i) := by
  simp only [dwObj_apply, dwAggregate_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]
/-- Restricted Master Problem (RMP) objective `∑ g, ∑ i, (c g ⬝ᵥ col g i) * p g i`. -/
def dwRMPObj [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) : ℝ :=
  ∑ g, ∑ i, (c g ⬝ᵥ col g i) * p g i
@[simp, grind =] lemma dwRMPObj_apply [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) :
    dwRMPObj c col p = ∑ g, ∑ i, (c g ⬝ᵥ col g i) * p g i := by rfl
/-- Exact agreement between RMP objective and original objective at `dwAggregate col p`. -/
theorem dwRMPObj_eq_dwObj_dwAggregate [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) :
    dwRMPObj c col p = dwObj c (dwAggregate col p) := by
  rw [dwRMPObj_apply, dwObj_dwAggregate]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
/-- Feasibility for the equality-linking Restricted Master Problem (RMP). -/
def IsDWRMPFeasible [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) : Prop :=
  (∑ g, ∑ i, p g i • (A g *ᵥ col g i) = a) ∧ (∀ g, ∑ i, p g i = 1) ∧ ∀ g i, 0 ≤ p g i
@[grind =] lemma isDWRMPFeasible_iff [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsDWRMPFeasible A a col p ↔
      (∑ g, ∑ i, p g i • (A g *ᵥ col g i) = a) ∧
        (∀ g, ∑ i, p g i = 1) ∧ ∀ g i, 0 ≤ p g i := .rfl
theorem IsDWRMPFeasible.linking_eq [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWRMPFeasible A a col p) : ∑ g, ∑ i, p g i • (A g *ᵥ col g i) = a := hp.1
theorem IsDWRMPFeasible.linking_dwAggregate_eq [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} (hp : IsDWRMPFeasible A a col p) :
    ∑ g, A g *ᵥ dwAggregate col p g = a := by simpa only [mulVec_dwAggregate] using hp.1
theorem IsDWRMPFeasible.sum_eq_one [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWRMPFeasible A a col p) (g : G) : ∑ i, p g i = 1 := hp.2.1 g
theorem IsDWRMPFeasible.nonneg [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWRMPFeasible A a col p) (g : G) (i : I g) : 0 ≤ p g i := hp.2.2 g i
theorem IsDWRMPFeasible.le_one [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWRMPFeasible A a col p) (g : G) (i : I g) : p g i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hp.nonneg g j) (Finset.mem_univ i)).trans_eq (hp.sum_eq_one g)
/-- Feasibility for the inequality-linking Restricted Master Problem (RMP). -/
def IsDWIneqRMPFeasible [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) : Prop :=
  (a ≤ ∑ g, ∑ i, p g i • (A g *ᵥ col g i)) ∧ (∀ g, ∑ i, p g i = 1) ∧ ∀ g i, 0 ≤ p g i
@[grind =] lemma isDWIneqRMPFeasible_iff [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsDWIneqRMPFeasible A a col p ↔
      (a ≤ ∑ g, ∑ i, p g i • (A g *ᵥ col g i)) ∧
        (∀ g, ∑ i, p g i = 1) ∧ ∀ g i, 0 ≤ p g i := .rfl
theorem IsDWIneqRMPFeasible.le_linking_dwAggregate [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} (hp : IsDWIneqRMPFeasible A a col p) :
    a ≤ ∑ g, A g *ᵥ dwAggregate col p g := by simpa only [mulVec_dwAggregate] using hp.1
theorem IsDWIneqRMPFeasible.sum_eq_one [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWIneqRMPFeasible A a col p) (g : G) : ∑ i, p g i = 1 := hp.2.1 g
theorem IsDWIneqRMPFeasible.nonneg [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWIneqRMPFeasible A a col p) (g : G) (i : I g) : 0 ≤ p g i := hp.2.2 g i
/-- Aggregation of equality-RMP feasible weights into `X g` yields an equality-MP feasible tuple. -/
theorem IsDWRMPFeasible.isDWHullMasterFeasible_dwAggregate [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {col : ∀ g, I g → (n g → ℝ)}
    (hcol : ∀ g i, col g i ∈ X g) {p : ∀ g, I g → ℝ} (hp : IsDWRMPFeasible A a col p) :
    IsDWHullMasterFeasible A a X (dwAggregate col p) :=
  ⟨fun g ↦ (convex_convexHull ℝ (X g)).sum_mem (fun i _ ↦ hp.nonneg g i) (hp.sum_eq_one g)
      fun i _ ↦ subset_convexHull ℝ (X g) (hcol g i),
    hp.linking_dwAggregate_eq⟩
/-- Aggregation of inequality-RMP feasible weights into `X g` yields an inequality-MP feasible
tuple. -/
theorem IsDWIneqRMPFeasible.isDWIneqMasterFeasible_dwAggregate [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {col : ∀ g, I g → (n g → ℝ)}
    (hcol : ∀ g i, col g i ∈ X g) {p : ∀ g, I g → ℝ} (hp : IsDWIneqRMPFeasible A a col p) :
    IsDWIneqMasterFeasible A a X (dwAggregate col p) :=
  ⟨fun g ↦ (convex_convexHull ℝ (X g)).sum_mem (fun i _ ↦ hp.nonneg g i) (hp.sum_eq_one g)
      fun i _ ↦ subset_convexHull ℝ (X g) (hcol g i),
    hp.le_linking_dwAggregate⟩

end ColumnAggregationAndRMP

section RMPStandardForm
variable {G C : Type*} {n I : G → Type*}

/-- Standard-form LP constraint matrix of the equality-linking RMP on `(C ⊕ G) × (Σ g, I g)`. -/
noncomputable def dwRMPMatrix [∀ g, Fintype (n g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) :
    Matrix (C ⊕ G) (Σ g, I g) ℝ :=
  let _ := Classical.decEq G
  Matrix.of fun r c ↦
    match r, c with
    | .inl row, ⟨g, i⟩ => (A g *ᵥ col g i) row
    | .inr g', ⟨g, _⟩ => if g' = g then (1 : ℝ) else 0
lemma dwRMPMatrix_def [∀ g, Fintype (n g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) :
    dwRMPMatrix A col =
      @Matrix.of (C ⊕ G) (Σ g, I g) ℝ fun r c ↦
        match r, c with
        | .inl row, ⟨g, i⟩ => (A g *ᵥ col g i) row
        | .inr g', ⟨g, _⟩ => @ite _ (g' = g) (Classical.decEq G g' g) (1 : ℝ) 0 := by rfl
@[simp, grind =] lemma dwRMPMatrix_inl [∀ g, Fintype (n g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) (row : C) (g : G) (i : I g) :
    dwRMPMatrix A col (.inl row) ⟨g, i⟩ = (A g *ᵥ col g i) row := by rfl
@[simp] lemma dwRMPMatrix_inr_self [∀ g, Fintype (n g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) (g : G) (i : I g) :
    dwRMPMatrix A col (.inr g) ⟨g, i⟩ = 1 := by simp [dwRMPMatrix_def]
lemma dwRMPMatrix_inr_of_ne [∀ g, Fintype (n g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) {g' g : G} (h : g' ≠ g) (i : I g) :
    dwRMPMatrix A col (.inr g') ⟨g, i⟩ = 0 := by simp [dwRMPMatrix_def, h]
/-- Standard-form RMP right-hand side `Sum.elim a 1`. -/
def dwRMPRhs {G : Type*} (a : C → ℝ) : C ⊕ G → ℝ := Sum.elim a 1
lemma dwRMPRhs_def (G : Type*) (a : C → ℝ) : (dwRMPRhs a : C ⊕ G → ℝ) = Sum.elim a 1 := by rfl
@[simp, grind =] lemma dwRMPRhs_inl (G : Type*) (a : C → ℝ) (r : C) :
    (dwRMPRhs a : C ⊕ G → ℝ) (.inl r) = a r := by rfl
@[simp, grind =] lemma dwRMPRhs_inr (G : Type*) (a : C → ℝ) (g : G) :
    (dwRMPRhs a : C ⊕ G → ℝ) (.inr g) = 1 := by rfl
/-- Standard-form RMP cost vector `fun ⟨g, i⟩ ↦ c g ⬝ᵥ col g i`. -/
def dwRMPCost [∀ g, Fintype (n g)] (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ)) :
    (Σ g, I g) → ℝ :=
  fun ⟨g, i⟩ ↦ c g ⬝ᵥ col g i
@[simp, grind =] lemma dwRMPCost_apply [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ)) (g : G) (i : I g) :
    dwRMPCost c col ⟨g, i⟩ = c g ⬝ᵥ col g i := by rfl
/-- Flatten block-indexed weights `p : ∀ g, I g → ℝ` onto `Σ g, I g`. -/
def dwUncurry (p : ∀ g, I g → ℝ) : (Σ g, I g) → ℝ := fun ⟨g, i⟩ ↦ p g i
@[simp, grind =] lemma dwUncurry_apply (p : ∀ g, I g → ℝ) (g : G) (i : I g) :
    dwUncurry p ⟨g, i⟩ = p g i := by rfl
/-- Unflatten `q : (Σ g, I g) → ℝ` into block-indexed weights `∀ g, I g → ℝ`. -/
def dwCurry (q : (Σ g, I g) → ℝ) (g : G) (i : I g) : ℝ := q ⟨g, i⟩
@[simp, grind =] lemma dwCurry_apply (q : (Σ g, I g) → ℝ) (g : G) (i : I g) :
    dwCurry q g i = q ⟨g, i⟩ := by rfl
@[simp] theorem dwCurry_dwUncurry (p : ∀ g, I g → ℝ) : dwCurry (dwUncurry p) = p := by rfl
@[simp] theorem dwUncurry_dwCurry (q : (Σ g, I g) → ℝ) : dwUncurry (dwCurry q) = q := by
  ext ⟨g, i⟩; rfl
@[simp] theorem dwRMPCost_dotProduct_dwUncurry [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] (c : ∀ g, n g → ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) :
    dwRMPCost c col ⬝ᵥ dwUncurry p = dwRMPObj c col p := by
  simp [dotProduct, Fintype.sum_sigma, dwRMPObj_apply]
@[simp] theorem dwRMPRhs_dotProduct_sumElim [Fintype C] [Fintype G]
    (a : C → ℝ) (y : C → ℝ) (σ : G → ℝ) :
    (dwRMPRhs a : C ⊕ G → ℝ) ⬝ᵥ Sum.elim y σ = a ⬝ᵥ y + ∑ g, σ g := by
  simp [dwRMPRhs_def, dotProduct, Fintype.sum_sum_type]
@[simp] theorem dwRMPMatrix_mulVec_dwUncurry_inl [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) (r : C) :
    (dwRMPMatrix A col *ᵥ dwUncurry p) (.inl r) =
      (∑ g, ∑ i, p g i • (A g *ᵥ col g i)) r := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply, mul_comm]
@[simp] theorem dwRMPMatrix_mulVec_dwUncurry_inr [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) (g : G) :
    (dwRMPMatrix A col *ᵥ dwUncurry p) (.inr g) = ∑ i, p g i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, dwRMPMatrix_def, dwUncurry_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'; have hne : g ≠ g' := hg'.symm; simp [hne]
  · intro hg; exact False.elim (hg (Finset.mem_univ g))
/-- Standard-form primal feasibility of `(dwRMPMatrix A col, dwRMPRhs a)` at `dwUncurry p`
coincides with `IsDWRMPFeasible A a col p`. -/
theorem isPrimalFeasible_dwRMPMatrix_iff [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsPrimalFeasible (dwRMPMatrix A col) (dwRMPRhs a) (dwUncurry p) ↔
      IsDWRMPFeasible A a col p := by
  rw [isPrimalFeasible_iff, isDWRMPFeasible_iff]
  constructor
  · rintro ⟨hEq, hnn⟩
    refine ⟨funext fun r ↦ ?_, fun g ↦ ?_, fun g i ↦ hnn ⟨g, i⟩⟩
    · simpa using congrFun hEq (.inl r)
    · simpa using congrFun hEq (.inr g)
  · rintro ⟨hLink, hSum, hnn⟩
    refine ⟨funext fun r ↦ ?_, fun ⟨g, i⟩ ↦ hnn g i⟩
    cases r with
    | inl row => simpa using congrFun hLink row
    | inr g => simpa using hSum g
/-- Standard-form dual feasibility of `(dwRMPMatrix A col, dwRMPCost c col)` at `Sum.elim y σ`
coincides with `∀ g i, σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i`. -/
theorem isDualFeasible_dwRMPMatrix_iff [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    {A : ∀ g, Matrix C (n g) ℝ} {c : ∀ g, n g → ℝ} {col : ∀ g, I g → (n g → ℝ)}
    {y : C → ℝ} {σ : G → ℝ} :
    IsDualFeasible (dwRMPMatrix A col) (dwRMPCost c col) (Sum.elim y σ) ↔
      ∀ g i, σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i := by
  classical
  rw [isDualFeasible_iff]
  have hσ (g : G) (i : I g) :
      ∑ g' : G, dwRMPMatrix A col (.inr g') ⟨g, i⟩ * σ g' = σ g := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'; simp [dwRMPMatrix_inr_of_ne A col hg' i]
    · intro hg; exact False.elim (hg (Finset.mem_univ g))
  have hAy (g : G) (i : I g) :
      (∑ row : C, dwRMPMatrix A col (.inl row) ⟨g, i⟩ * y row) =
        ((A g)ᵀ *ᵥ y) ⬝ᵥ col g i := by
    calc (∑ row : C, dwRMPMatrix A col (.inl row) ⟨g, i⟩ * y row)
        = (A g *ᵥ col g i) ⬝ᵥ y := rfl
      _ = y ⬝ᵥ (A g *ᵥ col g i) := dotProduct_comm _ _
      _ = (y ᵥ* A g) ⬝ᵥ col g i := Matrix.dotProduct_mulVec _ _ _
      _ = ((A g)ᵀ *ᵥ y) ⬝ᵥ col g i := by rw [← Matrix.mulVec_transpose]
  have hrow (g : G) (i : I g) :
      ((dwRMPMatrix A col)ᵀ *ᵥ Sum.elim y σ) ⟨g, i⟩ =
        ((A g)ᵀ *ᵥ y) ⬝ᵥ col g i + σ g := by
    rw [← hAy g i, ← hσ g i]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  refine ⟨fun h g i ↦ ?_, fun h ⟨g, i⟩ ↦ ?_⟩
  · have hgi := h ⟨g, i⟩
    rw [hrow g i, dwRMPCost_apply] at hgi
    rw [sub_dotProduct, le_sub_iff_add_le']
    exact hgi
  · rw [hrow g i, dwRMPCost_apply, ← le_sub_iff_add_le', ← sub_dotProduct]
    exact h g i
/-- Basic feasibility for the equality-linking RMP: `dwUncurry p` is a standard-form basic feasible
solution of `(dwRMPMatrix A col, dwRMPRhs a)`. -/
def IsDWRMPBasicFeasible [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) : Prop :=
  IsBasicFeasible (dwRMPMatrix A col) (dwRMPRhs a) (dwUncurry p)
@[simp, grind =] lemma isDWRMPBasicFeasible_iff [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsDWRMPBasicFeasible A a col p ↔
      IsBasicFeasible (dwRMPMatrix A col) (dwRMPRhs a) (dwUncurry p) := .rfl
theorem IsDWRMPBasicFeasible.isDWRMPFeasible [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWRMPBasicFeasible A a col p) : IsDWRMPFeasible A a col p :=
  isPrimalFeasible_dwRMPMatrix_iff.mp hp.isPrimalFeasible
/-- Primal optimality for the equality-linking RMP. -/
def IsDWRMPOptimal [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) : Prop :=
  IsDWRMPFeasible A a col p ∧
    ∀ p', IsDWRMPFeasible A a col p' → dwRMPObj c col p ≤ dwRMPObj c col p'
@[grind =] lemma isDWRMPOptimal_iff [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsDWRMPOptimal c A a col p ↔
      IsDWRMPFeasible A a col p ∧
        ∀ p', IsDWRMPFeasible A a col p' → dwRMPObj c col p ≤ dwRMPObj c col p' := .rfl
theorem IsDWRMPOptimal.isDWRMPFeasible [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ}
    (hp : IsDWRMPOptimal c A a col p) : IsDWRMPFeasible A a col p := hp.1
/-- Standard-form primal optimality equivalence for the equality RMP. -/
theorem isPrimalOptimal_dwRMPMatrix_iff [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsPrimalOptimal (dwRMPMatrix A col) (dwRMPRhs a) (dwRMPCost c col) (dwUncurry p) ↔
      IsDWRMPOptimal c A a col p := by
  rw [isPrimalOptimal_iff, isDWRMPOptimal_iff, isPrimalFeasible_dwRMPMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun h p' hp' ↦ ?_, fun h q hq ↦ ?_⟩
  · simpa [dwRMPCost_dotProduct_dwUncurry] using
      h (dwUncurry p') (isPrimalFeasible_dwRMPMatrix_iff.mpr hp')
  · have hq' : IsDWRMPFeasible A a col (dwCurry q) :=
      isPrimalFeasible_dwRMPMatrix_iff.mp (by simpa using hq)
    have hle := h (dwCurry q) hq'
    rwa [← dwRMPCost_dotProduct_dwUncurry, ← dwRMPCost_dotProduct_dwUncurry,
      dwUncurry_dwCurry] at hle
/-- Dual optimality for the equality-linking RMP: `(y, σ)` satisfies
`σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i` for all `g, i` and maximizes `a ⬝ᵥ y + ∑ g, σ g`. -/
def IsDWRMPDualOptimal [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (col : ∀ g, I g → (n g → ℝ)) (y : C → ℝ) (σ : G → ℝ) : Prop :=
  (∀ g i, σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i) ∧
    ∀ (y' : C → ℝ) (σ' : G → ℝ), (∀ g i, σ' g ≤ (c g - (A g)ᵀ *ᵥ y') ⬝ᵥ col g i) →
      a ⬝ᵥ y' + ∑ g, σ' g ≤ a ⬝ᵥ y + ∑ g, σ g
@[grind =] lemma isDWRMPDualOptimal_iff [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {y : C → ℝ} {σ : G → ℝ} :
    IsDWRMPDualOptimal c A a col y σ ↔
      (∀ g i, σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i) ∧
        ∀ (y' : C → ℝ) (σ' : G → ℝ), (∀ g i, σ' g ≤ (c g - (A g)ᵀ *ᵥ y') ⬝ᵥ col g i) →
          a ⬝ᵥ y' + ∑ g, σ' g ≤ a ⬝ᵥ y + ∑ g, σ g := .rfl
theorem IsDWRMPDualOptimal.le_reducedCost [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {y : C → ℝ} {σ : G → ℝ}
    (h : IsDWRMPDualOptimal c A a col y σ) (g : G) (i : I g) :
    σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i := h.1 g i
/-- Standard-form dual optimality equivalence for the equality RMP. -/
theorem isDualOptimal_dwRMPMatrix_iff [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {y : C → ℝ} {σ : G → ℝ} :
    IsDualOptimal (dwRMPMatrix A col) (dwRMPRhs a) (dwRMPCost c col) (Sum.elim y σ) ↔
      IsDWRMPDualOptimal c A a col y σ := by
  rw [isDualOptimal_iff, isDWRMPDualOptimal_iff, isDualFeasible_dwRMPMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y' σ' h' ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa [dwRMPRhs_dotProduct_sumElim] using
      h (Sum.elim y' σ') (isDualFeasible_dwRMPMatrix_iff.mpr h')
  · have hsplit : z = Sum.elim (fun r ↦ z (.inl r)) (fun g ↦ z (.inr g)) := by
      ext (r | g) <;> rfl
    rw [hsplit] at hz ⊢
    rw [dwRMPRhs_dotProduct_sumElim, dwRMPRhs_dotProduct_sumElim]
    exact h _ _ (isDualFeasible_dwRMPMatrix_iff.mp hz)
/-- Equality-row matrix for the mixed equality/inequality formulation of the inequality RMP. -/
noncomputable def dwRMPConvMatrix (G : Type*) (I : G → Type*) : Matrix G (Σ g, I g) ℝ :=
  let _ := Classical.decEq G
  Matrix.of fun g' c ↦ match c with | ⟨g, _⟩ => if g' = g then (1 : ℝ) else 0
lemma dwRMPConvMatrix_def (G : Type*) (I : G → Type*) :
    dwRMPConvMatrix G I =
      @Matrix.of G (Σ g, I g) ℝ fun g' c ↦
        match c with | ⟨g, _⟩ => @ite _ (g' = g) (Classical.decEq G g' g) (1 : ℝ) 0 := by rfl
@[simp] lemma dwRMPConvMatrix_apply_self (G : Type*) (I : G → Type*) (g : G) (i : I g) :
    dwRMPConvMatrix G I g ⟨g, i⟩ = 1 := by simp [dwRMPConvMatrix_def]
lemma dwRMPConvMatrix_apply_of_ne (G : Type*) (I : G → Type*) {g' g : G} (h : g' ≠ g)
    (i : I g) : dwRMPConvMatrix G I g' ⟨g, i⟩ = 0 := by simp [dwRMPConvMatrix_def, h]
/-- Inequality-row matrix for the mixed equality/inequality formulation of the inequality RMP. -/
def dwRMPLinkMatrix [∀ g, Fintype (n g)] (A : ∀ g, Matrix C (n g) ℝ)
    (col : ∀ g, I g → (n g → ℝ)) : Matrix C (Σ g, I g) ℝ :=
  Matrix.of fun row c ↦ match c with | ⟨g, i⟩ => (A g *ᵥ col g i) row
@[simp, grind =] lemma dwRMPLinkMatrix_apply [∀ g, Fintype (n g)]
    (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ)) (row : C) (g : G) (i : I g) :
    dwRMPLinkMatrix A col row ⟨g, i⟩ = (A g *ᵥ col g i) row := by rfl
@[simp] theorem dwRMPConvMatrix_mulVec_dwUncurry [Fintype G] [∀ g, Fintype (I g)]
    (p : ∀ g, I g → ℝ) (g : G) :
    (dwRMPConvMatrix G I *ᵥ dwUncurry p) g = ∑ i, p g i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, dwRMPConvMatrix_def, dwUncurry_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'; have hne : g ≠ g' := hg'.symm; simp [hne]
  · intro hg; exact False.elim (hg (Finset.mem_univ g))
@[simp] theorem dwRMPLinkMatrix_mulVec_dwUncurry [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] (A : ∀ g, Matrix C (n g) ℝ) (col : ∀ g, I g → (n g → ℝ))
    (p : ∀ g, I g → ℝ) :
    dwRMPLinkMatrix A col *ᵥ dwUncurry p = ∑ g, ∑ i, p g i • (A g *ᵥ col g i) := by
  ext row
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply, mul_comm]
/-- Mixed equality/inequality feasibility of `(dwRMPConvMatrix G I, 1, dwRMPLinkMatrix A col, a)`
at `dwUncurry p` coincides with `IsDWIneqRMPFeasible A a col p`. -/
theorem isMixedPrimalFeasible_dwIneqRMP_iff [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsMixedPrimalFeasible (dwRMPConvMatrix G I) (1 : G → ℝ) (dwRMPLinkMatrix A col) a
        (dwUncurry p) ↔ IsDWIneqRMPFeasible A a col p := by
  rw [isMixedPrimalFeasible_iff, isDWIneqRMPFeasible_iff]
  constructor
  · rintro ⟨hEq, hGe, hnn⟩
    refine ⟨?_, fun g ↦ ?_, fun g i ↦ hnn ⟨g, i⟩⟩
    · simpa using hGe
    · simpa using congrFun hEq g
  · rintro ⟨hLink, hSum, hnn⟩
    refine ⟨funext fun g ↦ ?_, ?_, fun ⟨g, i⟩ ↦ hnn g i⟩
    · simpa using hSum g
    · simpa using hLink
/-- Primal optimality for the inequality-linking RMP. -/
def IsDWIneqRMPOptimal [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (col : ∀ g, I g → (n g → ℝ)) (p : ∀ g, I g → ℝ) : Prop :=
  IsDWIneqRMPFeasible A a col p ∧
    ∀ p', IsDWIneqRMPFeasible A a col p' → dwRMPObj c col p ≤ dwRMPObj c col p'
@[grind =] lemma isDWIneqRMPOptimal_iff [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {p : ∀ g, I g → ℝ} :
    IsDWIneqRMPOptimal c A a col p ↔
      IsDWIneqRMPFeasible A a col p ∧
        ∀ p', IsDWIneqRMPFeasible A a col p' → dwRMPObj c col p ≤ dwRMPObj c col p' := .rfl
/-- Dual optimality for the inequality-linking RMP (`0 ≤ y r` for all `r`). -/
def IsDWIneqRMPDualOptimal [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (col : ∀ g, I g → (n g → ℝ)) (y : C → ℝ) (σ : G → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧ (∀ g i, σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i) ∧
    ∀ (y' : C → ℝ) (σ' : G → ℝ),
      (∀ r, 0 ≤ y' r) → (∀ g i, σ' g ≤ (c g - (A g)ᵀ *ᵥ y') ⬝ᵥ col g i) →
      a ⬝ᵥ y' + ∑ g, σ' g ≤ a ⬝ᵥ y + ∑ g, σ g
@[grind =] lemma isDWIneqRMPDualOptimal_iff [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {y : C → ℝ} {σ : G → ℝ} :
    IsDWIneqRMPDualOptimal c A a col y σ ↔
      (∀ r, 0 ≤ y r) ∧ (∀ g i, σ g ≤ (c g - (A g)ᵀ *ᵥ y) ⬝ᵥ col g i) ∧
        ∀ (y' : C → ℝ) (σ' : G → ℝ),
          (∀ r, 0 ≤ y' r) → (∀ g i, σ' g ≤ (c g - (A g)ᵀ *ᵥ y') ⬝ᵥ col g i) →
          a ⬝ᵥ y' + ∑ g, σ' g ≤ a ⬝ᵥ y + ∑ g, σ g := .rfl

end RMPStandardForm

/-! ### 2. Pricing Subproblems, Lagrangian Dual, and Column-Generation Optimality -/

section PricingAndLagrangian
variable {G C : Type*} {n I : G → Type*}

/-- Block reduced-cost vector `c g - (A g)ᵀ *ᵥ y` associated with linking dual multipliers `y`. -/
def dwReducedCostVec [Fintype C] (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (g : G)
    (y : C → ℝ) : n g → ℝ :=
  c g - (A g)ᵀ *ᵥ y
lemma dwReducedCostVec_def [Fintype C] (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (g : G)
    (y : C → ℝ) : dwReducedCostVec c A g y = c g - (A g)ᵀ *ᵥ y := by rfl
@[simp, grind =] lemma dwReducedCostVec_apply [Fintype C] (c : ∀ g, n g → ℝ)
    (A : ∀ g, Matrix C (n g) ℝ) (g : G) (y : C → ℝ) (j : n g) :
    dwReducedCostVec c A g y j = c g j - ((A g)ᵀ *ᵥ y) j := by rfl
/-- Reduced-cost pairing identity `dwReducedCostVec c A g y ⬝ᵥ x = c g ⬝ᵥ x - y ⬝ᵥ (A g *ᵥ x)`. -/
theorem dwReducedCostVec_dotProduct [Fintype C] {g : G} [Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (y : C → ℝ) (x : n g → ℝ) :
    dwReducedCostVec c A g y ⬝ᵥ x = c g ⬝ᵥ x - y ⬝ᵥ (A g *ᵥ x) := by
  rw [dwReducedCostVec_def, sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
/-- Continuity of `x ↦ dwReducedCostVec c A g y ⬝ᵥ x`. -/
theorem continuous_dwReducedCostVec_dotProduct [Fintype C] {g : G} [Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (y : C → ℝ) :
    Continuous (fun x : n g → ℝ ↦ dwReducedCostVec c A g y ⬝ᵥ x) :=
  continuous_const.dotProduct continuous_id
/-- Block pricing subproblem value `sInf ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g)`. -/
noncomputable def dwPricingVal [Fintype C] (c : ∀ g, n g → ℝ)
    (A : ∀ g, Matrix C (n g) ℝ) (X : ∀ g, Set (n g → ℝ)) (g : G) [Fintype (n g)]
    (y : C → ℝ) : ℝ :=
  sInf ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g)
@[simp, grind =] lemma dwPricingVal_apply [Fintype C] (c : ∀ g, n g → ℝ)
    (A : ∀ g, Matrix C (n g) ℝ) (X : ∀ g, Set (n g → ℝ)) (g : G) [Fintype (n g)]
    (y : C → ℝ) :
    dwPricingVal c A X g y = sInf ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g) := by rfl
/-- Compactness of `X g` implies boundedness below of the pricing image. -/
theorem bddBelow_image_dwReducedCostVec [Fintype C]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {X : ∀ g, Set (n g → ℝ)} {g : G}
    [Fintype (n g)] (hcomp : IsCompact (X g)) (y : C → ℝ) :
    BddBelow ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g) :=
  hcomp.bddBelow_image (continuous_dwReducedCostVec_dotProduct c A y).continuousOn
/-- Lower bound from `dwPricingVal` to any block point `x ∈ X g`, guarded by `BddBelow`. -/
theorem dwPricingVal_le_of_mem [Fintype C]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {X : ∀ g, Set (n g → ℝ)} {g : G}
    [Fintype (n g)] {y : C → ℝ}
    (hbdd : BddBelow ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g))
    {x : n g → ℝ} (hx : x ∈ X g) :
    dwPricingVal c A X g y ≤ dwReducedCostVec c A g y ⬝ᵥ x :=
  csInf_le hbdd ⟨x, hx, rfl⟩
/-- Lower bound from `dwPricingVal` to any point in `convexHull ℝ (X g)`, guarded by `BddBelow`. -/
theorem dwPricingVal_le_of_mem_convexHull [Fintype C]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {X : ∀ g, Set (n g → ℝ)} {g : G}
    [Fintype (n g)] {y : C → ℝ}
    (hbdd : BddBelow ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g))
    {x : n g → ℝ} (hx : x ∈ convexHull ℝ (X g)) :
    dwPricingVal c A X g y ≤ dwReducedCostVec c A g y ⬝ᵥ x := by
  have hconv : Convex ℝ {z : n g → ℝ | dwPricingVal c A X g y ≤ dwReducedCostVec c A g y ⬝ᵥ z} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change dwPricingVal c A X g y ≤ dwReducedCostVec c A g y ⬝ᵥ (a • z₁ + b • z₂)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc dwPricingVal c A X g y
        = a * dwPricingVal c A X g y + b * dwPricingVal c A X g y := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * (dwReducedCostVec c A g y ⬝ᵥ z₁) + b * (dwReducedCostVec c A g y ⬝ᵥ z₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
  exact convexHull_min (fun z hz ↦ dwPricingVal_le_of_mem hbdd hz) hconv hx
/-- Concavity of the pricing subproblem value `y ↦ dwPricingVal c A X g y` on any convex set `Y`
where `X g` is nonempty and bounded below along every `y ∈ Y`. -/
theorem concaveOn_dwPricingVal [Fintype C]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (X : ∀ g, Set (n g → ℝ)) (g : G)
    [Fintype (n g)] (hne : (X g).Nonempty) {Y : Set (C → ℝ)} (hY : Convex ℝ Y)
    (hbdd : ∀ y ∈ Y, BddBelow ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g)) :
    ConcaveOn ℝ Y (dwPricingVal c A X g) := by
  refine ⟨hY, fun y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have _ := hbdd _ (hY hy₁ hy₂ ht₁ ht₂ hsum)
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := dwPricingVal_le_of_mem (hbdd y₁ hy₁) hx
  have h2 := dwPricingVal_le_of_mem (hbdd y₂ hy₂) hx
  have hid :
      dwReducedCostVec c A g (t₁ • y₁ + t₂ • y₂) ⬝ᵥ x =
        t₁ * (dwReducedCostVec c A g y₁ ⬝ᵥ x) + t₂ * (dwReducedCostVec c A g y₂ ⬝ᵥ x) := by
    rw [dwReducedCostVec_dotProduct, dwReducedCostVec_dotProduct, dwReducedCostVec_dotProduct,
      add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc c g ⬝ᵥ x - (t₁ * (y₁ ⬝ᵥ (A g *ᵥ x)) + t₂ * (y₂ ⬝ᵥ (A g *ᵥ x)))
        = (t₁ + t₂) * (c g ⬝ᵥ x) -
            (t₁ * (y₁ ⬝ᵥ (A g *ᵥ x)) + t₂ * (y₂ ⬝ᵥ (A g *ᵥ x))) := by rw [hsum, one_mul]
      _ = t₁ * (c g ⬝ᵥ x - y₁ ⬝ᵥ (A g *ᵥ x)) + t₂ * (c g ⬝ᵥ x - y₂ ⬝ᵥ (A g *ᵥ x)) := by ring
  change t₁ * dwPricingVal c A X g y₁ + t₂ * dwPricingVal c A X g y₂ ≤
    dwReducedCostVec c A g (t₁ • y₁ + t₂ • y₂) ⬝ᵥ x
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂)
/-- Lagrangian dual function `a ⬝ᵥ y + ∑ g, dwPricingVal c A X g y`. -/
noncomputable def dwLagrangianDual [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (y : C → ℝ) : ℝ :=
  a ⬝ᵥ y + ∑ g, dwPricingVal c A X g y
@[simp, grind =] lemma dwLagrangianDual_apply [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (y : C → ℝ) :
    dwLagrangianDual c A a X y = a ⬝ᵥ y + ∑ g, dwPricingVal c A X g y := by rfl
/-- Concavity of `dwLagrangianDual c A a X` on `Set.univ` for compact nonempty `X g`. -/
theorem concaveOn_dwLagrangianDual [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (hX : ∀ g, IsCompact (X g) ∧ (X g).Nonempty) :
    ConcaveOn ℝ Set.univ (dwLagrangianDual c A a X) := by
  have hlin : ConcaveOn ℝ Set.univ (fun y : C → ℝ ↦ a ⬝ᵥ y) := by
    let L : (C → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ a ⬝ᵥ y
        map_add' := fun y₁ y₂ ↦ dotProduct_add a y₁ y₂
        map_smul' := fun r y ↦ by simp [dotProduct_smul] }
    exact L.concaveOn convex_univ
  have hsum : ConcaveOn ℝ Set.univ (fun y : C → ℝ ↦ ∑ g, dwPricingVal c A X g y) := by
    refine ⟨convex_univ, fun y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
    have hg : ∀ g,
        t₁ * dwPricingVal c A X g y₁ + t₂ * dwPricingVal c A X g y₂ ≤
          dwPricingVal c A X g (t₁ • y₁ + t₂ • y₂) := fun g ↦
      (concaveOn_dwPricingVal c A X g (hX g).2 convex_univ
        (fun y _ ↦ bddBelow_image_dwReducedCostVec (hX g).1 y)).2 hy₁ hy₂ ht₁ ht₂ hsum
    calc t₁ • (∑ g, dwPricingVal c A X g y₁) + t₂ • (∑ g, dwPricingVal c A X g y₂)
        = ∑ g, (t₁ * dwPricingVal c A X g y₁ + t₂ * dwPricingVal c A X g y₂) := by
          simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ g, dwPricingVal c A X g (t₁ • y₁ + t₂ • y₂) :=
          Finset.sum_le_sum fun g _ ↦ hg g
  exact (hlin.add hsum).congr (fun y _ ↦ by simp [dwLagrangianDual_apply])
/-- Exact Lagrangian gap identity against any block-separable tuple `x`. -/
theorem dwObj_sub_dwLagrangianDual_eq [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (X : ∀ g, Set (n g → ℝ)) (x : ∀ g, n g → ℝ) (y : C → ℝ) :
    dwObj c x - dwLagrangianDual c A a X y =
      ∑ g, (dwReducedCostVec c A g y ⬝ᵥ x g - dwPricingVal c A X g y) +
        (∑ g, A g *ᵥ x g - a) ⬝ᵥ y := by
  have hdot : ∑ g, y ⬝ᵥ (A g *ᵥ x g) = (∑ g, A g *ᵥ x g) ⬝ᵥ y := by
    rw [← dotProduct_sum, dotProduct_comm]
  have hsum :
      ∑ g, dwReducedCostVec c A g y ⬝ᵥ x g =
        dwObj c x - (∑ g, A g *ᵥ x g) ⬝ᵥ y := by
    calc ∑ g, dwReducedCostVec c A g y ⬝ᵥ x g
        = ∑ g, (c g ⬝ᵥ x g - y ⬝ᵥ (A g *ᵥ x g)) :=
          Finset.sum_congr rfl fun g _ ↦ dwReducedCostVec_dotProduct c A y (x g)
      _ = (∑ g, c g ⬝ᵥ x g) - ∑ g, y ⬝ᵥ (A g *ᵥ x g) := Finset.sum_sub_distrib _ _
      _ = dwObj c x - (∑ g, A g *ᵥ x g) ⬝ᵥ y := by rw [← dwObj_apply, hdot]
  rw [dwLagrangianDual_apply, Finset.sum_sub_distrib, hsum, sub_dotProduct, dotProduct_comm a y]
  ring
/-- **Lagrangian weak duality (equality linking)**: for any `y : C → ℝ` and any equality-MP
feasible `x`, `dwLagrangianDual c A a X y ≤ dwObj c x`. -/
theorem dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {y : C → ℝ}
    (hbdd : ∀ g, BddBelow ((fun u ↦ dwReducedCostVec c A g y ⬝ᵥ u) '' X g))
    {x : ∀ g, n g → ℝ} (hx : IsDWHullMasterFeasible A a X x) :
    dwLagrangianDual c A a X y ≤ dwObj c x := by
  rw [← sub_nonneg, dwObj_sub_dwLagrangianDual_eq, hx.linking_eq, sub_self, zero_dotProduct,
    add_zero]
  exact Finset.sum_nonneg fun g _ ↦
    sub_nonneg.mpr (dwPricingVal_le_of_mem_convexHull (hbdd g) (hx.mem_convexHull g))
theorem dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible_of_isCompact [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} (hcomp : ∀ g, IsCompact (X g)) (y : C → ℝ)
    {x : ∀ g, n g → ℝ} (hx : IsDWHullMasterFeasible A a X x) :
    dwLagrangianDual c A a X y ≤ dwObj c x :=
  dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible
    (fun g ↦ bddBelow_image_dwReducedCostVec (hcomp g) y) hx
theorem dwLagrangianDual_le_dwObj_of_isDWOrigFeasible_of_isCompact [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} (hcomp : ∀ g, IsCompact (X g)) (y : C → ℝ)
    {x : ∀ g, n g → ℝ} (hx : IsDWOrigFeasible A a X x) :
    dwLagrangianDual c A a X y ≤ dwObj c x :=
  dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible_of_isCompact
    hcomp y hx.isDWHullMasterFeasible
/-- **Lagrangian weak duality (inequality linking)**: for any `y ≥ 0` and any inequality-MP
feasible `x`, `dwLagrangianDual c A a X y ≤ dwObj c x`. -/
theorem dwLagrangianDual_le_dwObj_of_isDWIneqMasterFeasible [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {y : C → ℝ} (hy : ∀ r, 0 ≤ y r)
    (hbdd : ∀ g, BddBelow ((fun u ↦ dwReducedCostVec c A g y ⬝ᵥ u) '' X g))
    {x : ∀ g, n g → ℝ} (hx : IsDWIneqMasterFeasible A a X x) :
    dwLagrangianDual c A a X y ≤ dwObj c x := by
  rw [← sub_nonneg, dwObj_sub_dwLagrangianDual_eq]
  refine add_nonneg (Finset.sum_nonneg fun g _ ↦
      sub_nonneg.mpr (dwPricingVal_le_of_mem_convexHull (hbdd g) (hx.mem_convexHull g))) ?_
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hx.le_linking r)) (hy r)
theorem dwLagrangianDual_le_dwObj_of_isDWIneqMasterFeasible_of_isCompact [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} (hcomp : ∀ g, IsCompact (X g)) {y : C → ℝ} (hy : ∀ r, 0 ≤ y r)
    {x : ∀ g, n g → ℝ} (hx : IsDWIneqMasterFeasible A a X x) :
    dwLagrangianDual c A a X y ≤ dwObj c x :=
  dwLagrangianDual_le_dwObj_of_isDWIneqMasterFeasible hy
    (fun g ↦ bddBelow_image_dwReducedCostVec (hcomp g) y) hx
theorem dwLagrangianDual_le_dwObj_of_isDWIneqOrigFeasible_of_isCompact [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} (hcomp : ∀ g, IsCompact (X g)) {y : C → ℝ} (hy : ∀ r, 0 ≤ y r)
    {x : ∀ g, n g → ℝ} (hx : IsDWIneqOrigFeasible A a X x) :
    dwLagrangianDual c A a X y ≤ dwObj c x :=
  dwLagrangianDual_le_dwObj_of_isDWIneqMasterFeasible_of_isCompact hcomp hy
    hx.isDWIneqMasterFeasible
/-- **Convex-hull pricing invariance**: when `X g` is nonempty and bounded below along
`dwReducedCostVec c A g y`, minimizing over `convexHull ℝ (X g)` gives `dwPricingVal`. -/
theorem sInf_dwReducedCostVec_convexHull [Fintype C]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {X : ∀ g, Set (n g → ℝ)} {g : G}
    [Fintype (n g)] (hne : (X g).Nonempty) {y : C → ℝ}
    (hbdd : BddBelow ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' X g)) :
    sInf ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' convexHull ℝ (X g)) =
      dwPricingVal c A X g y := by
  refine le_antisymm ?_ ?_
  · have hbdd_conv : BddBelow ((fun x ↦ dwReducedCostVec c A g y ⬝ᵥ x) '' convexHull ℝ (X g)) := by
      refine ⟨dwPricingVal c A X g y, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact dwPricingVal_le_of_mem_convexHull hbdd hx
    exact csInf_le_csInf hbdd_conv (hne.image _) (Set.image_mono (subset_convexHull ℝ (X g)))
  · refine le_csInf (hne.convexHull.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact dwPricingVal_le_of_mem_convexHull hbdd hx
/-- **RMP boundedness below**: the RMP objective is bounded below on any equality-RMP feasible
set. -/
theorem bddBelow_dwRMPObj [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    (c : ∀ g, n g → ℝ) (A : ∀ g, Matrix C (n g) ℝ) (a : C → ℝ)
    (col : ∀ g, I g → (n g → ℝ)) :
    BddBelow (dwRMPObj c col '' {p | IsDWRMPFeasible A a col p}) := by
  refine ⟨-∑ g, ∑ i, |c g ⬝ᵥ col g i|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dwRMPObj_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases le_total 0 (c g ⬝ᵥ col g i) with hpos | hnonpos
  · exact (neg_nonpos.mpr (abs_nonneg _)).trans (mul_nonneg hpos (hp.nonneg g i))
  · calc -|c g ⬝ᵥ col g i| = (c g ⬝ᵥ col g i) * 1 := by rw [abs_of_nonpos hnonpos]; ring
      _ ≤ (c g ⬝ᵥ col g i) * p g i := mul_le_mul_of_nonpos_left (hp.le_one g i) hnonpos
/-- **RMP strong duality and basic-optimal attainment**: whenever the equality RMP is feasible,
it attains a basic optimal primal solution `p*` and dual optimal multipliers `(y*, σ*)` with zero
duality gap `dwRMPObj c col p* = a ⬝ᵥ y* + ∑ g, σ* g`. -/
theorem exists_isDWRMPBasicOptimal_and_isDWRMPDualOptimal [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} (hfeas : ∃ p₀, IsDWRMPFeasible A a col p₀) :
    ∃ (pStar : ∀ g, I g → ℝ) (yStar : C → ℝ) (σStar : G → ℝ),
      IsDWRMPBasicFeasible A a col pStar ∧ IsDWRMPOptimal c A a col pStar ∧
        IsDWRMPDualOptimal c A a col yStar σStar ∧
        dwRMPObj c col pStar = a ⬝ᵥ yStar + ∑ g, σStar g := by
  obtain ⟨p₀, hp₀⟩ := hfeas
  have hbdd_std :
      BddBelow ((dwRMPCost c col ⬝ᵥ ·) ''
        {q : (Σ g, I g) → ℝ | IsPrimalFeasible (dwRMPMatrix A col) (dwRMPRhs a) q}) := by
    obtain ⟨L, hL⟩ := bddBelow_dwRMPObj c A a col
    refine ⟨L, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq' : IsDWRMPFeasible A a col (dwCurry q) :=
      isPrimalFeasible_dwRMPMatrix_iff.mp (by simpa using hq)
    have hEq : dwRMPCost c col ⬝ᵥ q = dwRMPObj c col (dwCurry q) := by
      simpa using dwRMPCost_dotProduct_dwUncurry c col (dwCurry q)
    change L ≤ dwRMPCost c col ⬝ᵥ q; rw [hEq]
    exact hL ⟨dwCurry q, hq', rfl⟩
  obtain ⟨q₀, zStar, hq₀, hzStar, hgap⟩ :=
    exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
      ⟨dwUncurry p₀, isPrimalFeasible_dwRMPMatrix_iff.mpr hp₀⟩ hbdd_std
  obtain ⟨qStar, hqStar_basic, -, hqStar_obj⟩ :=
    exists_isBasicOptimal_of_isPrimalOptimal hq₀
  let pStar : ∀ g, I g → ℝ := dwCurry qStar
  let yStar : C → ℝ := fun r ↦ zStar (.inl r)
  let σStar : G → ℝ := fun g ↦ zStar (.inr g)
  have hz_eq : zStar = Sum.elim yStar σStar := by ext (r | g) <;> rfl
  have hq_eq : dwUncurry pStar = qStar := dwUncurry_dwCurry qStar
  refine ⟨pStar, yStar, σStar, ?_, ?_, ?_, ?_⟩
  · rw [isDWRMPBasicFeasible_iff, hq_eq]; exact hqStar_basic.isBasicFeasible
  · rw [← isPrimalOptimal_dwRMPMatrix_iff, hq_eq]; exact hqStar_basic.isPrimalOptimal
  · rw [← isDualOptimal_dwRMPMatrix_iff, ← hz_eq]; exact hzStar
  · calc dwRMPObj c col pStar
        = dwRMPCost c col ⬝ᵥ qStar := by
          rw [← dwRMPCost_dotProduct_dwUncurry c col pStar, hq_eq]
      _ = dwRMPCost c col ⬝ᵥ q₀ := hqStar_obj
      _ = dwRMPRhs a ⬝ᵥ zStar := hgap
      _ = a ⬝ᵥ yStar + ∑ g, σStar g := by rw [hz_eq, dwRMPRhs_dotProduct_sumElim]
/-- **Duality bound linking RMP dual optimal values to `dwPricingVal`**:
for any equality-RMP primal feasible `p` and dual feasible `(y, σ)` with zero duality gap,
`dwPricingVal c A X g y ≤ σ g` for every block `g` when `col g i ∈ X g`. -/
theorem dwPricingVal_le_of_zero_duality_gap [Fintype C] [Fintype G] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} {col : ∀ g, I g → (n g → ℝ)}
    (hcol : ∀ g i, col g i ∈ X g) {p : ∀ g, I g → ℝ} {y : C → ℝ} {σ : G → ℝ}
    (hp : IsDWRMPFeasible A a col p) (hdual : ∀ g i, σ g ≤ dwReducedCostVec c A g y ⬝ᵥ col g i)
    (hgap : dwRMPObj c col p = a ⬝ᵥ y + ∑ g, σ g)
    (hbdd : ∀ g, BddBelow ((fun u ↦ dwReducedCostVec c A g y ⬝ᵥ u) '' X g)) (g : G) :
    dwPricingVal c A X g y ≤ σ g := by
  have hsum_gap :
      ∑ g', ∑ i, p g' i * (dwReducedCostVec c A g' y ⬝ᵥ col g' i - σ g') = 0 := by
    have hlink_y : ∑ g', ∑ i, p g' i * (y ⬝ᵥ (A g' *ᵥ col g' i)) = a ⬝ᵥ y := by
      calc ∑ g', ∑ i, p g' i * (y ⬝ᵥ (A g' *ᵥ col g' i))
          = ∑ g', ∑ i, y ⬝ᵥ (p g' i • (A g' *ᵥ col g' i)) := by
            simp_rw [dotProduct_smul, smul_eq_mul]
        _ = y ⬝ᵥ (∑ g', ∑ i, p g' i • (A g' *ᵥ col g' i)) := by simp_rw [← dotProduct_sum]
        _ = y ⬝ᵥ a := by rw [hp.linking_eq]
        _ = a ⬝ᵥ y := dotProduct_comm _ _
    have hsum_σ : ∑ g', ∑ i, p g' i * σ g' = ∑ g', σ g' :=
      Finset.sum_congr rfl fun g' _ ↦ by rw [← Finset.sum_mul, hp.sum_eq_one g', one_mul]
    calc ∑ g', ∑ i, p g' i * (dwReducedCostVec c A g' y ⬝ᵥ col g' i - σ g')
        = (∑ g', ∑ i, p g' i * (c g' ⬝ᵥ col g' i)) -
            (∑ g', ∑ i, p g' i * (y ⬝ᵥ (A g' *ᵥ col g' i))) -
            ∑ g', ∑ i, p g' i * σ g' := by
          simp_rw [dwReducedCostVec_dotProduct, mul_sub, Finset.sum_sub_distrib]
      _ = dwRMPObj c col p - a ⬝ᵥ y - ∑ g', σ g' := by
          rw [dwRMPObj_eq_dwObj_dwAggregate, dwObj_dwAggregate, hlink_y, hsum_σ]
      _ = 0 := by linarith
  have hterm_nn :
      ∀ g' i, 0 ≤ p g' i * (dwReducedCostVec c A g' y ⬝ᵥ col g' i - σ g') := fun g' i ↦
    mul_nonneg (hp.nonneg g' i) (sub_nonneg.mpr (hdual g' i))
  have houter :
      ∑ i, p g i * (dwReducedCostVec c A g y ⬝ᵥ col g i - σ g) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun g' _ ↦
      Finset.sum_nonneg fun i _ ↦ hterm_nn g' i).mp hsum_gap g (Finset.mem_univ g)
  obtain ⟨i₀, hi₀⟩ := posCoords_nonempty_of_sum_eq_one (hp.nonneg g) (hp.sum_eq_one g)
  have hzero : p g i₀ * (dwReducedCostVec c A g y ⬝ᵥ col g i₀ - σ g) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn g i).mp houter i₀ (Finset.mem_univ i₀)
  have hdiff : dwReducedCostVec c A g y ⬝ᵥ col g i₀ - σ g = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (mem_posCoords_iff.mp hi₀).ne'
  rw [← sub_eq_zero.mp hdiff]
  exact dwPricingVal_le_of_mem (hbdd g) (hcol g i₀)
/-- **Column Generation Global Optimality Certificate**:
if all RMP columns lie in `X g`, `p*` is RMP-feasible with zero gap against dual `(y, σ)`,
and every block pricing value satisfies `σ g ≤ dwPricingVal c A X g y`, then `dwAggregate col p*`
is globally optimal for the convexified Master Problem (MP) and `dwLagrangianDual c A a X y` equals
`dwObj c (dwAggregate col p*)`. -/
theorem isDWHullMasterOptimal_dwAggregate_of_pricing_ge [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} (hcomp : ∀ g, IsCompact (X g))
    {col : ∀ g, I g → (n g → ℝ)} (hcol : ∀ g i, col g i ∈ X g)
    {pStar : ∀ g, I g → ℝ} {y : C → ℝ} {σ : G → ℝ}
    (hpStar : IsDWRMPFeasible A a col pStar)
    (hgap : dwRMPObj c col pStar = a ⬝ᵥ y + ∑ g, σ g)
    (hpricing : ∀ g, σ g ≤ dwPricingVal c A X g y) :
    IsDWHullMasterOptimal c A a X (dwAggregate col pStar) ∧
      dwLagrangianDual c A a X y = dwObj c (dwAggregate col pStar) := by
  have hfeas : IsDWHullMasterFeasible A a X (dwAggregate col pStar) :=
    hpStar.isDWHullMasterFeasible_dwAggregate hcol
  have hle_lag : dwObj c (dwAggregate col pStar) ≤ dwLagrangianDual c A a X y := by
    rw [← dwRMPObj_eq_dwObj_dwAggregate, hgap, dwLagrangianDual_apply]
    exact add_le_add_right (Finset.sum_le_sum fun g _ ↦ hpricing g) (a ⬝ᵥ y)
  have hweak : dwLagrangianDual c A a X y ≤ dwObj c (dwAggregate col pStar) :=
    dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible_of_isCompact hcomp y hfeas
  have heq : dwLagrangianDual c A a X y = dwObj c (dwAggregate col pStar) :=
    le_antisymm hweak hle_lag
  refine ⟨⟨hfeas, fun x' hx' ↦ ?_⟩, heq⟩
  rw [← heq]
  exact dwLagrangianDual_le_dwObj_of_isDWHullMasterFeasible_of_isCompact hcomp y hx'
/-- **Negative reduced-cost extreme-point witness**:
if all RMP columns lie in `X g`, every `X g` is compact and nonempty, `(p*, y, σ)` are
primal–dual optimal for the equality RMP, and `dwAggregate col p*` is not globally MP-optimal,
then some block `g` admits an extreme point `x ∈ Set.extremePoints ℝ (X g)` with strictly
negative reduced cost `dwReducedCostVec c A g y ⬝ᵥ x < σ g` and `x ∉ Set.range (col g)`. -/
theorem exists_neg_reducedCost_of_not_masterOptimal [Fintype C] [Fintype G]
    [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {c : ∀ g, n g → ℝ} {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {X : ∀ g, Set (n g → ℝ)} (hX : ∀ g, IsCompact (X g) ∧ (X g).Nonempty)
    {col : ∀ g, I g → (n g → ℝ)} (hcol : ∀ g i, col g i ∈ X g)
    {pStar : ∀ g, I g → ℝ} {y : C → ℝ} {σ : G → ℝ}
    (hpStar : IsDWRMPOptimal c A a col pStar)
    (hy : IsDWRMPDualOptimal c A a col y σ)
    (hnot : ¬ IsDWHullMasterOptimal c A a X (dwAggregate col pStar)) :
    ∃ g, ∃ x ∈ Set.extremePoints ℝ (X g),
      dwReducedCostVec c A g y ⬝ᵥ x < σ g ∧ x ∉ Set.range (col g) := by
  have hgap : dwRMPObj c col pStar = a ⬝ᵥ y + ∑ g, σ g := by
    have hp_std := isPrimalOptimal_dwRMPMatrix_iff.mpr hpStar
    have hy_std := isDualOptimal_dwRMPMatrix_iff.mpr hy
    obtain ⟨y', hy', hy'_eq⟩ := exists_isDualOptimal_of_isPrimalOptimal hp_std
    have hy_eq : dwRMPRhs a ⬝ᵥ Sum.elim y σ = dwRMPRhs a ⬝ᵥ y' :=
      le_antisymm (hy'.dotProduct_le hy_std.isDualFeasible)
        (hy_std.dotProduct_le hy'.isDualFeasible)
    calc dwRMPObj c col pStar
        = dwRMPCost c col ⬝ᵥ dwUncurry pStar := (dwRMPCost_dotProduct_dwUncurry c col pStar).symm
      _ = dwRMPRhs a ⬝ᵥ y' := hy'_eq.symm
      _ = dwRMPRhs a ⬝ᵥ Sum.elim y σ := hy_eq.symm
      _ = a ⬝ᵥ y + ∑ g, σ g := dwRMPRhs_dotProduct_sumElim a y σ
  have hex_pricing : ∃ g, dwPricingVal c A X g y < σ g := by
    by_contra! hge
    exact hnot (isDWHullMasterOptimal_dwAggregate_of_pricing_ge (fun g ↦ (hX g).1) hcol
      hpStar.isDWRMPFeasible hgap hge).1
  obtain ⟨g, hg⟩ := hex_pricing
  let f : (n g → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.mk
      { toFun := fun u ↦ -(dwReducedCostVec c A g y ⬝ᵥ u)
        map_add' := fun u₁ u₂ ↦ by simp [dotProduct_add, add_comm]
        map_smul' := fun r u ↦ by simp [dotProduct_smul, smul_eq_mul] }
      (continuous_dwReducedCostVec_dotProduct (n := n) c A (g := g) y).neg
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (hX g).1.exists_isMinOn (hX g).2
      (continuous_dwReducedCostVec_dotProduct (n := n) c A (g := g) y).continuousOn
  let F : Set (n g → ℝ) := {u ∈ X g | ∀ v ∈ X g, f v ≤ f u}
  have hF_exp : IsExposed ℝ (X g) F := fun _ ↦ ⟨f, rfl⟩
  have hF_ne : F.Nonempty := ⟨x₀, hx₀_mem, fun v hv ↦ neg_le_neg (hx₀_min hv)⟩
  obtain ⟨xExt, hxExt_F⟩ := (hF_exp.isCompact (hX g).1).extremePoints_nonempty hF_ne
  have hxExt_min : ∀ v ∈ X g, dwReducedCostVec c A g y ⬝ᵥ xExt ≤
      dwReducedCostVec c A g y ⬝ᵥ v := fun v hv ↦ by
    simpa [f] using (extremePoints_subset hxExt_F).2 v hv
  have hval_eq : dwReducedCostVec c A g y ⬝ᵥ xExt = dwPricingVal c A X g y := by
    have hleast : IsLeast ((fun u ↦ dwReducedCostVec c A g y ⬝ᵥ u) '' X g)
        (dwReducedCostVec c A g y ⬝ᵥ xExt) :=
      ⟨⟨xExt, (extremePoints_subset hxExt_F).1, rfl⟩,
        by rintro _ ⟨v, hv, rfl⟩; exact hxExt_min v hv⟩
    exact hleast.csInf_eq.symm
  have hlt : dwReducedCostVec c A g y ⬝ᵥ xExt < σ g := hval_eq ▸ hg
  have hnot_range : xExt ∉ Set.range (col g) := by
    rintro ⟨i, hi⟩
    have hle := hy.le_reducedCost g i
    rw [← dwReducedCostVec_def, hi] at hle
    linarith
  exact ⟨g, xExt, hF_exp.isExtreme.extremePoints_subset_extremePoints hxExt_F, hlt, hnot_range⟩

end PricingAndLagrangian

/-! ### 3. Bertsekas–Shapley–Folkman RMP Basic-Solution Sparsity & Binary Fractionality -/

section BasicSparsity
variable {G : Type*} {I : G → Type*}

/-- Active (strictly positive weight) column indices in block `g` of an RMP weight tuple `p`. -/
noncomputable def dwActiveCols [∀ g, Fintype (I g)] (p : ∀ g, I g → ℝ) (g : G) : Finset (I g) :=
  posCoords (p g)
@[simp, grind =] lemma mem_dwActiveCols_iff [∀ g, Fintype (I g)] {p : ∀ g, I g → ℝ} {g : G}
    {i : I g} : i ∈ dwActiveCols p g ↔ 0 < p g i := mem_posCoords_iff
/-- Blocks with at least two active columns (`2 ≤ (dwActiveCols p g).card`). -/
noncomputable def dwMultiColBlocks [Fintype G] [∀ g, Fintype (I g)] (p : ∀ g, I g → ℝ) :
    Finset G :=
  @Finset.filter G (fun g ↦ 2 ≤ (dwActiveCols p g).card) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_dwMultiColBlocks_iff [Fintype G] [∀ g, Fintype (I g)]
    {p : ∀ g, I g → ℝ} {g : G} :
    g ∈ dwMultiColBlocks p ↔ 2 ≤ (dwActiveCols p g).card := by simp [dwMultiColBlocks]
/-- Blocks with a unique active column (`(dwActiveCols p g).card = 1`). -/
noncomputable def dwSingleColBlocks [Fintype G] [∀ g, Fintype (I g)] (p : ∀ g, I g → ℝ) :
    Finset G :=
  @Finset.filter G (fun g ↦ (dwActiveCols p g).card = 1) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_dwSingleColBlocks_iff [Fintype G] [∀ g, Fintype (I g)]
    {p : ∀ g, I g → ℝ} {g : G} :
    g ∈ dwSingleColBlocks p ↔ (dwActiveCols p g).card = 1 := by simp [dwSingleColBlocks]
/-- Total active columns across blocks equals `(posCoords (dwUncurry p)).card`. -/
theorem sum_card_dwActiveCols_eq_card_posCoords [Fintype G] [∀ g, Fintype (I g)]
    (p : ∀ g, I g → ℝ) :
    ∑ g, (dwActiveCols p g).card = (posCoords (dwUncurry p)).card := by
  classical
  have hL : ∑ g, (dwActiveCols p g).card = ∑ g, Fintype.card {i : I g // 0 < p g i} :=
    Finset.sum_congr rfl fun g _ ↦
      (Fintype.card_of_subtype (dwActiveCols p g) fun _ ↦ mem_dwActiveCols_iff).symm
  have hR : (posCoords (dwUncurry p)).card =
      Fintype.card {q : Σ g, I g // 0 < dwUncurry p q} :=
    (Fintype.card_of_subtype (posCoords (dwUncurry p)) fun _ ↦ mem_posCoords_iff).symm
  rw [hL, hR, ← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun ⟨g, i, hi⟩ ↦ ⟨⟨g, i⟩, hi⟩, invFun := fun ⟨⟨g, i⟩, hi⟩ ↦ ⟨g, i, hi⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
/-- Per-block active-column nonemptiness for simplex weights. -/
theorem one_le_card_dwActiveCols_of_sum_eq_one [∀ g, Fintype (I g)] {p : ∀ g, I g → ℝ}
    (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i) (g : G) :
    1 ≤ (dwActiveCols p g).card :=
  one_le_card_posCoords_of_sum_eq_one (hnn g) (hsum g)
/-- Disjointness of single-column and multi-column blocks. -/
theorem disjoint_dwSingleColBlocks_dwMultiColBlocks [Fintype G] [∀ g, Fintype (I g)]
    (p : ∀ g, I g → ℝ) : Disjoint (dwSingleColBlocks p) (dwMultiColBlocks p) :=
  Finset.disjoint_left.mpr fun g h1 h2 ↦ by
    rw [mem_dwSingleColBlocks_iff] at h1; rw [mem_dwMultiColBlocks_iff] at h2; omega
/-- Single-column and multi-column blocks partition `Finset.univ`. -/
theorem union_dwSingleColBlocks_dwMultiColBlocks [DecidableEq G] [Fintype G] [∀ g, Fintype (I g)]
    {p : ∀ g, I g → ℝ} (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i) :
    dwSingleColBlocks p ∪ dwMultiColBlocks p = Finset.univ := by
  ext g
  simp only [Finset.mem_union, mem_dwSingleColBlocks_iff, mem_dwMultiColBlocks_iff,
    Finset.mem_univ, iff_true]
  have hpos := one_le_card_dwActiveCols_of_sum_eq_one hsum hnn g; omega
/-- Cardinality sum `(dwSingleColBlocks p).card + (dwMultiColBlocks p).card = Fintype.card G`. -/
theorem card_dwSingleColBlocks_add_card_dwMultiColBlocks [Fintype G] [∀ g, Fintype (I g)]
    {p : ∀ g, I g → ℝ} (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i) :
    (dwSingleColBlocks p).card + (dwMultiColBlocks p).card = Fintype.card G := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_dwSingleColBlocks_dwMultiColBlocks p),
    union_dwSingleColBlocks_dwMultiColBlocks hsum hnn, Finset.card_univ]
/-- **Core combinatorial Bertsekas–Shapley–Folkman counting engine**:
for any simplex weights `p` satisfying `∑ g, (dwActiveCols p g).card ≤ Fintype.card G + K`,
at most `K` blocks are multi-column and at least `Fintype.card G - K` blocks are single-column. -/
theorem card_dwMultiColBlocks_le_of_sum_le [Fintype G] [∀ g, Fintype (I g)]
    {p : ∀ g, I g → ℝ} (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i)
    {K : ℕ} (hbound : ∑ g, (dwActiveCols p g).card ≤ Fintype.card G + K) :
    (dwMultiColBlocks p).card ≤ K ∧ Fintype.card G - K ≤ (dwSingleColBlocks p).card := by
  classical
  have hpart := card_dwSingleColBlocks_add_card_dwMultiColBlocks hsum hnn
  have hsplit :
      ∑ g, (dwActiveCols p g).card =
        ∑ g ∈ dwSingleColBlocks p, (dwActiveCols p g).card +
          ∑ g ∈ dwMultiColBlocks p, (dwActiveCols p g).card := by
    rw [← Finset.sum_union (disjoint_dwSingleColBlocks_dwMultiColBlocks p),
      union_dwSingleColBlocks_dwMultiColBlocks hsum hnn]
  have h1 :
      ∑ g ∈ dwSingleColBlocks p, (dwActiveCols p g).card = (dwSingleColBlocks p).card := by
    calc ∑ g ∈ dwSingleColBlocks p, (dwActiveCols p g).card
        = ∑ _g ∈ dwSingleColBlocks p, 1 :=
          Finset.sum_congr rfl fun g hg ↦ mem_dwSingleColBlocks_iff.mp hg
      _ = (dwSingleColBlocks p).card := by simp
  have h2 :
      2 * (dwMultiColBlocks p).card ≤ ∑ g ∈ dwMultiColBlocks p, (dwActiveCols p g).card := by
    calc 2 * (dwMultiColBlocks p).card
        = ∑ _g ∈ dwMultiColBlocks p, 2 := by simp [mul_comm]
      _ ≤ ∑ g ∈ dwMultiColBlocks p, (dwActiveCols p g).card :=
          Finset.sum_le_sum fun g hg ↦ mem_dwMultiColBlocks_iff.mp hg
  exact ⟨by omega, by omega⟩
/-- Exact single-column block collapse: for every `g ∈ dwSingleColBlocks p`, there is a unique
active column `i : I g` with `p g i = 1`, `∀ j ≠ i, p g j = 0`, and
`dwAggregate col p g = col g i`. -/
theorem existsUnique_eq_one_of_mem_dwSingleColBlocks {n : G → Type*} [Fintype G]
    [∀ g, Fintype (I g)] (col : ∀ g, I g → (n g → ℝ)) {p : ∀ g, I g → ℝ}
    (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i)
    {g : G} (hg : g ∈ dwSingleColBlocks p) :
    ∃! i : I g, 0 < p g i ∧ p g i = 1 ∧ (∀ j ≠ i, p g j = 0) ∧
      dwAggregate col p g = col g i := by
  have hcard : (posCoords (p g)).card = 1 := mem_dwSingleColBlocks_iff.mp hg
  obtain ⟨i, hi_pos, hi_uniq⟩ := existsUnique_pos_of_card_posCoords_eq_one hcard
  exact ⟨i, ⟨hi_pos, eq_one_of_card_posCoords_eq_one (hnn g) (hsum g) hcard hi_pos,
    fun j hji ↦ eq_zero_of_card_posCoords_eq_one (hnn g) hcard hi_pos hji,
    sum_smul_eq_of_card_posCoords_eq_one (hnn g) (hsum g) hcard hi_pos (col g)⟩,
    fun j hj ↦ hi_uniq j hj.1⟩
/-- Total active-column sparsity bound for equality-RMP basic feasible solutions. -/
theorem sum_card_dwActiveCols_le_of_isDWRMPBasicFeasible {C : Type*} {n : G → Type*}
    [Fintype C] [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)}
    {p : ∀ g, I g → ℝ} (hp : IsDWRMPBasicFeasible A a col p) :
    ∑ g, (dwActiveCols p g).card ≤ Fintype.card G + Fintype.card C := by
  rw [sum_card_dwActiveCols_eq_card_posCoords]
  simpa [Fintype.card_sum, add_comm] using hp.card_posCoords_le
/-- **Bertsekas–Shapley–Folkman Sparsity Theorem (Equality RMP)**. -/
theorem dw_rmp_basic_sparsity_of_isDWRMPBasicFeasible {C : Type*} {n : G → Type*}
    [Fintype C] [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)}
    {p : ∀ g, I g → ℝ} (hp : IsDWRMPBasicFeasible A a col p) :
    (dwMultiColBlocks p).card ≤ Fintype.card C ∧
      Fintype.card G - Fintype.card C ≤ (dwSingleColBlocks p).card :=
  card_dwMultiColBlocks_le_of_sum_le hp.isDWRMPFeasible.sum_eq_one
    hp.isDWRMPFeasible.nonneg (sum_card_dwActiveCols_le_of_isDWRMPBasicFeasible hp)
/-- Total active-column sparsity bound for extreme points of the inequality RMP. -/
theorem sum_card_dwActiveCols_le_of_mem_extremePoints_ineqRMP {C : Type*} {n : G → Type*}
    [Fintype C] [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)}
    {p : ∀ g, I g → ℝ}
    (hp : dwUncurry p ∈ Set.extremePoints ℝ {q | IsDWIneqRMPFeasible A a col (dwCurry q)}) :
    ∑ g, (dwActiveCols p g).card ≤ Fintype.card G + Fintype.card C := by
  have hset :
      {q : (Σ g, I g) → ℝ | IsDWIneqRMPFeasible A a col (dwCurry q)} =
        {q | IsMixedPrimalFeasible (dwRMPConvMatrix G I) (1 : G → ℝ) (dwRMPLinkMatrix A col) a
          q} := by
    ext q
    simpa [dwUncurry_dwCurry] using
      (isMixedPrimalFeasible_dwIneqRMP_iff (A := A) (a := a) (col := col)
        (p := dwCurry q)).symm
  rw [hset] at hp; rw [sum_card_dwActiveCols_eq_card_posCoords]
  exact card_posCoords_le_of_mem_extremePoints_mixedFeasible hp
/-- **Bertsekas–Shapley–Folkman Sparsity Theorem (Inequality RMP)**. -/
theorem dw_rmp_basic_sparsity_of_mem_extremePoints_ineqRMP {C : Type*} {n : G → Type*}
    [Fintype C] [Fintype G] [∀ g, Fintype (n g)] [∀ g, Fintype (I g)]
    {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ} {col : ∀ g, I g → (n g → ℝ)}
    {p : ∀ g, I g → ℝ}
    (hp : dwUncurry p ∈ Set.extremePoints ℝ {q | IsDWIneqRMPFeasible A a col (dwCurry q)}) :
    (dwMultiColBlocks p).card ≤ Fintype.card C ∧
      Fintype.card G - Fintype.card C ≤ (dwSingleColBlocks p).card := by
  have hfeas : IsDWIneqRMPFeasible A a col p := by simpa using hp.1
  exact card_dwMultiColBlocks_le_of_sum_le hfeas.sum_eq_one hfeas.nonneg
    (sum_card_dwActiveCols_le_of_mem_extremePoints_ineqRMP hp)
/-- Aggregated binary-coordinate vector `fun (g, j) ↦ ∑ i, p g i * colBin g i j`. -/
def dwAggregateBin {m : Type*} [∀ g, Fintype (I g)]
    (colBin : ∀ g, I g → (m → ℝ)) (p : ∀ g, I g → ℝ) : G × m → ℝ :=
  fun ⟨g, j⟩ ↦ ∑ i, p g i * colBin g i j
@[simp, grind =] lemma dwAggregateBin_apply {m : Type*} [∀ g, Fintype (I g)]
    (colBin : ∀ g, I g → (m → ℝ)) (p : ∀ g, I g → ℝ) (g : G) (j : m) :
    dwAggregateBin colBin p (g, j) = ∑ i, p g i * colBin g i j := by rfl
/-- When all column binary parts are binary and `p` consists of simplex weights,
`dwAggregateBin colBin p` lies in `[0, 1]^(G × m)`. -/
theorem isUnitIntervalVec_dwAggregateBin {m : Type*} [∀ g, Fintype (I g)]
    {colBin : ∀ g, I g → (m → ℝ)} (hbin : ∀ g i, Optimization.IsBinaryVec (colBin g i))
    {p : ∀ g, I g → ℝ} (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i) :
    Optimization.IsUnitIntervalVec (dwAggregateBin colBin p) := by
  rintro ⟨g, j⟩; rw [dwAggregateBin_apply]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn g i) ((hbin g i j).nonneg), ?_⟩
  calc ∑ i, p g i * colBin g i j
      ≤ ∑ i, p g i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hbin g i j).le_one) (hnn g i)
    _ = 1 := by simp [hsum g]
/-- On every single-column block `g ∈ dwSingleColBlocks p`, every binary coordinate of
`dwAggregateBin colBin p` is strictly binary (`0` or `1`). -/
theorem isBinary_dwAggregateBin_of_mem_dwSingleColBlocks {m : Type*} [Fintype G]
    [∀ g, Fintype (I g)] {colBin : ∀ g, I g → (m → ℝ)}
    (hbin : ∀ g i, Optimization.IsBinaryVec (colBin g i))
    {p : ∀ g, I g → ℝ} (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i)
    {g : G} (hg : g ∈ dwSingleColBlocks p) (j : m) :
    Optimization.IsBinary (dwAggregateBin colBin p (g, j)) := by
  obtain ⟨i, ⟨_, _, _, hagg⟩, _⟩ :=
    existsUnique_eq_one_of_mem_dwSingleColBlocks colBin hsum hnn hg
  have heq : dwAggregateBin colBin p (g, j) = colBin g i j := by
    simpa [dwAggregate_apply, dwAggregateBin_apply] using congrFun hagg j
  rw [heq]; exact hbin g i j
/-- **Block-Independent Binary Fractionality Bound**. -/
theorem card_fractionalCoords_dwAggregateBin_le {m : Type*} [Fintype G] [Fintype m]
    [∀ g, Fintype (I g)] {colBin : ∀ g, I g → (m → ℝ)}
    (hbin : ∀ g i, Optimization.IsBinaryVec (colBin g i))
    {p : ∀ g, I g → ℝ} (hsum : ∀ g, ∑ i, p g i = 1) (hnn : ∀ g i, 0 ≤ p g i)
    {K : ℕ} (hbound : ∑ g, (dwActiveCols p g).card ≤ Fintype.card G + K) :
    (Optimization.fractionalCoords (dwAggregateBin colBin p)).card ≤
      (dwMultiColBlocks p).card * Fintype.card m ∧
      (dwMultiColBlocks p).card * Fintype.card m ≤ K * Fintype.card m := by
  classical
  have hsub : Optimization.fractionalCoords (dwAggregateBin colBin p) ⊆
      dwMultiColBlocks p ×ˢ (Finset.univ : Finset m) := by
    rintro ⟨g, j⟩ hmem
    rw [Optimization.mem_fractionalCoords_iff] at hmem
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ j⟩
    have hg_not_single : g ∉ dwSingleColBlocks p := fun hsingle ↦
      hmem (isBinary_dwAggregateBin_of_mem_dwSingleColBlocks hbin hsum hnn hsingle j)
    have hunion : g ∈ dwSingleColBlocks p ∪ dwMultiColBlocks p := by
      rw [union_dwSingleColBlocks_dwMultiColBlocks hsum hnn]; exact Finset.mem_univ g
    exact (Finset.mem_union.mp hunion).resolve_left hg_not_single
  have hcard1 :
      (Optimization.fractionalCoords (dwAggregateBin colBin p)).card ≤
        (dwMultiColBlocks p).card * Fintype.card m := by
    calc (Optimization.fractionalCoords (dwAggregateBin colBin p)).card
        ≤ (dwMultiColBlocks p ×ˢ (Finset.univ : Finset m)).card := Finset.card_le_card hsub
      _ = (dwMultiColBlocks p).card * Fintype.card m := by
          rw [Finset.card_product, Finset.card_univ]
  exact ⟨hcard1, Nat.mul_le_mul_right (Fintype.card m)
    (card_dwMultiColBlocks_le_of_sum_le hsum hnn hbound).1⟩
/-- Equality-RMP specialization of the block-independent binary fractionality bound (`K = |C|`). -/
theorem card_fractionalCoords_dwAggregateBin_le_of_isDWRMPBasicFeasible {C m : Type*}
    {n : G → Type*} [Fintype C] [Fintype G] [Fintype m] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {colBin : ∀ g, I g → (m → ℝ)}
    (hbin : ∀ g i, Optimization.IsBinaryVec (colBin g i))
    {p : ∀ g, I g → ℝ} (hp : IsDWRMPBasicFeasible A a col p) :
    (Optimization.fractionalCoords (dwAggregateBin colBin p)).card ≤
      Fintype.card C * Fintype.card m :=
  let h := card_fractionalCoords_dwAggregateBin_le hbin hp.isDWRMPFeasible.sum_eq_one
    hp.isDWRMPFeasible.nonneg (sum_card_dwActiveCols_le_of_isDWRMPBasicFeasible hp)
  h.1.trans h.2
/-- Inequality-RMP extreme-point specialization of the block-independent binary fractionality bound
(`K = |C|`). -/
theorem card_fractionalCoords_dwAggregateBin_le_of_mem_extremePoints_ineqRMP {C m : Type*}
    {n : G → Type*} [Fintype C] [Fintype G] [Fintype m] [∀ g, Fintype (n g)]
    [∀ g, Fintype (I g)] {A : ∀ g, Matrix C (n g) ℝ} {a : C → ℝ}
    {col : ∀ g, I g → (n g → ℝ)} {colBin : ∀ g, I g → (m → ℝ)}
    (hbin : ∀ g i, Optimization.IsBinaryVec (colBin g i))
    {p : ∀ g, I g → ℝ}
    (hp : dwUncurry p ∈ Set.extremePoints ℝ {q | IsDWIneqRMPFeasible A a col (dwCurry q)}) :
    (Optimization.fractionalCoords (dwAggregateBin colBin p)).card ≤
      Fintype.card C * Fintype.card m :=
  have hfeas : IsDWIneqRMPFeasible A a col p := by simpa using hp.1
  let h := card_fractionalCoords_dwAggregateBin_le hbin hfeas.sum_eq_one hfeas.nonneg
    (sum_card_dwActiveCols_le_of_mem_extremePoints_ineqRMP hp)
  h.1.trans h.2

end BasicSparsity

/-! ### 4. Concrete `Fin 3` / `Fin 1` Sharpness & Convexification Gap Witnesses -/

section Witnesses

/-- **Sharpness witness for Bertsekas–Shapley–Folkman sparsity and convexification gap** on
`G = Fin 3`, `C = Fin 1`, `X _ = {0, 1}`, and `∑ g, z g = 1 / 2`. -/
theorem exists_dw_sharpness_witness_fin3 :
    ∃ (c : ∀ _ : Fin 3, Fin 1 → ℝ) (A : ∀ _ : Fin 3, Matrix (Fin 1) (Fin 1) ℝ)
      (a : Fin 1 → ℝ) (col : ∀ _ : Fin 3, Fin 2 → (Fin 1 → ℝ)) (p : ∀ _ : Fin 3, Fin 2 → ℝ),
      IsDWRMPBasicFeasible A a col p ∧ IsDWRMPOptimal c A a col p ∧
        (∑ g, (dwActiveCols p g).card) = Fintype.card (Fin 3) + Fintype.card (Fin 1) ∧
        (dwMultiColBlocks p).card = Fintype.card (Fin 1) ∧
        (dwSingleColBlocks p).card = Fintype.card (Fin 3) - Fintype.card (Fin 1) ∧
        (Optimization.fractionalCoords (dwAggregateBin col p)).card = 1 ∧
        (∀ x : ∀ _ : Fin 3, Fin 1 → ℝ,
          ¬ IsDWOrigFeasible A a (fun _ ↦ {v | Optimization.IsBinaryVec v}) x) := by
  let c : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ _ ↦ 1
  let A : ∀ _ : Fin 3, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let col : ∀ _ : Fin 3, Fin 2 → (Fin 1 → ℝ) := fun _ i _ ↦ if i = 0 then 0 else 1
  let p : ∀ _ : Fin 3, Fin 2 → ℝ := fun g i ↦
    if g = 0 then 1 / 2 else if i = 0 then 1 else 0
  have hp_feas : IsDWRMPFeasible A a col p := by
    rw [isDWRMPFeasible_iff]
    refine ⟨funext fun r ↦ ?_, fun g ↦ ?_, fun g i ↦ ?_⟩
    · fin_cases r
      simp only [Finset.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, p, A, col, a]
      norm_num
    · fin_cases g <;> simp [p]
    · fin_cases g <;> fin_cases i <;> norm_num [p]
  have hp_bfs : IsDWRMPBasicFeasible A a col p := by
    rw [isDWRMPBasicFeasible_iff, isBasicFeasible_iff_ker_zero]
    refine ⟨isPrimalFeasible_dwRMPMatrix_iff.mpr hp_feas, fun w hAw hw0 ↦ ?_⟩
    have hw11 : w ⟨1, 1⟩ = 0 := hw0 ⟨1, 1⟩ (by simp [p])
    have hw21 : w ⟨2, 1⟩ = 0 := hw0 ⟨2, 1⟩ (by simp [p])
    have hconv0 := congrFun hAw (.inr 0)
    have hconv1 := congrFun hAw (.inr 1)
    have hconv2 := congrFun hAw (.inr 2)
    have hlink0 := congrFun hAw (.inl 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, dwRMPMatrix_def,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, hw11, hw21,
      A, col, Pi.zero_apply] at hconv0 hconv1 hconv2 hlink0
    norm_num at hconv0 hconv1 hconv2 hlink0
    ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;> simp_all
  have hp_opt : IsDWRMPOptimal c A a col p := by
    refine ⟨hp_feas, fun p' hp' ↦ ?_⟩
    have hlink := congrFun hp'.linking_eq 0
    simp only [Finset.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
      A, col, a] at hlink
    simp only [dwRMPObj_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
      c, col, p]
    norm_num at hlink ⊢
    linarith
  have hact0 : dwActiveCols p 0 = Finset.univ := by ext i; fin_cases i <;> simp [p]
  have hact1 : dwActiveCols p 1 = {0} := by ext i; fin_cases i <;> simp [p]
  have hact2 : dwActiveCols p 2 = {0} := by ext i; fin_cases i <;> simp [p]
  have hsum_act : (∑ g, (dwActiveCols p g).card) = Fintype.card (Fin 3) + Fintype.card (Fin 1) := by
    rw [Fin.sum_univ_three, hact0, hact1, hact2]; decide
  have hmulti_eq : dwMultiColBlocks p = {0} := by ext g; fin_cases g <;> simp [hact0, hact1, hact2]
  have hsingle_eq : dwSingleColBlocks p = {1, 2} := by
    ext g; fin_cases g <;> simp [hact0, hact1, hact2]
  have hfrac_eq : Optimization.fractionalCoords (dwAggregateBin col p) = {(0, 0)} := by
    ext ⟨g, j⟩
    fin_cases g <;> fin_cases j <;>
      simp [Optimization.mem_fractionalCoords_iff, dwAggregateBin_apply,
        Optimization.isBinary_iff, Fin.sum_univ_two, p, col]
  have hno_orig :
      ∀ x : ∀ _ : Fin 3, Fin 1 → ℝ,
        ¬ IsDWOrigFeasible A a (fun _ ↦ {v | Optimization.IsBinaryVec v}) x := by
    rintro x ⟨hx_bin, hx_link⟩
    have h0 := congrFun hx_link 0
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fin.sum_univ_three, Fin.isValue, A, a] at h0
    norm_num at h0
    rcases hx_bin 0 0 with h00 | h00 <;> rcases hx_bin 1 0 with h10 | h10 <;>
      rcases hx_bin 2 0 with h20 | h20 <;> linarith
  refine ⟨c, A, a, col, p, hp_bfs, hp_opt, hsum_act, ?_, ?_, ?_, hno_orig⟩
  · rw [hmulti_eq]; decide
  · rw [hsingle_eq]; decide
  · rw [hfrac_eq]; decide
/-- **Positive pricing & optimality certificate witness on `Fin 2`**. -/
theorem exists_dw_masterOptimal_certificate_fin2 :
    ∃ (c : ∀ _ : Fin 2, Fin 1 → ℝ) (A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (a : Fin 1 → ℝ) (X : ∀ _ : Fin 2, Set (Fin 1 → ℝ))
      (col : ∀ _ : Fin 2, Fin 2 → (Fin 1 → ℝ)) (pStar : ∀ _ : Fin 2, Fin 2 → ℝ)
      (yStar : Fin 1 → ℝ) (σStar : Fin 2 → ℝ),
      (∀ g i, col g i ∈ X g) ∧ IsDWHullMasterOptimal c A a X (dwAggregate col pStar) ∧
      dwLagrangianDual c A a X yStar = dwObj c (dwAggregate col pStar) ∧
      (∀ g, σStar g ≤ dwPricingVal c A X g yStar) := by
  let c : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 1
  let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let X : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun _ ↦ {v | 0 ≤ v 0 ∧ v 0 ≤ 1}
  let col : ∀ _ : Fin 2, Fin 2 → (Fin 1 → ℝ) := fun _ i _ ↦ if i = 0 then 0 else 1
  let pStar : ∀ _ : Fin 2, Fin 2 → ℝ := fun g i ↦
    if g = 0 then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 0)
  let yStar : Fin 1 → ℝ := fun _ ↦ 1
  let σStar : Fin 2 → ℝ := fun _ ↦ 0
  have hcomp : ∀ g, IsCompact (X g) := fun g ↦ by
    have heq : X g = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1 := by
      ext v
      simp only [X, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_one,
        Set.mem_Icc, Fin.isValue]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcol : ∀ g i, col g i ∈ X g := fun g i ↦ by fin_cases i <;> simp [X, col]
  have hp_feas : IsDWRMPFeasible A a col pStar := by
    rw [isDWRMPFeasible_iff]
    refine ⟨funext fun r ↦ ?_, fun g ↦ ?_, fun g i ↦ ?_⟩
    · fin_cases r; simp [Fin.sum_univ_two, A, col, pStar, a]
    · fin_cases g <;> simp [pStar, Fin.sum_univ_two]
    · fin_cases g <;> fin_cases i <;> norm_num [pStar]
  have hgap : dwRMPObj c col pStar = a ⬝ᵥ yStar + ∑ g, σStar g := by
    simp [dwRMPObj_apply, dotProduct, Fin.sum_univ_two, c, col, pStar, a, yStar, σStar]
  have hpricing : ∀ g, σStar g ≤ dwPricingVal c A X g yStar := fun g ↦ by
    rw [dwPricingVal_apply]
    refine le_csInf ?_ ?_
    · exact ⟨0, ⟨fun _ ↦ 0, by simp [X], by simp [dwReducedCostVec_def, c, A]⟩⟩
    · rintro _ ⟨v, _, rfl⟩
      simp [σStar, dotProduct, Matrix.mulVec, c, A, yStar]
  obtain ⟨hopt, hlag⟩ :=
    isDWHullMasterOptimal_dwAggregate_of_pricing_ge hcomp hcol hp_feas hgap hpricing
  exact ⟨c, A, a, X, col, pStar, yStar, σStar, hcol, hopt, hlag, hpricing⟩

end Witnesses

end PaperLib.LinearProgramming
