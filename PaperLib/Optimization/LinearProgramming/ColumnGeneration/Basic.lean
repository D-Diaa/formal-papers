module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Matrix.Mul
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Column Generation: Master Problem, Restricted Master Duality, and Lagrangian Bounds

Foundational theory for Dantzig–Wolfe column generation on linear programs with linking capacity
constraints, per-block convexity constraints, and per-block dummy slack variables:

1. **Master LP (`MP`), Restricted Master LP (`RMP(S)`), and dual formulations**: primal objective
   (`PaperLib.Optimization.cgPrimalObj`), full and restricted primal feasibility and optimality
   (`PaperLib.Optimization.IsCGPrimalFeasible`, `PaperLib.Optimization.IsCGRMPFeasible`,
   `PaperLib.Optimization.IsCGPrimalOptimal`, `PaperLib.Optimization.IsCGRMPOptimal`), dual
   objective (`PaperLib.Optimization.cgDualObj`), column reduced costs
   (`PaperLib.Optimization.cgReducedCost`), and full and restricted dual feasibility and optimality
   (`PaperLib.Optimization.IsCGRMPDualFeasible`, `PaperLib.Optimization.IsCGDualFeasible`,
   `PaperLib.Optimization.IsCGRMPDualOptimal`, `PaperLib.Optimization.IsCGDualOptimal`).
2. **Dummy feasibility, exact duality gap, weak duality, complementary slackness, and strong LP
   duality**: dummy primal feasibility (`PaperLib.Optimization.isCGPrimalFeasible_dummy`,
   `PaperLib.Optimization.isCGRMPFeasible_dummy`, `PaperLib.Optimization.cgPrimalObj_dummy`), zero
   dual feasibility (`PaperLib.Optimization.isCGRMPDualFeasible_zero`,
   `PaperLib.Optimization.isCGDualFeasible_zero`), exact duality gap decomposition
   (`PaperLib.Optimization.cgPrimalObj_sub_cgDualObj_eq`), weak duality and complementary slackness
   (`PaperLib.Optimization.cg_rmp_weak_duality`, `PaperLib.Optimization.cg_weak_duality`,
   `PaperLib.Optimization.cg_rmp_complementary_slackness_iff`,
   `PaperLib.Optimization.cg_complementary_slackness_iff`), mutual optimality certificates, and
   unconditional strong LP duality for finite `RMP(S)` over linearly ordered fields
   (`PaperLib.Optimization.exists_isCGRMPOptimal_and_dualOptimal_of_feasible`,
   `PaperLib.Optimization.exists_isCGRMPOptimal_and_dualOptimal_of_nonneg`,
   `PaperLib.Optimization.exists_isCGPrimalOptimal_and_dualOptimal_of_feasible`).
3. **Global Master optimality, Lagrangian lower bounds, and dual-invariance stopping**: global
   `MP` primal and dual optimality from nonnegative reduced costs
   (`PaperLib.Optimization.isCGPrimalOptimal_of_rmp_eq_dual_and_reducedCost_nonneg`,
   `PaperLib.Optimization.isCGDualOptimal_of_rmp_eq_dual_and_reducedCost_nonneg`), Dantzig–Wolfe /
   Lagrangian lower bounds and monotonic updates
   (`PaperLib.Optimization.cgDualObj_add_sum_min_le_cgPrimalObj`,
   `PaperLib.Optimization.cgPrimalObj_add_sum_min_le_cgPrimalObj`,
   `PaperLib.Optimization.max_lagrangian_bound_le_cgPrimalObj`,
   `PaperLib.Optimization.isCGPrimalOptimal_of_lower_bound_eq`,
   `PaperLib.Optimization.isCGPrimalOptimal_of_lagrangian_bound_eq`), and strict dual infeasibility
   and dual change upon adjoining a negative-reduced-cost column
   (`PaperLib.Optimization.cgAdjoinCol`,
   `PaperLib.Optimization.notMem_of_isCGRMPDualFeasible_of_reducedCost_neg`,
   `PaperLib.Optimization.not_isCGRMPDualFeasible_cgAdjoinCol_of_reducedCost_neg`,
   `PaperLib.Optimization.dual_ne_of_isCGRMPDualFeasible_cgAdjoinCol`).

## Main definitions

- `PaperLib.Optimization.cgPrimalObj`, `PaperLib.Optimization.IsCGPrimalFeasible`,
  `PaperLib.Optimization.IsCGRMPFeasible`, `PaperLib.Optimization.IsCGPrimalOptimal`,
  `PaperLib.Optimization.IsCGRMPOptimal`.
- `PaperLib.Optimization.cgDualObj`, `PaperLib.Optimization.cgReducedCost`,
  `PaperLib.Optimization.IsCGRMPDualFeasible`, `PaperLib.Optimization.IsCGDualFeasible`,
  `PaperLib.Optimization.IsCGRMPDualOptimal`, `PaperLib.Optimization.IsCGDualOptimal`.
- `PaperLib.Optimization.cgAdjoinCol`.

## Main results

- `PaperLib.Optimization.isCGPrimalFeasible_dummy`, `PaperLib.Optimization.isCGRMPFeasible_dummy`,
  `PaperLib.Optimization.cgPrimalObj_dummy`, `PaperLib.Optimization.isCGRMPDualFeasible_zero`,
  `PaperLib.Optimization.isCGDualFeasible_zero`.
- `PaperLib.Optimization.cgPrimalObj_sub_cgDualObj_eq`,
  `PaperLib.Optimization.cg_rmp_weak_duality`, `PaperLib.Optimization.cg_weak_duality`,
  `PaperLib.Optimization.cg_rmp_complementary_slackness_iff`,
  `PaperLib.Optimization.cg_complementary_slackness_iff`,
  `PaperLib.Optimization.isCGRMPOptimal_of_eq_dual`,
  `PaperLib.Optimization.isCGRMPDualOptimal_of_eq_primal`,
  `PaperLib.Optimization.isCGPrimalOptimal_of_eq_dual`,
  `PaperLib.Optimization.isCGDualOptimal_of_eq_primal`.
- `PaperLib.Optimization.exists_isCGRMPDualOptimal_of_isCGRMPOptimal`,
  `PaperLib.Optimization.exists_isCGRMPOptimal_and_dualOptimal_of_feasible`,
  `PaperLib.Optimization.exists_isCGRMPOptimal_and_dualOptimal_of_nonneg`,
  `PaperLib.Optimization.exists_isCGPrimalOptimal_and_dualOptimal_of_feasible`.
- `PaperLib.Optimization.isCGPrimalOptimal_of_rmp_eq_dual_and_reducedCost_nonneg`,
  `PaperLib.Optimization.isCGDualOptimal_of_rmp_eq_dual_and_reducedCost_nonneg`,
  `PaperLib.Optimization.cgDualObj_add_sum_min_le_cgPrimalObj`,
  `PaperLib.Optimization.cgPrimalObj_add_sum_min_le_cgPrimalObj`,
  `PaperLib.Optimization.max_lagrangian_bound_le_cgPrimalObj`,
  `PaperLib.Optimization.isCGPrimalOptimal_of_lower_bound_eq`,
  `PaperLib.Optimization.isCGPrimalOptimal_of_lagrangian_bound_eq`.
- `PaperLib.Optimization.notMem_of_isCGRMPDualFeasible_of_reducedCost_neg`,
  `PaperLib.Optimization.not_isCGRMPDualFeasible_cgAdjoinCol_of_reducedCost_neg`,
  `PaperLib.Optimization.dual_ne_of_isCGRMPDualFeasible_cgAdjoinCol`.

## References

- George B. Dantzig and Philip Wolfe, *Decomposition Principle for Linear Programs*,
  Operations Research 8(1), 1960, 101–111. https://doi.org/10.1287/opre.8.1.101
- Marco E. Lübbecke and Jacques Desrosiers, *Selected Topics in Column Generation*,
  Operations Research 53(6), 2005, 1007–1023. https://doi.org/10.1287/opre.1050.0234
- Guy Desaulniers, Jacques Desrosiers, and Marius M. Solomon (eds.), *Column Generation*,
  Springer, 2005. https://doi.org/10.1007/b135457
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### 1. Master Problem, Restricted Master Problem, and Dual Variables -/

section PrimalDefs
variable {I P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)] [Semiring K]

/-- Master primal objective value `∑ p, (ρ p * μ p + ∑ v, c p v * l p v)` combining dummy penalty
allocations `μ` and column weights `l`. -/
def cgPrimalObj (ρ : P → K) (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) : K :=
  ∑ p : P, (ρ p * μ p + ∑ v : V p, c p v * l p v)

theorem cgPrimalObj_def (ρ : P → K) (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) :
    cgPrimalObj ρ c μ l = ∑ p : P, (ρ p * μ p + ∑ v : V p, c p v * l p v) := by rfl

@[simp, grind =]
theorem cgPrimalObj_apply (ρ : P → K) (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) :
    cgPrimalObj ρ c μ l = ∑ p : P, (ρ p * μ p + ∑ v : V p, c p v * l p v) := by rfl

variable [PartialOrder K]

/-- Primal feasibility for the full Master LP (`MP`): nonnegativity of dummy allocations `μ` and
column weights `l`, linking capacity bounds `∑ p, ∑ v, l p v * Y p v i ≤ κ i`, and per-block
convexity equations `μ p + ∑ v, l p v = 1`. -/
def IsCGPrimalFeasible (κ : I → K) (Y : ∀ p : P, V p → I → K) (μ : P → K)
    (l : ∀ p : P, V p → K) : Prop :=
  (∀ p, 0 ≤ μ p) ∧ (∀ p v, 0 ≤ l p v) ∧
    (∀ i, ∑ p, ∑ v, l p v * Y p v i ≤ κ i) ∧ ∀ p, μ p + ∑ v, l p v = 1

theorem isCGPrimalFeasible_def (κ : I → K) (Y : ∀ p : P, V p → I → K) (μ : P → K)
    (l : ∀ p : P, V p → K) :
    IsCGPrimalFeasible κ Y μ l =
      ((∀ p, 0 ≤ μ p) ∧ (∀ p v, 0 ≤ l p v) ∧
        (∀ i, ∑ p, ∑ v, l p v * Y p v i ≤ κ i) ∧ ∀ p, μ p + ∑ v, l p v = 1) := by rfl

section
variable {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S S' : ∀ p : P, V p → Prop} {μ μ' : P → K} {l l' : ∀ p : P, V p → K}

theorem isCGPrimalFeasible_iff :
    IsCGPrimalFeasible κ Y μ l ↔
      (∀ p, 0 ≤ μ p) ∧ (∀ p v, 0 ≤ l p v) ∧
        (∀ i, ∑ p, ∑ v, l p v * Y p v i ≤ κ i) ∧ ∀ p, μ p + ∑ v, l p v = 1 := .rfl

/-- Dummy variables of a Master-feasible allocation are nonnegative. -/
theorem IsCGPrimalFeasible.mu_nonneg (h : IsCGPrimalFeasible κ Y μ l) (p : P) : 0 ≤ μ p := h.1 p

/-- Column weights of a Master-feasible allocation are nonnegative. -/
theorem IsCGPrimalFeasible.col_nonneg (h : IsCGPrimalFeasible κ Y μ l) (p : P) (v : V p) :
    0 ≤ l p v := h.2.1 p v

/-- Linking capacity inequality for a Master-feasible allocation. -/
theorem IsCGPrimalFeasible.capacity_le (h : IsCGPrimalFeasible κ Y μ l) (i : I) :
    ∑ p, ∑ v, l p v * Y p v i ≤ κ i := h.2.2.1 i

/-- Per-block convexity equality `μ p + ∑ v, l p v = 1` for a Master-feasible allocation. -/
theorem IsCGPrimalFeasible.convexity_eq (h : IsCGPrimalFeasible κ Y μ l) (p : P) :
    μ p + ∑ v, l p v = 1 := h.2.2.2 p

/-- Every dummy variable `μ p` of a Master-feasible allocation satisfies `μ p ≤ 1`. -/
theorem IsCGPrimalFeasible.mu_le_one [IsOrderedAddMonoid K] (h : IsCGPrimalFeasible κ Y μ l)
    (p : P) : μ p ≤ 1 := by
  rw [← h.convexity_eq p]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ h.col_nonneg p v)

/-- Every column weight `l p v` of a Master-feasible allocation satisfies `l p v ≤ 1`. -/
theorem IsCGPrimalFeasible.col_le_one [IsOrderedAddMonoid K] (h : IsCGPrimalFeasible κ Y μ l)
    (p : P) (v : V p) : l p v ≤ 1 := by
  rw [← h.convexity_eq p]
  have hv : l p v ≤ ∑ v', l p v' :=
    Finset.single_le_sum (fun v' _ ↦ h.col_nonneg p v') (Finset.mem_univ v)
  exact hv.trans (le_add_of_nonneg_left (h.mu_nonneg p))

/-- Primal feasibility for the Restricted Master Problem `RMP(S)`: `(μ, l)` is feasible for the
full Master LP and vanishes outside the active column subset `S`. -/
def IsCGRMPFeasible (κ : I → K) (Y : ∀ p : P, V p → I → K) (S : ∀ p : P, V p → Prop)
    (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  IsCGPrimalFeasible κ Y μ l ∧ ∀ p v, ¬ S p v → l p v = 0

theorem isCGRMPFeasible_def (κ : I → K) (Y : ∀ p : P, V p → I → K) (S : ∀ p : P, V p → Prop)
    (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGRMPFeasible κ Y S μ l = (IsCGPrimalFeasible κ Y μ l ∧ ∀ p v, ¬ S p v → l p v = 0) := by rfl

theorem isCGRMPFeasible_iff :
    IsCGRMPFeasible κ Y S μ l ↔ IsCGPrimalFeasible κ Y μ l ∧ ∀ p v, ¬ S p v → l p v = 0 := .rfl

/-- Every `RMP(S)`-feasible allocation is feasible for the full Master LP. -/
theorem IsCGRMPFeasible.isCGPrimalFeasible (h : IsCGRMPFeasible κ Y S μ l) :
    IsCGPrimalFeasible κ Y μ l := h.1

/-- Inactive columns outside `S` carry zero weight in an `RMP(S)`-feasible allocation. -/
theorem IsCGRMPFeasible.eq_zero_of_notMem (h : IsCGRMPFeasible κ Y S μ l) {p : P} {v : V p}
    (hv : ¬ S p v) : l p v = 0 := h.2 p v hv

/-- Enlarging the active column set `S` preserves `RMP`-primal feasibility. -/
theorem IsCGRMPFeasible.mono (h : IsCGRMPFeasible κ Y S μ l) (hS : ∀ p v, S p v → S' p v) :
    IsCGRMPFeasible κ Y S' μ l :=
  ⟨h.isCGPrimalFeasible, fun _ _ hv' ↦ h.eq_zero_of_notMem fun hv ↦ hv' (hS _ _ hv)⟩

/-- When all columns are active (`S = fun _ _ ↦ True`), `RMP(S)`-feasibility coincides with full
Master LP feasibility. -/
theorem isCGRMPFeasible_true_iff :
    IsCGRMPFeasible κ Y (fun _ _ ↦ True) μ l ↔ IsCGPrimalFeasible κ Y μ l := by
  simp [isCGRMPFeasible_iff]

/-- Global primal optimality for the full Master LP (`MP`). -/
def IsCGPrimalOptimal (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  IsCGPrimalFeasible κ Y μ l ∧
    ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l'

theorem isCGPrimalOptimal_def (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGPrimalOptimal κ ρ Y c μ l =
      (IsCGPrimalFeasible κ Y μ l ∧
        ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l') := by
  rfl

theorem isCGPrimalOptimal_iff :
    IsCGPrimalOptimal κ ρ Y c μ l ↔
      IsCGPrimalFeasible κ Y μ l ∧
        ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  .rfl

/-- A Master-optimal allocation is Master-feasible. -/
theorem IsCGPrimalOptimal.isCGPrimalFeasible (h : IsCGPrimalOptimal κ ρ Y c μ l) :
    IsCGPrimalFeasible κ Y μ l := h.1

/-- A Master-optimal allocation minimizes `cgPrimalObj` over all Master-feasible allocations. -/
theorem IsCGPrimalOptimal.le_cgPrimalObj (h : IsCGPrimalOptimal κ ρ Y c μ l)
    (h' : IsCGPrimalFeasible κ Y μ' l') : cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  h.2 μ' l' h'

/-- Primal optimality for the Restricted Master Problem `RMP(S)`. -/
def IsCGRMPOptimal (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (S : ∀ p : P, V p → Prop) (μ : P → K) (l : ∀ p : P, V p → K) : Prop :=
  IsCGRMPFeasible κ Y S μ l ∧
    ∀ μ' l', IsCGRMPFeasible κ Y S μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l'

theorem isCGRMPOptimal_def (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (S : ∀ p : P, V p → Prop) (μ : P → K) (l : ∀ p : P, V p → K) :
    IsCGRMPOptimal κ ρ Y c S μ l =
      (IsCGRMPFeasible κ Y S μ l ∧
        ∀ μ' l', IsCGRMPFeasible κ Y S μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l') := by
  rfl

theorem isCGRMPOptimal_iff :
    IsCGRMPOptimal κ ρ Y c S μ l ↔
      IsCGRMPFeasible κ Y S μ l ∧
        ∀ μ' l', IsCGRMPFeasible κ Y S μ' l' → cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  .rfl

/-- An `RMP(S)`-optimal allocation is `RMP(S)`-feasible. -/
theorem IsCGRMPOptimal.isCGRMPFeasible (h : IsCGRMPOptimal κ ρ Y c S μ l) :
    IsCGRMPFeasible κ Y S μ l := h.1

/-- An `RMP(S)`-optimal allocation minimizes `cgPrimalObj` over all `RMP(S)`-feasible
allocations. -/
theorem IsCGRMPOptimal.le_cgPrimalObj (h : IsCGRMPOptimal κ ρ Y c S μ l)
    (h' : IsCGRMPFeasible κ Y S μ' l') : cgPrimalObj ρ c μ l ≤ cgPrimalObj ρ c μ' l' :=
  h.2 μ' l' h'

/-- When all columns are active (`S = fun _ _ ↦ True`), `RMP(S)`-primal optimality coincides with
full Master LP primal optimality. -/
theorem isCGRMPOptimal_true_iff :
    IsCGRMPOptimal κ ρ Y c (fun _ _ ↦ True) μ l ↔ IsCGPrimalOptimal κ ρ Y c μ l := by
  simp [isCGRMPOptimal_iff, isCGPrimalOptimal_iff, isCGRMPFeasible_true_iff]

end
end PrimalDefs

section DualObjDefs
variable {I P K : Type*} [Fintype I] [Fintype P] [Semiring K]

/-- Dual objective value `κ ⬝ᵥ w + ∑ p, α p` for linking capacity multipliers `w` and convexity
multipliers `α`. -/
def cgDualObj (κ : I → K) (w : I → K) (α : P → K) : K := κ ⬝ᵥ w + ∑ p : P, α p

theorem cgDualObj_def (κ : I → K) (w : I → K) (α : P → K) :
    cgDualObj κ w α = κ ⬝ᵥ w + ∑ p : P, α p := by rfl

@[simp, grind =]
theorem cgDualObj_apply (κ : I → K) (w : I → K) (α : P → K) :
    cgDualObj κ w α = κ ⬝ᵥ w + ∑ p : P, α p := by rfl

end DualObjDefs

section DualFeasibleDefs
variable {I P K : Type*} {V : P → Type*} [Fintype I] [Ring K]

/-- Reduced cost `c p v - (w ⬝ᵥ Y p v) - α p` of candidate column `(p, v)` with respect to dual
multipliers `(w, α)`. -/
def cgReducedCost (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K) (w : I → K) (α : P → K)
    (p : P) (v : V p) : K :=
  c p v - (w ⬝ᵥ Y p v) - α p

theorem cgReducedCost_def (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K) (w : I → K)
    (α : P → K) (p : P) (v : V p) :
    cgReducedCost Y c w α p v = c p v - (w ⬝ᵥ Y p v) - α p := by rfl

@[simp, grind =]
theorem cgReducedCost_apply (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K) (w : I → K)
    (α : P → K) (p : P) (v : V p) :
    cgReducedCost Y c w α p v = c p v - (w ⬝ᵥ Y p v) - α p := by rfl

variable [PartialOrder K]

/-- Dual feasibility for the Restricted Master Problem `RMP(S)`: nonpositivity `w i ≤ 0` of
linking capacity multipliers, dummy dual bounds `α p ≤ ρ p`, and nonnegative reduced costs on
all active columns `v` satisfying `S p v`. -/
def IsCGRMPDualFeasible (ρ : P → K) (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K)
    (S : ∀ p : P, V p → Prop) (w : I → K) (α : P → K) : Prop :=
  (∀ i, w i ≤ 0) ∧ (∀ p, α p ≤ ρ p) ∧ ∀ p v, S p v → 0 ≤ cgReducedCost Y c w α p v

theorem isCGRMPDualFeasible_def (ρ : P → K) (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K)
    (S : ∀ p : P, V p → Prop) (w : I → K) (α : P → K) :
    IsCGRMPDualFeasible ρ Y c S w α =
      ((∀ i, w i ≤ 0) ∧ (∀ p, α p ≤ ρ p) ∧
        ∀ p v, S p v → 0 ≤ cgReducedCost Y c w α p v) := by rfl

/-- Dual feasibility for the full Master LP (`MP`): `w i ≤ 0`, `α p ≤ ρ p`, and nonnegative
reduced costs across all candidate columns `(p, v)`. -/
def IsCGDualFeasible (ρ : P → K) (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K)
    (w : I → K) (α : P → K) : Prop :=
  (∀ i, w i ≤ 0) ∧ (∀ p, α p ≤ ρ p) ∧ ∀ p v, 0 ≤ cgReducedCost Y c w α p v

theorem isCGDualFeasible_def (ρ : P → K) (Y : ∀ p : P, V p → I → K) (c : ∀ p : P, V p → K)
    (w : I → K) (α : P → K) :
    IsCGDualFeasible ρ Y c w α =
      ((∀ i, w i ≤ 0) ∧ (∀ p, α p ≤ ρ p) ∧ ∀ p v, 0 ≤ cgReducedCost Y c w α p v) := by rfl

section
variable {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S S' : ∀ p : P, V p → Prop} {w : I → K} {α : P → K}

theorem isCGRMPDualFeasible_iff :
    IsCGRMPDualFeasible ρ Y c S w α ↔
      (∀ i, w i ≤ 0) ∧ (∀ p, α p ≤ ρ p) ∧
        ∀ p v, S p v → 0 ≤ cgReducedCost Y c w α p v := .rfl

/-- Linking capacity dual multipliers of an `RMP(S)`-dual feasible pair are nonpositive. -/
theorem IsCGRMPDualFeasible.w_nonpos (h : IsCGRMPDualFeasible ρ Y c S w α) (i : I) : w i ≤ 0 :=
  h.1 i

/-- Convexity dual multipliers of an `RMP(S)`-dual feasible pair are bounded above by `ρ`. -/
theorem IsCGRMPDualFeasible.alpha_le_rho (h : IsCGRMPDualFeasible ρ Y c S w α) (p : P) :
    α p ≤ ρ p := h.2.1 p

/-- Active columns in `S` have nonnegative reduced cost under an `RMP(S)`-dual feasible pair. -/
theorem IsCGRMPDualFeasible.reducedCost_nonneg (h : IsCGRMPDualFeasible ρ Y c S w α)
    {p : P} {v : V p} (hv : S p v) : 0 ≤ cgReducedCost Y c w α p v := h.2.2 p v hv

/-- Restricting the active column set `S` preserves `RMP`-dual feasibility. -/
theorem IsCGRMPDualFeasible.anti (h : IsCGRMPDualFeasible ρ Y c S' w α)
    (hS : ∀ p v, S p v → S' p v) : IsCGRMPDualFeasible ρ Y c S w α :=
  ⟨h.w_nonpos, h.alpha_le_rho, fun _ _ hv ↦ h.reducedCost_nonneg (hS _ _ hv)⟩

theorem isCGDualFeasible_iff :
    IsCGDualFeasible ρ Y c w α ↔
      (∀ i, w i ≤ 0) ∧ (∀ p, α p ≤ ρ p) ∧ ∀ p v, 0 ≤ cgReducedCost Y c w α p v := .rfl

/-- Linking capacity dual multipliers of a Master-dual feasible pair are nonpositive. -/
theorem IsCGDualFeasible.w_nonpos (h : IsCGDualFeasible ρ Y c w α) (i : I) : w i ≤ 0 := h.1 i

/-- Convexity dual multipliers of a Master-dual feasible pair satisfy `α p ≤ ρ p`. -/
theorem IsCGDualFeasible.alpha_le_rho (h : IsCGDualFeasible ρ Y c w α) (p : P) : α p ≤ ρ p :=
  h.2.1 p

/-- Every candidate column `(p, v)` has nonnegative reduced cost under a Master-dual feasible
pair. -/
theorem IsCGDualFeasible.reducedCost_nonneg (h : IsCGDualFeasible ρ Y c w α) (p : P) (v : V p) :
    0 ≤ cgReducedCost Y c w α p v := h.2.2 p v

/-- Every Master-dual feasible pair is dual feasible for `RMP(S)` for any column subset `S`. -/
theorem IsCGDualFeasible.isCGRMPDualFeasible (h : IsCGDualFeasible ρ Y c w α)
    (S : ∀ p : P, V p → Prop) : IsCGRMPDualFeasible ρ Y c S w α :=
  ⟨h.w_nonpos, h.alpha_le_rho, fun p v _ ↦ h.reducedCost_nonneg p v⟩

/-- When all columns are active (`S = fun _ _ ↦ True`), `RMP(S)`-dual feasibility coincides with
full Master LP dual feasibility. -/
theorem isCGRMPDualFeasible_true_iff :
    IsCGRMPDualFeasible ρ Y c (fun _ _ ↦ True) w α ↔ IsCGDualFeasible ρ Y c w α := by
  simp [isCGRMPDualFeasible_iff, isCGDualFeasible_iff]

end
end DualFeasibleDefs

section DualOptimalDefs
variable {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P] [Ring K] [PartialOrder K]

/-- Dual optimality for the Restricted Master Problem `RMP(S)`. -/
def IsCGRMPDualOptimal (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (S : ∀ p : P, V p → Prop) (w : I → K) (α : P → K) : Prop :=
  IsCGRMPDualFeasible ρ Y c S w α ∧
    ∀ w' α', IsCGRMPDualFeasible ρ Y c S w' α' → cgDualObj κ w' α' ≤ cgDualObj κ w α

theorem isCGRMPDualOptimal_def (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (S : ∀ p : P, V p → Prop) (w : I → K) (α : P → K) :
    IsCGRMPDualOptimal κ ρ Y c S w α =
      (IsCGRMPDualFeasible ρ Y c S w α ∧
        ∀ w' α', IsCGRMPDualFeasible ρ Y c S w' α' → cgDualObj κ w' α' ≤ cgDualObj κ w α) := by
  rfl

/-- Global dual optimality for the full Master LP (`MP`). -/
def IsCGDualOptimal (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (w : I → K) (α : P → K) : Prop :=
  IsCGDualFeasible ρ Y c w α ∧
    ∀ w' α', IsCGDualFeasible ρ Y c w' α' → cgDualObj κ w' α' ≤ cgDualObj κ w α

theorem isCGDualOptimal_def (κ : I → K) (ρ : P → K) (Y : ∀ p : P, V p → I → K)
    (c : ∀ p : P, V p → K) (w : I → K) (α : P → K) :
    IsCGDualOptimal κ ρ Y c w α =
      (IsCGDualFeasible ρ Y c w α ∧
        ∀ w' α', IsCGDualFeasible ρ Y c w' α' → cgDualObj κ w' α' ≤ cgDualObj κ w α) := by rfl

section
variable {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S : ∀ p : P, V p → Prop} {w w' : I → K} {α α' : P → K}

theorem isCGRMPDualOptimal_iff :
    IsCGRMPDualOptimal κ ρ Y c S w α ↔
      IsCGRMPDualFeasible ρ Y c S w α ∧
        ∀ w' α', IsCGRMPDualFeasible ρ Y c S w' α' → cgDualObj κ w' α' ≤ cgDualObj κ w α :=
  .rfl

/-- An `RMP(S)`-dual optimal pair is `RMP(S)`-dual feasible. -/
theorem IsCGRMPDualOptimal.isCGRMPDualFeasible (h : IsCGRMPDualOptimal κ ρ Y c S w α) :
    IsCGRMPDualFeasible ρ Y c S w α := h.1

/-- An `RMP(S)`-dual optimal pair maximizes `cgDualObj` over all `RMP(S)`-dual feasible pairs. -/
theorem IsCGRMPDualOptimal.cgDualObj_le (h : IsCGRMPDualOptimal κ ρ Y c S w α)
    (h' : IsCGRMPDualFeasible ρ Y c S w' α') : cgDualObj κ w' α' ≤ cgDualObj κ w α :=
  h.2 w' α' h'

theorem isCGDualOptimal_iff :
    IsCGDualOptimal κ ρ Y c w α ↔
      IsCGDualFeasible ρ Y c w α ∧
        ∀ w' α', IsCGDualFeasible ρ Y c w' α' → cgDualObj κ w' α' ≤ cgDualObj κ w α := .rfl

/-- A Master-dual optimal pair is Master-dual feasible. -/
theorem IsCGDualOptimal.isCGDualFeasible (h : IsCGDualOptimal κ ρ Y c w α) :
    IsCGDualFeasible ρ Y c w α := h.1

/-- A Master-dual optimal pair maximizes `cgDualObj` over all Master-dual feasible pairs. -/
theorem IsCGDualOptimal.cgDualObj_le (h : IsCGDualOptimal κ ρ Y c w α)
    (h' : IsCGDualFeasible ρ Y c w' α') : cgDualObj κ w' α' ≤ cgDualObj κ w α :=
  h.2 w' α' h'

/-- When all columns are active (`S = fun _ _ ↦ True`), `RMP(S)`-dual optimality coincides with
full Master LP dual optimality. -/
theorem isCGRMPDualOptimal_true_iff :
    IsCGRMPDualOptimal κ ρ Y c (fun _ _ ↦ True) w α ↔ IsCGDualOptimal κ ρ Y c w α := by
  simp [isCGRMPDualOptimal_iff, isCGDualOptimal_iff, isCGRMPDualFeasible_true_iff]

end
end DualOptimalDefs

/-! ### 2. Dummy Feasibility, Weak Duality, Complementary Slackness, and Strong LP Duality -/

section DummyAndZeroFeasibility

/-- The pure dummy allocation `(μ ≡ 1, l ≡ 0)` has objective value `∑ p, ρ p`. -/
theorem cgPrimalObj_dummy {P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)]
    [Semiring K] (ρ : P → K) (c : ∀ p : P, V p → K) :
    cgPrimalObj ρ c (fun _ ↦ 1) (fun _ _ ↦ 0) = ∑ p, ρ p := by simp

/-- Whenever all linking capacities `κ i` are nonnegative, the pure dummy allocation
`(μ ≡ 1, l ≡ 0)` is primal feasible for the Master LP. -/
theorem isCGPrimalFeasible_dummy {I P K : Type*} {V : P → Type*} [Fintype P]
    [∀ p, Fintype (V p)] [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {Y : ∀ p : P, V p → I → K} (hκ : ∀ i, 0 ≤ κ i) :
    IsCGPrimalFeasible κ Y (fun _ ↦ 1) (fun _ _ ↦ 0) :=
  ⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun i ↦ by simpa using hκ i, fun _ ↦ by simp⟩

/-- Whenever all linking capacities `κ i` are nonnegative, the pure dummy allocation
`(μ ≡ 1, l ≡ 0)` is primal feasible for `RMP(S)` for every active column subset `S`. -/
theorem isCGRMPFeasible_dummy {I P K : Type*} {V : P → Type*} [Fintype P]
    [∀ p, Fintype (V p)] [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {Y : ∀ p : P, V p → I → K} (S : ∀ p : P, V p → Prop) (hκ : ∀ i, 0 ≤ κ i) :
    IsCGRMPFeasible κ Y S (fun _ ↦ 1) (fun _ _ ↦ 0) :=
  ⟨isCGPrimalFeasible_dummy hκ, fun _ _ _ ↦ rfl⟩

/-- Whenever dummy penalties `ρ` and active column costs `c` on `S` are nonnegative, the zero dual
pair `(0, 0)` is dual feasible for `RMP(S)`. -/
theorem isCGRMPDualFeasible_zero {I P K : Type*} {V : P → Type*} [Fintype I] [Ring K]
    [PartialOrder K] {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} (hρ : ∀ p, 0 ≤ ρ p) (hc : ∀ p v, S p v → 0 ≤ c p v) :
    IsCGRMPDualFeasible ρ Y c S 0 0 :=
  ⟨fun _ ↦ le_rfl, hρ, fun p v hv ↦ by simpa using hc p v hv⟩

/-- Whenever dummy penalties `ρ` and all column costs `c` are nonnegative, the zero dual pair
`(0, 0)` is dual feasible for the full Master LP. -/
theorem isCGDualFeasible_zero {I P K : Type*} {V : P → Type*} [Fintype I] [Ring K]
    [PartialOrder K] {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    (hρ : ∀ p, 0 ≤ ρ p) (hc : ∀ p v, 0 ≤ c p v) :
    IsCGDualFeasible ρ Y c 0 0 :=
  ⟨fun _ ↦ le_rfl, hρ, fun p v ↦ by simpa using hc p v⟩

end DummyAndZeroFeasibility

section DualityGapAndWeakDuality
variable {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P] [∀ p, Fintype (V p)]
  [CommRing K]

/-- Exact column-generation duality gap identity: for any `(μ, l)` satisfying the per-block
convexity equations `μ p + ∑ v, l p v = 1` and any dual pair `(w, α)`, the primal–dual gap
decomposes into dummy slack, reduced-cost column slack, and linking capacity slack. -/
theorem cgPrimalObj_sub_cgDualObj_eq {κ : I → K} {ρ : P → K} (Y : ∀ p : P, V p → I → K)
    {c : ∀ p : P, V p → K} {μ : P → K} {l : ∀ p : P, V p → K}
    (hconv : ∀ p, μ p + ∑ v, l p v = 1) (w : I → K) (α : P → K) :
    cgPrimalObj ρ c μ l - cgDualObj κ w α =
      (∑ p, (ρ p - α p) * μ p) +
        (∑ p, ∑ v, cgReducedCost Y c w α p v * l p v) +
        ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) := by
  have hα : ∑ p, α p = ∑ p, (α p * μ p + ∑ v, α p * l p v) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc α p = α p * 1 := (mul_one _).symm
      _ = α p * (μ p + ∑ v, l p v) := by rw [hconv p]
      _ = α p * μ p + ∑ v, α p * l p v := by rw [mul_add, Finset.mul_sum]
  have hcap : ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) =
      -(κ ⬝ᵥ w) + ∑ p, ∑ v, (w ⬝ᵥ Y p v) * l p v := by
    have h1 : ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) =
        -(∑ i, w i * κ i) + ∑ i, ∑ p, ∑ v, w i * (l p v * Y p v i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : ∑ p, ∑ v, w i * (l p v * Y p v i) =
          w i * ∑ p, ∑ v, l p v * Y p v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hmul]
      ring
    have hkw : ∑ i, w i * κ i = κ ⬝ᵥ w :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm (w i) (κ i)
    have hswap : ∑ i, ∑ p, ∑ v, w i * (l p v * Y p v i) =
        ∑ p, ∑ v, (w ⬝ᵥ Y p v) * l p v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hkw, hswap]
  have hrc : (∑ p, (ρ p - α p) * μ p) + (∑ p, ∑ v, cgReducedCost Y c w α p v * l p v) =
      cgPrimalObj ρ c μ l - ∑ p, α p - ∑ p, ∑ v, (w ⬝ᵥ Y p v) * l p v := by
    rw [cgPrimalObj_apply, hα]
    simp only [cgReducedCost_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [cgDualObj_apply, hrc, hcap]
  ring

/-- Exact column-generation duality gap identity specialized to any `MP`-feasible `(μ, l)`. -/
theorem IsCGPrimalFeasible.cgPrimalObj_sub_cgDualObj_eq [PartialOrder K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {μ : P → K} {l : ∀ p : P, V p → K} (hP : IsCGPrimalFeasible κ Y μ l)
    (w : I → K) (α : P → K) :
    cgPrimalObj ρ c μ l - cgDualObj κ w α =
      (∑ p, (ρ p - α p) * μ p) +
        (∑ p, ∑ v, cgReducedCost Y c w α p v * l p v) +
        ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) :=
  PaperLib.Optimization.cgPrimalObj_sub_cgDualObj_eq Y hP.convexity_eq w α

variable [PartialOrder K] [IsOrderedRing K]
  {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S : ∀ p : P, V p → Prop} {μ : P → K} {l : ∀ p : P, V p → K} {w : I → K} {α : P → K}

private lemma rmp_col_term_nonneg (hP : IsCGRMPFeasible κ Y S μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α) (p : P) (v : V p) :
    0 ≤ cgReducedCost Y c w α p v * l p v := by
  classical
  by_cases hv : S p v
  · exact mul_nonneg (hD.reducedCost_nonneg hv) (hP.isCGPrimalFeasible.col_nonneg p v)
  · rw [hP.eq_zero_of_notMem hv, mul_zero]

/-- **Weak duality for the Restricted Master Problem `RMP(S)`**: every `RMP(S)`-dual feasible pair
bounds every `RMP(S)`-primal feasible allocation from below. -/
theorem cg_rmp_weak_duality (hP : IsCGRMPFeasible κ Y S μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α) :
    cgDualObj κ w α ≤ cgPrimalObj ρ c μ l := by
  rw [← sub_nonneg, hP.isCGPrimalFeasible.cgPrimalObj_sub_cgDualObj_eq w α]
  have h1 : 0 ≤ ∑ p, (ρ p - α p) * μ p :=
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg (sub_nonneg.mpr (hD.alpha_le_rho p)) (hP.isCGPrimalFeasible.mu_nonneg p)
  have h2 : 0 ≤ ∑ p, ∑ v, cgReducedCost Y c w α p v * l p v :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun v _ ↦ rmp_col_term_nonneg hP hD p v
  have h3 : 0 ≤ ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (neg_nonneg.mpr (hD.w_nonpos i))
        (sub_nonneg.mpr (hP.isCGPrimalFeasible.capacity_le i))
  exact add_nonneg (add_nonneg h1 h2) h3

/-- **Weak duality for the full Master LP (`MP`)**: every Master-dual feasible pair bounds every
Master-primal feasible allocation from below. -/
theorem cg_weak_duality (hP : IsCGPrimalFeasible κ Y μ l) (hD : IsCGDualFeasible ρ Y c w α) :
    cgDualObj κ w α ≤ cgPrimalObj ρ c μ l :=
  cg_rmp_weak_duality (isCGRMPFeasible_true_iff.mpr hP) (isCGRMPDualFeasible_true_iff.mpr hD)

/-- **Complementary slackness characterization for `RMP(S)`**: for `RMP(S)`-feasible `(μ, l)` and
`RMP(S)`-dual feasible `(w, α)`, strong duality `cgPrimalObj ρ c μ l = cgDualObj κ w α` holds if
and only if complementary slackness holds on dummy variables, active columns in `S`, and linking
capacity slacks. -/
theorem cg_rmp_complementary_slackness_iff (hP : IsCGRMPFeasible κ Y S μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α) :
    cgPrimalObj ρ c μ l = cgDualObj κ w α ↔
      (∀ p, (ρ p - α p) * μ p = 0) ∧
        (∀ p v, S p v → cgReducedCost Y c w α p v * l p v = 0) ∧
        ∀ i, w i * (κ i - ∑ p, ∑ v, l p v * Y p v i) = 0 := by
  have hd : ∀ p, 0 ≤ (ρ p - α p) * μ p := fun p ↦
    mul_nonneg (sub_nonneg.mpr (hD.alpha_le_rho p)) (hP.isCGPrimalFeasible.mu_nonneg p)
  have hc_col : ∀ p v, 0 ≤ cgReducedCost Y c w α p v * l p v := rmp_col_term_nonneg hP hD
  have hcap : ∀ i, 0 ≤ (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) := fun i ↦
    mul_nonneg (neg_nonneg.mpr (hD.w_nonpos i))
      (sub_nonneg.mpr (hP.isCGPrimalFeasible.capacity_le i))
  have hsum1 : 0 ≤ ∑ p, (ρ p - α p) * μ p := Finset.sum_nonneg fun p _ ↦ hd p
  have hsum2 : 0 ≤ ∑ p, ∑ v, cgReducedCost Y c w α p v * l p v :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun v _ ↦ hc_col p v
  have hsum3 : 0 ≤ ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) :=
    Finset.sum_nonneg fun i _ ↦ hcap i
  rw [← sub_eq_zero, hP.isCGPrimalFeasible.cgPrimalObj_sub_cgDualObj_eq w α,
    add_eq_zero_iff_of_nonneg (add_nonneg hsum1 hsum2) hsum3,
    add_eq_zero_iff_of_nonneg hsum1 hsum2,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hd p,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ Finset.sum_nonneg fun v _ ↦ hc_col p v,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hcap i]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun p ↦ h1 p (Finset.mem_univ p), fun p v _ ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun p _ ↦ h1 p, fun p _ ↦ ?_⟩, fun i _ ↦ ?_⟩⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hc_col p v').mp
      (h2 p (Finset.mem_univ p)) v (Finset.mem_univ v)
  · have hi := h3 i (Finset.mem_univ i)
    rwa [neg_mul, neg_eq_zero] at hi
  · refine (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hc_col p v).mpr fun v _ ↦ ?_
    classical
    by_cases hv : S p v
    · exact h2 p v hv
    · rw [hP.eq_zero_of_notMem hv, mul_zero]
  · rw [neg_mul, h3 i, neg_zero]

/-- **Complementary slackness characterization for the full Master LP (`MP`)**. -/
theorem cg_complementary_slackness_iff (hP : IsCGPrimalFeasible κ Y μ l)
    (hD : IsCGDualFeasible ρ Y c w α) :
    cgPrimalObj ρ c μ l = cgDualObj κ w α ↔
      (∀ p, (ρ p - α p) * μ p = 0) ∧
        (∀ p v, cgReducedCost Y c w α p v * l p v = 0) ∧
        ∀ i, w i * (κ i - ∑ p, ∑ v, l p v * Y p v i) = 0 := by
  simpa using cg_rmp_complementary_slackness_iff (S := fun _ _ ↦ True)
    (isCGRMPFeasible_true_iff.mpr hP) (isCGRMPDualFeasible_true_iff.mpr hD)

/-- Zero duality gap with any `RMP(S)`-dual feasible pair certifies `RMP(S)`-primal optimality. -/
theorem isCGRMPOptimal_of_eq_dual (hP : IsCGRMPFeasible κ Y S μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α) (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α) :
    IsCGRMPOptimal κ ρ Y c S μ l :=
  ⟨hP, fun _ _ hP' ↦ hEq.trans_le (cg_rmp_weak_duality hP' hD)⟩

/-- Zero duality gap with any `RMP(S)`-primal feasible allocation certifies `RMP(S)`-dual
optimality. -/
theorem isCGRMPDualOptimal_of_eq_primal (hP : IsCGRMPFeasible κ Y S μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α) (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α) :
    IsCGRMPDualOptimal κ ρ Y c S w α :=
  ⟨hD, fun _ _ hD' ↦ (cg_rmp_weak_duality hP hD').trans_eq hEq⟩

/-- Zero duality gap with any Master-dual feasible pair certifies Master-primal optimality. -/
theorem isCGPrimalOptimal_of_eq_dual (hP : IsCGPrimalFeasible κ Y μ l)
    (hD : IsCGDualFeasible ρ Y c w α) (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α) :
    IsCGPrimalOptimal κ ρ Y c μ l :=
  ⟨hP, fun _ _ hP' ↦ hEq.trans_le (cg_weak_duality hP' hD)⟩

/-- Zero duality gap with any Master-primal feasible allocation certifies Master-dual optimality. -/
theorem isCGDualOptimal_of_eq_primal (hP : IsCGPrimalFeasible κ Y μ l)
    (hD : IsCGDualFeasible ρ Y c w α) (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α) :
    IsCGDualOptimal κ ρ Y c w α :=
  ⟨hD, fun _ _ hD' ↦ (cg_weak_duality hP hD').trans_eq hEq⟩

end DualityGapAndWeakDuality

section StrongDualityRMP

private abbrev ColS {P : Type*} {V : P → Type*} (S : ∀ p : P, V p → Prop) : Type _ :=
  Σ p : P, {v : V p // S p v}

private abbrev rmpVar (I P : Type*) {V : P → Type*} (S : ∀ p : P, V p → Prop) : Type _ :=
  P ⊕ ColS S ⊕ I

private lemma sum_subtype_eq_sum_dite {P K : Type*} {V : P → Type*} [AddCommMonoid K] {p : P}
    [Fintype (V p)] (S : ∀ p : P, V p → Prop) [DecidablePred (S p)]
    (F : ∀ v : V p, S p v → K) :
    (∑ u : {v : V p // S p v}, F u.1 u.2) = ∑ v : V p, if hv : S p v then F v hv else 0 := by
  let f : V p → K := fun v ↦ if hv : S p v then F v hv else 0
  have hf : ∀ u : {v : V p // S p v}, F u.1 u.2 = f u.1 := fun u ↦ by simp [f, u.2]
  simp_rw [hf]
  rw [← Finset.sum_subtype (Finset.univ.filter (S p)) (fun _ ↦ by simp) f]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot ↦ by
    have hv : ¬ S p v := by simpa using hnot
    simp [f, hv]

private lemma sum_colS_eq_sum {P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)]
    [AddCommMonoid K] (S : ∀ p : P, V p → Prop) [∀ p, DecidablePred (S p)]
    (f : ∀ p : P, V p → K) (hf : ∀ p v, ¬ S p v → f p v = 0) :
    (∑ u : ColS S, f u.1 u.2.1) = ∑ p : P, ∑ v : V p, f p v := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_subtype_eq_sum_dite S (fun v _ ↦ f p v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hv
  · rfl
  · exact (hf p v hv).symm

private noncomputable def rmpMatrix {I P K : Type*} {V : P → Type*} [Zero K] [One K]
    (S : ∀ p : P, V p → Prop) (Y : ∀ p : P, V p → I → K) :
    Matrix (I ⊕ P) (rmpVar I P S) K :=
  let _ := Classical.decEq I
  let _ := Classical.decEq P
  Matrix.of fun r j ↦
    match r, j with
    | .inl _, .inl _ => 0
    | .inl i, .inr (.inl u) => Y u.1 u.2.1 i
    | .inl i, .inr (.inr i') => if i = i' then 1 else 0
    | .inr p, .inl p' => if p = p' then 1 else 0
    | .inr p, .inr (.inl u) => if p = u.1 then 1 else 0
    | .inr _, .inr (.inr _) => 0

private def rmpRhs {I : Type*} (P : Type*) {K : Type*} [One K] (κ : I → K) : I ⊕ P → K :=
  Sum.elim κ fun _ ↦ 1

private def rmpCost (I : Type*) {P K : Type*} {V : P → Type*} [Zero K]
    (S : ∀ p : P, V p → Prop) (ρ : P → K) (c : ∀ p : P, V p → K) : rmpVar I P S → K :=
  Sum.elim ρ (Sum.elim (fun u ↦ c u.1 u.2.1) 0)

private def toRMPVec {I P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)]
    [Ring K] (S : ∀ p : P, V p → Prop) (κ : I → K) (Y : ∀ p : P, V p → I → K)
    (μ : P → K) (l : ∀ p : P, V p → K) : rmpVar I P S → K :=
  Sum.elim μ (Sum.elim (fun u ↦ l u.1 u.2.1) fun i ↦ κ i - ∑ p, ∑ v, l p v * Y p v i)

private def rmpMu {I P K : Type*} {V : P → Type*} (S : ∀ p : P, V p → Prop)
    (x : rmpVar I P S → K) : P → K :=
  fun p ↦ x (.inl p)

private def rmpCol {I P K : Type*} {V : P → Type*} [Zero K] (S : ∀ p : P, V p → Prop)
    [∀ p, DecidablePred (S p)] (x : rmpVar I P S → K) : ∀ p : P, V p → K :=
  fun p v ↦ if hv : S p v then x (.inr (.inl ⟨p, v, hv⟩)) else 0

private lemma rmpRhs_dotProduct {I P K : Type*} [Fintype I] [Fintype P] [Semiring K]
    (κ : I → K) (w : I → K) (α : P → K) :
    rmpRhs P κ ⬝ᵥ Sum.elim w α = cgDualObj κ w α := by
  simp [rmpRhs, cgDualObj_apply, dotProduct, Fintype.sum_sum_type]

private lemma isDualFeasible_rmp_iff {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P]
    [CommRing K] [PartialOrder K] [IsOrderedRing K] (S : ∀ p : P, V p → Prop)
    {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {w : I → K} {α : P → K} :
    LinearProgramming.IsDualFeasible (rmpMatrix S Y) (rmpCost I S ρ c) (Sum.elim w α) ↔
      IsCGRMPDualFeasible ρ Y c S w α := by
  classical
  rw [LinearProgramming.isDualFeasible_iff, isCGRMPDualFeasible_iff, Sum.forall, Sum.forall]
  have h1 : (∀ p : P, ((rmpMatrix S Y)ᵀ *ᵥ Sum.elim w α) (.inl p) ≤
      rmpCost I S ρ c (.inl p)) ↔ ∀ p : P, α p ≤ ρ p :=
    forall_congr' fun p ↦ by
      simp [rmpMatrix, rmpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h2 : (∀ u : ColS S, ((rmpMatrix S Y)ᵀ *ᵥ Sum.elim w α) (.inr (.inl u)) ≤
      rmpCost I S ρ c (.inr (.inl u))) ↔
        ∀ p v, S p v → 0 ≤ cgReducedCost Y c w α p v := by
    rw [Sigma.forall]
    refine forall_congr' fun p ↦ ⟨fun h v hv ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
    · have hu := h ⟨v, hv⟩
      simp only [rmpMatrix, rmpCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hu
      have hwy : (∑ i : I, Y p v i * w i) = w ⬝ᵥ Y p v :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hwy] at hu
      rwa [cgReducedCost_apply, sub_sub, sub_nonneg]
    · have hv' := h v hv
      rw [cgReducedCost_apply, sub_sub, sub_nonneg] at hv'
      have hwy : (∑ i : I, Y p v i * w i) = w ⬝ᵥ Y p v :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      simpa [rmpMatrix, rmpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hwy] using hv'
  have h3 : (∀ i : I, ((rmpMatrix S Y)ᵀ *ᵥ Sum.elim w α) (.inr (.inr i)) ≤
      rmpCost I S ρ c (.inr (.inr i))) ↔ ∀ i : I, w i ≤ 0 :=
    forall_congr' fun i ↦ by
      simp [rmpMatrix, rmpCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [h1, h2, h3]
  exact ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨hc, ha, hb⟩, fun ⟨hc, ha, hb⟩ ↦ ⟨ha, hb, hc⟩⟩

section PrimalEncodingLemmas
variable {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P] [∀ p, Fintype (V p)]
  (S : ∀ p : P, V p → Prop) [∀ p, DecidablePred (S p)]

private lemma rmpMatrix_mulVec_inl [Semiring K] (Y : ∀ p : P, V p → I → K)
    (x : rmpVar I P S → K) (i : I) :
    (rmpMatrix S Y *ᵥ x) (.inl i) =
      (∑ u : ColS S, Y u.1 u.2.1 i * x (.inr (.inl u))) + x (.inr (.inr i)) := by
  classical
  simp [rmpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rmpMatrix_mulVec_inr [Semiring K] (Y : ∀ p : P, V p → I → K)
    (x : rmpVar I P S → K) (p : P) :
    (rmpMatrix S Y *ᵥ x) (.inr p) =
      x (.inl p) + ∑ u : {v : V p // S p v}, x (.inr (.inl ⟨p, u.1, u.2⟩)) := by
  classical
  simp only [rmpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  have hinner : ∀ p' : P,
      (∑ u : {v : V p' // S p' v},
        if p = p' then x (.inr (.inl ⟨p', u.1, u.2⟩)) else 0) =
      if p = p' then ∑ u : {v : V p' // S p' v}, x (.inr (.inl ⟨p', u.1, u.2⟩)) else 0 :=
    fun p' ↦ by split_ifs <;> simp
  simp_rw [hinner]
  simp

private lemma isPrimalFeasible_toRMPVec [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {Y : ∀ p : P, V p → I → K} {μ : P → K} {l : ∀ p : P, V p → K}
    (hP : IsCGRMPFeasible κ Y S μ l) :
    LinearProgramming.IsPrimalFeasible (rmpMatrix S Y) (rmpRhs P κ) (toRMPVec S κ Y μ l) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun r ↦ ?_, ?_⟩
  · cases r with
    | inl i =>
      rw [rmpMatrix_mulVec_inl]
      simp only [rmpRhs, toRMPVec, Sum.elim_inl, Sum.elim_inr]
      have hsum : (∑ u : ColS S, Y u.1 u.2.1 i * l u.1 u.2.1) =
          ∑ p, ∑ v, l p v * Y p v i := by
        have h1 := sum_colS_eq_sum S (fun p v ↦ l p v * Y p v i) fun p v hv ↦ by
          rw [hP.eq_zero_of_notMem hv, zero_mul]
        exact (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans h1
      rw [hsum, add_sub_cancel]
    | inr p =>
      rw [rmpMatrix_mulVec_inr]
      simp only [rmpRhs, toRMPVec, Sum.elim_inl, Sum.elim_inr]
      have hsub : (∑ u : {v : V p // S p v}, l p u.1) = ∑ v : V p, l p v := by
        rw [sum_subtype_eq_sum_dite S (fun v _ ↦ l p v)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hv
        · rfl
        · exact (hP.eq_zero_of_notMem hv).symm
      rw [hsub, hP.isCGPrimalFeasible.convexity_eq p]
  · rintro (p | (u | i))
    · exact hP.isCGPrimalFeasible.mu_nonneg p
    · exact hP.isCGPrimalFeasible.col_nonneg u.1 u.2.1
    · exact sub_nonneg.mpr (hP.isCGPrimalFeasible.capacity_le i)

private lemma rmpCost_dotProduct_toRMPVec [CommRing K] {κ : I → K} {ρ : P → K}
    {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K} {μ : P → K} {l : ∀ p : P, V p → K}
    (hS : ∀ p v, ¬ S p v → l p v = 0) :
    rmpCost I S ρ c ⬝ᵥ toRMPVec S κ Y μ l = cgPrimalObj ρ c μ l := by
  simp only [rmpCost, toRMPVec, cgPrimalObj_apply, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_add_distrib]
  rw [sum_colS_eq_sum S (fun p v ↦ c p v * l p v) fun p v hv ↦ by rw [hS p v hv, mul_zero]]

private lemma isCGRMPFeasible_of_isPrimalFeasible [CommRing K] [PartialOrder K]
    [IsOrderedRing K] {κ : I → K} {Y : ∀ p : P, V p → I → K} {x : rmpVar I P S → K}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix S Y) (rmpRhs P κ) x) :
    IsCGRMPFeasible κ Y S (rmpMu S x) (rmpCol S x) := by
  rw [LinearProgramming.isPrimalFeasible_iff] at hx
  rcases hx with ⟨hAx, hx0⟩
  refine ⟨⟨fun p ↦ hx0 (.inl p), fun p v ↦ ?_, fun i ↦ ?_, fun p ↦ ?_⟩,
    fun p v hv ↦ by simp [rmpCol, hv]⟩
  · simp only [rmpCol]
    split_ifs with hv
    · exact hx0 (.inr (.inl ⟨p, v, hv⟩))
    · exact le_rfl
  · have hi := congrFun hAx (.inl i)
    rw [rmpMatrix_mulVec_inl, rmpRhs, Sum.elim_inl] at hi
    have hsum : (∑ p, ∑ v, rmpCol S x p v * Y p v i) =
        ∑ u : ColS S, Y u.1 u.2.1 i * x (.inr (.inl u)) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sum_subtype_eq_sum_dite S (fun v hv ↦ Y p v i * x (.inr (.inl ⟨p, v, hv⟩)))]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [rmpCol]
      split_ifs with hv
      · exact mul_comm _ _
      · exact zero_mul _
    rw [hsum, ← hi]
    exact le_add_of_nonneg_right (hx0 (.inr (.inr i)))
  · have hp := congrFun hAx (.inr p)
    rw [rmpMatrix_mulVec_inr, rmpRhs, Sum.elim_inr] at hp
    have hsub : (∑ v : V p, rmpCol S x p v) =
        ∑ u : {v : V p // S p v}, x (.inr (.inl ⟨p, u.1, u.2⟩)) :=
      (sum_subtype_eq_sum_dite S fun v hv ↦ x (.inr (.inl ⟨p, v, hv⟩))).symm
    rw [rmpMu, hsub]
    exact hp

private lemma cgPrimalObj_rmpMu_rmpCol [CommSemiring K] (ρ : P → K) (c : ∀ p : P, V p → K)
    (x : rmpVar I P S → K) :
    cgPrimalObj ρ c (rmpMu S x) (rmpCol S x) = rmpCost I S ρ c ⬝ᵥ x := by
  simp only [cgPrimalObj_apply, rmpCost, rmpMu, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_subtype_eq_sum_dite S (fun v hv ↦ c p v * x (.inr (.inl ⟨p, v, hv⟩)))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [rmpCol]
  split_ifs
  · rfl
  · exact mul_zero _

private lemma isPrimalOptimal_toRMPVec [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {μ : P → K} {l : ∀ p : P, V p → K} (hP : IsCGRMPOptimal κ ρ Y c S μ l) :
    LinearProgramming.IsPrimalOptimal (rmpMatrix S Y) (rmpRhs P κ) (rmpCost I S ρ c)
      (toRMPVec S κ Y μ l) := by
  rw [LinearProgramming.isPrimalOptimal_iff]
  refine ⟨isPrimalFeasible_toRMPVec S hP.isCGRMPFeasible, fun x hx ↦ ?_⟩
  rw [rmpCost_dotProduct_toRMPVec S hP.isCGRMPFeasible.2, ← cgPrimalObj_rmpMu_rmpCol S ρ c x]
  exact hP.le_cgPrimalObj (isCGRMPFeasible_of_isPrimalFeasible S hx)

end PrimalEncodingLemmas

variable {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P] [∀ p, Fintype (V p)]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strong LP duality for finite `RMP(S)` (primal optimal to dual optimal)**: over any linearly
ordered field `K`, every `RMP(S)`-primal optimal allocation `(μ, l)` admits an `RMP(S)`-dual
optimal pair `(w, α)` attaining `cgPrimalObj ρ c μ l = cgDualObj κ w α`. -/
theorem exists_isCGRMPDualOptimal_of_isCGRMPOptimal
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} {μ : P → K} {l : ∀ p : P, V p → K}
    (hP : IsCGRMPOptimal κ ρ Y c S μ l) :
    ∃ w α, IsCGRMPDualOptimal κ ρ Y c S w α ∧ cgPrimalObj ρ c μ l = cgDualObj κ w α := by
  classical
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal
    (isPrimalOptimal_toRMPVec S hP)
  let w : I → K := fun i ↦ y (.inl i)
  let α : P → K := fun p ↦ y (.inr p)
  have hy_eq : y = Sum.elim w α := funext fun r ↦ by cases r <;> rfl
  rw [hy_eq, rmpRhs_dotProduct, rmpCost_dotProduct_toRMPVec S hP.isCGRMPFeasible.2] at hEq
  rw [hy_eq, isDualFeasible_rmp_iff] at hy
  exact ⟨w, α, isCGRMPDualOptimal_of_eq_primal hP.isCGRMPFeasible hy hEq.symm, hEq.symm⟩

/-- **Unconditional strong LP duality for finite `RMP(S)`**: over any linearly ordered field `K`,
whenever `RMP(S)` is both primal feasible and dual feasible, there exist an `RMP(S)`-primal optimal
allocation `(μ, l)` and an `RMP(S)`-dual optimal pair `(w, α)` with
`cgPrimalObj ρ c μ l = cgDualObj κ w α`. -/
theorem exists_isCGRMPOptimal_and_dualOptimal_of_feasible
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop}
    (hP : ∃ μ l, IsCGRMPFeasible κ Y S μ l)
    (hD : ∃ w α, IsCGRMPDualFeasible ρ Y c S w α) :
    ∃ μ l w α,
      IsCGRMPOptimal κ ρ Y c S μ l ∧
        IsCGRMPDualOptimal κ ρ Y c S w α ∧
        cgPrimalObj ρ c μ l = cgDualObj κ w α := by
  classical
  obtain ⟨μ₀, l₀, hP₀⟩ := hP
  obtain ⟨w₀, α₀, hD₀⟩ := hD
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨toRMPVec S κ Y μ₀ l₀, isPrimalFeasible_toRMPVec S hP₀⟩
      ⟨Sum.elim w₀ α₀, (isDualFeasible_rmp_iff S).mpr hD₀⟩
  let w : I → K := fun i ↦ y (.inl i)
  let α : P → K := fun p ↦ y (.inr p)
  have hy_eq : y = Sum.elim w α := funext fun r ↦ by cases r <;> rfl
  have hP_feas : IsCGRMPFeasible κ Y S (rmpMu S x) (rmpCol S x) :=
    isCGRMPFeasible_of_isPrimalFeasible S hx.isPrimalFeasible
  have hD_feas : IsCGRMPDualFeasible ρ Y c S w α := by
    have hy' := hy.isDualFeasible
    rwa [hy_eq, isDualFeasible_rmp_iff] at hy'
  have hObj : cgPrimalObj ρ c (rmpMu S x) (rmpCol S x) = cgDualObj κ w α := by
    rw [cgPrimalObj_rmpMu_rmpCol, hEq, hy_eq, rmpRhs_dotProduct]
  exact ⟨rmpMu S x, rmpCol S x, w, α,
    isCGRMPOptimal_of_eq_dual hP_feas hD_feas hObj,
    isCGRMPDualOptimal_of_eq_primal hP_feas hD_feas hObj, hObj⟩

/-- **Strong LP duality for finite `RMP(S)` under nonnegative data**: over any linearly ordered
field `K`, when capacities `κ`, dummy penalties `ρ`, and active column costs `c` on `S` are
nonnegative, `RMP(S)` attains primal and dual optima with zero duality gap. -/
theorem exists_isCGRMPOptimal_and_dualOptimal_of_nonneg
    {κ : I → K} {ρ : P → K} (Y : ∀ p : P, V p → I → K) {c : ∀ p : P, V p → K}
    {S : ∀ p : P, V p → Prop} (hκ : ∀ i, 0 ≤ κ i) (hρ : ∀ p, 0 ≤ ρ p)
    (hc : ∀ p v, S p v → 0 ≤ c p v) :
    ∃ μ l w α,
      IsCGRMPOptimal κ ρ Y c S μ l ∧
        IsCGRMPDualOptimal κ ρ Y c S w α ∧
        cgPrimalObj ρ c μ l = cgDualObj κ w α :=
  exists_isCGRMPOptimal_and_dualOptimal_of_feasible
    ⟨_, _, isCGRMPFeasible_dummy S hκ⟩
    ⟨0, 0, isCGRMPDualFeasible_zero hρ hc⟩

/-- **Unconditional strong LP duality for the finite Master LP (`MP`)**: over any linearly ordered
field `K`, whenever `MP` is both primal feasible and dual feasible, there exist a Master-primal
optimal `(μ, l)` and a Master-dual optimal `(w, α)` with
`cgPrimalObj ρ c μ l = cgDualObj κ w α`. -/
theorem exists_isCGPrimalOptimal_and_dualOptimal_of_feasible
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    (hP : ∃ μ l, IsCGPrimalFeasible κ Y μ l)
    (hD : ∃ w α, IsCGDualFeasible ρ Y c w α) :
    ∃ μ l w α,
      IsCGPrimalOptimal κ ρ Y c μ l ∧
        IsCGDualOptimal κ ρ Y c w α ∧
        cgPrimalObj ρ c μ l = cgDualObj κ w α := by
  obtain ⟨μ₀, l₀, hP₀⟩ := hP
  obtain ⟨w₀, α₀, hD₀⟩ := hD
  obtain ⟨μ, l, w, α, hP_opt, hD_opt, hEq⟩ :=
    exists_isCGRMPOptimal_and_dualOptimal_of_feasible (S := fun _ _ ↦ True)
      ⟨μ₀, l₀, isCGRMPFeasible_true_iff.mpr hP₀⟩
      ⟨w₀, α₀, isCGRMPDualFeasible_true_iff.mpr hD₀⟩
  exact ⟨μ, l, w, α, isCGRMPOptimal_true_iff.mp hP_opt,
    isCGRMPDualOptimal_true_iff.mp hD_opt, hEq⟩

end StrongDualityRMP

/-! ### 3. Global Master Optimality, Lagrangian Lower Bounds, and Dual-Invariance Stopping -/

section GlobalOptimality
variable {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P] [∀ p, Fintype (V p)]
  [CommRing K] [PartialOrder K] [IsOrderedRing K]
  {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S : ∀ p : P, V p → Prop} {μ : P → K} {l : ∀ p : P, V p → K} {w : I → K} {α : P → K}

/-- **Column-generation global primal optimality criterion**: if `(μ, l)` is `RMP(S)`-feasible,
`(w, α)` is `RMP(S)`-dual feasible with zero `RMP` duality gap
`cgPrimalObj ρ c μ l = cgDualObj κ w α`, and every candidate column `(p, v)` across the full pool
has nonnegative reduced cost `0 ≤ cgReducedCost Y c w α p v`, then `(μ, l)` is globally optimal for
the full Master LP (`MP`). -/
theorem isCGPrimalOptimal_of_rmp_eq_dual_and_reducedCost_nonneg
    (hP : IsCGRMPFeasible κ Y S μ l) (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α)
    (hrc : ∀ p v, 0 ≤ cgReducedCost Y c w α p v) :
    IsCGPrimalOptimal κ ρ Y c μ l :=
  isCGPrimalOptimal_of_eq_dual hP.isCGPrimalFeasible ⟨hD.w_nonpos, hD.alpha_le_rho, hrc⟩ hEq

/-- **Column-generation global dual optimality criterion**: if `(μ, l)` is `RMP(S)`-feasible,
`(w, α)` is `RMP(S)`-dual feasible with `cgPrimalObj ρ c μ l = cgDualObj κ w α`, and every
candidate column `(p, v)` has nonnegative reduced cost, then `(w, α)` is globally dual optimal for
the full Master LP (`MP`). -/
theorem isCGDualOptimal_of_rmp_eq_dual_and_reducedCost_nonneg
    (hP : IsCGRMPFeasible κ Y S μ l) (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α)
    (hrc : ∀ p v, 0 ≤ cgReducedCost Y c w α p v) :
    IsCGDualOptimal κ ρ Y c w α :=
  isCGDualOptimal_of_eq_primal hP.isCGPrimalFeasible ⟨hD.w_nonpos, hD.alpha_le_rho, hrc⟩ hEq

end GlobalOptimality

section LowerBoundOptimality
variable {I P K : Type*} {V : P → Type*} [Fintype P] [∀ p, Fintype (V p)]
  [Semiring K] [PartialOrder K]

/-- Any Master-feasible allocation `(μ, l)` whose objective matches a valid universal `MP` lower
bound `LB` is globally optimal for the full Master LP (`MP`). -/
theorem isCGPrimalOptimal_of_lower_bound_eq
    {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
    {μ : P → K} {l : ∀ p : P, V p → K} {LB : K}
    (hP : IsCGPrimalFeasible κ Y μ l)
    (hLB : ∀ μ' l', IsCGPrimalFeasible κ Y μ' l' → LB ≤ cgPrimalObj ρ c μ' l')
    (hEq : LB = cgPrimalObj ρ c μ l) :
    IsCGPrimalOptimal κ ρ Y c μ l :=
  ⟨hP, fun μ' l' hP' ↦ hEq ▸ hLB μ' l' hP'⟩

end LowerBoundOptimality

section LagrangianBounds
variable {I P K : Type*} {V : P → Type*} [Fintype I] [Fintype P] [∀ p, Fintype (V p)]
  [CommRing K] [LinearOrder K] [IsOrderedRing K]
  {κ : I → K} {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S : ∀ p : P, V p → Prop} {w : I → K} {α z : P → K}

/-- **Lagrangian / Dantzig–Wolfe lower bound**: if `(w, α)` is `RMP(S)`-dual feasible and `z p`
lower-bounds the reduced costs of all candidate columns in block `p`, then
`cgDualObj κ w α + ∑ p, min 0 (z p)` lower-bounds `cgPrimalObj ρ c μ l` for every Master-feasible
allocation `(μ, l)`. -/
theorem cgDualObj_add_sum_min_le_cgPrimalObj
    {μ : P → K} {l : ∀ p : P, V p → K}
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hz : ∀ p v, z p ≤ cgReducedCost Y c w α p v)
    (hP : IsCGPrimalFeasible κ Y μ l) :
    cgDualObj κ w α + ∑ p, min 0 (z p) ≤ cgPrimalObj ρ c μ l := by
  have hblock : ∀ p : P, min 0 (z p) ≤
      (ρ p - α p) * μ p + ∑ v, cgReducedCost Y c w α p v * l p v := fun p ↦ by
    have hmu : min 0 (z p) * μ p ≤ (ρ p - α p) * μ p :=
      mul_le_mul_of_nonneg_right
        ((min_le_left 0 (z p)).trans (sub_nonneg.mpr (hD.alpha_le_rho p)))
        (hP.mu_nonneg p)
    have hcol : ∑ v, min 0 (z p) * l p v ≤ ∑ v, cgReducedCost Y c w α p v * l p v :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
        ((min_le_right 0 (z p)).trans (hz p v)) (hP.col_nonneg p v)
    calc min 0 (z p)
        = min 0 (z p) * 1 := (mul_one _).symm
      _ = min 0 (z p) * (μ p + ∑ v, l p v) := by rw [hP.convexity_eq p]
      _ = min 0 (z p) * μ p + ∑ v, min 0 (z p) * l p v := by rw [mul_add, Finset.mul_sum]
      _ ≤ (ρ p - α p) * μ p + ∑ v, cgReducedCost Y c w α p v * l p v := add_le_add hmu hcol
  have hsum : ∑ p, min 0 (z p) ≤
      (∑ p, (ρ p - α p) * μ p) + ∑ p, ∑ v, cgReducedCost Y c w α p v * l p v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ hblock p
  have hcap : 0 ≤ ∑ i, (-w i) * (κ i - ∑ p, ∑ v, l p v * Y p v i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (neg_nonneg.mpr (hD.w_nonpos i)) (sub_nonneg.mpr (hP.capacity_le i))
  rw [add_comm, ← le_sub_iff_add_le, hP.cgPrimalObj_sub_cgDualObj_eq (ρ := ρ) (c := c) w α]
  exact le_add_of_le_of_nonneg hsum hcap

/-- **Lagrangian lower bound from an `RMP(S)`-optimal primal value**: when
`cgPrimalObj ρ c μstar lstar = cgDualObj κ w α`, `cgPrimalObj ρ c μstar lstar + ∑ p, min 0 (z p)`
lower-bounds every Master-feasible objective value `cgPrimalObj ρ c μ l`. -/
theorem cgPrimalObj_add_sum_min_le_cgPrimalObj
    {μstar μ : P → K} {lstar l : ∀ p : P, V p → K}
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hEq : cgPrimalObj ρ c μstar lstar = cgDualObj κ w α)
    (hz : ∀ p v, z p ≤ cgReducedCost Y c w α p v)
    (hP : IsCGPrimalFeasible κ Y μ l) :
    cgPrimalObj ρ c μstar lstar + ∑ p, min 0 (z p) ≤ cgPrimalObj ρ c μ l := by
  rw [hEq]
  exact cgDualObj_add_sum_min_le_cgPrimalObj hD hz hP

/-- **Monotonic Lagrangian lower-bound update**: updating an existing valid lower bound `LB` via
`max LB (cgDualObj κ w α + ∑ p, min 0 (z p))` preserves validity on every Master-feasible
allocation `(μ, l)`. -/
theorem max_lagrangian_bound_le_cgPrimalObj
    {LB : K} {μ : P → K} {l : ∀ p : P, V p → K}
    (hLB : LB ≤ cgPrimalObj ρ c μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hz : ∀ p v, z p ≤ cgReducedCost Y c w α p v)
    (hP : IsCGPrimalFeasible κ Y μ l) :
    max LB (cgDualObj κ w α + ∑ p, min 0 (z p)) ≤ cgPrimalObj ρ c μ l :=
  max_le hLB (cgDualObj_add_sum_min_le_cgPrimalObj hD hz hP)

/-- When the Lagrangian lower bound `cgPrimalObj ρ c μ l + ∑ p, min 0 (z p)` matches the `RMP(S)`
objective `cgPrimalObj ρ c μ l`, `(μ, l)` is globally optimal for the full Master LP (`MP`). -/
theorem isCGPrimalOptimal_of_lagrangian_bound_eq
    {μ : P → K} {l : ∀ p : P, V p → K}
    (hP : IsCGRMPFeasible κ Y S μ l)
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hEq : cgPrimalObj ρ c μ l = cgDualObj κ w α)
    (hz : ∀ p v, z p ≤ cgReducedCost Y c w α p v)
    (hβ : cgPrimalObj ρ c μ l + ∑ p, min 0 (z p) = cgPrimalObj ρ c μ l) :
    IsCGPrimalOptimal κ ρ Y c μ l :=
  isCGPrimalOptimal_of_lower_bound_eq hP.isCGPrimalFeasible
    (fun _ _ hP' ↦ cgPrimalObj_add_sum_min_le_cgPrimalObj hD hEq hz hP') hβ

end LagrangianBounds

section StoppingAndAdjoin
variable {I P K : Type*} {V : P → Type*}

/-- Active column predicate obtained by adjoining a single candidate column `(p₀, v₀)` to `S`. -/
def cgAdjoinCol (S : ∀ p : P, V p → Prop) (p₀ : P) (v₀ : V p₀) : ∀ p : P, V p → Prop :=
  fun p v ↦ S p v ∨ ∃ h : p = p₀, h ▸ v = v₀

theorem cgAdjoinCol_def (S : ∀ p : P, V p → Prop) (p₀ : P) (v₀ : V p₀) (p : P) (v : V p) :
    cgAdjoinCol S p₀ v₀ p v = (S p v ∨ ∃ h : p = p₀, h ▸ v = v₀) := by rfl

theorem cgAdjoinCol_iff {S : ∀ p : P, V p → Prop} {p₀ : P} {v₀ : V p₀} {p : P} {v : V p} :
    cgAdjoinCol S p₀ v₀ p v ↔ S p v ∨ ∃ h : p = p₀, h ▸ v = v₀ := .rfl

/-- The newly adjoined column `(p₀, v₀)` belongs to `cgAdjoinCol S p₀ v₀`. -/
theorem cgAdjoinCol_self (S : ∀ p : P, V p → Prop) (p₀ : P) (v₀ : V p₀) :
    cgAdjoinCol S p₀ v₀ p₀ v₀ :=
  Or.inr ⟨rfl, rfl⟩

/-- Adjoining `(p₀, v₀)` preserves all previously active columns in `S`. -/
theorem subset_cgAdjoinCol (S : ∀ p : P, V p → Prop) (p₀ : P) (v₀ : V p₀) {p : P} {v : V p}
    (h : S p v) : cgAdjoinCol S p₀ v₀ p v :=
  Or.inl h

/-- Any `RMP(S)`-feasible allocation remains feasible after adjoining `(p₀, v₀)`. -/
theorem IsCGRMPFeasible.cgAdjoinCol [Fintype P] [∀ p, Fintype (V p)] [Semiring K] [PartialOrder K]
    {κ : I → K} {Y : ∀ p : P, V p → I → K} {S : ∀ p : P, V p → Prop}
    {μ : P → K} {l : ∀ p : P, V p → K} (h : IsCGRMPFeasible κ Y S μ l)
    (p₀ : P) (v₀ : V p₀) :
    IsCGRMPFeasible κ Y (PaperLib.Optimization.cgAdjoinCol S p₀ v₀) μ l :=
  h.mono fun _ _ ↦ Or.inl

variable [Fintype I] [Ring K] [PartialOrder K]
  {ρ : P → K} {Y : ∀ p : P, V p → I → K} {c : ∀ p : P, V p → K}
  {S : ∀ p : P, V p → Prop} {w w' : I → K} {α α' : P → K} {p₀ : P} {v₀ : V p₀}

/-- **Fresh-column guarantee**: any column `(p₀, v₀)` with strictly negative reduced cost under an
`RMP(S)`-dual feasible pair `(w, α)` cannot already belong to `S`. -/
theorem notMem_of_isCGRMPDualFeasible_of_reducedCost_neg
    (hD : IsCGRMPDualFeasible ρ Y c S w α)
    (hneg : cgReducedCost Y c w α p₀ v₀ < 0) :
    ¬ S p₀ v₀ :=
  fun hv ↦ not_lt_of_ge (hD.reducedCost_nonneg hv) hneg

/-- **Strict dual infeasibility upon column insertion**: if `(p₀, v₀)` has strictly negative
reduced cost under `(w, α)`, then `(w, α)` is infeasible for the dual of
`RMP(cgAdjoinCol S p₀ v₀)`. -/
theorem not_isCGRMPDualFeasible_cgAdjoinCol_of_reducedCost_neg
    (hneg : cgReducedCost Y c w α p₀ v₀ < 0) :
    ¬ IsCGRMPDualFeasible ρ Y c (cgAdjoinCol S p₀ v₀) w α :=
  fun hD ↦ not_lt_of_ge (hD.reducedCost_nonneg (cgAdjoinCol_self S p₀ v₀)) hneg

/-- **Dual-invariance stopping criterion**: after adjoining a column `(p₀, v₀)` of strictly
negative reduced cost under `(w, α)`, every dual-feasible (and in particular every dual-optimal)
pair `(w', α')` of the enlarged restricted master problem satisfies `(w', α') ≠ (w, α)`. -/
theorem dual_ne_of_isCGRMPDualFeasible_cgAdjoinCol
    (hneg : cgReducedCost Y c w α p₀ v₀ < 0)
    (hD' : IsCGRMPDualFeasible ρ Y c (cgAdjoinCol S p₀ v₀) w' α') :
    (w', α') ≠ (w, α) := by
  rintro hEq
  rw [Prod.mk.injEq] at hEq
  exact not_isCGRMPDualFeasible_cgAdjoinCol_of_reducedCost_neg hneg (hEq.1 ▸ hEq.2 ▸ hD')

end StoppingAndAdjoin

/-! ### 4. Nontrivial `Fin 2` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `IsCGRMPOptimal` and `IsCGRMPDualOptimal` with strong duality
on a coupled two-block column-generation problem over `ℝ`. -/
private theorem exists_cgRMP_strongDuality_fin2 :
    ∃ (κ ρ : Fin 2 → ℝ) (Y : Fin 2 → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (S : Fin 2 → Fin 2 → Prop) (μ : Fin 2 → ℝ) (l : Fin 2 → Fin 2 → ℝ)
      (w α : Fin 2 → ℝ),
      IsCGRMPOptimal κ ρ Y c S μ l ∧
        IsCGRMPDualOptimal κ ρ Y c S w α ∧
        cgPrimalObj ρ c μ l = cgDualObj κ w α := by
  let Y : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ v i ↦ if v = i then 1 else 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ v ↦ if v = 0 then 1 else 2
  let S : Fin 2 → Fin 2 → Prop := fun _ v ↦ v = 0
  obtain ⟨μ, l, w, α, hP, hD, hEq⟩ :=
    exists_isCGRMPOptimal_and_dualOptimal_of_nonneg (κ := fun _ ↦ (1 : ℝ))
      (ρ := fun _ ↦ (10 : ℝ)) Y (c := c) (S := S)
      (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num)
      (fun _ v _ ↦ by dsimp [c]; split_ifs <;> norm_num)
  exact ⟨fun _ ↦ 1, fun _ ↦ 10, Y, c, S, μ, l, w, α, hP, hD, hEq⟩

/-- Negative `Fin 2` witness for `IsCGPrimalFeasible` (violating per-block convexity). -/
private theorem exists_not_isCGPrimalFeasible_fin2 :
    ∃ (μ : Fin 2 → ℝ) (l : Fin 2 → Fin 2 → ℝ),
      ¬ IsCGPrimalFeasible (I := Fin 2) (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (1 : ℝ)) μ l :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun h ↦ by have h0 := h.convexity_eq 0; norm_num at h0⟩

/-- Negative `Fin 2` witness for `IsCGDualFeasible` (positive capacity multiplier violates
`w i ≤ 0`). -/
private theorem exists_not_isCGDualFeasible_fin2 :
    ∃ w α : Fin 2 → ℝ,
      ¬ IsCGDualFeasible (V := fun _ ↦ Fin 2) (fun _ ↦ (10 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
        (fun _ _ ↦ (1 : ℝ)) w α :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ by have h0 := h.w_nonpos 0; norm_num at h0⟩

end Witnesses

end PaperLib.Optimization
