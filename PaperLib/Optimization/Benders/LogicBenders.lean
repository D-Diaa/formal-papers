module

public import PaperLib.Optimization.Benders.Basic
public import Mathlib.Data.Set.Card

/-!
# Logic-Based Benders Decomposition and Finite-Domain Convergence

Reusable optimization infrastructure over `ℝ` for Hooker–Ottosson (2003) Logic-Based Benders
Decomposition (LBBD) of two-group discrete and hybrid constraint-scheduling problems:

1. **Two-group problem $\mathcal{P}$, master relaxation $\mathcal{M}$, and subproblem
   $\mathcal{S}(\bar{x})$**: joint feasibility `IsLBBDFullFeasible`, separable objective
   `lbbdFullObj`, optimal value `lbbdFullOpt`, initial epigraph master relaxation
   `IsLBBDMasterFeasible` / `lbbdMasterOpt`, and trial-restricted subproblem
   `IsLBBDSubFeasible` / `lbbdSubOpt` bridged to `PaperLib.Optimization.infimalValue`.
2. **Relaxation lower bound, subproblem upper bound, and optimality gap**: master feasibility of
   `(x, a x + b y)` under nonnegative second-stage costs, lower-bound validity of master minimizers
   and `lbbdMasterOpt`, upper-bound validity of `lbbdSubOpt`, and relative gap dominance via
   `Optimization.relativeOptimalityGap`.
3. **Logic optimality cuts, logic feasibility cuts, and cut-augmented master problems**:
   implication cuts `IsLogicOptCut` (including finite coordinate-agreement characterization),
   no-good cuts `IsLogicFeasCut`, soundness from subproblem lower bounds and subproblem
   infeasibility, cut-augmented master feasibility `IsLBBDMasterCutFeasible`, monotone lower-bound
   tightening under cut accumulation, and preservation of all jointly feasible solutions.
4. **Exact finite-domain LBBD convergence**: finite-time global convergence and non-repetition of
   non-terminal iterates for pure-optimality LBBD (`lbbd_finite_domain_convergence`) and general
   mixed feasible/infeasible LBBD (`lbbd_finite_domain_convergence_with_feasibility`), together
   with finite infeasibility-step bounds (`lbbd_infeasible_step_bound`).
5. **Concrete discrete LBBD witnesses**: explicit multi-step LBBD traces on `Fin 3` exhibiting
   strict lower-bound tightening across successive logic cuts and exact zero-gap termination.

## Main declarations

- **Two-group partition**: `IsLBBDFullFeasible`, `isLBBDFullFeasible_def`,
  `isLBBDFullFeasible_iff`, `lbbdFullSet`, `lbbdFullObj`, `lbbdFullOpt`, `IsLBBDMasterFeasible`,
  `isLBBDMasterFeasible_def`, `isLBBDMasterFeasible_iff`, `lbbdMasterSet`, `lbbdMasterOpt`,
  `IsLBBDSubFeasible`, `isLBBDSubFeasible_def`, `isLBBDSubFeasible_iff`, `lbbdSubSet`,
  `lbbdSubOpt`, `isLBBDFullFeasible_iff_master_and_sub`, `lbbdSubOpt_eq_infimalValue`.
- **Bounds & optimality gap**: `mem_lbbdMasterSet_of_mem_lbbdFullSet`,
  `bddBelow_lbbdMasterSet_of_nonneg`, `bddBelow_lbbdFullObj_of_nonneg`,
  `isMinOn_lbbdMaster_le_full_obj`, `isMinOn_lbbdMaster_le_lbbdFullOpt`,
  `lbbdMasterOpt_le_lbbdFullOpt_of_bddBelow`, `lbbdMasterOpt_le_lbbdFullOpt`,
  `lbbdFullOpt_le_sub_obj`, `lbbdFullOpt_le_lbbdSubOpt`,
  `lbbdMasterOpt_le_lbbdFullOpt_le_lbbdSubOpt`, `relativeOptimalityGap_true_le_master`,
  `lbbd_relativeOptimalityGap_bounds`, `lbbd_zero_gap_exact`.
- **Logic cuts & cut-augmented master**: `IsLogicOptCut`, `isLogicOptCut_def`,
  `isLogicOptCut_iff`, `IsLogicFeasCut`, `isLogicFeasCut_def`, `isLogicFeasCut_iff`,
  `sum_ite_eq_card_iff_eq`, `isLogicOptCut_iff_sum_ite_eq_card`,
  `isLogicOptCut_of_subproblem_lb`, `isLogicOptCut_lbbdSubOpt`,
  `isLogicFeasCut_of_subproblem_empty`, `IsLBBDMasterCutFeasible`,
  `isLBBDMasterCutFeasible_def`, `isLBBDMasterCutFeasible_iff`, `lbbdMasterCutSet`,
  `lbbdMasterCutOpt`, `lbbdMasterCutSet_antitone`, `lbbdMasterCutOpt_mono_of_bddBelow`,
  `lbbdMasterCutOpt_mono`, `lbbdMasterCutOpt_le_insert_optCut`,
  `lbbdMasterCutOpt_le_insert_feasCut`, `isLBBDMasterCutFeasible_of_mem_lbbdFullSet`,
  `isLBBDMasterCutFeasible_range_of_mem_lbbdFullSet`, `isMinOn_lbbdMasterCut_le_full_obj`,
  `lbbdMasterCutOpt_le_lbbdFullOpt_of_bddBelow`, `lbbdMasterCutOpt_le_lbbdFullOpt`.
- **Finite-domain convergence**: `lbbd_finite_domain_convergence_with_feasibility`,
  `lbbd_finite_domain_convergence`, `lbbd_infeasible_step_bound`.
- **Discrete witnesses**: `exists_fin3_lbbd_trace_strict_tightening_and_exact`,
  `exists_fin3_lbbd_feasibility_and_optimality_trace`.
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization (infimalValue infimalValue_apply csInf_le_csInf_of_relaxation
  sInf_eq_value_of_isMinOn bendersUpperBoundUpdate bendersUpperBoundUpdate_apply)

/-! ### 1. Two-group problem, master relaxation, and subproblem -/

section Partition

variable {X Y : Type*}

/-- Joint feasibility of `(x, y)` in a two-group logic-based Benders decomposition problem with
domains `Dx`, `Dy`, single-group constraints `C₁`, `C₂`, and coupling constraint `C₃`. -/
def IsLBBDFullFeasible (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (x : X) (y : Y) : Prop :=
  x ∈ Dx ∧ y ∈ Dy ∧ C₁ x ∧ C₂ y ∧ C₃ x y

lemma isLBBDFullFeasible_def (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (x : X) (y : Y) :
    IsLBBDFullFeasible Dx Dy C₁ C₂ C₃ x y =
      (x ∈ Dx ∧ y ∈ Dy ∧ C₁ x ∧ C₂ y ∧ C₃ x y) := rfl

@[simp, grind =] lemma isLBBDFullFeasible_iff {Dx : Set X} {Dy : Set Y}
    {C₁ : X → Prop} {C₂ : Y → Prop} {C₃ : X → Y → Prop} {x : X} {y : Y} :
    IsLBBDFullFeasible Dx Dy C₁ C₂ C₃ x y ↔
      x ∈ Dx ∧ y ∈ Dy ∧ C₁ x ∧ C₂ y ∧ C₃ x y := Iff.rfl

/-- Feasible set of the full two-group LBBD problem as a subset of `X × Y`. -/
def lbbdFullSet (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) : Set (X × Y) :=
  {p | IsLBBDFullFeasible Dx Dy C₁ C₂ C₃ p.1 p.2}

lemma lbbdFullSet_def (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) :
    lbbdFullSet Dx Dy C₁ C₂ C₃ = {p | IsLBBDFullFeasible Dx Dy C₁ C₂ C₃ p.1 p.2} := rfl

@[simp, grind =] lemma mem_lbbdFullSet_iff {Dx : Set X} {Dy : Set Y}
    {C₁ : X → Prop} {C₂ : Y → Prop} {C₃ : X → Y → Prop} {p : X × Y} :
    p ∈ lbbdFullSet Dx Dy C₁ C₂ C₃ ↔ IsLBBDFullFeasible Dx Dy C₁ C₂ C₃ p.1 p.2 := Iff.rfl

/-- Separable objective `a p.1 + b p.2` of the full two-group LBBD problem. -/
def lbbdFullObj (a : X → ℝ) (b : Y → ℝ) (p : X × Y) : ℝ := a p.1 + b p.2

lemma lbbdFullObj_def (a : X → ℝ) (b : Y → ℝ) (p : X × Y) :
    lbbdFullObj a b p = a p.1 + b p.2 := rfl

@[simp, grind =] lemma lbbdFullObj_apply (a : X → ℝ) (b : Y → ℝ) (p : X × Y) :
    lbbdFullObj a b p = a p.1 + b p.2 := rfl

/-- Optimal value `sInf (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃)` of the full two-group
LBBD problem. -/
noncomputable def lbbdFullOpt (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (a : X → ℝ) (b : Y → ℝ) : ℝ :=
  sInf (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃)

lemma lbbdFullOpt_def (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (a : X → ℝ) (b : Y → ℝ) :
    lbbdFullOpt Dx Dy C₁ C₂ C₃ a b =
      sInf (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃) := rfl

@[simp, grind =] lemma lbbdFullOpt_apply (Dx : Set X) (Dy : Set Y)
    (C₁ : X → Prop) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (a : X → ℝ) (b : Y → ℝ) :
    lbbdFullOpt Dx Dy C₁ C₂ C₃ a b =
      sInf (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃) := rfl

/-- Epigraph feasibility of `(x, z)` in the initial LBBD master relaxation:
`x ∈ Dx ∧ C₁ x ∧ a x ≤ z`. -/
def IsLBBDMasterFeasible (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) (x : X) (z : ℝ) : Prop :=
  x ∈ Dx ∧ C₁ x ∧ a x ≤ z

lemma isLBBDMasterFeasible_def (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) (x : X) (z : ℝ) :
    IsLBBDMasterFeasible Dx C₁ a x z = (x ∈ Dx ∧ C₁ x ∧ a x ≤ z) := rfl

@[simp, grind =] lemma isLBBDMasterFeasible_iff {Dx : Set X} {C₁ : X → Prop} {a : X → ℝ}
    {x : X} {z : ℝ} :
    IsLBBDMasterFeasible Dx C₁ a x z ↔ x ∈ Dx ∧ C₁ x ∧ a x ≤ z := Iff.rfl

/-- Feasible set of the initial LBBD master relaxation as a subset of `X × ℝ`. -/
def lbbdMasterSet (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) : Set (X × ℝ) :=
  {p | IsLBBDMasterFeasible Dx C₁ a p.1 p.2}

lemma lbbdMasterSet_def (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) :
    lbbdMasterSet Dx C₁ a = {p | IsLBBDMasterFeasible Dx C₁ a p.1 p.2} := rfl

@[simp, grind =] lemma mem_lbbdMasterSet_iff {Dx : Set X} {C₁ : X → Prop} {a : X → ℝ}
    {p : X × ℝ} :
    p ∈ lbbdMasterSet Dx C₁ a ↔ IsLBBDMasterFeasible Dx C₁ a p.1 p.2 := Iff.rfl

/-- Optimal value `sInf (Prod.snd '' lbbdMasterSet Dx C₁ a)` of the initial LBBD master
relaxation. -/
noncomputable def lbbdMasterOpt (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) : ℝ :=
  sInf (Prod.snd '' lbbdMasterSet Dx C₁ a)

lemma lbbdMasterOpt_def (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) :
    lbbdMasterOpt Dx C₁ a = sInf (Prod.snd '' lbbdMasterSet Dx C₁ a) := rfl

@[simp, grind =] lemma lbbdMasterOpt_apply (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) :
    lbbdMasterOpt Dx C₁ a = sInf (Prod.snd '' lbbdMasterSet Dx C₁ a) := rfl

/-- Feasibility of `y : Y` in the LBBD subproblem restricted to a fixed master trial `xBar : X`:
`y ∈ Dy ∧ C₂ y ∧ C₃ xBar y`. -/
def IsLBBDSubFeasible (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop)
    (xBar : X) (y : Y) : Prop :=
  y ∈ Dy ∧ C₂ y ∧ C₃ xBar y

lemma isLBBDSubFeasible_def (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop)
    (xBar : X) (y : Y) :
    IsLBBDSubFeasible Dy C₂ C₃ xBar y = (y ∈ Dy ∧ C₂ y ∧ C₃ xBar y) := rfl

@[simp, grind =] lemma isLBBDSubFeasible_iff {Dy : Set Y} {C₂ : Y → Prop} {C₃ : X → Y → Prop}
    {xBar : X} {y : Y} :
    IsLBBDSubFeasible Dy C₂ C₃ xBar y ↔ y ∈ Dy ∧ C₂ y ∧ C₃ xBar y := Iff.rfl

/-- Feasible set `{y | IsLBBDSubFeasible Dy C₂ C₃ xBar y}` of the LBBD subproblem at `xBar`. -/
def lbbdSubSet (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (xBar : X) : Set Y :=
  {y | IsLBBDSubFeasible Dy C₂ C₃ xBar y}

lemma lbbdSubSet_def (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (xBar : X) :
    lbbdSubSet Dy C₂ C₃ xBar = {y | IsLBBDSubFeasible Dy C₂ C₃ xBar y} := rfl

@[simp, grind =] lemma mem_lbbdSubSet_iff {Dy : Set Y} {C₂ : Y → Prop} {C₃ : X → Y → Prop}
    {xBar : X} {y : Y} :
    y ∈ lbbdSubSet Dy C₂ C₃ xBar ↔ IsLBBDSubFeasible Dy C₂ C₃ xBar y := Iff.rfl

/-- Optimal objective value `sInf ((fun y ↦ a xBar + b y) '' lbbdSubSet Dy C₂ C₃ xBar)` of the
LBBD subproblem at `xBar`. -/
noncomputable def lbbdSubOpt (a : X → ℝ) (b : Y → ℝ)
    (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (xBar : X) : ℝ :=
  sInf ((fun y ↦ a xBar + b y) '' lbbdSubSet Dy C₂ C₃ xBar)

lemma lbbdSubOpt_def (a : X → ℝ) (b : Y → ℝ)
    (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (xBar : X) :
    lbbdSubOpt a b Dy C₂ C₃ xBar =
      sInf ((fun y ↦ a xBar + b y) '' lbbdSubSet Dy C₂ C₃ xBar) := rfl

@[simp, grind =] lemma lbbdSubOpt_apply (a : X → ℝ) (b : Y → ℝ)
    (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (xBar : X) :
    lbbdSubOpt a b Dy C₂ C₃ xBar =
      sInf ((fun y ↦ a xBar + b y) '' lbbdSubSet Dy C₂ C₃ xBar) := rfl

/-- Joint LBBD feasibility decomposes into master-domain feasibility `x ∈ Dx ∧ C₁ x` and
subproblem feasibility `IsLBBDSubFeasible Dy C₂ C₃ x y`. -/
theorem isLBBDFullFeasible_iff_master_and_sub {Dx : Set X} {Dy : Set Y}
    {C₁ : X → Prop} {C₂ : Y → Prop} {C₃ : X → Y → Prop} {x : X} {y : Y} :
    IsLBBDFullFeasible Dx Dy C₁ C₂ C₃ x y ↔
      (x ∈ Dx ∧ C₁ x) ∧ IsLBBDSubFeasible Dy C₂ C₃ x y := by
  simp only [isLBBDFullFeasible_iff, isLBBDSubFeasible_iff]; tauto

/-- The LBBD subproblem optimal value `lbbdSubOpt` coincides with
`PaperLib.Optimization.infimalValue` evaluated on
`{p : X × Y | IsLBBDSubFeasible Dy C₂ C₃ p.1 p.2}` and `lbbdFullObj a b`. -/
theorem lbbdSubOpt_eq_infimalValue (a : X → ℝ) (b : Y → ℝ)
    (Dy : Set Y) (C₂ : Y → Prop) (C₃ : X → Y → Prop) (xBar : X) :
    lbbdSubOpt a b Dy C₂ C₃ xBar =
      infimalValue {p : X × Y | IsLBBDSubFeasible Dy C₂ C₃ p.1 p.2} (lbbdFullObj a b) xBar := by
  rw [lbbdSubOpt_apply, infimalValue_apply]; rfl

end Partition

/-! ### 2. Relaxation lower bound, subproblem upper bound, and optimality gap -/

section BoundsAndGap

section PrimalDualBounds

variable {X Y : Type*} {Dx : Set X} {Dy : Set Y}
  {C₁ : X → Prop} {C₂ : Y → Prop} {C₃ : X → Y → Prop} {a : X → ℝ} {b : Y → ℝ}

/-- When `b` is nonnegative on `{y ∈ Dy | C₂ y}`, every jointly feasible pair
`(x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃` lifts to a master-feasible pair `(x, a x + b y)`. -/
theorem mem_lbbdMasterSet_of_mem_lbbdFullSet (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    (x, a x + b y) ∈ lbbdMasterSet Dx C₁ a := by
  rcases mem_lbbdFullSet_iff.mp hxy with ⟨hx, hy, hC₁, hC₂, _⟩
  exact ⟨hx, hC₁, le_add_of_nonneg_right (hb y hy hC₂)⟩

/-- If `a` is nonnegative on `{x ∈ Dx | C₁ x}`, then the master objective values
`Prod.snd '' lbbdMasterSet Dx C₁ a` are bounded below by `0`. -/
theorem bddBelow_lbbdMasterSet_of_nonneg (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x) :
    BddBelow (Prod.snd '' lbbdMasterSet Dx C₁ a) :=
  ⟨0, by rintro _ ⟨⟨x, z⟩, ⟨hx, hC₁, haz⟩, rfl⟩; exact le_trans (ha x hx hC₁) haz⟩

/-- If `a` is nonnegative on `{x ∈ Dx | C₁ x}` and `b` is nonnegative on `{y ∈ Dy | C₂ y}`, then
the full objective values `lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃` are bounded below. -/
theorem bddBelow_lbbdFullObj_of_nonneg (C₃ : X → Y → Prop)
    (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x) (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y) :
    BddBelow (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃) :=
  ⟨0, by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hC₁, hC₂, _⟩, rfl⟩
    exact add_nonneg (ha x hx hC₁) (hb y hy hC₂)⟩

/-- If `b` is nonnegative on `{y ∈ Dy | C₂ y}` and `(xBar, zBar)` minimizes `Prod.snd` over
`lbbdMasterSet Dx C₁ a`, then `zBar ≤ a x + b y` for every `(x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃`. -/
theorem isMinOn_lbbdMaster_le_full_obj {xBar : X} {zBar : ℝ}
    (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hMin : IsMinOn Prod.snd (lbbdMasterSet Dx C₁ a) (xBar, zBar))
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    zBar ≤ a x + b y :=
  isMinOn_iff.mp hMin (x, a x + b y) (mem_lbbdMasterSet_of_mem_lbbdFullSet hb hxy)

/-- Under the hypotheses of `isMinOn_lbbdMaster_le_full_obj`, if the full feasible set is nonempty,
then `zBar ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b`. -/
theorem isMinOn_lbbdMaster_le_lbbdFullOpt {xBar : X} {zBar : ℝ}
    (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hMin : IsMinOn Prod.snd (lbbdMasterSet Dx C₁ a) (xBar, zBar))
    (hNe : (lbbdFullSet Dx Dy C₁ C₂ C₃).Nonempty) :
    zBar ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b := by
  rw [lbbdFullOpt_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact isMinOn_lbbdMaster_le_full_obj hb hMin hxy

/-- Master relaxation lower bound (`BddBelow` version): when `b` is nonnegative on
`{y ∈ Dy | C₂ y}`, the full problem is feasible, and the master objective is bounded below,
`lbbdMasterOpt Dx C₁ a ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b`. -/
theorem lbbdMasterOpt_le_lbbdFullOpt_of_bddBelow (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hNe : (lbbdFullSet Dx Dy C₁ C₂ C₃).Nonempty)
    (hBdd : BddBelow (Prod.snd '' lbbdMasterSet Dx C₁ a)) :
    lbbdMasterOpt Dx C₁ a ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b := by
  rw [lbbdMasterOpt_apply, lbbdFullOpt_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact csInf_le hBdd ⟨(x, a x + b y), mem_lbbdMasterSet_of_mem_lbbdFullSet hb hxy, rfl⟩

/-- Master relaxation lower bound (nonnegative cost version): when `a` and `b` are nonnegative on
their respective feasible domains and `(lbbdFullSet Dx Dy C₁ C₂ C₃).Nonempty`,
`lbbdMasterOpt Dx C₁ a ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b`. -/
theorem lbbdMasterOpt_le_lbbdFullOpt
    (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x) (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hNe : (lbbdFullSet Dx Dy C₁ C₂ C₃).Nonempty) :
    lbbdMasterOpt Dx C₁ a ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b :=
  lbbdMasterOpt_le_lbbdFullOpt_of_bddBelow hb hNe (bddBelow_lbbdMasterSet_of_nonneg ha)

/-- For a master-feasible `xBar` (`xBar ∈ Dx` and `C₁ xBar`), any subproblem-feasible
`y ∈ lbbdSubSet Dy C₂ C₃ xBar` yields `(xBar, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃` and hence
`lbbdFullOpt Dx Dy C₁ C₂ C₃ a b ≤ a xBar + b y` whenever the full objective is bounded below. -/
theorem lbbdFullOpt_le_sub_obj {xBar : X} {y : Y}
    (hx : xBar ∈ Dx) (hC₁ : C₁ xBar) (hy : y ∈ lbbdSubSet Dy C₂ C₃ xBar)
    (hBdd : BddBelow (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃)) :
    lbbdFullOpt Dx Dy C₁ C₂ C₃ a b ≤ a xBar + b y := by
  rcases mem_lbbdSubSet_iff.mp hy with ⟨hyD, hC₂, hC₃⟩
  rw [lbbdFullOpt_apply]
  exact csInf_le hBdd ⟨(xBar, y), ⟨hx, hyD, hC₁, hC₂, hC₃⟩, rfl⟩

/-- Subproblem upper bound: if `xBar ∈ Dx`, `C₁ xBar`, the subproblem at `xBar` is feasible, and
the full objective is bounded below, then
`lbbdFullOpt Dx Dy C₁ C₂ C₃ a b ≤ lbbdSubOpt a b Dy C₂ C₃ xBar`. -/
theorem lbbdFullOpt_le_lbbdSubOpt {xBar : X}
    (hx : xBar ∈ Dx) (hC₁ : C₁ xBar)
    (hNe : (lbbdSubSet Dy C₂ C₃ xBar).Nonempty)
    (hBdd : BddBelow (lbbdFullObj a b '' lbbdFullSet Dx Dy C₁ C₂ C₃)) :
    lbbdFullOpt Dx Dy C₁ C₂ C₃ a b ≤ lbbdSubOpt a b Dy C₂ C₃ xBar := by
  rw [lbbdSubOpt_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact lbbdFullOpt_le_sub_obj hx hC₁ hy hBdd

/-- Two-sided LBBD primal–dual bracket under nonnegative costs: if `xBar ∈ Dx`, `C₁ xBar`, and
`(lbbdSubSet Dy C₂ C₃ xBar).Nonempty`, then the full optimum is bracketed between `lbbdMasterOpt`
and `lbbdSubOpt`. -/
theorem lbbdMasterOpt_le_lbbdFullOpt_le_lbbdSubOpt {xBar : X}
    (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x) (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hx : xBar ∈ Dx) (hC₁ : C₁ xBar)
    (hNe : (lbbdSubSet Dy C₂ C₃ xBar).Nonempty) :
    lbbdMasterOpt Dx C₁ a ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b ∧
      lbbdFullOpt Dx Dy C₁ C₂ C₃ a b ≤ lbbdSubOpt a b Dy C₂ C₃ xBar := by
  rcases hNe with ⟨y₀, hy₀D, hC₂₀, hC₃₀⟩
  exact ⟨lbbdMasterOpt_le_lbbdFullOpt ha hb ⟨(xBar, y₀), hx, hy₀D, hC₁, hC₂₀, hC₃₀⟩,
    lbbdFullOpt_le_lbbdSubOpt hx hC₁ ⟨y₀, hy₀D, hC₂₀, hC₃₀⟩
      (bddBelow_lbbdFullObj_of_nonneg C₃ ha hb)⟩

end PrimalDualBounds

/-- Relative optimality gap dominance: for `0 < ζBar` and `zBar ≤ vStar`, the computable LBBD
gap `relativeOptimalityGap ζBar zBar = (ζBar - zBar) / ζBar` upper-bounds the true suboptimality
gap `relativeOptimalityGap ζBar vStar = (ζBar - vStar) / ζBar`. -/
theorem relativeOptimalityGap_true_le_master {ζBar zBar vStar : ℝ}
    (hζ : 0 < ζBar) (hz : zBar ≤ vStar) :
    relativeOptimalityGap ζBar vStar ≤ relativeOptimalityGap ζBar zBar := by
  rw [relativeOptimalityGap_apply, relativeOptimalityGap_apply]
  exact div_le_div_of_nonneg_right (by linarith) hζ.le

/-- Full LBBD relative optimality gap validity: when `0 < ζBar` and `zBar ≤ vStar ≤ ζBar`, both
the true and master-certified relative optimality gaps are nonnegative and
`relativeOptimalityGap ζBar vStar ≤ relativeOptimalityGap ζBar zBar`. -/
theorem lbbd_relativeOptimalityGap_bounds {ζBar zBar vStar : ℝ}
    (hζ : 0 < ζBar) (hz : zBar ≤ vStar) (hv : vStar ≤ ζBar) :
    0 ≤ relativeOptimalityGap ζBar vStar ∧
      0 ≤ relativeOptimalityGap ζBar zBar ∧
      relativeOptimalityGap ζBar vStar ≤ relativeOptimalityGap ζBar zBar :=
  ⟨relativeOptimalityGap_nonneg hζ hv,
    relativeOptimalityGap_nonneg hζ (le_trans hz hv),
    relativeOptimalityGap_true_le_master hζ hz⟩

/-- When `0 < ζBar`, `zBar ≤ vStar ≤ ζBar`, and `relativeOptimalityGap ζBar zBar ≤ 0`, the master
lower bound, true optimal value, and subproblem upper bound all coincide. -/
theorem lbbd_zero_gap_exact {ζBar zBar vStar : ℝ}
    (hζ : 0 < ζBar) (hz : zBar ≤ vStar) (hv : vStar ≤ ζBar)
    (hGap : relativeOptimalityGap ζBar zBar ≤ 0) :
    zBar = vStar ∧ vStar = ζBar := by
  have hGe : ζBar ≤ zBar := by linarith [(relativeOptimalityGap_le_iff hζ).mp hGap]
  exact ⟨le_antisymm hz (le_trans hv hGe), le_antisymm hv (le_trans hGe hz)⟩

end BoundsAndGap

/-! ### 3. Logic optimality cuts, logic feasibility cuts, and cut-augmented master -/

section LogicCuts

section CutDefs

variable {X : Type*}

/-- Point-specific logic optimality cut `x = xBar → ζBar ≤ z` for an LBBD master pair `(x, z)`. -/
def IsLogicOptCut (xBar : X) (ζBar : ℝ) (x : X) (z : ℝ) : Prop := x = xBar → ζBar ≤ z

lemma isLogicOptCut_def (xBar : X) (ζBar : ℝ) (x : X) (z : ℝ) :
    IsLogicOptCut xBar ζBar x z = (x = xBar → ζBar ≤ z) := rfl

@[simp, grind =] lemma isLogicOptCut_iff {xBar : X} {ζBar : ℝ} {x : X} {z : ℝ} :
    IsLogicOptCut xBar ζBar x z ↔ (x = xBar → ζBar ≤ z) := Iff.rfl

/-- Point-specific logic feasibility (no-good) cut `x ≠ xBar` excluding an infeasible trial
master assignment `xBar`. -/
def IsLogicFeasCut (xBar : X) (x : X) : Prop := x ≠ xBar

lemma isLogicFeasCut_def (xBar : X) (x : X) : IsLogicFeasCut xBar x = (x ≠ xBar) := rfl

@[simp, grind =] lemma isLogicFeasCut_iff {xBar : X} {x : X} :
    IsLogicFeasCut xBar x ↔ x ≠ xBar := Iff.rfl

/-- Coordinate-agreement counting characterization on a finite index type `ι`: the number of
coordinates `i : ι` where `x i = xBar i` equals `Fintype.card ι` if and only if `x = xBar`. -/
theorem sum_ite_eq_card_iff_eq {ι α : Type*} [Fintype ι] {x xBar : ι → α} :
    (∑ i : ι, @ite ℕ (x i = xBar i) (Classical.propDecidable _) 1 0) = Fintype.card ι ↔
      x = xBar := by
  classical
  rw [← Finset.card_filter, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  exact ⟨fun h ↦ funext fun i ↦ (Finset.mem_filter.mp (h i)).2,
    fun h i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, congrFun h i⟩⟩

/-- Equivalence between a CP coordinate-agreement implication cut
`((∑ i, if x i = xBar i then 1 else 0) = Fintype.card ι → ζBar ≤ z)` and `IsLogicOptCut`. -/
theorem isLogicOptCut_iff_sum_ite_eq_card {ι α : Type*} [Fintype ι]
    {xBar x : ι → α} {ζBar z : ℝ} :
    IsLogicOptCut xBar ζBar x z ↔
      ((∑ i : ι, @ite ℕ (x i = xBar i) (Classical.propDecidable _) 1 0) = Fintype.card ι →
        ζBar ≤ z) := by
  rw [isLogicOptCut_iff, sum_ite_eq_card_iff_eq]

/-- Cut-augmented LBBD master feasibility under a set `optCuts : Set (X × ℝ)` of logic optimality
cuts `(xBar, ζBar)` and a set `feasCuts : Set X` of logic feasibility cuts `xBar`. -/
def IsLBBDMasterCutFeasible (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) (x : X) (z : ℝ) : Prop :=
  IsLBBDMasterFeasible Dx C₁ a x z ∧
    (∀ c ∈ optCuts, IsLogicOptCut c.1 c.2 x z) ∧
    (∀ xBar ∈ feasCuts, IsLogicFeasCut xBar x)

lemma isLBBDMasterCutFeasible_def (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) (x : X) (z : ℝ) :
    IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts x z =
      (IsLBBDMasterFeasible Dx C₁ a x z ∧
        (∀ c ∈ optCuts, IsLogicOptCut c.1 c.2 x z) ∧
        (∀ xBar ∈ feasCuts, IsLogicFeasCut xBar x)) := rfl

@[simp, grind =] lemma isLBBDMasterCutFeasible_iff {Dx : Set X} {C₁ : X → Prop} {a : X → ℝ}
    {optCuts : Set (X × ℝ)} {feasCuts : Set X} {x : X} {z : ℝ} :
    IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts x z ↔
      IsLBBDMasterFeasible Dx C₁ a x z ∧
        (∀ c ∈ optCuts, IsLogicOptCut c.1 c.2 x z) ∧
        (∀ xBar ∈ feasCuts, IsLogicFeasCut xBar x) := Iff.rfl

/-- With empty optimality and feasibility cut sets, cut-augmented master feasibility reduces to
`IsLBBDMasterFeasible`. -/
lemma isLBBDMasterCutFeasible_empty {Dx : Set X} {C₁ : X → Prop} {a : X → ℝ}
    {x : X} {z : ℝ} :
    IsLBBDMasterCutFeasible Dx C₁ a ∅ ∅ x z ↔ IsLBBDMasterFeasible Dx C₁ a x z := by
  simp [isLBBDMasterCutFeasible_iff]

/-- Feasible set of the cut-augmented LBBD master problem as a subset of `X × ℝ`. -/
def lbbdMasterCutSet (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) : Set (X × ℝ) :=
  {p | IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts p.1 p.2}

lemma lbbdMasterCutSet_def (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) :
    lbbdMasterCutSet Dx C₁ a optCuts feasCuts =
      {p | IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts p.1 p.2} := rfl

@[simp, grind =] lemma mem_lbbdMasterCutSet_iff {Dx : Set X} {C₁ : X → Prop} {a : X → ℝ}
    {optCuts : Set (X × ℝ)} {feasCuts : Set X} {p : X × ℝ} :
    p ∈ lbbdMasterCutSet Dx C₁ a optCuts feasCuts ↔
      IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts p.1 p.2 := Iff.rfl

@[simp] lemma lbbdMasterCutSet_empty (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) :
    lbbdMasterCutSet Dx C₁ a ∅ ∅ = lbbdMasterSet Dx C₁ a := by ext p; simp

/-- Optimal value `sInf (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts)` of the
cut-augmented LBBD master problem. -/
noncomputable def lbbdMasterCutOpt (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) : ℝ :=
  sInf (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts)

lemma lbbdMasterCutOpt_def (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) :
    lbbdMasterCutOpt Dx C₁ a optCuts feasCuts =
      sInf (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts) := rfl

@[simp, grind =] lemma lbbdMasterCutOpt_apply (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) :
    lbbdMasterCutOpt Dx C₁ a optCuts feasCuts =
      sInf (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts) := rfl

/-- With empty optimality and feasibility cut sets, `lbbdMasterCutOpt` coincides with
`lbbdMasterOpt`. -/
lemma lbbdMasterCutOpt_empty (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ) :
    lbbdMasterCutOpt Dx C₁ a ∅ ∅ = lbbdMasterOpt Dx C₁ a := by
  rw [lbbdMasterCutOpt_apply, lbbdMasterCutSet_empty, lbbdMasterOpt_apply]

end CutDefs

section CutMonotonicity

variable {X : Type*} {Dx : Set X} {C₁ : X → Prop} {a : X → ℝ}

/-- Every cut-augmented master feasible set is contained in the initial master feasible set. -/
theorem lbbdMasterCutSet_subset_lbbdMasterSet (Dx : Set X) (C₁ : X → Prop) (a : X → ℝ)
    (optCuts : Set (X × ℝ)) (feasCuts : Set X) :
    lbbdMasterCutSet Dx C₁ a optCuts feasCuts ⊆ lbbdMasterSet Dx C₁ a := fun _ h ↦ h.1

/-- Adding optimality or feasibility cuts shrinks the cut-augmented master feasible set. -/
theorem lbbdMasterCutSet_antitone {optCuts₁ optCuts₂ : Set (X × ℝ)} {feasCuts₁ feasCuts₂ : Set X}
    (hOpt : optCuts₁ ⊆ optCuts₂) (hFeas : feasCuts₁ ⊆ feasCuts₂) :
    lbbdMasterCutSet Dx C₁ a optCuts₂ feasCuts₂ ⊆ lbbdMasterCutSet Dx C₁ a optCuts₁ feasCuts₁ :=
  fun _ ⟨hM, hO, hF⟩ ↦ ⟨hM, fun c hc ↦ hO c (hOpt hc), fun xBar hxBar ↦ hF xBar (hFeas hxBar)⟩

/-- If `a` is nonnegative on `{x ∈ Dx | C₁ x}`, then any cut-augmented master objective set is
bounded below. -/
theorem bddBelow_lbbdMasterCutSet_of_nonneg (optCuts : Set (X × ℝ)) (feasCuts : Set X)
    (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x) :
    BddBelow (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts) :=
  (bddBelow_lbbdMasterSet_of_nonneg ha).mono
    (Set.image_mono (lbbdMasterCutSet_subset_lbbdMasterSet Dx C₁ a optCuts feasCuts))

/-- Cut-monotone lower-bound tightening (`BddBelow` version): enlarging `optCuts` and `feasCuts`
monotonically raises `lbbdMasterCutOpt`, provided the tighter master problem remains feasible and
the looser master objective is bounded below. -/
theorem lbbdMasterCutOpt_mono_of_bddBelow
    {optCuts₁ optCuts₂ : Set (X × ℝ)} {feasCuts₁ feasCuts₂ : Set X}
    (hOpt : optCuts₁ ⊆ optCuts₂) (hFeas : feasCuts₁ ⊆ feasCuts₂)
    (hNe : (lbbdMasterCutSet Dx C₁ a optCuts₂ feasCuts₂).Nonempty)
    (hBdd : BddBelow (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts₁ feasCuts₁)) :
    lbbdMasterCutOpt Dx C₁ a optCuts₁ feasCuts₁ ≤ lbbdMasterCutOpt Dx C₁ a optCuts₂ feasCuts₂ := by
  rw [lbbdMasterCutOpt_apply, lbbdMasterCutOpt_apply]
  exact csInf_le_csInf_of_relaxation (lbbdMasterCutSet_antitone hOpt hFeas) hNe hBdd

/-- Cut-monotone lower-bound tightening under nonnegative first-stage costs. -/
theorem lbbdMasterCutOpt_mono {optCuts₁ optCuts₂ : Set (X × ℝ)} {feasCuts₁ feasCuts₂ : Set X}
    (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x)
    (hOpt : optCuts₁ ⊆ optCuts₂) (hFeas : feasCuts₁ ⊆ feasCuts₂)
    (hNe : (lbbdMasterCutSet Dx C₁ a optCuts₂ feasCuts₂).Nonempty) :
    lbbdMasterCutOpt Dx C₁ a optCuts₁ feasCuts₁ ≤ lbbdMasterCutOpt Dx C₁ a optCuts₂ feasCuts₂ :=
  lbbdMasterCutOpt_mono_of_bddBelow hOpt hFeas hNe
    (bddBelow_lbbdMasterCutSet_of_nonneg optCuts₁ feasCuts₁ ha)

/-- Inserting a single logic optimality cut `(xBar, ζBar)` monotonically raises
`lbbdMasterCutOpt`. -/
theorem lbbdMasterCutOpt_le_insert_optCut {optCuts : Set (X × ℝ)} {feasCuts : Set X}
    (xBar : X) (ζBar : ℝ)
    (hNe : (lbbdMasterCutSet Dx C₁ a (insert (xBar, ζBar) optCuts) feasCuts).Nonempty)
    (hBdd : BddBelow (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts)) :
    lbbdMasterCutOpt Dx C₁ a optCuts feasCuts ≤
      lbbdMasterCutOpt Dx C₁ a (insert (xBar, ζBar) optCuts) feasCuts :=
  lbbdMasterCutOpt_mono_of_bddBelow (Set.subset_insert _ _) Set.Subset.rfl hNe hBdd

/-- Inserting a single logic feasibility cut `xBar` monotonically raises `lbbdMasterCutOpt`. -/
theorem lbbdMasterCutOpt_le_insert_feasCut {optCuts : Set (X × ℝ)} {feasCuts : Set X} (xBar : X)
    (hNe : (lbbdMasterCutSet Dx C₁ a optCuts (insert xBar feasCuts)).Nonempty)
    (hBdd : BddBelow (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts)) :
    lbbdMasterCutOpt Dx C₁ a optCuts feasCuts ≤
      lbbdMasterCutOpt Dx C₁ a optCuts (insert xBar feasCuts) :=
  lbbdMasterCutOpt_mono_of_bddBelow Set.Subset.rfl (Set.subset_insert _ _) hNe hBdd

end CutMonotonicity

section CutSoundness

variable {X Y : Type*} {Dx : Set X} {Dy : Set Y}
  {C₁ : X → Prop} {C₂ : Y → Prop} {C₃ : X → Y → Prop} {a : X → ℝ} {b : Y → ℝ}

/-- Soundness of a logic optimality cut: if `ζBar` is a valid lower bound on `a xBar + b y` across
all subproblem-feasible `y ∈ lbbdSubSet Dy C₂ C₃ xBar`, then every jointly feasible pair
`(x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃` satisfies `IsLogicOptCut xBar ζBar x (a x + b y)`. -/
theorem isLogicOptCut_of_subproblem_lb {xBar : X} {ζBar : ℝ}
    (hSubLB : ∀ y ∈ lbbdSubSet Dy C₂ C₃ xBar, ζBar ≤ a xBar + b y)
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    IsLogicOptCut xBar ζBar x (a x + b y) := by
  rw [isLogicOptCut_iff]; rintro rfl
  rcases mem_lbbdFullSet_iff.mp hxy with ⟨_, hy, _, hC₂, hC₃⟩
  exact hSubLB y ⟨hy, hC₂, hC₃⟩

/-- When the subproblem objective at `xBar` is bounded below, the exact subproblem optimum
`lbbdSubOpt a b Dy C₂ C₃ xBar` generates a sound logic optimality cut on all jointly feasible
solutions. -/
theorem isLogicOptCut_lbbdSubOpt {xBar : X}
    (hBdd : BddBelow ((fun y ↦ a xBar + b y) '' lbbdSubSet Dy C₂ C₃ xBar))
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    IsLogicOptCut xBar (lbbdSubOpt a b Dy C₂ C₃ xBar) x (a x + b y) :=
  isLogicOptCut_of_subproblem_lb
    (fun y hy ↦ by rw [lbbdSubOpt_apply]; exact csInf_le hBdd ⟨y, hy, rfl⟩) hxy

/-- Soundness of a logic feasibility cut: if the subproblem at `xBar` is infeasible
(`lbbdSubSet Dy C₂ C₃ xBar = ∅`), then every jointly feasible pair
`(x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃` satisfies `IsLogicFeasCut xBar x`. -/
theorem isLogicFeasCut_of_subproblem_empty {xBar : X} (hEmpty : lbbdSubSet Dy C₂ C₃ xBar = ∅)
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    IsLogicFeasCut xBar x := by
  rw [isLogicFeasCut_iff]; rintro rfl
  rcases mem_lbbdFullSet_iff.mp hxy with ⟨_, hy, _, hC₂, hC₃⟩
  have hMem : y ∈ lbbdSubSet Dy C₂ C₃ x := ⟨hy, hC₂, hC₃⟩
  rw [hEmpty] at hMem; exact hMem

/-- Preservation of joint feasibility under sound logic cuts: if `b` is nonnegative on
`{y ∈ Dy | C₂ y}`, every `(xBar, ζBar) ∈ optCuts` underestimates the `xBar`-subproblem objective,
and every `xBar ∈ feasCuts` has an empty subproblem, then every jointly feasible pair
`(x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃` satisfies
`IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts x (a x + b y)`. -/
theorem isLBBDMasterCutFeasible_of_mem_lbbdFullSet {optCuts : Set (X × ℝ)} {feasCuts : Set X}
    (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hOptSound : ∀ c ∈ optCuts, ∀ y ∈ lbbdSubSet Dy C₂ C₃ c.1, c.2 ≤ a c.1 + b y)
    (hFeasSound : ∀ xBar ∈ feasCuts, lbbdSubSet Dy C₂ C₃ xBar = ∅)
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    IsLBBDMasterCutFeasible Dx C₁ a optCuts feasCuts x (a x + b y) :=
  ⟨mem_lbbdMasterSet_of_mem_lbbdFullSet hb hxy,
    fun c hc ↦ isLogicOptCut_of_subproblem_lb (hOptSound c hc) hxy,
    fun xBar hxBar ↦ isLogicFeasCut_of_subproblem_empty (hFeasSound xBar hxBar) hxy⟩

/-- Indexed-family specialization of `isLBBDMasterCutFeasible_of_mem_lbbdFullSet` for families
`optFamily : ι → X × ℝ` and `feasFamily : κ → X`. -/
theorem isLBBDMasterCutFeasible_range_of_mem_lbbdFullSet {ι κ : Type*}
    {optFamily : ι → X × ℝ} {feasFamily : κ → X}
    (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hOptSound : ∀ i, ∀ y ∈ lbbdSubSet Dy C₂ C₃ (optFamily i).1,
      (optFamily i).2 ≤ a (optFamily i).1 + b y)
    (hFeasSound : ∀ j, lbbdSubSet Dy C₂ C₃ (feasFamily j) = ∅)
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    IsLBBDMasterCutFeasible Dx C₁ a (Set.range optFamily) (Set.range feasFamily)
      x (a x + b y) :=
  isLBBDMasterCutFeasible_of_mem_lbbdFullSet hb
    (by rintro _ ⟨i, rfl⟩; exact hOptSound i)
    (by rintro _ ⟨j, rfl⟩; exact hFeasSound j)
    hxy

/-- Every minimizer `(xBar, zBar)` of the cut-augmented master problem under sound optimality and
feasibility cuts provides a valid lower bound `zBar ≤ a x + b y` on every jointly feasible
`(x, y)`. -/
theorem isMinOn_lbbdMasterCut_le_full_obj {optCuts : Set (X × ℝ)} {feasCuts : Set X}
    {xBar : X} {zBar : ℝ}
    (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hOptSound : ∀ c ∈ optCuts, ∀ y ∈ lbbdSubSet Dy C₂ C₃ c.1, c.2 ≤ a c.1 + b y)
    (hFeasSound : ∀ x₀ ∈ feasCuts, lbbdSubSet Dy C₂ C₃ x₀ = ∅)
    (hMin : IsMinOn Prod.snd (lbbdMasterCutSet Dx C₁ a optCuts feasCuts) (xBar, zBar))
    {x : X} {y : Y} (hxy : (x, y) ∈ lbbdFullSet Dx Dy C₁ C₂ C₃) :
    zBar ≤ a x + b y :=
  isMinOn_iff.mp hMin (x, a x + b y)
    (isLBBDMasterCutFeasible_of_mem_lbbdFullSet hb hOptSound hFeasSound hxy)

/-- Cut-augmented master lower bound (`BddBelow` version): under sound optimality and feasibility
cuts, `lbbdMasterCutOpt Dx C₁ a optCuts feasCuts ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b`. -/
theorem lbbdMasterCutOpt_le_lbbdFullOpt_of_bddBelow {optCuts : Set (X × ℝ)} {feasCuts : Set X}
    (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hOptSound : ∀ c ∈ optCuts, ∀ y ∈ lbbdSubSet Dy C₂ C₃ c.1, c.2 ≤ a c.1 + b y)
    (hFeasSound : ∀ xBar ∈ feasCuts, lbbdSubSet Dy C₂ C₃ xBar = ∅)
    (hNe : (lbbdFullSet Dx Dy C₁ C₂ C₃).Nonempty)
    (hBdd : BddBelow (Prod.snd '' lbbdMasterCutSet Dx C₁ a optCuts feasCuts)) :
    lbbdMasterCutOpt Dx C₁ a optCuts feasCuts ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b := by
  rw [lbbdMasterCutOpt_apply, lbbdFullOpt_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact csInf_le hBdd ⟨(x, a x + b y),
    isLBBDMasterCutFeasible_of_mem_lbbdFullSet hb hOptSound hFeasSound hxy, rfl⟩

/-- Cut-augmented master lower bound under nonnegative costs `a` and `b`. -/
theorem lbbdMasterCutOpt_le_lbbdFullOpt {optCuts : Set (X × ℝ)} {feasCuts : Set X}
    (ha : ∀ x ∈ Dx, C₁ x → 0 ≤ a x) (hb : ∀ y ∈ Dy, C₂ y → 0 ≤ b y)
    (hOptSound : ∀ c ∈ optCuts, ∀ y ∈ lbbdSubSet Dy C₂ C₃ c.1, c.2 ≤ a c.1 + b y)
    (hFeasSound : ∀ xBar ∈ feasCuts, lbbdSubSet Dy C₂ C₃ xBar = ∅)
    (hNe : (lbbdFullSet Dx Dy C₁ C₂ C₃).Nonempty) :
    lbbdMasterCutOpt Dx C₁ a optCuts feasCuts ≤ lbbdFullOpt Dx Dy C₁ C₂ C₃ a b :=
  lbbdMasterCutOpt_le_lbbdFullOpt_of_bddBelow hb hOptSound hFeasSound hNe
    (bddBelow_lbbdMasterCutSet_of_nonneg optCuts feasCuts ha)

end CutSoundness

end LogicCuts

/-! ### 4. Exact finite-domain LBBD convergence -/

section FiniteDomainConvergence

variable {X : Type*}

/-- Exact finite-domain LBBD convergence with mixed feasible and infeasible subproblems: let
`M_dom : Set X` be a finite master domain, `F_dom : Set X` be the set of master assignments with
feasible subproblems, and `Φ : X → ℝ` be the subproblem optimal value on `M_dom ∩ F_dom`. Suppose
`(x : ℕ → X)` and `(lb ub : ℕ → ℝ)` satisfy:
- `hx : ∀ k, x k ∈ M_dom`;
- `hub_init`: at the first feasible step (`x k ∈ F_dom` with `∀ j < k, x j ∉ F_dom`),
  `ub k = Φ (x k)`;
- `hub_feas`: once a feasible step has occurred, any feasible `x (k + 1) ∈ F_dom` updates
  `ub (k + 1) = bendersUpperBoundUpdate (ub k) (Φ (x (k + 1)))`;
- `hub_infeas`: once a feasible step has occurred, any infeasible `x (k + 1) ∉ F_dom` preserves
  `ub (k + 1) = ub k`;
- `hlb_valid : ∀ k, ∀ x' ∈ M_dom ∩ F_dom, lb k ≤ Φ x'`;
- `hfeas_cut : ∀ j k, j < k → x j ∉ F_dom → x k ≠ x j`;
- `hopt_cut : ∀ j k, j < k → x j ∈ F_dom → x k = x j → Φ (x j) ≤ lb k`.

Then:
1. whenever a feasible step has occurred by iteration `k`, `ub k` is attained at some feasible
   `j ≤ k` and bounds `Φ (x j)` below across all feasible `j ≤ k`;
2. `x` is injective on the set `nonterm = {k | ¬ ((∃ j ≤ k, x j ∈ F_dom) ∧ ub k ≤ lb k)}` of
   non-terminated iterations;
3. `nonterm` is finite with `nonterm.ncard ≤ M_dom.ncard`;
4. termination `(∃ j ≤ K, x j ∈ F_dom) ∧ ub K ≤ lb K` occurs at some `K ≤ M_dom.ncard`;
5. at every terminated iteration `K`, `ub K = lb K`, some feasible `j ≤ K` attains `Φ (x j) = ub K`
   and globally minimizes `Φ` on `M_dom ∩ F_dom`, and `ub K = sInf (Φ '' (M_dom ∩ F_dom))`. -/
theorem lbbd_finite_domain_convergence_with_feasibility
    {M_dom F_dom : Set X} (hFin : M_dom.Finite) {Φ : X → ℝ}
    {x : ℕ → X} {lb ub : ℕ → ℝ}
    (hx : ∀ k, x k ∈ M_dom)
    (hub_init : ∀ k, x k ∈ F_dom → (∀ j < k, x j ∉ F_dom) → ub k = Φ (x k))
    (hub_feas : ∀ k, (∃ j ≤ k, x j ∈ F_dom) → x (k + 1) ∈ F_dom →
      ub (k + 1) = bendersUpperBoundUpdate (ub k) (Φ (x (k + 1))))
    (hub_infeas : ∀ k, (∃ j ≤ k, x j ∈ F_dom) → x (k + 1) ∉ F_dom → ub (k + 1) = ub k)
    (hlb_valid : ∀ k, ∀ x' ∈ M_dom ∩ F_dom, lb k ≤ Φ x')
    (hfeas_cut : ∀ j k, j < k → x j ∉ F_dom → x k ≠ x j)
    (hopt_cut : ∀ j k, j < k → x j ∈ F_dom → x k = x j → Φ (x j) ≤ lb k) :
    let nonterm : Set ℕ := {k : ℕ | ¬ ((∃ j ≤ k, x j ∈ F_dom) ∧ ub k ≤ lb k)}
    (∀ k, (∃ j ≤ k, x j ∈ F_dom) →
      (∃ j ≤ k, x j ∈ F_dom ∧ ub k = Φ (x j)) ∧
      (∀ j ≤ k, x j ∈ F_dom → ub k ≤ Φ (x j))) ∧
    Set.InjOn x nonterm ∧
    nonterm.Finite ∧
    nonterm.ncard ≤ M_dom.ncard ∧
    (∃ K ≤ M_dom.ncard, (∃ j ≤ K, x j ∈ F_dom) ∧ ub K ≤ lb K) ∧
    (∀ K, (∃ j ≤ K, x j ∈ F_dom) → ub K ≤ lb K →
      ub K = lb K ∧
      (∃ j ≤ K, x j ∈ F_dom ∧ Φ (x j) = ub K ∧ IsMinOn Φ (M_dom ∩ F_dom) (x j)) ∧
      ub K = sInf (Φ '' (M_dom ∩ F_dom))) := by
  intro nonterm
  have hInc : ∀ k, (∃ j ≤ k, x j ∈ F_dom) →
      (∃ j ≤ k, x j ∈ F_dom ∧ ub k = Φ (x j)) ∧
      (∀ j ≤ k, x j ∈ F_dom → ub k ≤ Φ (x j)) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨j, hj, hxj⟩
      rw [Nat.le_zero.mp hj] at hxj
      have h0 : ub 0 = Φ (x 0) := hub_init 0 hxj (fun i hi ↦ absurd hi (Nat.not_lt_zero i))
      refine ⟨⟨0, le_rfl, hxj, h0⟩, fun i hi _ ↦ ?_⟩
      rw [Nat.le_zero.mp hi]; exact h0.le
    | succ k ih =>
      intro hExSucc
      by_cases hExK : ∃ j ≤ k, x j ∈ F_dom
      · obtain ⟨⟨j₀, hj₀, hxj₀, hubEq⟩, hubLe⟩ := ih hExK
        by_cases hxSucc : x (k + 1) ∈ F_dom
        · have hStep := hub_feas k hExK hxSucc
          rw [bendersUpperBoundUpdate_apply] at hStep
          refine ⟨?_, fun j hj hxj ↦ ?_⟩
          · rcases min_choice (ub k) (Φ (x (k + 1))) with hMin | hMin
            · exact ⟨j₀, Nat.le_succ_of_le hj₀, hxj₀, hStep.trans (hMin.trans hubEq)⟩
            · exact ⟨k + 1, le_rfl, hxSucc, hStep.trans hMin⟩
          · rw [hStep]
            rcases Nat.of_le_succ hj with hjk | rfl
            · exact le_trans (min_le_left _ _) (hubLe j hjk hxj)
            · exact min_le_right _ _
        · have hStep := hub_infeas k hExK hxSucc
          refine ⟨⟨j₀, Nat.le_succ_of_le hj₀, hxj₀, hStep.trans hubEq⟩, fun j hj hxj ↦ ?_⟩
          rcases Nat.of_le_succ hj with hjk | rfl
          · rw [hStep]; exact hubLe j hjk hxj
          · exact absurd hxj hxSucc
      · have hNoneLt : ∀ j < k + 1, x j ∉ F_dom := fun j hj hxj ↦
          hExK ⟨j, Nat.lt_succ_iff.mp hj, hxj⟩
        rcases hExSucc with ⟨j, hj, hxj⟩
        have hjEq : j = k + 1 := by
          rcases Nat.of_le_succ hj with hjk | rfl
          · exact absurd hxj (hNoneLt j (Nat.lt_succ_of_le hjk))
          · rfl
        subst hjEq
        have hInit := hub_init (k + 1) hxj hNoneLt
        refine ⟨⟨k + 1, le_rfl, hxj, hInit⟩, fun i hi hxi ↦ ?_⟩
        rcases Nat.of_le_succ hi with hik | rfl
        · exact absurd hxi (hNoneLt i (Nat.lt_succ_of_le hik))
        · exact hInit.le
  have hInj : Set.InjOn x nonterm := by
    intro s hs t ht hEq
    have hNoLt : ∀ u v, u < v → v ∈ nonterm → x u ≠ x v := by
      intro u v huv hv hEqUV
      by_cases hxu : x u ∈ F_dom
      · have hExV : ∃ i ≤ v, x i ∈ F_dom := ⟨u, huv.le, hxu⟩
        exact hv ⟨hExV, le_trans ((hInc v hExV).2 u huv.le hxu) (hopt_cut u v huv hxu hEqUV.symm)⟩
      · exact hfeas_cut u v huv hxu hEqUV.symm
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact absurd hEq (hNoLt s t hst ht)
    · rfl
    · exact absurd hEq.symm (hNoLt t s hts hs)
  have hNontermFin : nonterm.Finite := hFin.of_injOn (fun k _ ↦ hx k) hInj
  have hNcard : nonterm.ncard ≤ M_dom.ncard :=
    Set.ncard_le_ncard_of_injOn x (fun k _ ↦ hx k) hInj hFin
  have hExTerm : ∃ K ≤ M_dom.ncard, (∃ j ≤ K, x j ∈ F_dom) ∧ ub K ≤ lb K := by
    by_contra hNo; push Not at hNo
    have hSub : (Finset.range (M_dom.ncard + 1) : Set ℕ) ⊆ nonterm := fun k hk ⟨hEx, hLe⟩ ↦
      not_le_of_gt (hNo k (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hk))) hEx)
        hLe
    have hCardLe := Set.ncard_le_ncard hSub hNontermFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hCardLe; omega
  have hExact : ∀ K, (∃ j ≤ K, x j ∈ F_dom) → ub K ≤ lb K →
      ub K = lb K ∧
      (∃ j ≤ K, x j ∈ F_dom ∧ Φ (x j) = ub K ∧ IsMinOn Φ (M_dom ∩ F_dom) (x j)) ∧
      ub K = sInf (Φ '' (M_dom ∩ F_dom)) := by
    intro K hExK hubLe
    obtain ⟨j, hjK, hxjF, hubEq⟩ := (hInc K hExK).1
    have hxjMem : x j ∈ M_dom ∩ F_dom := ⟨hx j, hxjF⟩
    have hEqVal : ub K = lb K := le_antisymm hubLe (hubEq ▸ hlb_valid K (x j) hxjMem)
    have hMin : IsMinOn Φ (M_dom ∩ F_dom) (x j) := fun x' hx' ↦
      le_trans (hubEq.symm ▸ hubLe) (hlb_valid K x' hx')
    exact ⟨hEqVal, ⟨j, hjK, hxjF, hubEq.symm, hMin⟩,
      hubEq.trans (sInf_eq_value_of_isMinOn hMin hxjMem).symm⟩
  exact ⟨hInc, hInj, hNontermFin, hNcard, hExTerm, hExact⟩

/-- Exact finite-domain LBBD convergence (Hooker–Ottosson 2003): over a finite master domain
`M_dom : Set X`, if every iterate `x k ∈ M_dom` has subproblem value `ζ k = Φ (x k)`, incumbent
upper bounds evolve via `ub 0 = ζ 0` and
`ub (k + 1) = bendersUpperBoundUpdate (ub k) (ζ (k + 1))`, master lower bounds satisfy
`lb k ≤ Φ x'` on `M_dom`, and logic optimality cuts enforce `ζ j ≤ lb k` whenever `j < k` and
`x k = x j`, then:
1. every `ub k` is attained at some `x j` (`j ≤ k`) and satisfies `ub k ≤ ζ j` for all `j ≤ k`;
2. `x` is injective on `{k | lb k < ub k}`;
3. `{k | lb k < ub k}` is finite of cardinality at most `M_dom.ncard`;
4. termination `ub K ≤ lb K` occurs at some `K ≤ M_dom.ncard`;
5. at every `K` with `ub K ≤ lb K`, `ub K = lb K`, some `j ≤ K` satisfies `Φ (x j) = ub K` and
   `IsMinOn Φ M_dom (x j)`, and `ub K = sInf (Φ '' M_dom)`. -/
theorem lbbd_finite_domain_convergence
    {M_dom : Set X} (hFin : M_dom.Finite) {Φ : X → ℝ}
    {x : ℕ → X} {lb ζ ub : ℕ → ℝ}
    (hx : ∀ k, x k ∈ M_dom)
    (hζ : ∀ k, ζ k = Φ (x k))
    (hub0 : ub 0 = ζ 0)
    (hub_step : ∀ k, ub (k + 1) = bendersUpperBoundUpdate (ub k) (ζ (k + 1)))
    (hlb_valid : ∀ k, ∀ x' ∈ M_dom, lb k ≤ Φ x')
    (hopt_cut : ∀ j k, j < k → x k = x j → ζ j ≤ lb k) :
    (∀ k, (∃ j ≤ k, ub k = Φ (x j)) ∧ (∀ j ≤ k, ub k ≤ ζ j)) ∧
      Set.InjOn x {k : ℕ | lb k < ub k} ∧
      {k : ℕ | lb k < ub k}.Finite ∧
      {k : ℕ | lb k < ub k}.ncard ≤ M_dom.ncard ∧
      (∃ K ≤ M_dom.ncard, ub K ≤ lb K) ∧
      (∀ K, ub K ≤ lb K →
        ub K = lb K ∧
        (∃ j ≤ K, Φ (x j) = ub K ∧ IsMinOn Φ M_dom (x j)) ∧
        ub K = sInf (Φ '' M_dom)) := by
  have hMain := lbbd_finite_domain_convergence_with_feasibility
    (M_dom := M_dom) (F_dom := Set.univ) hFin (Φ := Φ) (x := x) (lb := lb) (ub := ub)
    hx
    (fun k _ hNone ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · exact hub0.trans (hζ 0)
      · exact absurd (Set.mem_univ (x 0)) (hNone 0 hkPos))
    (fun k _ _ ↦ by rw [hub_step k, hζ (k + 1)])
    (fun _ _ hNotUniv ↦ absurd (Set.mem_univ _) hNotUniv)
    (fun k x' hx' ↦ hlb_valid k x' hx'.1)
    (fun _ _ _ hNotUniv ↦ absurd (Set.mem_univ _) hNotUniv)
    (fun j k hjk _ hEq ↦ by rw [← hζ j]; exact hopt_cut j k hjk hEq)
  have hAlwaysFeas : ∀ k : ℕ, ∃ j ≤ k, x j ∈ (Set.univ : Set X) :=
    fun k ↦ ⟨0, Nat.zero_le k, Set.mem_univ _⟩
  have hNontermEq :
      {k : ℕ | ¬ ((∃ j ≤ k, x j ∈ (Set.univ : Set X)) ∧ ub k ≤ lb k)} =
        {k : ℕ | lb k < ub k} := by
    ext k
    exact ⟨fun h ↦ lt_of_not_ge fun hLe ↦ h ⟨hAlwaysFeas k, hLe⟩,
      fun hLt ⟨_, hLe⟩ ↦ not_le_of_gt hLt hLe⟩
  rcases hMain with ⟨hInc, hInj, hNontermFin, hNcard, ⟨K, hKLe, _, hubKLe⟩, hExact⟩
  rw [hNontermEq] at hInj hNontermFin hNcard
  refine ⟨fun k ↦ ?_, hInj, hNontermFin, hNcard, ⟨K, hKLe, hubKLe⟩, fun T hT ↦ ?_⟩
  · obtain ⟨⟨j, hj, _, hubEq⟩, hubLe⟩ := hInc k (hAlwaysFeas k)
    exact ⟨⟨j, hj, hubEq⟩, fun i hi ↦ by rw [hζ i]; exact hubLe i hi (Set.mem_univ _)⟩
  · obtain ⟨hEqVal, ⟨j, hj, _, hPhiEq, hMin⟩, hsInf⟩ := hExact T (hAlwaysFeas T) hT
    rw [Set.inter_univ] at hMin hsInf
    exact ⟨hEqVal, ⟨j, hj, hPhiEq, hMin⟩, hsInf⟩

/-- Finite bound on infeasible LBBD iterations: over a finite master domain `M_dom`, any set
`S : Set ℕ` of iterations visiting infeasible master solutions (`x k ∈ M_dom \ F_dom`) and obeying
logic feasibility cuts (`j < k → x k ≠ x j` on `S`) is finite of cardinality at most
`(M_dom \ F_dom).ncard ≤ M_dom.ncard`. -/
theorem lbbd_infeasible_step_bound {M_dom F_dom : Set X} (hFin : M_dom.Finite)
    {x : ℕ → X} {S : Set ℕ}
    (hx : ∀ k ∈ S, x k ∈ M_dom ∧ x k ∉ F_dom)
    (hfeas_cut : ∀ j ∈ S, ∀ k ∈ S, j < k → x k ≠ x j) :
    S.Finite ∧ S.ncard ≤ (M_dom \ F_dom).ncard ∧ (M_dom \ F_dom).ncard ≤ M_dom.ncard := by
  have hDiffFin : (M_dom \ F_dom).Finite := hFin.sdiff
  have hInj : Set.InjOn x S := by
    intro j hj k hk hEq
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact absurd hEq.symm (hfeas_cut j hj k hk hjk)
    · rfl
    · exact absurd hEq (hfeas_cut k hk j hj hkj)
  exact ⟨hDiffFin.of_injOn (fun k hk ↦ hx k hk) hInj,
    Set.ncard_le_ncard_of_injOn x (fun k hk ↦ hx k hk) hInj hDiffFin,
    Set.ncard_le_ncard Set.sdiff_subset hFin⟩

end FiniteDomainConvergence

/-! ### 5. Concrete discrete LBBD witnesses -/

section Witnesses

/-- Concrete three-step LBBD trace on `X = Fin 3`, `Y = Fin 2` demonstrating strict lower-bound
tightening across successive logic optimality cuts (`1 < 2 < 4`), incumbent upper-bound tightening
(`4 < 6`), and exact zero-gap termination at global optimum `4` on `(1, 0)`. -/
theorem exists_fin3_lbbd_trace_strict_tightening_and_exact :
    let Dx : Set (Fin 3) := Set.univ; let Dy : Set (Fin 2) := Set.univ
    let C₁ : Fin 3 → Prop := fun _ ↦ True; let C₂ : Fin 2 → Prop := fun _ ↦ True
    let C₃ : Fin 3 → Fin 2 → Prop := fun x y ↦ x = 0 → y = 1
    let a : Fin 3 → ℝ := ![1, 2, 5]; let b : Fin 2 → ℝ := ![2, 5]
    let cut₀ : Fin 3 × ℝ := (0, 6); let cut₁ : Fin 3 × ℝ := (1, 4)
    lbbdSubOpt a b Dy C₂ C₃ 0 = 6 ∧ lbbdSubOpt a b Dy C₂ C₃ 1 = 4 ∧
      lbbdSubOpt a b Dy C₂ C₃ 2 = 7 ∧ lbbdMasterCutOpt Dx C₁ a ∅ ∅ = 1 ∧
      lbbdMasterCutOpt Dx C₁ a {cut₀} ∅ = 2 ∧ lbbdMasterCutOpt Dx C₁ a {cut₀, cut₁} ∅ = 4 ∧
      lbbdFullOpt Dx Dy C₁ C₂ C₃ a b = 4 ∧
      lbbdMasterCutOpt Dx C₁ a ∅ ∅ < lbbdMasterCutOpt Dx C₁ a {cut₀} ∅ ∧
      lbbdMasterCutOpt Dx C₁ a {cut₀} ∅ < lbbdMasterCutOpt Dx C₁ a {cut₀, cut₁} ∅ ∧
      relativeOptimalityGap (bendersUpperBoundUpdate 6 4)
        (lbbdMasterCutOpt Dx C₁ a {cut₀, cut₁} ∅) = 0 := by
  intro Dx Dy C₁ C₂ C₃ a b cut₀ cut₁
  have hSub0 : lbbdSubOpt a b Dy C₂ C₃ 0 = 6 := by
    calc lbbdSubOpt a b Dy C₂ C₃ 0 = a 0 + b 1 := by
          rw [lbbdSubOpt_apply]
          exact sInf_eq_value_of_isMinOn
            (by rintro y ⟨_, _, hC₃⟩; change a 0 + b 1 ≤ a 0 + b y; rw [hC₃ rfl])
            ⟨trivial, trivial, fun _ ↦ rfl⟩
      _ = 6 := by norm_num [a, b]
  have hSub1 : lbbdSubOpt a b Dy C₂ C₃ 1 = 4 := by
    calc lbbdSubOpt a b Dy C₂ C₃ 1 = a 1 + b 0 := by
          rw [lbbdSubOpt_apply]
          exact sInf_eq_value_of_isMinOn
            (fun y _ ↦ by fin_cases y <;> norm_num [a, b]) ⟨trivial, trivial, by decide⟩
      _ = 4 := by norm_num [a, b]
  have hSub2 : lbbdSubOpt a b Dy C₂ C₃ 2 = 7 := by
    calc lbbdSubOpt a b Dy C₂ C₃ 2 = a 2 + b 0 := by
          rw [lbbdSubOpt_apply]
          exact sInf_eq_value_of_isMinOn
            (fun y _ ↦ by fin_cases y <;> norm_num [a, b]) ⟨trivial, trivial, by decide⟩
      _ = 7 := by norm_num [a, b]
  have hM0 : lbbdMasterCutOpt Dx C₁ a ∅ ∅ = 1 := by
    rw [lbbdMasterCutOpt_apply]
    refine sInf_eq_value_of_isMinOn (x := ((0 : Fin 3), (1 : ℝ))) ?_
      ⟨⟨trivial, trivial, by norm_num [a]⟩, by simp, by simp⟩
    rintro ⟨x, z⟩ ⟨⟨_, _, haz⟩, _, _⟩
    fin_cases x <;> norm_num [a] at haz ⊢ <;> linarith
  have hM1 : lbbdMasterCutOpt Dx C₁ a {cut₀} ∅ = 2 := by
    rw [lbbdMasterCutOpt_apply]
    refine sInf_eq_value_of_isMinOn (x := ((1 : Fin 3), (2 : ℝ))) ?_
      ⟨⟨trivial, trivial, by norm_num [a]⟩,
        by rintro c rfl; rw [isLogicOptCut_iff]; decide, by simp⟩
    rintro ⟨x, z⟩ ⟨⟨_, _, haz⟩, hOpt, _⟩
    have hc0 := isLogicOptCut_iff.mp (hOpt cut₀ (Set.mem_singleton cut₀))
    fin_cases x
    · have hz6 : (6 : ℝ) ≤ z := hc0 rfl; dsimp; linarith
    · norm_num [a] at haz ⊢; linarith
    · norm_num [a] at haz ⊢; linarith
  have hM2 : lbbdMasterCutOpt Dx C₁ a {cut₀, cut₁} ∅ = 4 := by
    rw [lbbdMasterCutOpt_apply]
    refine sInf_eq_value_of_isMinOn (x := ((1 : Fin 3), (4 : ℝ))) ?_
      ⟨⟨trivial, trivial, by norm_num [a]⟩,
        by rintro c (rfl | rfl) <;> rw [isLogicOptCut_iff] <;> [decide; (intro _; norm_num [cut₁])],
        by simp⟩
    rintro ⟨x, z⟩ ⟨⟨_, _, haz⟩, hOpt, _⟩
    have hc0 := isLogicOptCut_iff.mp (hOpt cut₀ (Set.mem_insert cut₀ {cut₁}))
    have hc1 := isLogicOptCut_iff.mp (hOpt cut₁ (Set.mem_insert_of_mem cut₀ rfl))
    fin_cases x
    · have hz6 : (6 : ℝ) ≤ z := hc0 rfl; dsimp; linarith
    · have hz4 : (4 : ℝ) ≤ z := hc1 rfl; dsimp; linarith
    · norm_num [a] at haz ⊢; linarith
  have hFull : lbbdFullOpt Dx Dy C₁ C₂ C₃ a b = 4 := by
    calc lbbdFullOpt Dx Dy C₁ C₂ C₃ a b = lbbdFullObj a b (1, 0) := by
          rw [lbbdFullOpt_apply]
          refine sInf_eq_value_of_isMinOn ?_ ⟨trivial, trivial, trivial, trivial, by decide⟩
          rintro ⟨x, y⟩ ⟨_, _, _, _, hC₃⟩
          fin_cases x
          · have hy1 : y = 1 := hC₃ rfl; rw [hy1]; norm_num [a, b]
          · fin_cases y <;> norm_num [a, b]
          · fin_cases y <;> norm_num [a, b]
      _ = 4 := by norm_num [a, b]
  have hGap : relativeOptimalityGap (bendersUpperBoundUpdate 6 4)
      (lbbdMasterCutOpt Dx C₁ a {cut₀, cut₁} ∅) = 0 := by
    rw [bendersUpperBoundUpdate_apply, hM2, relativeOptimalityGap_apply]; norm_num
  exact ⟨hSub0, hSub1, hSub2, hM0, hM1, hM2, hFull, by linarith, by linarith, hGap⟩

/-- Concrete mixed feasibility-and-optimality LBBD witness on `X = Fin 3`, `Y = Fin 2`: trial
`x = 0` has an empty subproblem and generates `IsLogicFeasCut 0`, raising the master lower bound
from `1` to `2`; adding `IsLogicOptCut 1 4` raises it further to the exact optimum `4`. -/
theorem exists_fin3_lbbd_feasibility_and_optimality_trace :
    let Dx : Set (Fin 3) := Set.univ; let Dy : Set (Fin 2) := Set.univ
    let C₁ : Fin 3 → Prop := fun _ ↦ True; let C₂ : Fin 2 → Prop := fun _ ↦ True
    let C₃ : Fin 3 → Fin 2 → Prop := fun x _ ↦ x ≠ 0
    let a : Fin 3 → ℝ := ![1, 2, 5]; let b : Fin 2 → ℝ := ![2, 5]
    lbbdSubSet Dy C₂ C₃ 0 = ∅ ∧ lbbdMasterCutOpt Dx C₁ a ∅ ∅ = 1 ∧
      lbbdMasterCutOpt Dx C₁ a ∅ {0} = 2 ∧ lbbdMasterCutOpt Dx C₁ a {(1, 4)} {0} = 4 ∧
      lbbdFullOpt Dx Dy C₁ C₂ C₃ a b = 4 := by
  intro Dx Dy C₁ C₂ C₃ a b
  have hEmpty0 : lbbdSubSet Dy C₂ C₃ 0 = ∅ := by ext y; simp [C₃]
  have hM0 : lbbdMasterCutOpt Dx C₁ a ∅ ∅ = 1 := by
    rw [lbbdMasterCutOpt_apply]
    refine sInf_eq_value_of_isMinOn (x := ((0 : Fin 3), (1 : ℝ))) ?_
      ⟨⟨trivial, trivial, by norm_num [a]⟩, by simp, by simp⟩
    rintro ⟨x, z⟩ ⟨⟨_, _, haz⟩, _, _⟩
    fin_cases x <;> norm_num [a] at haz ⊢ <;> linarith
  have hMFeas : lbbdMasterCutOpt Dx C₁ a ∅ {0} = 2 := by
    rw [lbbdMasterCutOpt_apply]
    refine sInf_eq_value_of_isMinOn (x := ((1 : Fin 3), (2 : ℝ))) ?_
      ⟨⟨trivial, trivial, by norm_num [a]⟩, by simp,
        by rintro xBar rfl; rw [isLogicFeasCut_iff]; decide⟩
    rintro ⟨x, z⟩ ⟨⟨_, _, haz⟩, _, hFeas⟩
    have hNe0 : x ≠ 0 := isLogicFeasCut_iff.mp (hFeas 0 (Set.mem_singleton 0))
    fin_cases x
    · exact absurd rfl hNe0
    · norm_num [a] at haz ⊢; linarith
    · norm_num [a] at haz ⊢; linarith
  have hMOpt : lbbdMasterCutOpt Dx C₁ a {(1, 4)} {0} = 4 := by
    rw [lbbdMasterCutOpt_apply]
    refine sInf_eq_value_of_isMinOn (x := ((1 : Fin 3), (4 : ℝ))) ?_
      ⟨⟨trivial, trivial, by norm_num [a]⟩,
        by rintro c rfl; rw [isLogicOptCut_iff]; intro _; norm_num,
        by rintro xBar rfl; rw [isLogicFeasCut_iff]; decide⟩
    rintro ⟨x, z⟩ ⟨⟨_, _, haz⟩, hOpt, hFeas⟩
    have hNe0 : x ≠ 0 := isLogicFeasCut_iff.mp (hFeas 0 (Set.mem_singleton 0))
    have hc1 := isLogicOptCut_iff.mp (hOpt (1, 4) (Set.mem_singleton _))
    fin_cases x
    · exact absurd rfl hNe0
    · have hz4 : (4 : ℝ) ≤ z := hc1 rfl; dsimp; linarith
    · norm_num [a] at haz ⊢; linarith
  have hFull : lbbdFullOpt Dx Dy C₁ C₂ C₃ a b = 4 := by
    calc lbbdFullOpt Dx Dy C₁ C₂ C₃ a b = lbbdFullObj a b (1, 0) := by
          rw [lbbdFullOpt_apply]
          refine sInf_eq_value_of_isMinOn ?_ ⟨trivial, trivial, trivial, trivial, by decide⟩
          rintro ⟨x, y⟩ ⟨_, _, _, _, hC₃⟩
          fin_cases x
          · exact absurd rfl hC₃
          · fin_cases y <;> norm_num [a, b]
          · fin_cases y <;> norm_num [a, b]
      _ = 4 := by norm_num [a, b]
  exact ⟨hEmpty0, hM0, hMFeas, hMOpt, hFull⟩

end Witnesses

end Optimization
