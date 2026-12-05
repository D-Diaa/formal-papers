module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Progressive Barrier Constraint Handling and Dominance Relations

Formalization of the Audet–Dennis (2009) Progressive Barrier (PB) framework for constrained
direct-search optimization with extended-real objective `f : α → EReal` and constraints
`g : J → α → EReal` over `dom : Set α`:

1. **Feasible set and constraint violation**: `PaperLib.DirectSearch.feasibleSet`,
   `PaperLib.DirectSearch.posPartSq`, and `PaperLib.DirectSearch.constraintViolation`.
2. **Dominance relations**: `PaperLib.DirectSearch.FeasDom` (`x ≺_f y`) and
   `PaperLib.DirectSearch.InfeasDom` (`x ≺_h y`), with irreflexivity, asymmetry, and transitivity.
3. **PB monotonicity and finiteness**: `PaperLib.DirectSearch.pbProgressKey`,
   `PaperLib.DirectSearch.pbIsDom`, `PaperLib.DirectSearch.pbIsImp`,
   `PaperLib.DirectSearch.pbNextHMax`, `PaperLib.DirectSearch.pbSelectFeas`,
   `PaperLib.DirectSearch.pbSelectInfeas`, monotonicity of `f` on `xF`, `h` on `xI`, `hMax`, and
   `pbProgressKey`, strict progress on dominating/improving steps
   (`pb_progressKey_strict_of_dom_or_imp`), and finiteness under finite incumbent ranges
   (`pb_finite_successful_of_finite_range`, `pb_finite_successful_of_constraints`).
4. **Concrete model on `ℝ`**: one-constraint model `g 0 x = -x` with feasible set and
   violation characterizations.

## Main declarations

- `PaperLib.DirectSearch.feasibleSet`, `PaperLib.DirectSearch.feasibleSet_def`,
  `PaperLib.DirectSearch.mem_feasibleSet_iff`, `PaperLib.DirectSearch.feasibleSet_subset`.
- `PaperLib.DirectSearch.posPartSq`, `PaperLib.DirectSearch.posPartSq_def`,
  `PaperLib.DirectSearch.posPartSq_nonneg`, `PaperLib.DirectSearch.posPartSq_eq_zero_iff`,
  `PaperLib.DirectSearch.posPartSq_pos_iff`, `PaperLib.DirectSearch.posPartSq_top`,
  `PaperLib.DirectSearch.posPartSq_coe`, `PaperLib.DirectSearch.posPartSq_mono`.
- `PaperLib.DirectSearch.constraintViolation`, `PaperLib.DirectSearch.constraintViolation_def`,
  `PaperLib.DirectSearch.constraintViolation_of_mem`,
  `PaperLib.DirectSearch.constraintViolation_of_notMem`,
  `PaperLib.DirectSearch.constraintViolation_nonneg`,
  `PaperLib.DirectSearch.constraintViolation_eq_zero_iff`,
  `PaperLib.DirectSearch.constraintViolation_pos_iff_mem_diff`,
  `PaperLib.DirectSearch.constraintViolation_eq_sum_coe`.
- `PaperLib.DirectSearch.FeasDom`, `PaperLib.DirectSearch.feasDom_def`,
  `PaperLib.DirectSearch.feasDom_iff`, `PaperLib.DirectSearch.feasDom_irrefl`,
  `PaperLib.DirectSearch.feasDom_asymm`, `PaperLib.DirectSearch.feasDom_trans`.
- `PaperLib.DirectSearch.InfeasDom`, `PaperLib.DirectSearch.infeasDom_def`,
  `PaperLib.DirectSearch.infeasDom_iff`, `PaperLib.DirectSearch.infeasDom_irrefl`,
  `PaperLib.DirectSearch.infeasDom_asymm`, `PaperLib.DirectSearch.infeasDom_trans`.
- `PaperLib.DirectSearch.pbProgressKey`, `PaperLib.DirectSearch.pbIsDom`,
  `PaperLib.DirectSearch.pbIsImp`, `PaperLib.DirectSearch.pbNextHMax`,
  `PaperLib.DirectSearch.pbSelectFeas`, `PaperLib.DirectSearch.pbSelectInfeas`,
  `PaperLib.DirectSearch.pb_feas_isSome_mono`, `PaperLib.DirectSearch.pb_feas_antitone`,
  `PaperLib.DirectSearch.pb_hMax_antitone`, `PaperLib.DirectSearch.pb_infeas_isSome_mono`,
  `PaperLib.DirectSearch.pb_infeas_lex_antitone`, `PaperLib.DirectSearch.pb_infeas_h_antitone`,
  `PaperLib.DirectSearch.pb_progressKey_antitone`,
  `PaperLib.DirectSearch.pb_progressKey_strict_of_dom_or_imp`,
  `PaperLib.DirectSearch.pb_finite_successful_of_finite_range`,
  `PaperLib.DirectSearch.pb_finite_successful_of_constraints`.
-/

public section

noncomputable section

open scoped BigOperators
open Set

namespace PaperLib.DirectSearch

/-! ### 1. Feasible Set, Squared Positive Part, and Constraint Violation -/

section ConstraintViolation

/-- Feasible set `{x ∈ dom | ∀ j, g j x ≤ 0}` for domain `dom` and constraints `g`. -/
def feasibleSet {α J : Type*} (dom : Set α) (g : J → α → EReal) : Set α :=
  {x ∈ dom | ∀ j, g j x ≤ 0}

lemma feasibleSet_def {α J : Type*} (dom : Set α) (g : J → α → EReal) :
    feasibleSet dom g = {x ∈ dom | ∀ j, g j x ≤ 0} := by rfl

@[grind =]
lemma mem_feasibleSet_iff {α J : Type*} (dom : Set α) (g : J → α → EReal) (x : α) :
    x ∈ feasibleSet dom g ↔ x ∈ dom ∧ ∀ j, g j x ≤ 0 := Iff.rfl

/-- Every point of `feasibleSet dom g` lies in `dom`. -/
theorem feasibleSet_subset {α J : Type*} (dom : Set α) (g : J → α → EReal) :
    feasibleSet dom g ⊆ dom := fun _ hx ↦ by exact hx.1

/-- Squared positive part `(max 0 r) * (max 0 r)` on `EReal`. -/
def posPartSq (r : EReal) : EReal := max 0 r * max 0 r

lemma posPartSq_def (r : EReal) : posPartSq r = max 0 r * max 0 r := by rfl

/-- `posPartSq r` is nonnegative for all `r : EReal`. -/
theorem posPartSq_nonneg (r : EReal) : 0 ≤ posPartSq r :=
  EReal.mul_nonneg (le_max_left 0 r) (le_max_left 0 r)

@[simp] theorem posPartSq_top : posPartSq ⊤ = ⊤ := by simp [posPartSq_def]

@[simp] theorem posPartSq_bot : posPartSq ⊥ = 0 := by simp [posPartSq_def]

@[simp] theorem posPartSq_zero : posPartSq 0 = 0 := by simp [posPartSq_def]

@[simp, grind =]
theorem posPartSq_eq_zero_iff {r : EReal} : posPartSq r = 0 ↔ r ≤ 0 := by
  simp [posPartSq_def, mul_eq_zero]

@[simp, grind =]
theorem posPartSq_pos_iff {r : EReal} : 0 < posPartSq r ↔ 0 < r := by
  rw [posPartSq_def, EReal.mul_pos_iff]
  refine ⟨?_, fun hr ↦ Or.inl ⟨lt_max_of_lt_right hr, lt_max_of_lt_right hr⟩⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · simpa using h
  · exact absurd h (not_lt_of_ge (le_max_left 0 r))

/-- On a coerced real `(r : EReal)`, `posPartSq (r : EReal)` equals
`(((max 0 r) ^ 2 : ℝ) : EReal)`. -/
theorem posPartSq_coe (r : ℝ) : posPartSq (r : EReal) = (((max 0 r) ^ 2 : ℝ) : EReal) := by
  rw [posPartSq_def]
  have hmax : max (0 : EReal) (r : EReal) = ((max 0 r : ℝ) : EReal) := by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_right (EReal.coe_nonneg.mpr hr), max_eq_right hr]
    · rw [max_eq_left (EReal.coe_nonpos.mpr hr), max_eq_left hr, EReal.coe_zero]
  rw [hmax, ← EReal.coe_mul, sq]

/-- `posPartSq` is monotone on `EReal`. -/
theorem posPartSq_mono : Monotone posPartSq := fun a b hab ↦
  let hmax : max (0 : EReal) a ≤ max 0 b := max_le_max le_rfl hab
  (mul_le_mul_of_nonneg_left hmax (le_max_left 0 a)).trans
    (mul_le_mul_of_nonneg_right hmax (le_max_left 0 b))

/-- Audet–Dennis constraint violation `∑ j : J, (max 0 (g j x)) ^ 2` on `dom`, `⊤` off `dom`. -/
def constraintViolation {α J : Type*} [Fintype J] (dom : Set α)
    (g : J → α → EReal) (x : α) : EReal :=
  @ite EReal (x ∈ dom) (Classical.propDecidable _) (∑ j : J, posPartSq (g j x)) ⊤

lemma constraintViolation_def {α J : Type*} [Fintype J] (dom : Set α)
    (g : J → α → EReal) (x : α) :
    constraintViolation dom g x =
      @ite EReal (x ∈ dom) (Classical.propDecidable _) (∑ j : J, posPartSq (g j x)) ⊤ := by rfl

@[simp, grind =]
theorem constraintViolation_of_mem {α J : Type*} [Fintype J] {dom : Set α}
    {g : J → α → EReal} {x : α} (hx : x ∈ dom) :
    constraintViolation dom g x = ∑ j : J, posPartSq (g j x) :=
  constraintViolation_def dom g x ▸ ite_eq_left hx

@[simp, grind =]
theorem constraintViolation_of_notMem {α J : Type*} [Fintype J] {dom : Set α}
    {g : J → α → EReal} {x : α} (hx : x ∉ dom) :
    constraintViolation dom g x = ⊤ :=
  constraintViolation_def dom g x ▸ ite_eq_right hx

/-- `constraintViolation` is nonnegative everywhere. -/
theorem constraintViolation_nonneg {α J : Type*} [Fintype J] (dom : Set α)
    (g : J → α → EReal) (x : α) : 0 ≤ constraintViolation dom g x := by
  classical
  by_cases hx : x ∈ dom
  · rw [constraintViolation_of_mem hx]
    exact Finset.sum_nonneg fun j _ ↦ posPartSq_nonneg (g j x)
  · rw [constraintViolation_of_notMem hx]; exact le_top

/-- `constraintViolation` never takes the value `⊥`. -/
theorem constraintViolation_ne_bot {α J : Type*} [Fintype J] (dom : Set α)
    (g : J → α → EReal) (x : α) : constraintViolation dom g x ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (constraintViolation_nonneg dom g x))

@[simp, grind =]
theorem constraintViolation_eq_zero_iff {α J : Type*} [Fintype J] (dom : Set α)
    (g : J → α → EReal) (x : α) :
    constraintViolation dom g x = 0 ↔ x ∈ feasibleSet dom g := by
  classical
  by_cases hx : x ∈ dom
  · rw [constraintViolation_of_mem hx, mem_feasibleSet_iff,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ posPartSq_nonneg (g j x))]
    simp [hx]
  · rw [constraintViolation_of_notMem hx, mem_feasibleSet_iff]; simp [hx]

/-- For `x ∈ dom`, `0 < constraintViolation dom g x` if and only if `x ∉ feasibleSet dom g`. -/
theorem constraintViolation_pos_iff_mem_diff {α J : Type*} [Fintype J] {dom : Set α}
    {g : J → α → EReal} {x : α} (hx : x ∈ dom) :
    0 < constraintViolation dom g x ↔ x ∉ feasibleSet dom g := by
  classical
  rw [constraintViolation_of_mem hx, mem_feasibleSet_iff, not_and, lt_iff_le_and_ne,
    and_iff_right (Finset.sum_nonneg fun j _ ↦ posPartSq_nonneg (g j x)), ne_comm, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ posPartSq_nonneg (g j x))]
  simp [hx]

/-- Globally, `0 < constraintViolation dom g x` if and only if `x ∉ feasibleSet dom g`. -/
theorem constraintViolation_pos_iff {α J : Type*} [Fintype J] (dom : Set α)
    (g : J → α → EReal) (x : α) :
    0 < constraintViolation dom g x ↔ x ∉ feasibleSet dom g := by
  rw [lt_iff_le_and_ne, and_iff_right (constraintViolation_nonneg dom g x), ne_comm,
    ne_eq, constraintViolation_eq_zero_iff]

/-- When `x ∈ dom` and every `g j x` equals `(r j : EReal)`, `constraintViolation dom g x`
equals `((∑ j : J, (max 0 (r j)) ^ 2 : ℝ) : EReal)`. -/
theorem constraintViolation_eq_sum_coe {α J : Type*} [Fintype J] {dom : Set α}
    {g : J → α → EReal} {x : α} (hx : x ∈ dom) (r : J → ℝ)
    (hr : ∀ j, g j x = (r j : EReal)) :
    constraintViolation dom g x = ((∑ j : J, (max 0 (r j)) ^ 2 : ℝ) : EReal) := by
  rw [constraintViolation_of_mem hx, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hr j, posPartSq_coe]

end ConstraintViolation

/-! ### 2. Feasible and Infeasible Dominance Relations -/

section Dominance

variable {α : Type*}

/-- Feasible dominance relation `x ≺_f y`: `x ∈ Ω`, `y ∈ Ω`, and `f x < f y`. -/
def FeasDom (f : α → EReal) (Ω : Set α) (x y : α) : Prop :=
  x ∈ Ω ∧ y ∈ Ω ∧ f x < f y

lemma feasDom_def (f : α → EReal) (Ω : Set α) (x y : α) :
    FeasDom f Ω x y = (x ∈ Ω ∧ y ∈ Ω ∧ f x < f y) := by rfl

@[grind =]
lemma feasDom_iff (f : α → EReal) (Ω : Set α) (x y : α) :
    FeasDom f Ω x y ↔ x ∈ Ω ∧ y ∈ Ω ∧ f x < f y := Iff.rfl

/-- `FeasDom f Ω` is irreflexive. -/
theorem feasDom_irrefl (f : α → EReal) (Ω : Set α) (x : α) : ¬ FeasDom f Ω x x :=
  fun h ↦ by exact lt_irrefl (f x) h.2.2

/-- `FeasDom f Ω` is asymmetric. -/
theorem feasDom_asymm {f : α → EReal} {Ω : Set α} {x y : α} (h : FeasDom f Ω x y) :
    ¬ FeasDom f Ω y x := fun hyx ↦ by exact lt_asymm h.2.2 hyx.2.2

/-- `FeasDom f Ω` is transitive. -/
theorem feasDom_trans {f : α → EReal} {Ω : Set α} {x y z : α}
    (hxy : FeasDom f Ω x y) (hyz : FeasDom f Ω y z) : FeasDom f Ω x z := by
  exact ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

/-- Infeasible dominance `x ≺_h y`: `x, y ∈ dom \ Ω`, `f x ≤ f y`, `h x ≤ h y`, one strict. -/
def InfeasDom (f h : α → EReal) (dom Ω : Set α) (x y : α) : Prop :=
  x ∈ dom \ Ω ∧ y ∈ dom \ Ω ∧ f x ≤ f y ∧ h x ≤ h y ∧ (f x < f y ∨ h x < h y)

lemma infeasDom_def (f h : α → EReal) (dom Ω : Set α) (x y : α) :
    InfeasDom f h dom Ω x y =
      (x ∈ dom \ Ω ∧ y ∈ dom \ Ω ∧ f x ≤ f y ∧ h x ≤ h y ∧ (f x < f y ∨ h x < h y)) := by rfl

@[grind =]
lemma infeasDom_iff (f h : α → EReal) (dom Ω : Set α) (x y : α) :
    InfeasDom f h dom Ω x y ↔
      x ∈ dom \ Ω ∧ y ∈ dom \ Ω ∧ f x ≤ f y ∧ h x ≤ h y ∧ (f x < f y ∨ h x < h y) := Iff.rfl

/-- `InfeasDom f h dom Ω` is irreflexive. -/
theorem infeasDom_irrefl (f h : α → EReal) (dom Ω : Set α) (x : α) :
    ¬ InfeasDom f h dom Ω x x := fun hx ↦ by
  rcases hx.2.2.2.2 with hlt | hlt <;> exact lt_irrefl _ hlt

/-- `InfeasDom f h dom Ω` is asymmetric. -/
theorem infeasDom_asymm {f h : α → EReal} {dom Ω : Set α} {x y : α}
    (hxy : InfeasDom f h dom Ω x y) : ¬ InfeasDom f h dom Ω y x := fun hyx ↦ by
  rcases hxy.2.2.2.2 with hlt | hlt
  · exact not_lt_of_ge hyx.2.2.1 hlt
  · exact not_lt_of_ge hyx.2.2.2.1 hlt

/-- `InfeasDom f h dom Ω` is transitive. -/
theorem infeasDom_trans {f h : α → EReal} {dom Ω : Set α} {x y z : α}
    (hxy : InfeasDom f h dom Ω x y) (hyz : InfeasDom f h dom Ω y z) :
    InfeasDom f h dom Ω x z := by
  refine ⟨hxy.1, hyz.2.1, hxy.2.2.1.trans hyz.2.2.1, hxy.2.2.2.1.trans hyz.2.2.2.1, ?_⟩
  rcases hxy.2.2.2.2 with hlt | hlt
  · exact Or.inl (hlt.trans_le hyz.2.2.1)
  · exact Or.inr (hlt.trans_le hyz.2.2.2.1)

end Dominance

/-! ### 3. Progressive Barrier Incumbent Rules, Monotonicity, and Finite Termination -/

section Trajectory

variable {α : Type*}

/-- Lexicographic 5-tuple `(xF.isNone, xI.isNone, f_F, h_I, f_I)` tracking PB progress:
acquiring an incumbent (`none → some`) or reducing `(f_F, h_I, f_I)` strictly decreases it. -/
def pbProgressKey (f h : α → EReal) (xF xI : Option α) :
    Bool ×ₗ Bool ×ₗ EReal ×ₗ EReal ×ₗ EReal :=
  toLex (xF.isNone, toLex (xI.isNone, toLex (xF.elim ⊤ f, toLex (xI.elim ⊤ h, xI.elim ⊤ f))))

lemma pbProgressKey_def (f h : α → EReal) (xF xI : Option α) :
    pbProgressKey f h xF xI = toLex (xF.isNone, toLex (xI.isNone,
      toLex (xF.elim ⊤ f, toLex (xI.elim ⊤ h, xI.elim ⊤ f)))) := by rfl

/-- Explicit lexicographic characterization of strict decrease of `pbProgressKey`. -/
theorem pbProgressKey_lt_iff (f h : α → EReal) (xF₂ xI₂ xF₁ xI₁ : Option α) :
    pbProgressKey f h xF₂ xI₂ < pbProgressKey f h xF₁ xI₁ ↔
      xF₁.isSome < xF₂.isSome ∨ (xF₂.isSome = xF₁.isSome ∧
        (xI₁.isSome < xI₂.isSome ∨ (xI₂.isSome = xI₁.isSome ∧
          (xF₂.elim ⊤ f < xF₁.elim ⊤ f ∨ (xF₂.elim ⊤ f = xF₁.elim ⊤ f ∧
            (xI₂.elim ⊤ h < xI₁.elim ⊤ h ∨
              (xI₂.elim ⊤ h = xI₁.elim ⊤ h ∧ xI₂.elim ⊤ f < xI₁.elim ⊤ f))))))) := by
  have h1 : ∀ a b : Option α, (a.isNone < b.isNone) ↔ b.isSome < a.isSome :=
    fun a b ↦ by cases a <;> cases b <;> simp
  have h2 : ∀ a b : Option α, (a.isNone = b.isNone) ↔ a.isSome = b.isSome :=
    fun a b ↦ by cases a <;> cases b <;> simp
  simp only [pbProgressKey_def, Prod.Lex.toLex_lt_toLex, h1, h2]

/-- Dominating-step predicate for Progressive Barrier: `knownNext` supplies a first feasible
point, a `FeasDom` point, a first infeasible point within `hMax`, or an `InfeasDom` point. -/
def pbIsDom (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) : Prop :=
  (xF = none ∧ ∃ y ∈ knownNext, y ∈ Ω) ∨ (∃ x, xF = some x ∧ ∃ y ∈ knownNext, FeasDom f Ω y x) ∨
  (xI = none ∧ ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y ≤ hMax) ∨
  (∃ x, xI = some x ∧ ∃ y ∈ knownNext, InfeasDom f h dom Ω y x)

lemma pbIsDom_def (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) :
    pbIsDom dom Ω f h hMax knownNext xF xI =
      ((xF = none ∧ ∃ y ∈ knownNext, y ∈ Ω) ∨
      (∃ x, xF = some x ∧ ∃ y ∈ knownNext, FeasDom f Ω y x) ∨
      (xI = none ∧ ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y ≤ hMax) ∨
      (∃ x, xI = some x ∧ ∃ y ∈ knownNext, InfeasDom f h dom Ω y x)) := by rfl

@[grind =]
lemma pbIsDom_iff (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) :
    pbIsDom dom Ω f h hMax knownNext xF xI ↔
      (xF = none ∧ ∃ y ∈ knownNext, y ∈ Ω) ∨
      (∃ x, xF = some x ∧ ∃ y ∈ knownNext, FeasDom f Ω y x) ∨
      (xI = none ∧ ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y ≤ hMax) ∨
      (∃ x, xI = some x ∧ ∃ y ∈ knownNext, InfeasDom f h dom Ω y x) := Iff.rfl

/-- Improving-step predicate for PB: non-dominating, and `knownNext` contains `y ∈ dom \ Ω`
with `h y < h u` for `xI = some u`. -/
def pbIsImp (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) : Prop :=
  ¬ pbIsDom dom Ω f h hMax knownNext xF xI ∧
    ∃ u, xI = some u ∧ ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y < h u

lemma pbIsImp_def (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) :
    pbIsImp dom Ω f h hMax knownNext xF xI =
      (¬ pbIsDom dom Ω f h hMax knownNext xF xI ∧
        ∃ u, xI = some u ∧ ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y < h u) := by rfl

@[grind =]
lemma pbIsImp_iff (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) :
    pbIsImp dom Ω f h hMax knownNext xF xI ↔
      ¬ pbIsDom dom Ω f h hMax knownNext xF xI ∧
        ∃ u, xI = some u ∧ ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y < h u := Iff.rfl

/-- Canonical PB threshold update: `max {h v | v ∈ knownNext ∩ (dom \ Ω), h v < h u}` on
improving steps, and `xI.elim hMax h` otherwise. -/
def pbNextHMax (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) : EReal :=
  @dite EReal (pbIsImp dom Ω f h hMax knownNext xF xI) (Classical.propDecidable _)
    (fun himp ↦
      let S := @Finset.filter α
        (fun v ↦ v ∈ dom \ Ω ∧ h v < h (Classical.choose ((pbIsImp_iff ..).mp himp).2))
        (Classical.decPred _) knownNext
      @dite EReal S.Nonempty (Classical.propDecidable _) (fun hne ↦ S.sup' hne h) (fun _ ↦ hMax))
    (fun _ ↦ xI.elim hMax h)

lemma pbNextHMax_def (dom Ω : Set α) (f h : α → EReal) (hMax : EReal) (knownNext : Finset α)
    (xF xI : Option α) :
    pbNextHMax dom Ω f h hMax knownNext xF xI =
      @dite EReal (pbIsImp dom Ω f h hMax knownNext xF xI) (Classical.propDecidable _)
        (fun himp ↦
          let S := @Finset.filter α
            (fun v ↦ v ∈ dom \ Ω ∧ h v < h (Classical.choose ((pbIsImp_iff ..).mp himp).2))
            (Classical.decPred _) knownNext
          @dite EReal S.Nonempty (Classical.propDecidable _)
            (fun hne ↦ S.sup' hne h) (fun _ ↦ hMax))
        (fun _ ↦ xI.elim hMax h) := by rfl

/-- When the step is not improving, `pbNextHMax` equals `xI.elim hMax h`. -/
theorem pbNextHMax_of_not_imp {dom Ω : Set α} {f h : α → EReal} {hMax : EReal}
    {knownNext : Finset α} {xF xI : Option α}
    (hnot : ¬ pbIsImp dom Ω f h hMax knownNext xF xI) :
    pbNextHMax dom Ω f h hMax knownNext xF xI = xI.elim hMax h :=
  pbNextHMax_def dom Ω f h hMax knownNext xF xI ▸ dite_eq_right hnot

/-- On an improving step with `xI = some u`, `pbNextHMax` is strictly below `h u` and above
at least one `y ∈ knownNext ∩ (dom \ Ω)`. -/
theorem pbNextHMax_spec_of_imp {dom Ω : Set α} {f h : α → EReal} {hMax : EReal}
    {knownNext : Finset α} {xF : Option α} {u : α}
    (himp : pbIsImp dom Ω f h hMax knownNext xF (some u)) :
    pbNextHMax dom Ω f h hMax knownNext xF (some u) < h u ∧
      ∃ y ∈ knownNext, y ∈ dom \ Ω ∧ h y ≤ pbNextHMax dom Ω f h hMax knownNext xF (some u) := by
  have himp' := (pbIsImp_iff ..).mp himp
  have hspec := Classical.choose_spec himp'.2
  have hu_eq : Classical.choose himp'.2 = u := Option.some.inj hspec.1.symm
  obtain ⟨y, hy_mem, hy_diff, hy_lt⟩ := hspec.2
  let S := @Finset.filter α
    (fun v ↦ v ∈ dom \ Ω ∧ h v < h (Classical.choose himp'.2))
    (Classical.decPred _) knownNext
  have hy_in : y ∈ S :=
    (@Finset.mem_filter α _ (Classical.decPred _) knownNext y).mpr ⟨hy_mem, hy_diff, hy_lt⟩
  have hne : S.Nonempty := ⟨y, hy_in⟩
  rw [pbNextHMax_def, dite_eq_left himp, dite_eq_left hne]
  exact ⟨(Finset.sup'_lt_iff hne).mpr fun v hv ↦
    hu_eq ▸ ((@Finset.mem_filter α _ (Classical.decPred _) knownNext v).mp hv).2.2,
    y, hy_mem, hy_diff, Finset.le_sup' h hy_in⟩

/-- Canonical feasible incumbent selector on `s`: `none` if `s ∩ Ω = ∅`, else an `f`-minimizer. -/
def pbSelectFeas (f : α → EReal) (Ω : Set α) (s : Finset α) : Option α :=
  let cand := @Finset.filter α (fun x ↦ x ∈ Ω) (Classical.decPred _) s
  @dite (Option α) cand.Nonempty (Classical.propDecidable _)
    (fun hne ↦ some (Classical.choose (cand.exists_min_image f hne))) (fun _ ↦ none)

lemma pbSelectFeas_def (f : α → EReal) (Ω : Set α) (s : Finset α) :
    pbSelectFeas f Ω s =
      let cand := @Finset.filter α (fun x ↦ x ∈ Ω) (Classical.decPred _) s
      @dite (Option α) cand.Nonempty (Classical.propDecidable _)
        (fun hne ↦ some (Classical.choose (cand.exists_min_image f hne))) (fun _ ↦ none) := by
  rfl

/-- If `pbSelectFeas f Ω s = none`, then no element of `s` lies in `Ω`. -/
theorem pbSelectFeas_eq_none {f : α → EReal} {Ω : Set α} {s : Finset α}
    (hnone : pbSelectFeas f Ω s = none) : ∀ y ∈ s, y ∉ Ω := by
  let cand := @Finset.filter α (fun x ↦ x ∈ Ω) (Classical.decPred _) s
  by_cases hne : cand.Nonempty
  · rw [pbSelectFeas_def, dite_eq_left hne] at hnone; cases hnone
  · exact fun y hy hyΩ ↦ hne ⟨y, (@Finset.mem_filter α _ (Classical.decPred _) s y).mpr ⟨hy, hyΩ⟩⟩

/-- If `pbSelectFeas f Ω s = some x`, then `x` minimizes `f` over `s ∩ Ω`. -/
theorem pbSelectFeas_eq_some {f : α → EReal} {Ω : Set α} {s : Finset α} {x : α}
    (hsome : pbSelectFeas f Ω s = some x) : x ∈ s ∧ x ∈ Ω ∧ ∀ y ∈ s, y ∈ Ω → f x ≤ f y := by
  let cand := @Finset.filter α (fun x ↦ x ∈ Ω) (Classical.decPred _) s
  by_cases hne : cand.Nonempty
  · rw [pbSelectFeas_def, dite_eq_left hne] at hsome
    obtain rfl := Option.some.inj hsome
    have hspec := Classical.choose_spec (cand.exists_min_image f hne)
    obtain ⟨hx_s, hx_Ω⟩ := (@Finset.mem_filter α _ (Classical.decPred _) s _).mp hspec.1
    exact ⟨hx_s, hx_Ω, fun y hy hyΩ ↦
      hspec.2 y ((@Finset.mem_filter α _ (Classical.decPred _) s y).mpr ⟨hy, hyΩ⟩)⟩
  · rw [pbSelectFeas_def, dite_eq_right hne] at hsome; cases hsome

/-- Canonical infeasible incumbent selector on `s` under `hMax`: minimizes `(f, h)` lex. -/
def pbSelectInfeas (f h : α → EReal) (hMax : EReal) (s : Finset α) : Option α :=
  let cand := @Finset.filter α (fun x ↦ 0 < h x ∧ h x ≤ hMax) (Classical.decPred _) s
  @dite (Option α) cand.Nonempty (Classical.propDecidable _)
    (fun hne ↦ some (Classical.choose (cand.exists_min_image (fun x ↦ toLex (f x, h x)) hne)))
    (fun _ ↦ none)

lemma pbSelectInfeas_def (f h : α → EReal) (hMax : EReal) (s : Finset α) :
    pbSelectInfeas f h hMax s =
      let cand := @Finset.filter α (fun x ↦ 0 < h x ∧ h x ≤ hMax) (Classical.decPred _) s
      @dite (Option α) cand.Nonempty (Classical.propDecidable _)
        (fun hne ↦ some (Classical.choose
          (cand.exists_min_image (fun x ↦ toLex (f x, h x)) hne))) (fun _ ↦ none) := by rfl

/-- If `pbSelectInfeas f h hMax s = none`, then every `y ∈ s` with `0 < h y` has `hMax < h y`. -/
theorem pbSelectInfeas_eq_none {f h : α → EReal} {hMax : EReal} {s : Finset α}
    (hnone : pbSelectInfeas f h hMax s = none) : ∀ y ∈ s, 0 < h y → hMax < h y := by
  let cand := @Finset.filter α (fun x ↦ 0 < h x ∧ h x ≤ hMax) (Classical.decPred _) s
  by_cases hne : cand.Nonempty
  · rw [pbSelectInfeas_def, dite_eq_left hne] at hnone; cases hnone
  · intro y hy hy0; by_contra hle
    exact hne ⟨y, (@Finset.mem_filter α _ (Classical.decPred _) s y).mpr
      ⟨hy, hy0, le_of_not_gt hle⟩⟩

/-- If `pbSelectInfeas f h hMax s = some u`, then `u` minimizes `(f, h)` lexicographically over
`{y ∈ s | 0 < h y ∧ h y ≤ hMax}`. -/
theorem pbSelectInfeas_eq_some {f h : α → EReal} {hMax : EReal} {s : Finset α} {u : α}
    (hsome : pbSelectInfeas f h hMax s = some u) :
    u ∈ s ∧ 0 < h u ∧ h u ≤ hMax ∧
      ∀ y ∈ s, 0 < h y → h y ≤ hMax → f u ≤ f y ∧ (f u = f y → h u ≤ h y) := by
  let cand := @Finset.filter α (fun x ↦ 0 < h x ∧ h x ≤ hMax) (Classical.decPred _) s
  by_cases hne : cand.Nonempty
  · rw [pbSelectInfeas_def, dite_eq_left hne] at hsome
    obtain rfl := Option.some.inj hsome
    have hspec := Classical.choose_spec (cand.exists_min_image (fun x ↦ toLex (f x, h x)) hne)
    obtain ⟨hu_s, hu0, hu_max⟩ := (@Finset.mem_filter α _ (Classical.decPred _) s _).mp hspec.1
    refine ⟨hu_s, hu0, hu_max, fun y hy hy0 hy_max ↦ ?_⟩
    have hlex : toLex (f (Classical.choose (cand.exists_min_image (fun x ↦ toLex (f x, h x)) hne)),
        h (Classical.choose (cand.exists_min_image (fun x ↦ toLex (f x, h x)) hne))) ≤
        toLex (f y, h y) :=
      hspec.2 y ((@Finset.mem_filter α _ (Classical.decPred _) s y).mpr ⟨hy, hy0, hy_max⟩)
    exact Prod.Lex.toLex_le_toLex'.mp hlex
  · rw [pbSelectInfeas_def, dite_eq_right hne] at hsome; cases hsome

section Steps

variable {dom Ω : Set α} {f h : α → EReal} {hMax : ℕ → EReal}
  {known : ℕ → Finset α} {xF xI : ℕ → Option α}

private lemma pb_feas_step (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧ ∀ y ∈ known k, y ∈ Ω → f x ≤ f y)
    (k : ℕ) : (xF k).isSome ≤ (xF (k + 1)).isSome ∧ (xF (k + 1)).elim ⊤ f ≤ (xF k).elim ⊤ f := by
  cases hfk : xF k with
  | none => simp
  | some x =>
    obtain ⟨hx_mem, hx_Ω, _⟩ := hxF_some k x hfk
    cases hfk1 : xF (k + 1) with
    | none => exact absurd hx_Ω (hxF_none (k + 1) hfk1 x (hknown_mono k hx_mem))
    | some y => exact ⟨le_rfl, (hxF_some (k + 1) y hfk1).2.2 x (hknown_mono k hx_mem) hx_Ω⟩

/-- Feasible-incumbent presence `(xF k).isSome` is monotone non-decreasing along a Progressive
Barrier trajectory (equivalently, `(xF k).isNone` is antitone). -/
theorem pb_feas_isSome_mono (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧ ∀ y ∈ known k, y ∈ Ω → f x ≤ f y) :
    Monotone (fun k ↦ (xF k).isSome) :=
  monotone_nat_of_le_succ fun k ↦ (pb_feas_step hknown_mono hxF_none hxF_some k).1

/-- Feasible-incumbent objective values `(xF k).elim ⊤ f` are monotone non-increasing along a
Progressive Barrier trajectory. -/
theorem pb_feas_antitone (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧ ∀ y ∈ known k, y ∈ Ω → f x ≤ f y) :
    Antitone (fun k ↦ (xF k).elim ⊤ f) :=
  antitone_nat_of_succ_le fun k ↦ (pb_feas_step hknown_mono hxF_none hxF_some k).2

/-- Barrier thresholds `hMax k` are monotone non-increasing along a PB trajectory. -/
theorem pb_hMax_antitone (hxI_some : ∀ k u, xI k = some u → h u ≤ hMax k)
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u)
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) : Antitone hMax := by
  classical
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases himp : pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k)
  · obtain ⟨u, hu, _⟩ := himp.2
    exact (hhMax_imp k u himp hu).le.trans (hxI_some k u hu)
  · rw [hhMax_nonimp k himp]
    cases hik : xI k with | none => exact le_rfl | some u => exact hxI_some k u hik

private lemma pb_infeas_some_of_mem {k : ℕ} {y : α}
    (hxI_none : xI (k + 1) = none → ∀ z ∈ known (k + 1), 0 < h z → hMax (k + 1) < h z)
    (hy_mem : y ∈ known (k + 1)) (hy0 : 0 < h y) (hy_le : h y ≤ hMax (k + 1)) :
    ∃ v, xI (k + 1) = some v := by
  cases hx : xI (k + 1) with
  | none => exact absurd hy_le (not_le_of_gt (hxI_none hx y hy_mem hy0))
  | some v => exact ⟨v, rfl⟩

private lemma pb_infeas_lex_step (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) (k : ℕ) :
    (xI k).isSome ≤ (xI (k + 1)).isSome ∧
      toLex ((xI (k + 1)).elim ⊤ h, (xI (k + 1)).elim ⊤ f) ≤
        toLex ((xI k).elim ⊤ h, (xI k).elim ⊤ f) := by
  classical
  cases hik : xI k with
  | none =>
    cases hik1 : xI (k + 1) with
    | none => exact ⟨le_rfl, le_rfl⟩
    | some v =>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_le, Option.elim_some,
        Option.elim_none, Prod.Lex.toLex_le_toLex, true_and]
      exact (lt_or_eq_of_le (le_top : h v ≤ ⊤)).imp id (fun heq ↦ ⟨heq, le_top⟩)
  | some u =>
    obtain ⟨hu_mem, hu_pos, _, _⟩ := hxI_some k u hik
    by_cases himp : pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k)
    · obtain ⟨hlt, y, hy_mem, hy_diff, hy_le⟩ := hhMax_imp k u himp hik
      obtain ⟨v, hik1⟩ := pb_infeas_some_of_mem (hxI_none (k + 1)) hy_mem (hh_pos y hy_diff) hy_le
      rw [hik1]
      exact ⟨le_rfl, Prod.Lex.toLex_le_toLex.mpr
        (Or.inl ((hxI_some (k + 1) v hik1).2.2.1.trans_lt hlt))⟩
    · have hmax_eq : hMax (k + 1) = h u := by simpa [hik] using hhMax_nonimp k himp
      obtain ⟨v, hik1⟩ :=
        pb_infeas_some_of_mem (hxI_none (k + 1)) (hknown_mono k hu_mem) hu_pos hmax_eq.ge
      rw [hik1]
      refine ⟨le_rfl, Prod.Lex.toLex_le_toLex'.mpr ⟨?_, fun _ ↦ ?_⟩⟩
      · dsimp only [Option.elim_some]; exact hmax_eq ▸ (hxI_some (k + 1) v hik1).2.2.1
      · exact ((hxI_some (k + 1) v hik1).2.2.2 u (hknown_mono k hu_mem) hu_pos hmax_eq.ge).1

/-- Infeasible-incumbent presence `(xI k).isSome` is monotone non-decreasing along a Progressive
Barrier trajectory (equivalently, `(xI k).isNone` is antitone). -/
theorem pb_infeas_isSome_mono (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) : Monotone (fun k ↦ (xI k).isSome) :=
  monotone_nat_of_le_succ fun k ↦
    (pb_infeas_lex_step hh_pos hknown_mono hxI_none hxI_some hhMax_imp hhMax_nonimp k).1

/-- Infeasible-incumbent lexicographic `(violation, objective)` pair
`toLex ((xI k).elim ⊤ h, (xI k).elim ⊤ f)` is monotone non-increasing along a Progressive Barrier
trajectory. -/
theorem pb_infeas_lex_antitone (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) :
    Antitone (fun k ↦ toLex ((xI k).elim ⊤ h, (xI k).elim ⊤ f)) :=
  antitone_nat_of_succ_le fun k ↦
    (pb_infeas_lex_step hh_pos hknown_mono hxI_none hxI_some hhMax_imp hhMax_nonimp k).2

/-- Infeasible-incumbent violation values `(xI k).elim ⊤ h` are monotone non-increasing along a
Progressive Barrier trajectory. -/
theorem pb_infeas_h_antitone (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) : Antitone (fun k ↦ (xI k).elim ⊤ h) :=
  antitone_nat_of_succ_le fun k ↦ Prod.Lex.monotone_fst _ _
    (pb_infeas_lex_step hh_pos hknown_mono hxI_none hxI_some hhMax_imp hhMax_nonimp k).2

/-- The lexicographic progress key `pbProgressKey` is monotone non-increasing along every
Progressive Barrier trajectory. -/
theorem pb_progressKey_antitone (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧ ∀ y ∈ known k, y ∈ Ω → f x ≤ f y)
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) :
    Antitone (fun k ↦ pbProgressKey f h (xF k) (xI k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨hf_some, hf_val⟩ := pb_feas_step hknown_mono hxF_none hxF_some k
  obtain ⟨hi_some, hi_lex⟩ :=
    pb_infeas_lex_step hh_pos hknown_mono hxI_none hxI_some hhMax_imp hhMax_nonimp k
  have hnone : ∀ {a b : Option α}, a.isSome ≤ b.isSome → b.isNone ≤ a.isNone := fun {a b} hab ↦ by
    cases a <;> cases b <;> simp only [Option.isSome_none, Option.isSome_some,
      Option.isNone_none, Option.isNone_some] at hab ⊢
    exacts [le_rfl, Bool.false_le _, absurd hab (by decide), le_rfl]
  exact Prod.Lex.toLex_le_toLex'.mpr ⟨hnone hf_some, fun _ ↦
    Prod.Lex.toLex_le_toLex'.mpr ⟨hnone hi_some, fun _ ↦
      Prod.Lex.toLex_le_toLex'.mpr ⟨hf_val, fun _ ↦ hi_lex⟩⟩⟩

private lemma pb_lift_tail {xF₀ xF₁ xI₀ xI₁ : Option α}
    (hf_some : xF₀.isSome ≤ xF₁.isSome) (hf_val : xF₁.elim ⊤ f ≤ xF₀.elim ⊤ f)
    {u v : α} (hik : xI₀ = some u) (hik1 : xI₁ = some v)
    (htail : h v < h u ∨ (h v = h u ∧ f v < f u)) :
    pbProgressKey f h xF₁ xI₁ < pbProgressKey f h xF₀ xI₀ := by
  rw [pbProgressKey_lt_iff]
  rcases lt_or_eq_of_le hf_some with hf_lt | hf_eq
  · exact Or.inl hf_lt
  · refine Or.inr ⟨hf_eq.symm, Or.inr ⟨by simp [hik, hik1], ?_⟩⟩
    rcases lt_or_eq_of_le hf_val with hfval_lt | hfval_eq
    · exact Or.inl hfval_lt
    · exact Or.inr ⟨hfval_eq, by simpa [hik, hik1] using htail⟩

/-- Every dominating or improving step strictly improves `pbProgressKey` lexicographically. -/
theorem pb_progressKey_strict_of_dom_or_imp (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧ ∀ y ∈ known k, y ∈ Ω → f x ≤ f y)
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) {k : ℕ}
    (hsucc : pbIsDom dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) ∨
      pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k)) :
    pbProgressKey f h (xF (k + 1)) (xI (k + 1)) < pbProgressKey f h (xF k) (xI k) := by
  have hfeas := pb_feas_step hknown_mono hxF_none hxF_some k
  have hinfeas := pb_infeas_lex_step hh_pos hknown_mono hxI_none hxI_some hhMax_imp hhMax_nonimp k
  rcases hsucc with hdom | himp
  · rcases hdom with ⟨hf_none, y, hy_mem, hy_Ω⟩ | ⟨x, hf_some, y, hy_mem, hy_dom⟩ |
        ⟨hi_none, y, hy_mem, hy_diff, hy_le⟩ | ⟨u, hi_some, y, hy_mem, hy_dom⟩
    · rw [pbProgressKey_lt_iff]
      cases hfk1 : xF (k + 1) with
      | none => exact absurd hy_Ω (hxF_none (k + 1) hfk1 y hy_mem)
      | some _ => left; simp [hf_none]
    · rw [pbProgressKey_lt_iff]
      obtain ⟨x', hfk1⟩ : ∃ x', xF (k + 1) = some x' := by
        cases hx : xF (k + 1) with
        | none => exact absurd (by simpa [hf_some, hx] using hfeas.1) (by decide)
        | some x' => exact ⟨x', rfl⟩
      have hflt := ((hxF_some (k + 1) x' hfk1).2.2 y hy_mem hy_dom.1).trans_lt hy_dom.2.2
      refine Or.inr ⟨by simp [hf_some, hfk1], ?_⟩
      exact (lt_or_eq_of_le hinfeas.1).imp id
        (fun hi_eq ↦ ⟨hi_eq.symm, Or.inl (by simpa [hf_some, hfk1] using hflt)⟩)
    · have hnot_imp : ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) :=
        fun hi ↦ hi.1 (Or.inr (Or.inr (Or.inl ⟨hi_none, y, hy_mem, hy_diff, hy_le⟩)))
      have hmax_eq : hMax (k + 1) = hMax k := by simpa [hi_none] using hhMax_nonimp k hnot_imp
      obtain ⟨u', hik1⟩ := pb_infeas_some_of_mem (hxI_none (k + 1)) hy_mem (hh_pos y hy_diff)
        (hmax_eq.symm ▸ hy_le)
      rw [pbProgressKey_lt_iff]
      exact (lt_or_eq_of_le hfeas.1).imp id
        (fun hf_eq ↦ ⟨hf_eq.symm, Or.inl (by simp [hi_none, hik1])⟩)
    · have hnot_imp : ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) :=
        fun hi ↦ hi.1 (Or.inr (Or.inr (Or.inr ⟨u, hi_some, y, hy_mem, hy_dom⟩)))
      have hmax_eq : hMax (k + 1) = h u := by simpa [hi_some] using hhMax_nonimp k hnot_imp
      obtain ⟨v, hik1⟩ := pb_infeas_some_of_mem (hxI_none (k + 1)) hy_mem
        (hh_pos y hy_dom.1) (hmax_eq.symm ▸ hy_dom.2.2.2.1)
      obtain ⟨_, _, hv_le, hv_min⟩ := hxI_some (k + 1) v hik1
      obtain ⟨hfvy, hfvy_eq⟩ := hv_min y hy_mem (hh_pos y hy_dom.1) (hmax_eq ▸ hy_dom.2.2.2.1)
      refine pb_lift_tail hfeas.1 hfeas.2 hi_some hik1 ?_
      rcases lt_or_eq_of_le (hmax_eq ▸ hv_le : h v ≤ h u) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, lt_of_le_of_ne (hfvy.trans hy_dom.2.2.1) fun hfeq ↦ ?_⟩
        have hfyu : f y = f u := le_antisymm hy_dom.2.2.1 (hfeq ▸ hfvy)
        have hhy_eq : h y = h u := le_antisymm hy_dom.2.2.2.1 (heq ▸ hfvy_eq (hfeq.trans hfyu.symm))
        rcases hy_dom.2.2.2.2 with hfl | hhl <;> [exact hfl.ne hfyu; exact hhl.ne hhy_eq]
  · have h_imp := himp
    obtain ⟨_, u, hi_some, _⟩ := h_imp
    obtain ⟨hlt, z, hz_mem, hz_diff, hz_le⟩ := hhMax_imp k u himp hi_some
    obtain ⟨v, hik1⟩ := pb_infeas_some_of_mem (hxI_none (k + 1)) hz_mem (hh_pos z hz_diff) hz_le
    exact pb_lift_tail hfeas.1 hfeas.2 hi_some hik1
      (Or.inl ((hxI_some (k + 1) v hik1).2.2.1.trans_lt hlt))

/-- If the ranges of `xF` and `xI` along a Progressive Barrier trajectory lie in a finite set
`S : Finset α`, then only finitely many iterations can be dominating or improving. -/
theorem pb_finite_successful_of_finite_range (hh_pos : ∀ x ∈ dom \ Ω, 0 < h x)
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧ ∀ y ∈ known k, y ∈ Ω → f x ≤ f y)
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < h y → h y ≤ hMax k → f u ≤ f y ∧ (f u = f y → h u ≤ h y))
    (hhMax_imp : ∀ k u, pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      xI k = some u → hMax (k + 1) < h u ∧ ∃ y ∈ known (k + 1), y ∈ dom \ Ω ∧ h y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) h) {S : Finset α}
    (hxF_range : ∀ k x, xF k = some x → x ∈ S) (hxI_range : ∀ k u, xI k = some u → u ∈ S) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ¬ pbIsDom dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) ∧
      ¬ pbIsImp dom Ω f h (hMax k) (known (k + 1)) (xF k) (xI k) := by
  classical
  let φ : ℕ → Bool ×ₗ Bool ×ₗ EReal ×ₗ EReal ×ₗ EReal := fun k ↦ pbProgressKey f h (xF k) (xI k)
  let optS : Finset (Option α) := insert none (S.image some)
  let keys := (optS ×ˢ optS).image fun p ↦ pbProgressKey f h p.1 p.2
  have hmem : ∀ o : Option α, (∀ x, o = some x → x ∈ S) → o ∈ optS := fun o ho ↦ match o with
    | none => Finset.mem_insert_self none _
    | some x => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, ho x rfl, rfl⟩)
  have hsub : Set.range φ ⊆ (keys : Set _) := by
    rintro _ ⟨k, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(xF k, xI k), Finset.mem_product.mpr ⟨hmem _ (hxF_range k), hmem _ (hxI_range k)⟩, rfl⟩)
  obtain ⟨_, ⟨K₀, rfl⟩, hmin⟩ :=
    Set.exists_min_image (Set.range φ) id (keys.finite_toSet.subset hsub) ⟨φ 0, 0, rfl⟩
  have hanti := pb_progressKey_antitone hh_pos hknown_mono hxF_none hxF_some
    hxI_none hxI_some hhMax_imp hhMax_nonimp
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hnot_lt : ¬ (φ (k + 1) < φ k) :=
    not_lt_of_ge ((hanti hk).trans (hmin (φ (k + 1)) ⟨k + 1, rfl⟩))
  refine ⟨fun hdom ↦ hnot_lt ?_, fun himp ↦ hnot_lt ?_⟩
  · exact pb_progressKey_strict_of_dom_or_imp hh_pos hknown_mono hxF_none hxF_some hxI_none
      hxI_some hhMax_imp hhMax_nonimp (Or.inl hdom)
  · exact pb_progressKey_strict_of_dom_or_imp hh_pos hknown_mono hxF_none hxF_some hxI_none
      hxI_some hhMax_imp hhMax_nonimp (Or.inr himp)

end Steps

/-- Specialization of `pb_finite_successful_of_finite_range` to `Ω = feasibleSet dom g` and
`h = constraintViolation dom g`. -/
theorem pb_finite_successful_of_constraints {J : Type*} [Fintype J] {dom : Set α}
    {g : J → α → EReal} {f : α → EReal} {hMax : ℕ → EReal} {known : ℕ → Finset α}
    {xF xI : ℕ → Option α}
    (hknown_mono : ∀ k, known k ⊆ known (k + 1))
    (hxF_none : ∀ k, xF k = none → ∀ y ∈ known k, y ∉ feasibleSet dom g)
    (hxF_some : ∀ k x, xF k = some x → x ∈ known k ∧ x ∈ feasibleSet dom g ∧
      ∀ y ∈ known k, y ∈ feasibleSet dom g → f x ≤ f y)
    (hxI_none : ∀ k, xI k = none → ∀ y ∈ known k, 0 < constraintViolation dom g y →
      hMax k < constraintViolation dom g y)
    (hxI_some : ∀ k u, xI k = some u → u ∈ known k ∧ 0 < constraintViolation dom g u ∧
      constraintViolation dom g u ≤ hMax k ∧
      ∀ y ∈ known k, 0 < constraintViolation dom g y → constraintViolation dom g y ≤ hMax k →
        f u ≤ f y ∧ (f u = f y → constraintViolation dom g u ≤ constraintViolation dom g y))
    (hhMax_imp : ∀ k u, pbIsImp dom (feasibleSet dom g) f (constraintViolation dom g) (hMax k)
      (known (k + 1)) (xF k) (xI k) → xI k = some u → hMax (k + 1) < constraintViolation dom g u ∧
      ∃ y ∈ known (k + 1), y ∈ dom \ feasibleSet dom g ∧ constraintViolation dom g y ≤ hMax (k + 1))
    (hhMax_nonimp : ∀ k, ¬ pbIsImp dom (feasibleSet dom g) f (constraintViolation dom g) (hMax k)
      (known (k + 1)) (xF k) (xI k) →
      hMax (k + 1) = (xI k).elim (hMax k) (constraintViolation dom g)) {S : Finset α}
    (hxF_range : ∀ k x, xF k = some x → x ∈ S) (hxI_range : ∀ k u, xI k = some u → u ∈ S) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ¬ pbIsDom dom (feasibleSet dom g) f (constraintViolation dom g) (hMax k) (known (k + 1))
        (xF k) (xI k) ∧
      ¬ pbIsImp dom (feasibleSet dom g) f (constraintViolation dom g) (hMax k) (known (k + 1))
        (xF k) (xI k) :=
  pb_finite_successful_of_finite_range
    (fun _ hx ↦ (constraintViolation_pos_iff_mem_diff hx.1).mpr hx.2)
    hknown_mono hxF_none hxF_some hxI_none hxI_some hhMax_imp hhMax_nonimp hxF_range hxI_range

end Trajectory

/-! ### 4. Concrete Witnesses on `ℝ` -/

section Witnesses

/-- Single constraint `g 0 x = -x` on `ℝ`, yielding feasible set `Set.Ici 0` and violation
`0` on `x ≥ 0` and `x ^ 2` on `x < 0`. -/
def quadConstraint : Fin 1 → ℝ → EReal := fun _ x ↦ ((-x : ℝ) : EReal)

/-- Quadratic test objective `f x = (x + 2) ^ 2` on `ℝ`. -/
def quadObj : ℝ → EReal := fun x ↦ (((x + 2) ^ 2 : ℝ) : EReal)

@[simp]
theorem feasibleSet_quadConstraint : feasibleSet Set.univ quadConstraint = Set.Ici (0 : ℝ) := by
  ext x; rw [mem_feasibleSet_iff]; simp [quadConstraint]

theorem constraintViolation_quadConstraint_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    constraintViolation Set.univ quadConstraint x = 0 := by
  rw [constraintViolation_eq_zero_iff, feasibleSet_quadConstraint]; exact hx

theorem constraintViolation_quadConstraint_of_neg {x : ℝ} (hx : x < 0) :
    constraintViolation Set.univ quadConstraint x = ((x ^ 2 : ℝ) : EReal) := by
  rw [constraintViolation_eq_sum_coe (Set.mem_univ x) (fun _ ↦ -x) (fun _ ↦ rfl)]
  have hmax : max (0 : ℝ) (-x) = -x := max_eq_right (neg_nonneg.mpr hx.le)
  simp [hmax]

private lemma quad_viol_neg {x : ℝ} (hx : x < 0) {n : ℕ} (hn : x ^ 2 = (n : ℝ)) :
    constraintViolation Set.univ quadConstraint x = (n : EReal) := by
  rw [constraintViolation_quadConstraint_of_neg hx, hn, EReal.coe_natCast]

/-- Positive feasible dominance witness: `0 ≺_f 1` for `quadObj`. -/
private theorem feasDom_quad_witness :
    FeasDom quadObj (feasibleSet Set.univ quadConstraint) 0 1 := by
  rw [feasDom_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [quadObj, EReal.coe_lt_coe_iff]; norm_num

/-- Negative feasible dominance witness: `-2` has smaller objective than `0` but is infeasible. -/
private theorem not_feasDom_quad_infeasible_witness :
    ¬ FeasDom quadObj (feasibleSet Set.univ quadConstraint) (-2) 0 := fun h ↦ by
  have hm : (-2 : ℝ) ∈ Set.Ici (0 : ℝ) := feasibleSet_quadConstraint ▸ h.1
  norm_num at hm

/-- Positive infeasible dominance witness (equal `f`, strictly smaller `h`): `-1 ≺_h -3`. -/
private theorem infeasDom_quad_witness :
    InfeasDom quadObj (constraintViolation Set.univ quadConstraint) Set.univ
      (feasibleSet Set.univ quadConstraint) (-1) (-3) := by
  have h1 := quad_viol_neg (x := -1) (by norm_num) (by norm_num : (-1 : ℝ) ^ 2 = (1 : ℕ))
  have h3 := quad_viol_neg (x := -3) (by norm_num) (by norm_num : (-3 : ℝ) ^ 2 = (9 : ℕ))
  rw [infeasDom_iff]
  refine ⟨⟨Set.mem_univ _, by simp⟩, ⟨Set.mem_univ _, by simp⟩, ?_, ?_, Or.inr ?_⟩
  · simp only [quadObj, EReal.coe_le_coe_iff]; norm_num
  · rw [h1, h3]; norm_num
  · rw [h1, h3]; norm_num

/-- Non-dominance trade-off witness: `-1` has smaller violation (`1 < 4`) while `-2` has smaller
objective (`0 < 1`), so neither dominates the other under `InfeasDom`. -/
private theorem not_infeasDom_quad_tradeoff_witness :
    ¬ InfeasDom quadObj (constraintViolation Set.univ quadConstraint) Set.univ
        (feasibleSet Set.univ quadConstraint) (-1) (-2) ∧
    ¬ InfeasDom quadObj (constraintViolation Set.univ quadConstraint) Set.univ
        (feasibleSet Set.univ quadConstraint) (-2) (-1) := by
  have h1 := quad_viol_neg (x := -1) (by norm_num) (by norm_num : (-1 : ℝ) ^ 2 = (1 : ℕ))
  have h2 := quad_viol_neg (x := -2) (by norm_num) (by norm_num : (-2 : ℝ) ^ 2 = (4 : ℕ))
  refine ⟨fun h12 ↦ ?_, fun h21 ↦ ?_⟩
  · have hf := h12.2.2.1; simp only [quadObj, EReal.coe_le_coe_iff] at hf; norm_num at hf
  · have hh := h21.2.2.2.1; rw [h2, h1] at hh; norm_num at hh

private def witnessKnown : ℕ → Finset ℝ | 0 => {-2} | 1 => {-2, -1} | _ + 2 => {-2, -1, 0}

private def witnessXF : ℕ → Option ℝ | 0 => none | 1 => none | _ + 2 => some 0

private def witnessXI : ℕ → Option ℝ | 0 => some (-2) | _ + 1 => some (-1)

private def witnessHMax : ℕ → EReal | 0 => ⊤ | _ + 1 => (1 : EReal)

/-- Concrete Progressive Barrier trajectory witness on `ℝ`: satisfies all trajectory axioms
(H2)–(H5) and finite incumbent range `S = {-2, -1, 0}` of `pb_finite_successful_of_constraints`,
exhibits an initial improving step (`-2 → -1`, where `f` rises `0 → 1` and `h` drops `4 → 1`) and
a dominating step acquiring feasible `0`, and terminates with unsuccessful iterations for all
`k ≥ 2`. -/
private theorem pb_quad_trajectory_witness :
    ∃ (known : ℕ → Finset ℝ) (xF xI : ℕ → Option ℝ) (hMax : ℕ → EReal) (S : Finset ℝ),
      let Ω := feasibleSet Set.univ quadConstraint
      let h := constraintViolation Set.univ quadConstraint
      (∀ k, known k ⊆ known (k + 1)) ∧
      (∀ k, xF k = none → ∀ y ∈ known k, y ∉ Ω) ∧
      (∀ k x, xF k = some x → x ∈ known k ∧ x ∈ Ω ∧
        ∀ y ∈ known k, y ∈ Ω → quadObj x ≤ quadObj y) ∧
      (∀ k, xI k = none → ∀ y ∈ known k, 0 < h y → hMax k < h y) ∧
      (∀ k u, xI k = some u → u ∈ known k ∧ 0 < h u ∧ h u ≤ hMax k ∧
        ∀ y ∈ known k, 0 < h y → h y ≤ hMax k →
          quadObj u ≤ quadObj y ∧ (quadObj u = quadObj y → h u ≤ h y)) ∧
      (∀ k u, pbIsImp Set.univ Ω quadObj h (hMax k) (known (k + 1)) (xF k) (xI k) →
        xI k = some u → hMax (k + 1) < h u ∧
          ∃ y ∈ known (k + 1), y ∈ Set.univ \ Ω ∧ h y ≤ hMax (k + 1)) ∧
      (∀ k, ¬ pbIsImp Set.univ Ω quadObj h (hMax k) (known (k + 1)) (xF k) (xI k) →
        hMax (k + 1) = (xI k).elim (hMax k) h) ∧
      (∀ k x, xF k = some x → x ∈ S) ∧
      (∀ k u, xI k = some u → u ∈ S) ∧
      pbIsImp Set.univ Ω quadObj h (hMax 0) (known 1) (xF 0) (xI 0) ∧
      pbIsDom Set.univ Ω quadObj h (hMax 1) (known 2) (xF 1) (xI 1) ∧
      (∀ k ≥ 2,
        ¬ pbIsDom Set.univ Ω quadObj h (hMax k) (known (k + 1)) (xF k) (xI k) ∧
        ¬ pbIsImp Set.univ Ω quadObj h (hMax k) (known (k + 1)) (xF k) (xI k)) ∧
      ∃ K₀ : ℕ, ∀ k ≥ K₀,
        ¬ pbIsDom Set.univ Ω quadObj h (hMax k) (known (k + 1)) (xF k) (xI k) ∧
        ¬ pbIsImp Set.univ Ω quadObj h (hMax k) (known (k + 1)) (xF k) (xI k) := by
  have hm1 := quad_viol_neg (x := -1) (by norm_num) (by norm_num : (-1 : ℝ) ^ 2 = (1 : ℕ))
  have hm2 := quad_viol_neg (x := -2) (by norm_num) (by norm_num : (-2 : ℝ) ^ 2 = (4 : ℕ))
  have h0 : constraintViolation Set.univ quadConstraint 0 = 0 :=
    constraintViolation_quadConstraint_of_nonneg le_rfl
  have himp0 : pbIsImp Set.univ (feasibleSet Set.univ quadConstraint) quadObj
      (constraintViolation Set.univ quadConstraint) (witnessHMax 0) (witnessKnown 1)
      (witnessXF 0) (witnessXI 0) := by
    refine ⟨?_, -2, rfl, -1, by simp [witnessKnown], ⟨Set.mem_univ _, by simp⟩, ?_⟩
    · simp only [pbIsDom_iff, witnessXF, witnessXI, witnessKnown, Finset.mem_insert,
        Finset.mem_singleton, feasibleSet_quadConstraint, mem_Ici, exists_eq_or_imp,
        exists_eq_left, Option.some.injEq, exists_eq_left', infeasDom_iff]
      rintro (⟨_, hle⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩ | hself | h12)
      · rcases hle with hle | hle <;> norm_num at hle
      · cases hne
      · cases hne
      · exact infeasDom_irrefl quadObj (constraintViolation Set.univ quadConstraint)
          Set.univ (Set.Ici 0) (-2) hself
      · have hf := h12.2.2.1; simp only [quadObj, EReal.coe_le_coe_iff] at hf; norm_num at hf
    · rw [hm1, hm2]; norm_num
  have hdom1 : pbIsDom Set.univ (feasibleSet Set.univ quadConstraint) quadObj
      (constraintViolation Set.univ quadConstraint) (witnessHMax 1) (witnessKnown 2)
      (witnessXF 1) (witnessXI 1) := Or.inl ⟨rfl, 0, by simp [witnessKnown], by simp⟩
  have hmono : ∀ k, witnessKnown k ⊆ witnessKnown (k + 1) := fun k y hy ↦ by
    rcases k with _ | _ | k <;> simp only [witnessKnown, Finset.mem_insert,
      Finset.mem_singleton] at hy ⊢ <;> tauto
  have hxF_none : ∀ k, witnessXF k = none →
      ∀ y ∈ witnessKnown k, y ∉ feasibleSet Set.univ quadConstraint := fun k hk y hy ↦ by
    rcases k with _ | _ | k
    · simp only [witnessKnown, Finset.mem_singleton] at hy; subst hy; simp
    · simp only [witnessKnown, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp
    · simp [witnessXF] at hk
  have hxF_some : ∀ k x, witnessXF k = some x → x ∈ witnessKnown k ∧
      x ∈ feasibleSet Set.univ quadConstraint ∧
      ∀ y ∈ witnessKnown k, y ∈ feasibleSet Set.univ quadConstraint → quadObj x ≤ quadObj y := by
    intro k x hx; rcases k with _ | _ | k <;> simp only [witnessXF] at hx
    · cases hx
    · cases hx
    · obtain rfl := Option.some.inj hx
      refine ⟨by simp [witnessKnown], by simp, fun y hy hy_feas ↦ ?_⟩
      simp only [witnessKnown, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> try exact le_rfl
      all_goals (simp at hy_feas; norm_num at hy_feas)
  have hxI_none : ∀ k, witnessXI k = none → ∀ y ∈ witnessKnown k,
      0 < constraintViolation Set.univ quadConstraint y →
      witnessHMax k < constraintViolation Set.univ quadConstraint y := fun k hk ↦ by
    cases k <;> simp [witnessXI] at hk
  have hxI_some : ∀ k u, witnessXI k = some u → u ∈ witnessKnown k ∧
      0 < constraintViolation Set.univ quadConstraint u ∧
      constraintViolation Set.univ quadConstraint u ≤ witnessHMax k ∧
      ∀ y ∈ witnessKnown k, 0 < constraintViolation Set.univ quadConstraint y →
        constraintViolation Set.univ quadConstraint y ≤ witnessHMax k →
        quadObj u ≤ quadObj y ∧ (quadObj u = quadObj y →
          constraintViolation Set.univ quadConstraint u ≤
            constraintViolation Set.univ quadConstraint y) := by
    intro k u hu
    rcases k with _ | k
    · simp only [witnessXI, Option.some.injEq] at hu; subst hu
      refine ⟨by simp [witnessKnown], hm2 ▸ by norm_num, le_top, fun y hy _ _ ↦ ?_⟩
      simp only [witnessKnown, Finset.mem_singleton] at hy; subst hy; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
    · simp only [witnessXI, Option.some.injEq] at hu; subst hu
      refine ⟨by rcases k with _ | _k <;> simp [witnessKnown], hm1 ▸ by norm_num,
        by rw [hm1]; simp [witnessHMax], fun y hy hy0 hy_le ↦ ?_⟩
      rcases k with _ | k <;> simp only [witnessKnown, Finset.mem_insert,
        Finset.mem_singleton] at hy
      · rcases hy with rfl | rfl
        · rw [hm2] at hy_le; simp [witnessHMax] at hy_le
        · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      · rcases hy with rfl | rfl | rfl
        · rw [hm2] at hy_le; simp [witnessHMax] at hy_le
        · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
        · rw [h0] at hy0; exact absurd hy0 (lt_irrefl 0)
  have hhMax_imp : ∀ k u,
      pbIsImp Set.univ (feasibleSet Set.univ quadConstraint) quadObj
        (constraintViolation Set.univ quadConstraint) (witnessHMax k) (witnessKnown (k + 1))
        (witnessXF k) (witnessXI k) →
      witnessXI k = some u →
      witnessHMax (k + 1) < constraintViolation Set.univ quadConstraint u ∧
      ∃ y ∈ witnessKnown (k + 1), y ∈ Set.univ \ feasibleSet Set.univ quadConstraint ∧
        constraintViolation Set.univ quadConstraint y ≤ witnessHMax (k + 1) := by
    intro k u himp hu
    rcases k with _ | k
    · simp only [witnessXI, Option.some.injEq] at hu; subst hu
      exact ⟨by rw [hm2]; simp [witnessHMax], -1, by simp [witnessKnown],
        ⟨Set.mem_univ _, by simp⟩, by rw [hm1]; simp [witnessHMax]⟩
    · exfalso; apply himp.1
      rcases k with _ | k
      · exact hdom1
      · obtain ⟨w, hw, y, hy_mem, hy_diff, hy_lt⟩ := himp.2
        simp only [witnessXI, Option.some.injEq] at hw
        rw [← hw] at hy_lt
        simp only [witnessKnown, Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | rfl | rfl
        · rw [hm2, hm1] at hy_lt; norm_num at hy_lt
        · exact absurd hy_lt (lt_irrefl _)
        · exact absurd (by simp : (0 : ℝ) ∈ feasibleSet Set.univ quadConstraint) hy_diff.2
  have hhMax_nonimp : ∀ k,
      ¬ pbIsImp Set.univ (feasibleSet Set.univ quadConstraint) quadObj
        (constraintViolation Set.univ quadConstraint) (witnessHMax k) (witnessKnown (k + 1))
        (witnessXF k) (witnessXI k) →
      witnessHMax (k + 1) =
        (witnessXI k).elim (witnessHMax k) (constraintViolation Set.univ quadConstraint) := by
    intro k hnot_imp; rcases k with _ | k
    · exact absurd himp0 hnot_imp
    · dsimp only [witnessXI, Option.elim_some]; rw [hm1]; simp [witnessHMax]
  have hxF_S : ∀ k x, witnessXF k = some x → x ∈ ({-2, -1, 0} : Finset ℝ) := fun k x hx ↦ by
    rcases k with _ | _ | k <;> simp only [witnessXF, Option.some.injEq] at hx
    · cases hx
    · cases hx
    · subst hx; simp
  have hxI_S : ∀ k u, witnessXI k = some u → u ∈ ({-2, -1, 0} : Finset ℝ) := fun k u hu ↦ by
    rcases k with _ | k <;> simp only [witnessXI, Option.some.injEq] at hu <;> subst hu <;> simp
  have hunsucc_ge2 : ∀ k ≥ 2,
      ¬ pbIsDom Set.univ (feasibleSet Set.univ quadConstraint) quadObj
          (constraintViolation Set.univ quadConstraint) (witnessHMax k) (witnessKnown (k + 1))
          (witnessXF k) (witnessXI k) ∧
      ¬ pbIsImp Set.univ (feasibleSet Set.univ quadConstraint) quadObj
          (constraintViolation Set.univ quadConstraint) (witnessHMax k) (witnessKnown (k + 1))
          (witnessXF k) (witnessXI k) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hnot_dom : ¬ pbIsDom Set.univ (feasibleSet Set.univ quadConstraint) quadObj
        (constraintViolation Set.univ quadConstraint) (witnessHMax (m + 2))
        (witnessKnown (m + 2 + 1)) (witnessXF (m + 2)) (witnessXI (m + 2)) := by
      rintro (⟨h, _⟩ | ⟨_, hx, y, hy, hyDom⟩ | ⟨h, _⟩ | ⟨_, hu, y, hy, hyDom⟩)
      · simp [witnessXF] at h
      · obtain rfl := Option.some.inj (by simpa [witnessXF] using hx)
        simp only [witnessKnown, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · have hm : (-2 : ℝ) ∈ Set.Ici (0 : ℝ) := feasibleSet_quadConstraint ▸ hyDom.1
          norm_num at hm
        · have hm : (-1 : ℝ) ∈ Set.Ici (0 : ℝ) := feasibleSet_quadConstraint ▸ hyDom.1
          norm_num at hm
        · exact lt_irrefl _ hyDom.2.2
      · simp [witnessXI] at h
      · obtain rfl := Option.some.inj (by simpa [witnessXI] using hu)
        simp only [witnessKnown, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · have hv := hyDom.2.2.2.1; rw [hm2, hm1] at hv; norm_num at hv
        · exact infeasDom_irrefl quadObj (constraintViolation Set.univ quadConstraint)
            Set.univ (feasibleSet Set.univ quadConstraint) (-1) hyDom
        · exact hyDom.1.2 (by simp)
    refine ⟨hnot_dom, fun himp ↦ ?_⟩
    obtain ⟨w, hw, y, hy, hy_diff, hy_lt⟩ := himp.2
    obtain rfl := Option.some.inj (by simpa [witnessXI] using hw)
    simp only [witnessKnown, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [hm2, hm1] at hy_lt; norm_num at hy_lt
    · exact lt_irrefl _ hy_lt
    · exact hy_diff.2 (by simp)
  exact ⟨witnessKnown, witnessXF, witnessXI, witnessHMax, {-2, -1, 0}, hmono, hxF_none, hxF_some,
    hxI_none, hxI_some, hhMax_imp, hhMax_nonimp, hxF_S, hxI_S, himp0, hdom1, hunsucc_ge2,
    pb_finite_successful_of_constraints hmono hxF_none hxF_some hxI_none hxI_some hhMax_imp
      hhMax_nonimp hxF_S hxI_S⟩

end Witnesses

end PaperLib.DirectSearch
