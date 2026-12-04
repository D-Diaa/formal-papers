module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplex Pivot Dictionaries, Solution Invariance, and the Pivot Involution

This module develops finite-dimensional simplex pivot dictionaries (with and without an objective
row) over a finite variable index type `ι` and ground field `K`, establishing solution-set
invariance under Schur-complement pivoting, the exact pivot involution, primal and dual feasibility
and optimality predicates, and reverse-pivot predicates for deterministic pivot-selection rules.

## Main declarations

- `LinearProgramming.Dictionary`, `LinearProgramming.Dictionary.basis`,
  `LinearProgramming.Dictionary.ext`, `LinearProgramming.Dictionary.mk'`:
  normalized objective-free simplex pivot dictionaries with complement basis, extensionality on
  active entries, and zero-normalizing smart constructor.
- `LinearProgramming.SatisfiesDict`, `LinearProgramming.basicSol`,
  `LinearProgramming.satisfiesDict_basicSol`: linear dictionary equations and basic solution.
- `LinearProgramming.IsPivotable`, `LinearProgramming.Dictionary.pivot`,
  `LinearProgramming.satisfiesDict_pivot_iff`, `LinearProgramming.isPivotable_pivot_symm`,
  `LinearProgramming.Dictionary.pivot_pivot`: pivot admissibility, Schur-complement pivot update,
  solution-set invariance, symmetry, and involution.
- `LinearProgramming.ObjectiveDictionary`, `LinearProgramming.SatisfiesObjDict`,
  `LinearProgramming.ObjectiveDictionary.pivot`, `LinearProgramming.satisfiesObjDict_pivot_iff`,
  `LinearProgramming.ObjectiveDictionary.pivot_pivot`: objective-equipped simplex dictionaries,
  solution-set invariance, and pivot involution.
- `LinearProgramming.IsPrimalFeasibleDict`, `LinearProgramming.IsDualFeasibleDict`,
  `LinearProgramming.IsOptimalDict`, `LinearProgramming.IsReversePivotFor`,
  `LinearProgramming.IsObjReversePivotFor`: feasibility, optimality, and reverse-pivot predicates,
  accompanied by concrete `Fin 3` rational witnesses.
-/

public section

open scoped BigOperators

namespace LinearProgramming

/-! ### 1. Pivot dictionaries, linear equations, and basis/cobasis partition -/

/-- An objective-free simplex pivot dictionary over finite variable indices `ι` and coefficients in
`K`, storing the nonbasic index set `cobasis`, basic constant column `constCol`, and tableau matrix
`coeff`, normalized to vanish outside `basis × cobasis`. -/
structure Dictionary (ι K : Type*) [Fintype ι] [DecidableEq ι] [Zero K] where
  /-- Finset of nonbasic (cobasic) variable indices. -/
  cobasis : Finset ι
  /-- Constant column vector, supported on basic indices `cobasisᶜ`. -/
  constCol : ι → K
  /-- Dictionary tableau coefficients, supported on `cobasisᶜ × cobasis`. -/
  coeff : ι → ι → K
  /-- Constant column entries vanish on the cobasis. -/
  constCol_mem_cobasis : ∀ i ∈ cobasis, constCol i = 0
  /-- Coefficient rows vanish on the cobasis. -/
  coeff_notMem_left : ∀ i j, i ∈ cobasis → coeff i j = 0
  /-- Coefficient columns vanish outside the cobasis. -/
  coeff_notMem_right : ∀ i j, j ∉ cobasis → coeff i j = 0

section DictionaryDefs

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Zero K]

namespace Dictionary

/-- The basic variable index set `D.cobasisᶜ` of a dictionary `D`. -/
def basis (D : Dictionary ι K) : Finset ι := D.cobasisᶜ

theorem basis_def (D : Dictionary ι K) : D.basis = D.cobasisᶜ := by rfl

@[simp, grind =]
theorem mem_basis_iff (D : Dictionary ι K) {i : ι} : i ∈ D.basis ↔ i ∉ D.cobasis := by
  simp [basis_def]

/-- The basis and cobasis of a dictionary are disjoint. -/
theorem disjoint_basis_cobasis (D : Dictionary ι K) : Disjoint D.basis D.cobasis := by
  rw [basis_def]; exact disjoint_compl_left

/-- The union of `D.basis` and `D.cobasis` is `Finset.univ`. -/
theorem basis_union_cobasis (D : Dictionary ι K) : D.basis ∪ D.cobasis = Finset.univ := by
  rw [basis_def, Finset.union_comm, Finset.union_compl]

/-- The cardinalities of `D.basis` and `D.cobasis` sum to `Fintype.card ι`. -/
theorem card_basis_add_card_cobasis (D : Dictionary ι K) :
    D.basis.card + D.cobasis.card = Fintype.card ι := by
  rw [basis_def]; exact Finset.card_compl_add_card D.cobasis

/-- Extensionality for `Dictionary`: two dictionaries are equal when they have the same cobasis,
agree on `constCol` over `basis`, and agree on `coeff` over `basis × cobasis`. -/
@[ext]
theorem ext {D₁ D₂ : Dictionary ι K}
    (hcob : D₁.cobasis = D₂.cobasis)
    (hconst : ∀ i ∈ D₁.basis, D₁.constCol i = D₂.constCol i)
    (hcoeff : ∀ i ∈ D₁.basis, ∀ j ∈ D₁.cobasis, D₁.coeff i j = D₂.coeff i j) :
    D₁ = D₂ := by
  rcases D₁ with ⟨c₁, b₁, a₁, hb₁, ha₁l, ha₁r⟩
  rcases D₂ with ⟨c₂, b₂, a₂, hb₂, ha₂l, ha₂r⟩
  simp only at hcob; subst hcob
  have hb_eq : b₁ = b₂ := by
    ext i
    by_cases hi : i ∈ c₁
    · rw [hb₁ i hi, hb₂ i hi]
    · exact hconst i (by rw [basis_def]; exact (Finset.mem_compl).mpr hi)
  have ha_eq : a₁ = a₂ := by
    ext i j
    by_cases hi : i ∈ c₁
    · rw [ha₁l i j hi, ha₂l i j hi]
    · by_cases hj : j ∈ c₁
      · exact hcoeff i (by rw [basis_def]; exact (Finset.mem_compl).mpr hi) j hj
      · rw [ha₁r i j hj, ha₂r i j hj]
  subst hb_eq ha_eq; rfl

/-- Smart constructor normalizing an arbitrary `(cobasis, constCol, coeff)` triple by zeroing
`constCol` on `cobasis` and `coeff` outside `cobasisᶜ × cobasis`. -/
def mk' (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K) : Dictionary ι K where
  cobasis := cobasis
  constCol i := if i ∉ cobasis then constCol i else 0
  coeff i j := if i ∉ cobasis ∧ j ∈ cobasis then coeff i j else 0
  constCol_mem_cobasis i hi := by simp [hi]
  coeff_notMem_left i j hi := by simp [hi]
  coeff_notMem_right i j hj := by simp [hj]

@[simp]
theorem mk'_cobasis (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K) :
    (mk' cobasis constCol coeff).cobasis = cobasis := by rfl

@[simp]
theorem mk'_basis (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K) :
    (mk' cobasis constCol coeff).basis = cobasisᶜ := by rfl

@[simp]
theorem mk'_constCol (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K) (i : ι) :
    (mk' cobasis constCol coeff).constCol i = if i ∉ cobasis then constCol i else 0 := by rfl

@[simp]
theorem mk'_coeff (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K) (i j : ι) :
    (mk' cobasis constCol coeff).coeff i j =
      if i ∉ cobasis ∧ j ∈ cobasis then coeff i j else 0 := by rfl

/-- Normalizing an existing dictionary via `Dictionary.mk'` returns the same dictionary. -/
theorem mk'_eta (D : Dictionary ι K) : mk' D.cobasis D.constCol D.coeff = D := by
  ext i hi j hj <;> simp_all

end Dictionary

/-- A pair `(r, s)` is pivotable in `D` when `r` is basic, `s` is cobasic, and `D.coeff r s ≠ 0`. -/
def IsPivotable (D : Dictionary ι K) (r s : ι) : Prop :=
  r ∈ D.basis ∧ s ∈ D.cobasis ∧ D.coeff r s ≠ 0

theorem isPivotable_def (D : Dictionary ι K) (r s : ι) :
    IsPivotable D r s = (r ∈ D.basis ∧ s ∈ D.cobasis ∧ D.coeff r s ≠ 0) := by rfl

@[simp, grind =]
theorem isPivotable_iff {D : Dictionary ι K} {r s : ι} :
    IsPivotable D r s ↔ r ∈ D.basis ∧ s ∈ D.cobasis ∧ D.coeff r s ≠ 0 := by rfl

/-- The leaving index `r` of a pivotable pair `(r, s)` belongs to `D.basis`. -/
theorem IsPivotable.mem_basis {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    r ∈ D.basis := (isPivotable_iff.mp h).1

/-- The entering index `s` of a pivotable pair `(r, s)` belongs to `D.cobasis`. -/
theorem IsPivotable.mem_cobasis {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    s ∈ D.cobasis := (isPivotable_iff.mp h).2.1

/-- The pivot entry `D.coeff r s` of a pivotable pair `(r, s)` is nonzero. -/
theorem IsPivotable.coeff_ne_zero {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    D.coeff r s ≠ 0 := (isPivotable_iff.mp h).2.2

/-- The leaving and entering indices of a pivotable pair are distinct. -/
theorem IsPivotable.ne {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) : r ≠ s :=
  fun hEq ↦ (D.mem_basis_iff.mp h.mem_basis) (hEq ▸ h.mem_cobasis)

end DictionaryDefs

section DictionaryEquations

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K]

/-- An assignment `x : ι → K` satisfies the linear equations of dictionary `D` when
`x i = D.constCol i + ∑ j ∈ D.cobasis, D.coeff i j * x j` holds for every basic index `i`. -/
def SatisfiesDict (D : Dictionary ι K) (x : ι → K) : Prop :=
  ∀ i ∈ D.basis, x i = D.constCol i + ∑ j ∈ D.cobasis, D.coeff i j * x j

theorem satisfiesDict_def (D : Dictionary ι K) (x : ι → K) :
    SatisfiesDict D x =
      (∀ i ∈ D.basis, x i = D.constCol i + ∑ j ∈ D.cobasis, D.coeff i j * x j) := by rfl

@[simp, grind =]
theorem satisfiesDict_iff {D : Dictionary ι K} {x : ι → K} :
    SatisfiesDict D x ↔
      ∀ i ∈ D.basis, x i = D.constCol i + ∑ j ∈ D.cobasis, D.coeff i j * x j := by rfl

/-- The basic solution of dictionary `D`, assigning `0` on `D.cobasis` and `D.constCol` on
`D.basis`. -/
def basicSol (D : Dictionary ι K) : ι → K := D.constCol

theorem basicSol_def (D : Dictionary ι K) : basicSol D = D.constCol := by rfl

@[simp, grind =]
theorem basicSol_apply (D : Dictionary ι K) (i : ι) : basicSol D i = D.constCol i := by rfl

/-- The basic solution `basicSol D` vanishes on `D.cobasis`. -/
theorem basicSol_of_mem_cobasis (D : Dictionary ι K) {j : ι} (hj : j ∈ D.cobasis) :
    basicSol D j = 0 :=
  D.constCol_mem_cobasis j hj

/-- The basic solution `basicSol D` satisfies the linear system of `D`. -/
theorem satisfiesDict_basicSol (D : Dictionary ι K) : SatisfiesDict D (basicSol D) := by
  intro i _
  have hzero : ∑ j ∈ D.cobasis, D.coeff i j * basicSol D j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [basicSol_of_mem_cobasis D hj, mul_zero]
  rw [hzero, add_zero, basicSol_apply]

end DictionaryEquations

/-! ### 2. Pivoting, solution-set invariance, and the pivot involution -/

section DictionaryPivot

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

namespace Dictionary

/-- Pivot dictionary `D` by swapping leaving basic variable `r` and entering cobasic variable `s`
when `IsPivotable D r s` holds, returning `D` otherwise. -/
noncomputable def pivot (D : Dictionary ι K) (r s : ι) : Dictionary ι K := by
  classical
  exact if IsPivotable D r s then
    Dictionary.mk' (insert r (D.cobasis.erase s))
      (fun i ↦
        if i = s then -D.constCol r / D.coeff r s
        else D.constCol i - D.coeff i s * D.constCol r / D.coeff r s)
      (fun i j ↦
        if i = s ∧ j = r then 1 / D.coeff r s
        else if i = s then -D.coeff r j / D.coeff r s
        else if j = r then D.coeff i s / D.coeff r s
        else D.coeff i j - D.coeff i s * D.coeff r j / D.coeff r s)
  else D

/-- Pivoting along a non-pivotable pair `(r, s)` leaves `D` unchanged. -/
theorem pivot_of_not_isPivotable {D : Dictionary ι K} {r s : ι}
    (h : ¬ IsPivotable D r s) : D.pivot r s = D := by
  classical
  unfold pivot; exact ite_eq_right h

/-- Pivoting along a pivotable pair `(r, s)` replaces `s` with `r` in the cobasis. -/
theorem pivot_cobasis {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    (D.pivot r s).cobasis = insert r (D.cobasis.erase s) := by
  classical
  unfold pivot; rw [ite_eq_left h, mk'_cobasis]

/-- Pivoting along a pivotable pair `(r, s)` replaces `r` with `s` in the basis. -/
theorem pivot_basis {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    (D.pivot r s).basis = insert s (D.basis.erase r) := by
  rw [basis_def, pivot_cobasis h, Finset.compl_insert, Finset.compl_erase, ← basis_def]
  exact Finset.erase_insert_of_ne h.ne.symm

/-- Pivoting preserves the cardinality of the cobasis. -/
theorem card_cobasis_pivot {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    (D.pivot r s).cobasis.card = D.cobasis.card := by
  have hr : r ∉ D.cobasis.erase s :=
    fun hm ↦ (D.mem_basis_iff.mp h.1) (Finset.mem_of_mem_erase hm)
  rw [pivot_cobasis h, Finset.card_insert_of_notMem hr, Finset.card_erase_add_one h.2.1]

private lemma notMem_pivot_cobasis_of_eq_entering {D : Dictionary ι K} {r s : ι}
    (h : IsPivotable D r s) : s ∉ insert r (D.cobasis.erase s) := by simp [h.ne.symm]

private lemma notMem_pivot_cobasis_of_mem_basis {D : Dictionary ι K} {r s i : ι}
    (hi : i ∈ D.basis) (hir : i ≠ r) : i ∉ insert r (D.cobasis.erase s) := by
  simp [hir, D.mem_basis_iff.mp hi]

private lemma mem_pivot_cobasis_of_mem_cobasis {D : Dictionary ι K} {r s j : ι}
    (hj : j ∈ D.cobasis) (hjs : j ≠ s) : j ∈ insert r (D.cobasis.erase s) := by
  simp [hj, hjs]

/-- Constant-column entry of the entering basic variable `s` after pivoting `(r, s)`. -/
theorem pivot_constCol_entering {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    (D.pivot r s).constCol s = -D.constCol r / D.coeff r s := by
  classical
  unfold pivot
  rw [ite_eq_left h, mk'_constCol, ite_eq_left (notMem_pivot_cobasis_of_eq_entering h),
    ite_eq_left rfl]

/-- Constant-column entry of a basic variable `i ≠ r` after pivoting `(r, s)`. -/
theorem pivot_constCol_other {D : Dictionary ι K} {r s i : ι} (h : IsPivotable D r s)
    (hi : i ∈ D.basis) (hir : i ≠ r) :
    (D.pivot r s).constCol i = D.constCol i - D.coeff i s * D.constCol r / D.coeff r s := by
  classical
  have his : i ≠ s := fun hEq ↦ (D.mem_basis_iff.mp hi) (hEq ▸ h.2.1)
  unfold pivot
  rw [ite_eq_left h, mk'_constCol, ite_eq_left (notMem_pivot_cobasis_of_mem_basis hi hir),
    ite_eq_right his]

/-- Constant-column entry vanishes outside the post-pivot basis. -/
theorem pivot_constCol_self_not_mem {D : Dictionary ι K} {r s i : ι}
    (hi : i ∉ (D.pivot r s).basis) : (D.pivot r s).constCol i = 0 :=
  (D.pivot r s).constCol_mem_cobasis i (by simpa [mem_basis_iff] using hi)

/-- Pivoted entry `(s, r)` equals the reciprocal of the pivot entry `D.coeff r s`. -/
theorem pivot_coeff_swap {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    (D.pivot r s).coeff s r = 1 / D.coeff r s := by
  classical
  unfold pivot
  rw [ite_eq_left h, mk'_coeff,
    ite_eq_left ⟨notMem_pivot_cobasis_of_eq_entering h, Finset.mem_insert_self r _⟩,
    ite_eq_left ⟨rfl, rfl⟩]

/-- Entering row entry `(s, j)` for `j ∈ D.cobasis \ {s}` after pivoting `(r, s)`. -/
theorem pivot_coeff_entering_row {D : Dictionary ι K} {r s j : ι} (h : IsPivotable D r s)
    (hj : j ∈ D.cobasis) (hjs : j ≠ s) :
    (D.pivot r s).coeff s j = -D.coeff r j / D.coeff r s := by
  classical
  have hjr : j ≠ r := fun hEq ↦ (D.mem_basis_iff.mp h.1) (hEq ▸ hj)
  unfold pivot
  rw [ite_eq_left h, mk'_coeff,
    ite_eq_left ⟨notMem_pivot_cobasis_of_eq_entering h, mem_pivot_cobasis_of_mem_cobasis hj hjs⟩,
    ite_eq_right (fun h' ↦ hjr h'.2), ite_eq_left rfl]

/-- Leaving column entry `(i, r)` for `i ∈ D.basis \ {r}` after pivoting `(r, s)`. -/
theorem pivot_coeff_leaving_col {D : Dictionary ι K} {r s i : ι} (h : IsPivotable D r s)
    (hi : i ∈ D.basis) (hir : i ≠ r) :
    (D.pivot r s).coeff i r = D.coeff i s / D.coeff r s := by
  classical
  have his : i ≠ s := fun hEq ↦ (D.mem_basis_iff.mp hi) (hEq ▸ h.2.1)
  unfold pivot
  rw [ite_eq_left h, mk'_coeff,
    ite_eq_left ⟨notMem_pivot_cobasis_of_mem_basis hi hir, Finset.mem_insert_self r _⟩,
    ite_eq_right (fun h' ↦ his h'.1), ite_eq_right his, ite_eq_left rfl]

/-- Remaining tableau entry `(i, j)` for `i ∈ D.basis \ {r}`, `j ∈ D.cobasis \ {s}`. -/
theorem pivot_coeff_other {D : Dictionary ι K} {r s i j : ι} (h : IsPivotable D r s)
    (hi : i ∈ D.basis) (hir : i ≠ r) (hj : j ∈ D.cobasis) (hjs : j ≠ s) :
    (D.pivot r s).coeff i j = D.coeff i j - D.coeff i s * D.coeff r j / D.coeff r s := by
  classical
  have his : i ≠ s := fun hEq ↦ (D.mem_basis_iff.mp hi) (hEq ▸ h.2.1)
  have hjr : j ≠ r := fun hEq ↦ (D.mem_basis_iff.mp h.1) (hEq ▸ hj)
  unfold pivot
  rw [ite_eq_left h, mk'_coeff,
    ite_eq_left
      ⟨notMem_pivot_cobasis_of_mem_basis hi hir, mem_pivot_cobasis_of_mem_cobasis hj hjs⟩,
    ite_eq_right (fun h' ↦ his h'.1), ite_eq_right his, ite_eq_right hjr]

end Dictionary

/-- If `(r, s)` is pivotable in `D`, then `(s, r)` is pivotable in `D.pivot r s`. -/
theorem isPivotable_pivot_symm {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    IsPivotable (D.pivot r s) s r := by
  rw [isPivotable_iff, Dictionary.pivot_basis h, Dictionary.pivot_cobasis h,
    Dictionary.pivot_coeff_swap h]
  exact ⟨Finset.mem_insert_self s _, Finset.mem_insert_self r _, one_div_ne_zero h.2.2⟩

namespace Dictionary

/-- Pivoting on `(s, r)` after pivoting on `(r, s)` recovers the original dictionary `D`. -/
theorem pivot_pivot {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s) :
    (D.pivot r s).pivot s r = D := by
  have h' : IsPivotable (D.pivot r s) s r := isPivotable_pivot_symm h
  have ha : D.coeff r s ≠ 0 := h.2.2
  have hcob : ((D.pivot r s).pivot s r).cobasis = D.cobasis := by
    rw [pivot_cobasis h', pivot_cobasis h,
      Finset.erase_insert (fun hm ↦ (D.mem_basis_iff.mp h.1) (Finset.mem_of_mem_erase hm)),
      Finset.insert_erase h.2.1]
  apply ext hcob
  · intro i hi
    have hiD : i ∈ D.basis := by simpa only [basis_def, hcob] using hi
    by_cases hir : i = r
    · subst hir
      rw [pivot_constCol_entering h', pivot_constCol_entering h, pivot_coeff_swap h]
      field_simp
    · have hi' : i ∈ (D.pivot r s).basis := by
        rw [pivot_basis h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hir, hiD⟩)
      have his : i ≠ s := fun hEq ↦ (D.mem_basis_iff.mp hiD) (hEq ▸ h.2.1)
      rw [pivot_constCol_other h' hi' his, pivot_constCol_other h hiD hir,
        pivot_coeff_leaving_col h hiD hir, pivot_constCol_entering h, pivot_coeff_swap h]
      field_simp; ring
  · intro i hi j hj
    have hiD : i ∈ D.basis := by simpa only [basis_def, hcob] using hi
    have hjD : j ∈ D.cobasis := by simpa only [hcob] using hj
    have his : i ≠ s := fun hEq ↦ (D.mem_basis_iff.mp hiD) (hEq ▸ h.2.1)
    have hjr : j ≠ r := fun hEq ↦ (D.mem_basis_iff.mp h.1) (hEq ▸ hjD)
    by_cases hir : i = r <;> by_cases hjs : j = s
    · rw [hir, hjs, pivot_coeff_swap h', pivot_coeff_swap h]; field_simp
    · have hj' : j ∈ (D.pivot r s).cobasis := by
        rw [pivot_cobasis h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjs, hjD⟩)
      rw [hir, pivot_coeff_entering_row h' hj' hjr, pivot_coeff_entering_row h hjD hjs,
        pivot_coeff_swap h]; field_simp
    · have hi' : i ∈ (D.pivot r s).basis := by
        rw [pivot_basis h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hir, hiD⟩)
      rw [hjs, pivot_coeff_leaving_col h' hi' his, pivot_coeff_leaving_col h hiD hir,
        pivot_coeff_swap h]; field_simp
    · have hi' : i ∈ (D.pivot r s).basis := by
        rw [pivot_basis h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hir, hiD⟩)
      have hj' : j ∈ (D.pivot r s).cobasis := by
        rw [pivot_cobasis h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjs, hjD⟩)
      rw [pivot_coeff_other h' hi' his hj' hjr, pivot_coeff_other h hiD hir hjD hjs,
        pivot_coeff_leaving_col h hiD hir, pivot_coeff_entering_row h hjD hjs,
        pivot_coeff_swap h]
      field_simp; ring

end Dictionary

private lemma satisfiesDict_pivot_of_satisfiesDict {D : Dictionary ι K} {r s : ι}
    (h : IsPivotable D r s) {x : ι → K} (hx : SatisfiesDict D x) :
    SatisfiesDict (D.pivot r s) x := by
  have hp : D.coeff r s ≠ 0 := h.coeff_ne_zero
  have hr_eq : x r = D.constCol r + D.coeff r s * x s +
      ∑ j ∈ D.cobasis.erase s, D.coeff r j * x j := by
    rw [hx r h.mem_basis, ← Finset.add_sum_erase _ _ h.mem_cobasis, add_assoc]
  have hs_eq : x s = (x r - D.constCol r - ∑ j ∈ D.cobasis.erase s, D.coeff r j * x j) /
      D.coeff r s := by
    rw [eq_div_iff hp, hr_eq]; ring
  have hr_notMem : r ∉ D.cobasis.erase s :=
    fun hm ↦ (D.mem_basis_iff.mp h.mem_basis) (Finset.mem_of_mem_erase hm)
  intro i hi
  rw [Dictionary.pivot_basis h, Finset.mem_insert, Finset.mem_erase] at hi
  rw [Dictionary.pivot_cobasis h, Finset.sum_insert hr_notMem]
  rcases hi with rfl | ⟨hir, hiB⟩
  · have hsum : ∑ j ∈ D.cobasis.erase i, (D.pivot r i).coeff i j * x j =
        -(∑ j ∈ D.cobasis.erase i, D.coeff r j * x j) / D.coeff r i := by
      rw [← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Dictionary.pivot_coeff_entering_row h (Finset.mem_of_mem_erase hj)
        (Finset.mem_erase.mp hj).1]
      field_simp
    rw [Dictionary.pivot_constCol_entering h, Dictionary.pivot_coeff_swap h, hsum, hs_eq]
    field_simp; ring
  · have hi_eq : x i = D.constCol i + D.coeff i s * x s +
        ∑ j ∈ D.cobasis.erase s, D.coeff i j * x j := by
      rw [hx i hiB, ← Finset.add_sum_erase _ _ h.mem_cobasis, add_assoc]
    have hsum : ∑ j ∈ D.cobasis.erase s, (D.pivot r s).coeff i j * x j =
        (∑ j ∈ D.cobasis.erase s, D.coeff i j * x j) -
          (D.coeff i s / D.coeff r s) * (∑ j ∈ D.cobasis.erase s, D.coeff r j * x j) := by
      simp only [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Dictionary.pivot_coeff_other h hiB hir (Finset.mem_of_mem_erase hj)
        (Finset.mem_erase.mp hj).1]
      field_simp; ring
    rw [Dictionary.pivot_constCol_other h hiB hir, Dictionary.pivot_coeff_leaving_col h hiB hir,
      hsum, hi_eq, hs_eq]
    field_simp; ring

/-- Solution-set invariance: for any pivotable pair `(r, s)`, `x` satisfies `D.pivot r s` if and
only if `x` satisfies `D`. -/
theorem satisfiesDict_pivot_iff {D : Dictionary ι K} {r s : ι} (h : IsPivotable D r s)
    {x : ι → K} :
    SatisfiesDict (D.pivot r s) x ↔ SatisfiesDict D x := by
  refine ⟨fun hx' ↦ ?_, satisfiesDict_pivot_of_satisfiesDict h⟩
  have hback := satisfiesDict_pivot_of_satisfiesDict (isPivotable_pivot_symm h) hx'
  rwa [Dictionary.pivot_pivot h] at hback

end DictionaryPivot

/-! ### 3. Objective dictionaries and objective pivot involution -/

/-- A simplex pivot dictionary equipped with a constant objective value `objConst` and reduced-cost
row `objRow` supported on `cobasis`. -/
structure ObjectiveDictionary (ι K : Type*) [Fintype ι] [DecidableEq ι] [Zero K] extends
    Dictionary ι K where
  /-- Current constant term of the objective row. -/
  objConst : K
  /-- Objective row coefficients, supported on `cobasis`. -/
  objRow : ι → K
  /-- Objective row entries vanish outside `cobasis`. -/
  objRow_notMem : ∀ j, j ∉ cobasis → objRow j = 0

section ObjectiveDictionaryDefs

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Zero K]

namespace ObjectiveDictionary

/-- Extensionality for `ObjectiveDictionary`: equality of underlying `Dictionary`, `objConst`,
and `objRow` on `cobasis`. -/
@[ext]
theorem ext {D₁ D₂ : ObjectiveDictionary ι K}
    (htod : D₁.toDictionary = D₂.toDictionary)
    (hconst : D₁.objConst = D₂.objConst)
    (hrow : ∀ j ∈ D₁.cobasis, D₁.objRow j = D₂.objRow j) :
    D₁ = D₂ := by
  rcases D₁ with ⟨d₁, c₁, r₁, hr₁⟩
  rcases D₂ with ⟨d₂, c₂, r₂, hr₂⟩
  simp only at htod hconst
  subst htod hconst
  have hr_eq : r₁ = r₂ := by
    ext j
    by_cases hj : j ∈ d₁.cobasis
    · exact hrow j hj
    · rw [hr₁ j hj, hr₂ j hj]
  subst hr_eq; rfl

/-- Smart constructor for `ObjectiveDictionary` normalizing both the underlying `Dictionary` and
the objective row outside `cobasis`. -/
def mk' (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K)
    (objConst : K) (objRow : ι → K) : ObjectiveDictionary ι K where
  toDictionary := Dictionary.mk' cobasis constCol coeff
  objConst := objConst
  objRow j := if j ∈ cobasis then objRow j else 0
  objRow_notMem j hj := by rw [Dictionary.mk'_cobasis] at hj; simp [hj]

@[simp]
theorem mk'_toDictionary (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K)
    (objConst : K) (objRow : ι → K) :
    (mk' cobasis constCol coeff objConst objRow).toDictionary =
      Dictionary.mk' cobasis constCol coeff := by rfl

@[simp]
theorem mk'_objConst (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K)
    (objConst : K) (objRow : ι → K) :
    (mk' cobasis constCol coeff objConst objRow).objConst = objConst := by rfl

@[simp]
theorem mk'_objRow (cobasis : Finset ι) (constCol : ι → K) (coeff : ι → ι → K)
    (objConst : K) (objRow : ι → K) (j : ι) :
    (mk' cobasis constCol coeff objConst objRow).objRow j =
      if j ∈ cobasis then objRow j else 0 := by rfl

end ObjectiveDictionary

end ObjectiveDictionaryDefs

section ObjectiveDictionaryPivot

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- An assignment `(x, xf)` satisfies the objective dictionary `D` when `x` satisfies
`D.toDictionary` and `xf = D.objConst + ∑ j ∈ D.cobasis, D.objRow j * x j`. -/
def SatisfiesObjDict (D : ObjectiveDictionary ι K) (x : ι → K) (xf : K) : Prop :=
  SatisfiesDict D.toDictionary x ∧ xf = D.objConst + ∑ j ∈ D.cobasis, D.objRow j * x j

theorem satisfiesObjDict_def (D : ObjectiveDictionary ι K) (x : ι → K) (xf : K) :
    SatisfiesObjDict D x xf =
      (SatisfiesDict D.toDictionary x ∧ xf = D.objConst + ∑ j ∈ D.cobasis, D.objRow j * x j) := by
  rfl

@[simp, grind =]
theorem satisfiesObjDict_iff {D : ObjectiveDictionary ι K} {x : ι → K} {xf : K} :
    SatisfiesObjDict D x xf ↔
      SatisfiesDict D.toDictionary x ∧ xf = D.objConst + ∑ j ∈ D.cobasis, D.objRow j * x j := by
  rfl

namespace ObjectiveDictionary

/-- Pivot an objective dictionary `D` by swapping leaving basic variable `r` and entering cobasic
variable `s` when `IsPivotable D.toDictionary r s` holds, returning `D` otherwise. -/
noncomputable def pivot (D : ObjectiveDictionary ι K) (r s : ι) : ObjectiveDictionary ι K := by
  classical
  exact if h : IsPivotable D.toDictionary r s then
    { toDictionary := D.toDictionary.pivot r s
      objConst := D.objConst - D.objRow s * D.constCol r / D.coeff r s
      objRow j :=
        if j ∈ (D.toDictionary.pivot r s).cobasis then
          if j = r then D.objRow s / D.coeff r s
          else D.objRow j - D.objRow s * D.coeff r j / D.coeff r s
        else 0
      objRow_notMem j hj := by simp [hj] }
  else D

/-- Pivoting an objective dictionary along a non-pivotable pair leaves it unchanged. -/
theorem pivot_of_not_isPivotable {D : ObjectiveDictionary ι K} {r s : ι}
    (h : ¬ IsPivotable D.toDictionary r s) : D.pivot r s = D := by
  classical
  unfold pivot; exact dite_eq_right h

@[simp]
theorem pivot_toDictionary (D : ObjectiveDictionary ι K) (r s : ι) :
    (D.pivot r s).toDictionary = D.toDictionary.pivot r s := by
  classical
  unfold pivot
  split_ifs with h
  · rfl
  · exact (Dictionary.pivot_of_not_isPivotable h).symm

/-- Constant term of the objective row after pivoting `(r, s)`. -/
theorem pivot_objConst {D : ObjectiveDictionary ι K} {r s : ι}
    (h : IsPivotable D.toDictionary r s) :
    (D.pivot r s).objConst = D.objConst - D.objRow s * D.constCol r / D.coeff r s := by
  classical
  unfold pivot; rw [dite_eq_left h]

/-- Objective-row entry of the newly entering cobasic index `r` after pivoting `(r, s)`. -/
theorem pivot_objRow_entering {D : ObjectiveDictionary ι K} {r s : ι}
    (h : IsPivotable D.toDictionary r s) :
    (D.pivot r s).objRow r = D.objRow s / D.coeff r s := by
  classical
  unfold pivot; rw [dite_eq_left h]; simp [Dictionary.pivot_cobasis h]

/-- Objective-row entry of a remaining cobasic index `j ≠ s` after pivoting `(r, s)`. -/
theorem pivot_objRow_other {D : ObjectiveDictionary ι K} {r s j : ι}
    (h : IsPivotable D.toDictionary r s) (hj : j ∈ D.cobasis) (hjs : j ≠ s) :
    (D.pivot r s).objRow j = D.objRow j - D.objRow s * D.coeff r j / D.coeff r s := by
  classical
  have hjr : j ≠ r := fun hEq ↦ (D.toDictionary.mem_basis_iff.mp h.1) (hEq ▸ hj)
  unfold pivot; rw [dite_eq_left h]; simp [Dictionary.pivot_cobasis h, hj, hjs, hjr]

/-- Pivoting an objective dictionary on `(s, r)` after `(r, s)` recovers `D`. -/
theorem pivot_pivot {D : ObjectiveDictionary ι K} {r s : ι}
    (h : IsPivotable D.toDictionary r s) :
    (D.pivot r s).pivot s r = D := by
  have h' : IsPivotable (D.pivot r s).toDictionary s r := by
    rw [pivot_toDictionary]; exact isPivotable_pivot_symm h
  have ha : D.coeff r s ≠ 0 := h.2.2
  apply ObjectiveDictionary.ext
  · simp [pivot_toDictionary, Dictionary.pivot_pivot h]
  · rw [pivot_objConst h', pivot_objConst h, pivot_objRow_entering h]
    simp only [pivot_toDictionary]
    rw [Dictionary.pivot_constCol_entering h, Dictionary.pivot_coeff_swap h]
    field_simp; ring
  · intro j hj
    have hjD : j ∈ D.cobasis := by
      have hcob : ((D.pivot r s).pivot s r).toDictionary = D.toDictionary := by
        simp [pivot_toDictionary, Dictionary.pivot_pivot h]
      simpa only [hcob] using hj
    by_cases hjs : j = s
    · rw [hjs, pivot_objRow_entering h', pivot_objRow_entering h]
      simp only [pivot_toDictionary]; rw [Dictionary.pivot_coeff_swap h]; field_simp
    · have hj' : j ∈ (D.pivot r s).cobasis := by
        rw [pivot_toDictionary, Dictionary.pivot_cobasis h]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjs, hjD⟩)
      have hjr : j ≠ r := fun hEq ↦ (D.toDictionary.mem_basis_iff.mp h.1) (hEq ▸ hjD)
      rw [pivot_objRow_other h' hj' hjr, pivot_objRow_other h hjD hjs, pivot_objRow_entering h]
      simp only [pivot_toDictionary]
      rw [Dictionary.pivot_coeff_entering_row h hjD hjs, Dictionary.pivot_coeff_swap h]
      field_simp; ring

end ObjectiveDictionary

private lemma satisfiesObjDict_pivot_of_satisfiesObjDict {D : ObjectiveDictionary ι K} {r s : ι}
    (h : IsPivotable D.toDictionary r s) {x : ι → K} {xf : K} (hx : SatisfiesObjDict D x xf) :
    SatisfiesObjDict (D.pivot r s) x xf := by
  rw [satisfiesObjDict_iff] at hx ⊢
  refine ⟨by
      rw [ObjectiveDictionary.pivot_toDictionary]
      exact (satisfiesDict_pivot_iff h).mpr hx.1, ?_⟩
  have hp : D.coeff r s ≠ 0 := h.coeff_ne_zero
  have hr_eq : x r = D.constCol r + D.coeff r s * x s +
      ∑ j ∈ D.cobasis.erase s, D.coeff r j * x j := by
    rw [satisfiesDict_iff.mp hx.1 r h.mem_basis, ← Finset.add_sum_erase _ _ h.mem_cobasis,
      add_assoc]
  have hs_eq : x s = (x r - D.constCol r - ∑ j ∈ D.cobasis.erase s, D.coeff r j * x j) /
      D.coeff r s := by
    rw [eq_div_iff hp, hr_eq]; ring
  have hr_notMem : r ∉ D.cobasis.erase s :=
    fun hm ↦ (D.toDictionary.mem_basis_iff.mp h.mem_basis) (Finset.mem_of_mem_erase hm)
  have hobj_eq : xf = D.objConst + D.objRow s * x s +
      ∑ j ∈ D.cobasis.erase s, D.objRow j * x j := by
    rw [hx.2, ← Finset.add_sum_erase _ _ h.mem_cobasis, add_assoc]
  have hsum : ∑ j ∈ D.cobasis.erase s, (D.pivot r s).objRow j * x j =
      (∑ j ∈ D.cobasis.erase s, D.objRow j * x j) -
        (D.objRow s / D.coeff r s) * (∑ j ∈ D.cobasis.erase s, D.coeff r j * x j) := by
    simp only [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ObjectiveDictionary.pivot_objRow_other h (Finset.mem_of_mem_erase hj)
      (Finset.mem_erase.mp hj).1]
    field_simp; ring
  have hcob_piv : (D.pivot r s).cobasis = insert r (D.cobasis.erase s) := by
    rw [ObjectiveDictionary.pivot_toDictionary, Dictionary.pivot_cobasis h]
  rw [hcob_piv, Finset.sum_insert hr_notMem, ObjectiveDictionary.pivot_objConst h,
    ObjectiveDictionary.pivot_objRow_entering h, hsum, hobj_eq, hs_eq]
  field_simp; ring

/-- Solution-set invariance for objective dictionaries under pivoting. -/
theorem satisfiesObjDict_pivot_iff {D : ObjectiveDictionary ι K} {r s : ι}
    (h : IsPivotable D.toDictionary r s) {x : ι → K} {xf : K} :
    SatisfiesObjDict (D.pivot r s) x xf ↔ SatisfiesObjDict D x xf := by
  refine ⟨fun hx' ↦ ?_, satisfiesObjDict_pivot_of_satisfiesObjDict h⟩
  have h' : IsPivotable (D.pivot r s).toDictionary s r := by
    rw [ObjectiveDictionary.pivot_toDictionary]; exact isPivotable_pivot_symm h
  have hback := satisfiesObjDict_pivot_of_satisfiesObjDict h' hx'
  rwa [ObjectiveDictionary.pivot_pivot h] at hback

end ObjectiveDictionaryPivot

/-! ### 4. Feasibility, optimality, and reverse-pivot predicates -/

section FeasibilityAndReverse

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- An objective dictionary `D` is primal feasible when `0 ≤ D.constCol i` on `D.basis`. -/
def IsPrimalFeasibleDict [Zero K] [LE K] (D : ObjectiveDictionary ι K) : Prop :=
  ∀ i ∈ D.basis, 0 ≤ D.constCol i

theorem isPrimalFeasibleDict_def [Zero K] [LE K] (D : ObjectiveDictionary ι K) :
    IsPrimalFeasibleDict D = (∀ i ∈ D.basis, 0 ≤ D.constCol i) := by rfl

@[simp, grind =]
theorem isPrimalFeasibleDict_iff [Zero K] [LE K] {D : ObjectiveDictionary ι K} :
    IsPrimalFeasibleDict D ↔ ∀ i ∈ D.basis, 0 ≤ D.constCol i := by rfl

/-- Every basic constant-column entry of a primal feasible dictionary is nonnegative. -/
theorem IsPrimalFeasibleDict.nonneg [Zero K] [LE K] {D : ObjectiveDictionary ι K}
    (h : IsPrimalFeasibleDict D) {i : ι} (hi : i ∈ D.basis) : 0 ≤ D.constCol i :=
  isPrimalFeasibleDict_iff.mp h i hi

/-- An objective dictionary `D` is dual feasible when `D.objRow j ≤ 0` for every `j ∈ D.cobasis`. -/
def IsDualFeasibleDict [Zero K] [LE K] (D : ObjectiveDictionary ι K) : Prop :=
  ∀ j ∈ D.cobasis, D.objRow j ≤ 0

theorem isDualFeasibleDict_def [Zero K] [LE K] (D : ObjectiveDictionary ι K) :
    IsDualFeasibleDict D = (∀ j ∈ D.cobasis, D.objRow j ≤ 0) := by rfl

@[simp, grind =]
theorem isDualFeasibleDict_iff [Zero K] [LE K] {D : ObjectiveDictionary ι K} :
    IsDualFeasibleDict D ↔ ∀ j ∈ D.cobasis, D.objRow j ≤ 0 := by rfl

/-- Every cobasic objective-row entry of a dual feasible dictionary is nonpositive. -/
theorem IsDualFeasibleDict.nonpos [Zero K] [LE K] {D : ObjectiveDictionary ι K}
    (h : IsDualFeasibleDict D) {j : ι} (hj : j ∈ D.cobasis) : D.objRow j ≤ 0 :=
  isDualFeasibleDict_iff.mp h j hj

/-- An objective dictionary `D` is optimal when it is both primal feasible and dual feasible. -/
def IsOptimalDict [Zero K] [LE K] (D : ObjectiveDictionary ι K) : Prop :=
  IsPrimalFeasibleDict D ∧ IsDualFeasibleDict D

theorem isOptimalDict_def [Zero K] [LE K] (D : ObjectiveDictionary ι K) :
    IsOptimalDict D = (IsPrimalFeasibleDict D ∧ IsDualFeasibleDict D) := by rfl

@[simp, grind =]
theorem isOptimalDict_iff [Zero K] [LE K] {D : ObjectiveDictionary ι K} :
    IsOptimalDict D ↔ IsPrimalFeasibleDict D ∧ IsDualFeasibleDict D := by rfl

/-- An optimal dictionary is primal feasible. -/
theorem IsOptimalDict.isPrimalFeasibleDict [Zero K] [LE K] {D : ObjectiveDictionary ι K}
    (h : IsOptimalDict D) : IsPrimalFeasibleDict D := (isOptimalDict_iff.mp h).1

/-- An optimal dictionary is dual feasible. -/
theorem IsOptimalDict.isDualFeasibleDict [Zero K] [LE K] {D : ObjectiveDictionary ι K}
    (h : IsOptimalDict D) : IsDualFeasibleDict D := (isOptimalDict_iff.mp h).2

/-- A pair `(s, r)` is a valid reverse pivot for `rule` at `D` when `(s, r)` is pivotable in `D`
and `rule (D.pivot s r)` returns `some (r, s)`. -/
def IsReversePivotFor [Field K] (rule : Dictionary ι K → Option (ι × ι)) (D : Dictionary ι K)
    (s r : ι) : Prop :=
  IsPivotable D s r ∧ rule (D.pivot s r) = some (r, s)

theorem isReversePivotFor_def [Field K] (rule : Dictionary ι K → Option (ι × ι))
    (D : Dictionary ι K) (s r : ι) :
    IsReversePivotFor rule D s r = (IsPivotable D s r ∧ rule (D.pivot s r) = some (r, s)) := by rfl

@[simp, grind =]
theorem isReversePivotFor_iff [Field K] {rule : Dictionary ι K → Option (ι × ι)}
    {D : Dictionary ι K} {s r : ι} :
    IsReversePivotFor rule D s r ↔ IsPivotable D s r ∧ rule (D.pivot s r) = some (r, s) := by rfl

/-- A reverse pivot `(s, r)` for `rule` at `D` is pivotable in `D`. -/
theorem IsReversePivotFor.isPivotable [Field K] {rule : Dictionary ι K → Option (ι × ι)}
    {D : Dictionary ι K} {s r : ι} (h : IsReversePivotFor rule D s r) :
    IsPivotable D s r := (isReversePivotFor_iff.mp h).1

/-- Evaluating `rule` on `D.pivot s r` returns `some (r, s)` for a reverse pivot `(s, r)`. -/
theorem IsReversePivotFor.rule_pivot [Field K] {rule : Dictionary ι K → Option (ι × ι)}
    {D : Dictionary ι K} {s r : ι} (h : IsReversePivotFor rule D s r) :
    rule (D.pivot s r) = some (r, s) := (isReversePivotFor_iff.mp h).2

/-- Applying the forward pivot `(r, s)` selected by `rule` at `D.pivot s r` recovers `D`. -/
theorem IsReversePivotFor.pivot_pivot [Field K] {rule : Dictionary ι K → Option (ι × ι)}
    {D : Dictionary ι K} {s r : ι} (h : IsReversePivotFor rule D s r) :
    (D.pivot s r).pivot r s = D :=
  Dictionary.pivot_pivot h.isPivotable

/-- Objective-dictionary reverse pivot: `(s, r)` is pivotable in `D.toDictionary` and
`rule (D.pivot s r)` selects `some (r, s)`. -/
def IsObjReversePivotFor [Field K] (rule : ObjectiveDictionary ι K → Option (ι × ι))
    (D : ObjectiveDictionary ι K) (s r : ι) : Prop :=
  IsPivotable D.toDictionary s r ∧ rule (D.pivot s r) = some (r, s)

theorem isObjReversePivotFor_def [Field K] (rule : ObjectiveDictionary ι K → Option (ι × ι))
    (D : ObjectiveDictionary ι K) (s r : ι) :
    IsObjReversePivotFor rule D s r =
      (IsPivotable D.toDictionary s r ∧ rule (D.pivot s r) = some (r, s)) := by rfl

@[simp, grind =]
theorem isObjReversePivotFor_iff [Field K]
    {rule : ObjectiveDictionary ι K → Option (ι × ι)} {D : ObjectiveDictionary ι K} {s r : ι} :
    IsObjReversePivotFor rule D s r ↔
      IsPivotable D.toDictionary s r ∧ rule (D.pivot s r) = some (r, s) := by rfl

/-- An objective reverse pivot `(s, r)` for `rule` at `D` is pivotable in `D.toDictionary`. -/
theorem IsObjReversePivotFor.isPivotable [Field K]
    {rule : ObjectiveDictionary ι K → Option (ι × ι)}
    {D : ObjectiveDictionary ι K} {s r : ι} (h : IsObjReversePivotFor rule D s r) :
    IsPivotable D.toDictionary s r := (isObjReversePivotFor_iff.mp h).1

/-- Evaluating `rule` on `D.pivot s r` returns `some (r, s)` for an objective reverse pivot. -/
theorem IsObjReversePivotFor.rule_pivot [Field K]
    {rule : ObjectiveDictionary ι K → Option (ι × ι)}
    {D : ObjectiveDictionary ι K} {s r : ι} (h : IsObjReversePivotFor rule D s r) :
    rule (D.pivot s r) = some (r, s) := (isObjReversePivotFor_iff.mp h).2

/-- Applying the forward pivot `(r, s)` after an objective reverse pivot `(s, r)` recovers `D`. -/
theorem IsObjReversePivotFor.pivot_pivot [Field K]
    {rule : ObjectiveDictionary ι K → Option (ι × ι)}
    {D : ObjectiveDictionary ι K} {s r : ι} (h : IsObjReversePivotFor rule D s r) :
    (D.pivot s r).pivot r s = D :=
  ObjectiveDictionary.pivot_pivot h.isPivotable

end FeasibilityAndReverse

/-! ### 5. Concrete `Fin 3` rational witnesses -/

section Witnesses

private def witnessDictFin3 : ObjectiveDictionary (Fin 3) ℚ :=
  ObjectiveDictionary.mk'
    {0, 1}
    (fun i ↦ if i = 2 then 4 else 0)
    (fun i j ↦ if i = 2 then (if j = 0 then -1 else if j = 1 then -2 else 0) else 0)
    0
    (fun j ↦ if j = 0 then 3 else if j = 1 then 4 else 0)

private lemma witnessDictFin3_pivotable :
    IsPivotable witnessDictFin3.toDictionary 2 0 := by
  rw [isPivotable_iff, Dictionary.mem_basis_iff]
  refine ⟨by decide, by decide, ?_⟩; simp [witnessDictFin3]

/-- Concrete `Fin 3` rational witness verifying `Dictionary.pivot_pivot` and
`ObjectiveDictionary.pivot_pivot`. -/
theorem exists_pivot_pivot_fin3 :
    ∃ (D : ObjectiveDictionary (Fin 3) ℚ) (r s : Fin 3),
      IsPivotable D.toDictionary r s ∧
        (D.pivot r s).pivot s r = D ∧
        (D.toDictionary.pivot r s).pivot s r = D.toDictionary :=
  ⟨witnessDictFin3, 2, 0, witnessDictFin3_pivotable,
    ObjectiveDictionary.pivot_pivot witnessDictFin3_pivotable,
    Dictionary.pivot_pivot witnessDictFin3_pivotable⟩

/-- Concrete `Fin 3` rational witness for `¬ IsOptimalDict`: primal feasible with positive
reduced costs `3` and `4`. -/
theorem exists_not_isOptimalDict_fin3 :
    ∃ D : ObjectiveDictionary (Fin 3) ℚ,
      IsPrimalFeasibleDict D ∧ ¬ IsOptimalDict D := by
  refine ⟨witnessDictFin3, ?_, fun hopt ↦ ?_⟩
  · intro i hi
    have hbasis : witnessDictFin3.toDictionary.basis = ({2} : Finset (Fin 3)) := by decide
    have hi2 : i = 2 := Finset.mem_singleton.mp (hbasis ▸ hi)
    subst hi2; simp [witnessDictFin3]
  · have hle := hopt.isDualFeasibleDict.nonpos (j := 0) (by simp [witnessDictFin3])
    simp [witnessDictFin3] at hle; norm_num at hle

/-- Concrete `Fin 3` rational witness for `IsOptimalDict`, obtained by one pivot from
`witnessDictFin3`. -/
theorem exists_isOptimalDict_fin3 :
    ∃ D : ObjectiveDictionary (Fin 3) ℚ, IsOptimalDict D := by
  have hp := witnessDictFin3_pivotable
  refine ⟨witnessDictFin3.pivot 2 0, ⟨?_, ?_⟩⟩
  · intro i hi
    have hi' : i ∈ (witnessDictFin3.toDictionary.pivot 2 0).basis := by simpa using hi
    rw [Dictionary.pivot_basis hp] at hi'
    have hbasis : witnessDictFin3.toDictionary.basis = ({2} : Finset (Fin 3)) := by decide
    have hi0 : i = 0 := by simpa [hbasis] using hi'
    subst hi0
    simp only [ObjectiveDictionary.pivot_toDictionary]
    rw [Dictionary.pivot_constCol_entering hp]
    simp [witnessDictFin3]
  · intro j hj
    have hj' : j ∈ (witnessDictFin3.toDictionary.pivot 2 0).cobasis := by simpa using hj
    rw [Dictionary.pivot_cobasis hp] at hj'
    have hcob : witnessDictFin3.cobasis = ({0, 1} : Finset (Fin 3)) := rfl
    rcases (by simpa [hcob] using hj' : j = 2 ∨ j = 1) with rfl | rfl
    · rw [ObjectiveDictionary.pivot_objRow_entering hp]; simp [witnessDictFin3]; norm_num
    · rw [ObjectiveDictionary.pivot_objRow_other hp (by simp [witnessDictFin3]) (by decide)]
      simp [witnessDictFin3]; norm_num

end Witnesses

end LinearProgramming
