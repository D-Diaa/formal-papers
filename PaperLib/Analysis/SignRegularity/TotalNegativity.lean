module

public import PaperLib.Analysis.SignRegularity.Basic

/-!
# Total Negativity and Total Non-Positivity of Matrices

This module develops order-bounded and rectangular total negativity
(`Matrix.IsTotallyNegativeOfOrder`, `Matrix.IsTotallyNegative`) and total non-positivity
(`Matrix.IsTotallyNonposOfOrder`, `Matrix.IsTotallyNonposRect`) over ordered commutative rings,
along with monotonicity, submatrix, contiguous submatrix, and transpose closure, entry/minor/
determinant sign bounds, order-`1` and order-`min m n` characterizations, constant-`(-1)`
sign-regularity bridges, two-sided positive diagonal scaling invariances, and concrete `Fin 2` /
`Fin 3` witnesses.

## Main declarations

* Predicates & closure API: `Matrix.IsTotallyNegativeOfOrder`, `Matrix.IsTotallyNegative`,
  `Matrix.IsTotallyNonposOfOrder`, `Matrix.IsTotallyNonposRect` (`_def`, `.mono`, `.ofOrder`,
  `.isTotallyNonposOfOrder`, `.isTotallyNonposRect`, `.submatrix`, `.contiguousSubmatrix`,
  `.transpose`, `*_transpose_iff`, `.entry_neg`, `.entry_ne_zero`, `.entry_nonpos`,
  `.pairMinor_neg`, `.det_neg`, `.det_ne_zero`, `.det_nonpos`, `isTotallyNegative_iff_ofOrder`,
  `isTotallyNonposRect_iff_ofOrder`, `isTotallyNegativeOfOrder_one_iff`,
  `isTotallyNonposOfOrder_one_iff`).
* Constant-`(-1)` sign-regularity bridges & diagonal scaling:
  `Matrix.isStrictlySignRegularWith_neg_one_iff_isTotallyNegative`,
  `Matrix.isSignRegularWith_neg_one_iff_isTotallyNonposRect`,
  `Matrix.IsTotallyNegative.isStrictlySignRegular`,
  `Matrix.IsTotallyNonposRect.isSignRegular`,
  `Matrix.isTotallyNegativeOfOrder_diagonal_mul_mul_diagonal_iff`,
  `Matrix.isTotallyNegative_diagonal_mul_mul_diagonal_iff`,
  `Matrix.isTotallyNonposOfOrder_diagonal_mul_mul_diagonal_iff`,
  `Matrix.isTotallyNonposRect_diagonal_mul_mul_diagonal_iff`.
* Concrete witnesses: `Matrix.exists_isTotallyNegative_finTwo`,
  `Matrix.exists_isTotallyNegative_finThree`,
  `Matrix.exists_isTotallyNegativeOfOrder_one_det_pos_finTwo`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

private lemma strictMono_finOne {α : Type*} [Preorder α] (a : α) :
    StrictMono (fun _ : Fin 1 ↦ a) :=
  fun _ _ hab ↦ absurd hab (by omega)

private lemma strictMono_finTwo_of_lt {α : Type*} [PartialOrder α] {a b : α} (hab : a < b) :
    StrictMono (fun u : Fin 2 ↦ if u = 0 then a else b) := fun u v huv ↦ by
  fin_cases u <;> fin_cases v <;> simp_all

private lemma card_le_min_of_strictMono' {m n k : ℕ} {r : Fin k → Fin m} {c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective)

/-! ### 1. Total negativity and total non-positivity predicates and closure API -/

section Predicates

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- `A : Matrix ι κ R` is **totally negative of order `r`** if every `k × k` minor with
`1 ≤ k ≤ r` and strictly increasing row and column indices has strictly negative determinant. -/
def IsTotallyNegativeOfOrder (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → (A.submatrix rows cols).det < 0

/-- Characterization of `Matrix.IsTotallyNegativeOfOrder` in terms of `k × k` minors
(`1 ≤ k ≤ r`). -/
theorem isTotallyNegativeOfOrder_def (r : ℕ) (A : Matrix ι κ R) :
    A.IsTotallyNegativeOfOrder r ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → (A.submatrix rows cols).det < 0 :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **totally negative** if every nonempty finite minor (`k ≥ 1`) with
strictly increasing row and column indices has strictly negative determinant. -/
def IsTotallyNegative (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → (A.submatrix rows cols).det < 0

/-- Characterization of `Matrix.IsTotallyNegative` in terms of all nonempty finite minors. -/
theorem isTotallyNegative_def (A : Matrix ι κ R) :
    A.IsTotallyNegative ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → (A.submatrix rows cols).det < 0 :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **totally non-positive of order `r`** if every `k × k` minor with
`1 ≤ k ≤ r` and strictly increasing row and column indices has nonpositive determinant. -/
def IsTotallyNonposOfOrder (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → (A.submatrix rows cols).det ≤ 0

/-- Characterization of `Matrix.IsTotallyNonposOfOrder` in terms of `k × k` minors
(`1 ≤ k ≤ r`). -/
theorem isTotallyNonposOfOrder_def (r : ℕ) (A : Matrix ι κ R) :
    A.IsTotallyNonposOfOrder r ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → (A.submatrix rows cols).det ≤ 0 :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **totally non-positive** (rectangular) if every nonempty finite minor
(`k ≥ 1`) with strictly increasing row and column indices has nonpositive determinant. -/
def IsTotallyNonposRect (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → (A.submatrix rows cols).det ≤ 0

/-- Characterization of `Matrix.IsTotallyNonposRect` in terms of all nonempty finite minors. -/
theorem isTotallyNonposRect_def (A : Matrix ι κ R) :
    A.IsTotallyNonposRect ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → (A.submatrix rows cols).det ≤ 0 :=
  Iff.rfl

/-- Downward order monotonicity of `Matrix.IsTotallyNegativeOfOrder`. -/
theorem IsTotallyNegativeOfOrder.mono {r₁ r₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNegativeOfOrder r₂) (hr : r₁ ≤ r₂) : A.IsTotallyNegativeOfOrder r₁ :=
  fun _ hk1 hkr _ _ hr' hc' ↦ hA hk1 (hkr.trans hr) hr' hc'

/-- Downward order monotonicity of `Matrix.IsTotallyNonposOfOrder`. -/
theorem IsTotallyNonposOfOrder.mono {r₁ r₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonposOfOrder r₂) (hr : r₁ ≤ r₂) : A.IsTotallyNonposOfOrder r₁ :=
  fun _ hk1 hkr _ _ hr' hc' ↦ hA hk1 (hkr.trans hr) hr' hc'

/-- A totally negative matrix is totally negative of every order `r`. -/
theorem IsTotallyNegative.ofOrder {A : Matrix ι κ R} (hA : A.IsTotallyNegative) (r : ℕ) :
    A.IsTotallyNegativeOfOrder r := fun _ hk1 _ _ _ hr hc ↦ hA hk1 hr hc

/-- A totally non-positive matrix is totally non-positive of every order `r`. -/
theorem IsTotallyNonposRect.ofOrder {A : Matrix ι κ R} (hA : A.IsTotallyNonposRect) (r : ℕ) :
    A.IsTotallyNonposOfOrder r := fun _ hk1 _ _ _ hr hc ↦ hA hk1 hr hc

/-- Every matrix totally negative of order `r` is totally non-positive of order `r`. -/
theorem IsTotallyNegativeOfOrder.isTotallyNonposOfOrder {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNegativeOfOrder r) : A.IsTotallyNonposOfOrder r :=
  fun _ hk1 hkr _ _ hr hc ↦ (hA hk1 hkr hr hc).le

/-- Every totally negative matrix is totally non-positive (`IsTotallyNonposRect`). -/
theorem IsTotallyNegative.isTotallyNonposRect {A : Matrix ι κ R} (hA : A.IsTotallyNegative) :
    A.IsTotallyNonposRect :=
  fun _ hk1 _ _ hr hc ↦ (hA hk1 hr hc).le

/-- Restricting to strictly increasing row and column maps preserves `IsTotallyNegativeOfOrder`. -/
protected theorem IsTotallyNegativeOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {r : ℕ} {A : Matrix ι κ R} (hA : A.IsTotallyNegativeOfOrder r)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsTotallyNegativeOfOrder r :=
  fun _ hk1 hkr _ _ hr hc ↦ by
    simpa [submatrix_submatrix] using hA hk1 hkr (hf.comp hr) (hg.comp hc)

/-- Restricting to strictly increasing row and column maps preserves `IsTotallyNegative`. -/
protected theorem IsTotallyNegative.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} (hA : A.IsTotallyNegative) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsTotallyNegative :=
  fun _ hk1 _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk1 (hf.comp hr) (hg.comp hc)

/-- Restricting to strictly increasing row and column maps preserves `IsTotallyNonposOfOrder`. -/
protected theorem IsTotallyNonposOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {r : ℕ} {A : Matrix ι κ R} (hA : A.IsTotallyNonposOfOrder r)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsTotallyNonposOfOrder r :=
  fun _ hk1 hkr _ _ hr hc ↦ by
    simpa [submatrix_submatrix] using hA hk1 hkr (hf.comp hr) (hg.comp hc)

/-- Restricting to strictly increasing row and column maps preserves `IsTotallyNonposRect`. -/
protected theorem IsTotallyNonposRect.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} (hA : A.IsTotallyNonposRect) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsTotallyNonposRect :=
  fun _ hk1 _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk1 (hf.comp hr) (hg.comp hc)

/-- Transposition preserves `Matrix.IsTotallyNegativeOfOrder`. -/
protected theorem IsTotallyNegativeOfOrder.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNegativeOfOrder r) : Aᵀ.IsTotallyNegativeOfOrder r :=
  fun _ hk1 hkr _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk1 hkr hc hr

/-- Transposition invariance for `Matrix.IsTotallyNegativeOfOrder`. -/
@[simp, grind =] theorem isTotallyNegativeOfOrder_transpose_iff (r : ℕ) (A : Matrix ι κ R) :
    Aᵀ.IsTotallyNegativeOfOrder r ↔ A.IsTotallyNegativeOfOrder r :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNegativeOfOrder.transpose⟩

/-- Transposition preserves `Matrix.IsTotallyNegative`. -/
protected theorem IsTotallyNegative.transpose {A : Matrix ι κ R} (hA : A.IsTotallyNegative) :
    Aᵀ.IsTotallyNegative :=
  fun _ hk1 _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk1 hc hr

/-- Transposition invariance for `Matrix.IsTotallyNegative`. -/
@[simp, grind =] theorem isTotallyNegative_transpose_iff (A : Matrix ι κ R) :
    Aᵀ.IsTotallyNegative ↔ A.IsTotallyNegative :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNegative.transpose⟩

/-- Transposition preserves `Matrix.IsTotallyNonposOfOrder`. -/
protected theorem IsTotallyNonposOfOrder.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonposOfOrder r) : Aᵀ.IsTotallyNonposOfOrder r :=
  fun _ hk1 hkr _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk1 hkr hc hr

/-- Transposition invariance for `Matrix.IsTotallyNonposOfOrder`. -/
@[simp, grind =] theorem isTotallyNonposOfOrder_transpose_iff (r : ℕ) (A : Matrix ι κ R) :
    Aᵀ.IsTotallyNonposOfOrder r ↔ A.IsTotallyNonposOfOrder r :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNonposOfOrder.transpose⟩

/-- Transposition preserves `Matrix.IsTotallyNonposRect`. -/
protected theorem IsTotallyNonposRect.transpose {A : Matrix ι κ R} (hA : A.IsTotallyNonposRect) :
    Aᵀ.IsTotallyNonposRect :=
  fun _ hk1 _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk1 hc hr

/-- Transposition invariance for `Matrix.IsTotallyNonposRect`. -/
@[simp, grind =] theorem isTotallyNonposRect_transpose_iff (A : Matrix ι κ R) :
    Aᵀ.IsTotallyNonposRect ↔ A.IsTotallyNonposRect :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNonposRect.transpose⟩

/-- Every entry of a matrix totally negative of order `r ≥ 1` is strictly negative. -/
theorem IsTotallyNegativeOfOrder.entry_neg {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNegativeOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : A i j < 0 := by
  simpa [det_fin_one] using hA (k := 1) le_rfl hr (strictMono_finOne i) (strictMono_finOne j)

/-- Every entry of a totally negative matrix is strictly negative. -/
theorem IsTotallyNegative.entry_neg {A : Matrix ι κ R} (hA : A.IsTotallyNegative) (i : ι) (j : κ) :
    A i j < 0 :=
  (hA.ofOrder 1).entry_neg le_rfl i j

/-- Every entry of a matrix totally negative of order `r ≥ 1` is nonzero. -/
theorem IsTotallyNegativeOfOrder.entry_ne_zero {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNegativeOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : A i j ≠ 0 :=
  (hA.entry_neg hr i j).ne

/-- Every entry of a totally negative matrix is nonzero. -/
theorem IsTotallyNegative.entry_ne_zero {A : Matrix ι κ R} (hA : A.IsTotallyNegative)
    (i : ι) (j : κ) : A i j ≠ 0 :=
  (hA.entry_neg i j).ne

/-- Every entry of a matrix totally non-positive of order `r ≥ 1` is nonpositive. -/
theorem IsTotallyNonposOfOrder.entry_nonpos {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonposOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : A i j ≤ 0 := by
  simpa [det_fin_one] using hA (k := 1) le_rfl hr (strictMono_finOne i) (strictMono_finOne j)

/-- Every entry of a totally non-positive matrix is nonpositive. -/
theorem IsTotallyNonposRect.entry_nonpos {A : Matrix ι κ R} (hA : A.IsTotallyNonposRect)
    (i : ι) (j : κ) : A i j ≤ 0 :=
  (hA.ofOrder 1).entry_nonpos le_rfl i j

/-- Every `2 × 2` minor of a matrix totally negative of order `r ≥ 2` is strictly negative. -/
theorem IsTotallyNegativeOfOrder.pairMinor_neg {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNegativeOfOrder r) (hr : 2 ≤ r) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ < 0 := by
  have h2 := hA (k := 2) (by decide) hr (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rwa [det_fin_two] at h2

/-- Every `2 × 2` minor of a totally negative matrix is strictly negative. -/
theorem IsTotallyNegative.pairMinor_neg {A : Matrix ι κ R} (hA : A.IsTotallyNegative)
    {i₁ i₂ : ι} {j₁ j₂ : κ} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ < 0 :=
  (hA.ofOrder 2).pairMinor_neg le_rfl hi hj

/-- A square `n × n` matrix (`1 ≤ n ≤ r`) totally negative of order `r` has negative determinant. -/
theorem IsTotallyNegativeOfOrder.det_neg {n r : ℕ} (hn1 : 1 ≤ n) (hnr : n ≤ r)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNegativeOfOrder r) : A.det < 0 := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) hn1 hnr strictMono_id strictMono_id

/-- A square `n × n` (`1 ≤ n`) totally negative matrix has strictly negative determinant. -/
theorem IsTotallyNegative.det_neg {n : ℕ} (hn1 : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNegative) : A.det < 0 :=
  (hA.ofOrder n).det_neg hn1 le_rfl

/-- A square `n × n` (`1 ≤ n`) totally negative matrix has nonzero determinant. -/
theorem IsTotallyNegative.det_ne_zero {n : ℕ} (hn1 : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNegative) : A.det ≠ 0 :=
  (hA.det_neg hn1).ne

/-- A square `n × n` (`1 ≤ n ≤ r`) matrix totally non-positive of order `r` has nonpositive
determinant. -/
theorem IsTotallyNonposOfOrder.det_nonpos {n r : ℕ} (hn1 : 1 ≤ n) (hnr : n ≤ r)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonposOfOrder r) : A.det ≤ 0 := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) hn1 hnr strictMono_id strictMono_id

/-- A square `n × n` (`1 ≤ n`) totally non-positive matrix has nonpositive determinant. -/
theorem IsTotallyNonposRect.det_nonpos {n : ℕ} (hn1 : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonposRect) : A.det ≤ 0 :=
  (hA.ofOrder n).det_nonpos hn1 le_rfl

/-- On `Fin m × Fin n` matrices, `IsTotallyNegative` agrees with `IsTotallyNegativeOfOrder r`
whenever `min m n ≤ r`. -/
theorem isTotallyNegative_iff_ofOrder {m n r : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hr : min m n ≤ r) : A.IsTotallyNegative ↔ A.IsTotallyNegativeOfOrder r :=
  ⟨fun h ↦ h.ofOrder r, fun h _ hk1 _ _ hr' hc' ↦
    h hk1 ((card_le_min_of_strictMono' hr' hc').trans hr) hr' hc'⟩

/-- On `Fin m × Fin n` matrices, `IsTotallyNonposRect` agrees with `IsTotallyNonposOfOrder r`
whenever `min m n ≤ r`. -/
theorem isTotallyNonposRect_iff_ofOrder {m n r : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hr : min m n ≤ r) : A.IsTotallyNonposRect ↔ A.IsTotallyNonposOfOrder r :=
  ⟨fun h ↦ h.ofOrder r, fun h _ hk1 _ _ hr' hc' ↦
    h hk1 ((card_le_min_of_strictMono' hr' hc').trans hr) hr' hc'⟩

/-- Order-`1` total negativity is equivalent to all entries being strictly negative. -/
theorem isTotallyNegativeOfOrder_one_iff (A : Matrix ι κ R) :
    A.IsTotallyNegativeOfOrder 1 ↔ ∀ i j, A i j < 0 := by
  refine ⟨fun h i j ↦ h.entry_neg le_rfl i j, fun h k hk1 hkr rows cols _ _ ↦ ?_⟩
  have hk : k = 1 := by omega
  subst hk
  simpa [det_fin_one] using h (rows 0) (cols 0)

/-- Order-`1` total non-positivity is equivalent to all entries being nonpositive. -/
theorem isTotallyNonposOfOrder_one_iff (A : Matrix ι κ R) :
    A.IsTotallyNonposOfOrder 1 ↔ ∀ i j, A i j ≤ 0 := by
  refine ⟨fun h i j ↦ h.entry_nonpos le_rfl i j, fun h k hk1 hkr rows cols _ _ ↦ ?_⟩
  have hk : k = 1 := by omega
  subst hk
  simpa [det_fin_one] using h (rows 0) (cols 0)

end Predicates

section ContiguousSubmatrix

variable {m n r : ℕ} {R : Type*} [CommRing R] [PartialOrder R]

/-- Contiguous square submatrices preserve `Matrix.IsTotallyNegativeOfOrder`. -/
protected theorem IsTotallyNegativeOfOrder.contiguousSubmatrix {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyNegativeOfOrder r) {k i₀ j₀ : ℕ} (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) :
    (A.contiguousSubmatrix k hi hj).IsTotallyNegativeOfOrder r := by
  rw [contiguousSubmatrix_def]
  exact hA.submatrix (fun _ _ hab ↦ by change i₀ + _ < i₀ + _; omega)
    (fun _ _ hab ↦ by change j₀ + _ < j₀ + _; omega)

/-- Contiguous square submatrices preserve `Matrix.IsTotallyNonposOfOrder`. -/
protected theorem IsTotallyNonposOfOrder.contiguousSubmatrix {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyNonposOfOrder r) {k i₀ j₀ : ℕ} (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) :
    (A.contiguousSubmatrix k hi hj).IsTotallyNonposOfOrder r := by
  rw [contiguousSubmatrix_def]
  exact hA.submatrix (fun _ _ hab ↦ by change i₀ + _ < i₀ + _; omega)
    (fun _ _ hab ↦ by change j₀ + _ < j₀ + _; omega)

end ContiguousSubmatrix

/-! ### 2. Sign-regularity bridges and positive diagonal scaling invariances -/

section Bridges

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]
  [IsOrderedAddMonoid R]

/-- Constant-`(-1)` strict sign regularity agrees with `Matrix.IsTotallyNegative`. -/
@[simp, grind =] theorem isStrictlySignRegularWith_neg_one_iff_isTotallyNegative
    (A : Matrix ι κ R) :
    A.IsStrictlySignRegularWith (fun _ ↦ -1) ↔ A.IsTotallyNegative := by
  constructor
  · intro hA k hk1 rows cols hr hc
    simpa [neg_pos] using hA hk1 hr hc
  · intro hA k hk1 rows cols hr hc
    simpa [neg_pos] using hA hk1 hr hc

/-- Constant-`(-1)` sign regularity agrees with `Matrix.IsTotallyNonposRect`. -/
@[simp, grind =] theorem isSignRegularWith_neg_one_iff_isTotallyNonposRect (A : Matrix ι κ R) :
    A.IsSignRegularWith (fun _ ↦ -1) ↔ A.IsTotallyNonposRect := by
  constructor
  · intro hA k hk1 rows cols hr hc
    simpa [neg_nonneg] using hA hk1 hr hc
  · intro hA k hk1 rows cols hr hc
    simpa [neg_nonneg] using hA hk1 hr hc

/-- Every totally negative matrix is strictly sign-regular (`Matrix.IsStrictlySignRegular`). -/
theorem IsTotallyNegative.isStrictlySignRegular {A : Matrix ι κ R} (hA : A.IsTotallyNegative) :
    A.IsStrictlySignRegular :=
  ⟨fun _ ↦ -1, (isStrictlySignRegularWith_neg_one_iff_isTotallyNegative A).mpr hA⟩

/-- Every totally non-positive matrix is sign-regular (`Matrix.IsSignRegular`). -/
theorem IsTotallyNonposRect.isSignRegular {A : Matrix ι κ R} (hA : A.IsTotallyNonposRect) :
    A.IsSignRegular :=
  ⟨fun _ ↦ -1, (isSignRegularWith_neg_one_iff_isTotallyNonposRect A).mpr hA⟩

end Bridges

section DiagonalScaling

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [PartialOrder ι] [PartialOrder κ] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [PartialOrder ι] [PartialOrder κ] in
private lemma det_submatrix_diagonal_lt_zero_iff' (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det < 0 ↔
      (A.submatrix rows cols).det < 0 := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  constructor
  · intro h
    rw [← neg_pos] at h ⊢
    have hneg : 0 < (∏ a, d₁ (rows a)) * (-(A.submatrix rows cols).det) * ∏ b, d₂ (cols b) := by
      have heq : (∏ a, d₁ (rows a)) * (-(A.submatrix rows cols).det) * ∏ b, d₂ (cols b) =
          -((∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b)) := by ring
      rwa [heq]
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hneg hp2.le) hp1.le
  · intro h
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp1 h) hp2

omit [PartialOrder ι] [PartialOrder κ] in
private lemma det_submatrix_diagonal_le_zero_iff' (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ≤ 0 ↔
      (A.submatrix rows cols).det ≤ 0 := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  constructor
  · intro h
    rw [← neg_nonneg] at h ⊢
    have hneg : 0 ≤ (∏ a, d₁ (rows a)) * (-(A.submatrix rows cols).det) * ∏ b, d₂ (cols b) := by
      have heq : (∏ a, d₁ (rows a)) * (-(A.submatrix rows cols).det) * ∏ b, d₂ (cols b) =
          -((∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b)) := by ring
      rwa [heq]
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hneg hp2) hp1
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp1.le h) hp2.le

/-- Two-sided strictly positive diagonal scaling invariance of `IsTotallyNegativeOfOrder`. -/
theorem isTotallyNegativeOfOrder_diagonal_mul_mul_diagonal_iff (r : ℕ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyNegativeOfOrder r ↔ A.IsTotallyNegativeOfOrder r :=
  ⟨fun h _ hk1 hkr rows cols hr hc ↦
      (det_submatrix_diagonal_lt_zero_iff' A hd₁ hd₂ rows cols).mp (h hk1 hkr hr hc),
   fun h _ hk1 hkr rows cols hr hc ↦
      (det_submatrix_diagonal_lt_zero_iff' A hd₁ hd₂ rows cols).mpr (h hk1 hkr hr hc)⟩

/-- Two-sided strictly positive diagonal scaling invariance of `IsTotallyNegative`. -/
theorem isTotallyNegative_diagonal_mul_mul_diagonal_iff (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyNegative ↔ A.IsTotallyNegative := by
  simpa only [← isStrictlySignRegularWith_neg_one_iff_isTotallyNegative] using
    isStrictlySignRegularWith_diagonal_mul_mul_diagonal_iff (fun _ ↦ -1) A hd₁ hd₂

/-- Two-sided strictly positive diagonal scaling invariance of `IsTotallyNonposOfOrder`. -/
theorem isTotallyNonposOfOrder_diagonal_mul_mul_diagonal_iff (r : ℕ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyNonposOfOrder r ↔ A.IsTotallyNonposOfOrder r :=
  ⟨fun h _ hk1 hkr rows cols hr hc ↦
      (det_submatrix_diagonal_le_zero_iff' A hd₁ hd₂ rows cols).mp (h hk1 hkr hr hc),
   fun h _ hk1 hkr rows cols hr hc ↦
      (det_submatrix_diagonal_le_zero_iff' A hd₁ hd₂ rows cols).mpr (h hk1 hkr hr hc)⟩

/-- Two-sided strictly positive diagonal scaling invariance of `IsTotallyNonposRect`. -/
theorem isTotallyNonposRect_diagonal_mul_mul_diagonal_iff (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsTotallyNonposRect ↔ A.IsTotallyNonposRect := by
  simpa only [← isSignRegularWith_neg_one_iff_isTotallyNonposRect] using
    isSignRegularWith_diagonal_mul_mul_diagonal_iff (fun _ ↦ -1) A hd₁ hd₂

end DiagonalScaling

/-! ### 3. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness: there exists a `2 × 2` totally negative real matrix. -/
theorem exists_isTotallyNegative_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyNegative := by
  obtain ⟨B, hB, _⟩ := exists_isStrictlySignRegularWith_alt_finTwo
  refine ⟨-B, (isStrictlySignRegularWith_neg_one_iff_isTotallyNegative (-B)).mp ?_⟩
  refine hB.neg.congr_pattern fun k hk ↦ ?_
  rcases k with _ | k'
  · omega
  · rw [Nat.add_sub_cancel, pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, mul_one]

/-- Concrete `Fin 3` witness: there exists a `3 × 3` totally negative real matrix. -/
theorem exists_isTotallyNegative_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsTotallyNegative := by
  obtain ⟨B, hB, _⟩ := exists_isStrictlySignRegularWith_alt_finThree
  refine ⟨-B, (isStrictlySignRegularWith_neg_one_iff_isTotallyNegative (-B)).mp ?_⟩
  refine hB.neg.congr_pattern fun k hk ↦ ?_
  rcases k with _ | k'
  · omega
  · rw [Nat.add_sub_cancel, pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, mul_one]

/-- Order-separation witness on `Fin 2`: `Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else -1`
is totally negative of order `1` (all entries negative) with strictly positive determinant `3`. -/
theorem exists_isTotallyNegativeOfOrder_one_det_pos_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyNegativeOfOrder 1 ∧ 0 < A.det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -2 else -1
  refine ⟨A, fun k hk1 hkr rows cols _ _ ↦ ?_, ?_⟩
  · have hk : k = 1 := by omega
    subst hk
    rw [det_fin_one, submatrix_apply]
    simp only [A, of_apply]
    split_ifs <;> norm_num
  · rw [det_fin_two]
    norm_num [A]

end Witnesses

end Matrix
