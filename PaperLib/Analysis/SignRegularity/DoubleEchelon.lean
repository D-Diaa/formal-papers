module

public import PaperLib.Analysis.TotalPositivity.Basic

/-!
# Double Echelon Patterns and the Order-2 Totally Nonnegative Zero-Pattern Theorem

Canonical $(0, +)$-pattern predicates (`Matrix.HasNoZeroRowCol`, `Matrix.IsDoubleEchelonPattern`,
`Matrix.RealizesZeroPosPattern`, `Matrix.AllowsTotallyNonnegOfOrder`), explicit first- and
last-nonzero column-index characterization of double echelon patterns, Fallat–Johnson's order-`2`
totally nonnegative zero-pattern realization theorem
(`allowsTotallyNonnegOfOrder_two_iff_isDoubleEchelonPattern`), and concrete `Fin 2` / `Fin 3` /
`Fin 4` witnesses.

## Main declarations

* Support & realization predicates: `Matrix.HasNoZeroRowCol`, `Matrix.RealizesZeroPosPattern`,
  `Matrix.AllowsTotallyNonnegOfOrder`, together with `_def`, `_iff`, `.mono`, transposition, order
  reversal, and submatrix APIs
* Double echelon patterns & monotone bounds: `Matrix.IsDoubleEchelonPattern`,
  `Matrix.rowFirstCol`, `Matrix.rowLastCol`, `Matrix.HasNoZeroRowCol.isDoubleEchelonPattern_iff`,
  `Matrix.HasNoZeroRowCol.isDoubleEchelonPattern_iff_exists`
* Order-`2` zero-pattern theorem: `Matrix.isDoubleEchelonPattern_of_isTotallyNonnegOfOrder_two`,
  `Matrix.exists_isTotallyNonnegOfOrder_two_of_isDoubleEchelonPattern`,
  `Matrix.allowsTotallyNonnegOfOrder_two_iff_isDoubleEchelonPattern`
* Concrete witnesses: `Matrix.exists_doubleEchelon_tridiagonal_finThree`,
  `Matrix.exists_doubleEchelon_banded_finFour`, `Matrix.exists_not_doubleEchelon_finTwo`
-/

@[expose] public section

namespace Matrix

/-! ### 1. Zero-row/column-free patterns and `(0, +)` realization -/

section SupportAndRealization

variable {m n : ℕ}

/-- A `(0, +)`-pattern `P : Matrix (Fin m) (Fin n) Bool` (with `true` representing `+` and `false`
representing `0`) has **no zero row and no zero column** if every row and every column contains at
least one `true` entry. -/
def HasNoZeroRowCol (P : Matrix (Fin m) (Fin n) Bool) : Prop :=
  (∀ i : Fin m, ∃ j : Fin n, P i j = true) ∧ (∀ j : Fin n, ∃ i : Fin m, P i j = true)

theorem hasNoZeroRowCol_def (P : Matrix (Fin m) (Fin n) Bool) :
    P.HasNoZeroRowCol ↔
      (∀ i : Fin m, ∃ j : Fin n, P i j = true) ∧
        (∀ j : Fin n, ∃ i : Fin m, P i j = true) :=
  Iff.rfl

theorem HasNoZeroRowCol.row_exists {P : Matrix (Fin m) (Fin n) Bool} (hP : P.HasNoZeroRowCol)
    (i : Fin m) : ∃ j : Fin n, P i j = true :=
  hP.1 i

theorem HasNoZeroRowCol.col_exists {P : Matrix (Fin m) (Fin n) Bool} (hP : P.HasNoZeroRowCol)
    (j : Fin n) : ∃ i : Fin m, P i j = true :=
  hP.2 j

@[simp, grind =]
theorem hasNoZeroRowCol_transpose_iff (P : Matrix (Fin m) (Fin n) Bool) :
    Pᵀ.HasNoZeroRowCol ↔ P.HasNoZeroRowCol := by
  simp [HasNoZeroRowCol, and_comm]

@[simp, grind =]
theorem hasNoZeroRowCol_rev_iff (P : Matrix (Fin m) (Fin n) Bool) :
    (P.submatrix Fin.rev Fin.rev).HasNoZeroRowCol ↔ P.HasNoZeroRowCol := by
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hr (Fin.rev i); exact ⟨Fin.rev j, by simpa using hj⟩
    · obtain ⟨i, hi⟩ := hc (Fin.rev j); exact ⟨Fin.rev i, by simpa using hi⟩
  · rintro ⟨hr, hc⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hr (Fin.rev i); exact ⟨Fin.rev j, by simpa using hj⟩
    · obtain ⟨i, hi⟩ := hc (Fin.rev j); exact ⟨Fin.rev i, by simpa using hi⟩

/-- A real matrix `A` **realizes** a `(0, +)`-pattern `P` if `0 < A i j` wherever `P i j = true`
and `A i j = 0` wherever `P i j = false`. -/
def RealizesZeroPosPattern (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i j, if P i j then 0 < A i j else A i j = 0

theorem realizesZeroPosPattern_def (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) Bool) :
    A.RealizesZeroPosPattern P ↔ ∀ i j, if P i j then 0 < A i j else A i j = 0 :=
  Iff.rfl

theorem realizesZeroPosPattern_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) Bool) :
    A.RealizesZeroPosPattern P ↔
      (∀ i j, 0 ≤ A i j) ∧ ∀ i j, P i j = true ↔ 0 < A i j := by
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hij := h i j
      cases hP : P i j <;> simp_all [le_of_lt]
    · have hij := h i j
      cases hP : P i j <;> simp_all
  · intro ⟨hnn, hiff⟩ i j
    cases hP : P i j
    · have hnot : ¬ (0 < A i j) := by simp [← hiff, hP]
      exact le_antisymm (not_lt.mp hnot) (hnn i j)
    · exact (hiff i j).mp hP

theorem RealizesZeroPosPattern.pos_of_true {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P)
    {i : Fin m} {j : Fin n} (hij : P i j = true) : 0 < A i j := by
  simpa [hij] using hA i j

theorem RealizesZeroPosPattern.eq_zero_of_false {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P)
    {i : Fin m} {j : Fin n} (hij : P i j = false) : A i j = 0 := by
  simpa [hij] using hA i j

theorem RealizesZeroPosPattern.nonneg {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P) (i : Fin m) (j : Fin n) :
    0 ≤ A i j :=
  ((realizesZeroPosPattern_iff A P).mp hA).1 i j

theorem RealizesZeroPosPattern.pos_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P) (i : Fin m) (j : Fin n) :
    0 < A i j ↔ P i j = true :=
  (((realizesZeroPosPattern_iff A P).mp hA).2 i j).symm

theorem RealizesZeroPosPattern.ne_zero_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P) (i : Fin m) (j : Fin n) :
    A i j ≠ 0 ↔ P i j = true := by
  rw [← hA.pos_iff i j]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hA.nonneg i j) hne.symm, ne_of_gt⟩

theorem RealizesZeroPosPattern.eq_zero_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P) (i : Fin m) (j : Fin n) :
    A i j = 0 ↔ P i j = false := by
  have h := hA.ne_zero_iff i j
  cases hP : P i j <;> simp_all

theorem RealizesZeroPosPattern.decide_pos_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P) :
    (Matrix.of fun i j ↦ decide (0 < A i j)) = P := by
  ext i j
  simp [hA.pos_iff i j]

@[simp, grind =]
theorem realizesZeroPosPattern_decide_pos_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    A.RealizesZeroPosPattern (Matrix.of fun i j ↦ decide (0 < A i j)) ↔
      ∀ i j, 0 ≤ A i j := by
  rw [realizesZeroPosPattern_iff]
  simp

@[simp, grind =]
theorem realizesZeroPosPattern_transpose_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) Bool) :
    Aᵀ.RealizesZeroPosPattern Pᵀ ↔ A.RealizesZeroPosPattern P :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

@[simp, grind =]
theorem realizesZeroPosPattern_rev_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) Bool) :
    (A.submatrix Fin.rev Fin.rev).RealizesZeroPosPattern (P.submatrix Fin.rev Fin.rev) ↔
      A.RealizesZeroPosPattern P := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h (Fin.rev i) (Fin.rev j)⟩
  simpa using h (Fin.rev i) (Fin.rev j)

protected theorem RealizesZeroPosPattern.submatrix {m' n' : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    (A.submatrix f g).RealizesZeroPosPattern (P.submatrix f g) :=
  fun i j ↦ hA (f i) (g j)

theorem RealizesZeroPosPattern.hasNoZeroRowCol_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hA : A.RealizesZeroPosPattern P) :
    P.HasNoZeroRowCol ↔ (∀ i, ∃ j, A i j ≠ 0) ∧ (∀ j, ∃ i, A i j ≠ 0) := by
  simp only [HasNoZeroRowCol, hA.ne_zero_iff]

/-- A `(0, +)`-pattern `P` **allows total nonnegativity of order `r`** if there exists a real matrix
`A` realizing `P` that is totally nonnegative of order `r`. -/
def AllowsTotallyNonnegOfOrder (r : ℕ) (P : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∃ A : Matrix (Fin m) (Fin n) ℝ, A.RealizesZeroPosPattern P ∧ A.IsTotallyNonnegOfOrder r

theorem allowsTotallyNonnegOfOrder_def (r : ℕ) (P : Matrix (Fin m) (Fin n) Bool) :
    P.AllowsTotallyNonnegOfOrder r ↔
      ∃ A : Matrix (Fin m) (Fin n) ℝ,
        A.RealizesZeroPosPattern P ∧ A.IsTotallyNonnegOfOrder r :=
  Iff.rfl

theorem AllowsTotallyNonnegOfOrder.mono {r₁ r₂ : ℕ} {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.AllowsTotallyNonnegOfOrder r₂) (hr : r₁ ≤ r₂) :
    P.AllowsTotallyNonnegOfOrder r₁ :=
  let ⟨A, hA, hTN⟩ := hP
  ⟨A, hA, hTN.mono hr⟩

@[simp, grind =]
theorem allowsTotallyNonnegOfOrder_transpose_iff (r : ℕ) (P : Matrix (Fin m) (Fin n) Bool) :
    Pᵀ.AllowsTotallyNonnegOfOrder r ↔ P.AllowsTotallyNonnegOfOrder r := by
  constructor
  · rintro ⟨A, hA, hTN⟩
    exact ⟨Aᵀ, by simpa using (realizesZeroPosPattern_transpose_iff A Pᵀ).mpr hA,
      hTN.transpose⟩
  · rintro ⟨A, hA, hTN⟩
    exact ⟨Aᵀ, (realizesZeroPosPattern_transpose_iff A P).mpr hA, hTN.transpose⟩

@[simp, grind =]
theorem allowsTotallyNonnegOfOrder_rev_iff (r : ℕ) (P : Matrix (Fin m) (Fin n) Bool) :
    (P.submatrix Fin.rev Fin.rev).AllowsTotallyNonnegOfOrder r ↔
      P.AllowsTotallyNonnegOfOrder r := by
  constructor
  · rintro ⟨A, hA, hTN⟩
    refine ⟨A.submatrix Fin.rev Fin.rev, ?_, (isTotallyNonnegOfOrder_rev_iff r A).mpr hTN⟩
    have hrev := (realizesZeroPosPattern_rev_iff A (P.submatrix Fin.rev Fin.rev)).mpr hA
    have hP : (P.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev = P := by
      ext i j; simp
    rwa [hP] at hrev
  · rintro ⟨A, hA, hTN⟩
    exact ⟨A.submatrix Fin.rev Fin.rev, (realizesZeroPosPattern_rev_iff A P).mpr hA,
      (isTotallyNonnegOfOrder_rev_iff r A).mpr hTN⟩

protected theorem AllowsTotallyNonnegOfOrder.submatrix {m' n' r : ℕ}
    {P : Matrix (Fin m) (Fin n) Bool} (hP : P.AllowsTotallyNonnegOfOrder r)
    {f : Fin m' → Fin m} {g : Fin n' → Fin n} (hf : StrictMono f) (hg : StrictMono g) :
    (P.submatrix f g).AllowsTotallyNonnegOfOrder r :=
  let ⟨A, hA, hTN⟩ := hP
  ⟨A.submatrix f g, hA.submatrix f g, hTN.submatrix hf hg⟩

/-- Every `(0, +)`-pattern allows total nonnegativity of order `1` via its `0`/`1` indicator
matrix. -/
theorem allowsTotallyNonnegOfOrder_one (P : Matrix (Fin m) (Fin n) Bool) :
    P.AllowsTotallyNonnegOfOrder 1 := by
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if P i j then 1 else 0
  refine ⟨A, fun i j ↦ ?_, fun k hk rows cols _ _ ↦ ?_⟩
  · cases hP : P i j <;> simp [A, hP]
  · interval_cases k
    · simp [det_isEmpty]
    · rw [det_fin_one]
      cases hP : P (rows 0) (cols 0) <;> simp [A, hP]

theorem allowsTotallyNonnegOfOrder_zero (P : Matrix (Fin m) (Fin n) Bool) :
    P.AllowsTotallyNonnegOfOrder 0 :=
  (allowsTotallyNonnegOfOrder_one P).mono (Nat.zero_le 1)

end SupportAndRealization

/-! ### 2. Double echelon patterns and monotone row-endpoint characterization -/

section DoubleEchelonPattern

variable {m n : ℕ}

/-- A `(0, +)`-pattern `P : Matrix (Fin m) (Fin n) Bool` is a **double echelon pattern** if:
1. every row of `P` is a contiguous interval of `true`s; and
2. for all `i₁ < i₂` and `j₁ < j₂`, neither
   `(P i₁ j₁, P i₁ j₂, P i₂ j₁) = (false, true, true)` nor
   `(P i₁ j₂, P i₂ j₁, P i₂ j₂) = (true, true, false)` occurs. -/
def IsDoubleEchelonPattern (P : Matrix (Fin m) (Fin n) Bool) : Prop :=
  (∀ i j₁ j₂ j₃, j₁ ≤ j₂ → j₂ ≤ j₃ →
      P i j₁ = true → P i j₃ = true → P i j₂ = true) ∧
    (∀ ⦃i₁ i₂ : Fin m⦄ ⦃j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ →
      ¬ (P i₁ j₁ = false ∧ P i₁ j₂ = true ∧ P i₂ j₁ = true)) ∧
    (∀ ⦃i₁ i₂ : Fin m⦄ ⦃j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ →
      ¬ (P i₁ j₂ = true ∧ P i₂ j₁ = true ∧ P i₂ j₂ = false))

theorem isDoubleEchelonPattern_def (P : Matrix (Fin m) (Fin n) Bool) :
    P.IsDoubleEchelonPattern ↔
      (∀ i j₁ j₂ j₃, j₁ ≤ j₂ → j₂ ≤ j₃ →
          P i j₁ = true → P i j₃ = true → P i j₂ = true) ∧
        (∀ ⦃i₁ i₂ : Fin m⦄ ⦃j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ →
          ¬ (P i₁ j₁ = false ∧ P i₁ j₂ = true ∧ P i₂ j₁ = true)) ∧
        (∀ ⦃i₁ i₂ : Fin m⦄ ⦃j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ →
          ¬ (P i₁ j₂ = true ∧ P i₂ j₁ = true ∧ P i₂ j₂ = false)) :=
  Iff.rfl

theorem IsDoubleEchelonPattern.row_interval {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.IsDoubleEchelonPattern) (i : Fin m) {j₁ j₂ j₃ : Fin n} (h₁₂ : j₁ ≤ j₂)
    (h₂₃ : j₂ ≤ j₃) (h₁ : P i j₁ = true) (h₃ : P i j₃ = true) : P i j₂ = true :=
  hP.1 i j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃

theorem IsDoubleEchelonPattern.eq_true_top_left {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.IsDoubleEchelonPattern) {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂)
    (hj : j₁ < j₂) (h₁₂ : P i₁ j₂ = true) (h₂₁ : P i₂ j₁ = true) :
    P i₁ j₁ = true := by
  by_contra hfalse
  exact hP.2.1 hi hj ⟨Bool.eq_false_iff.mpr hfalse, h₁₂, h₂₁⟩

theorem IsDoubleEchelonPattern.eq_true_bottom_right {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.IsDoubleEchelonPattern) {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂)
    (hj : j₁ < j₂) (h₁₂ : P i₁ j₂ = true) (h₂₁ : P i₂ j₁ = true) :
    P i₂ j₂ = true := by
  by_contra hfalse
  exact hP.2.2 hi hj ⟨h₁₂, h₂₁, Bool.eq_false_iff.mpr hfalse⟩

protected theorem IsDoubleEchelonPattern.submatrix {m' n' : ℕ} {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.IsDoubleEchelonPattern) {f : Fin m' → Fin m} {g : Fin n' → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) : (P.submatrix f g).IsDoubleEchelonPattern := by
  refine ⟨fun i j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃ ↦ ?_,
    fun i₁ i₂ j₁ j₂ hi hj h ↦ ?_, fun i₁ i₂ j₁ j₂ hi hj h ↦ ?_⟩
  · exact hP.row_interval (f i) (hg.monotone h₁₂) (hg.monotone h₂₃) h₁ h₃
  · exact hP.2.1 (hf hi) (hg hj) h
  · exact hP.2.2 (hf hi) (hg hj) h

@[simp, grind =]
theorem isDoubleEchelonPattern_rev_iff (P : Matrix (Fin m) (Fin n) Bool) :
    (P.submatrix Fin.rev Fin.rev).IsDoubleEchelonPattern ↔ P.IsDoubleEchelonPattern := by
  have fwd : ∀ Q : Matrix (Fin m) (Fin n) Bool,
      Q.IsDoubleEchelonPattern → (Q.submatrix Fin.rev Fin.rev).IsDoubleEchelonPattern := by
    intro Q hQ
    refine ⟨fun i j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃ ↦ ?_,
      fun i₁ i₂ j₁ j₂ hi hj ⟨h₁₁, h₁₂, h₂₁⟩ ↦ ?_,
      fun i₁ i₂ j₁ j₂ hi hj ⟨h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
    · exact hQ.row_interval (Fin.rev i)
        (Fin.rev_le_rev.mpr h₂₃) (Fin.rev_le_rev.mpr h₁₂) h₃ h₁
    · exact hQ.2.2 (Fin.rev_lt_rev.mpr hi) (Fin.rev_lt_rev.mpr hj) ⟨h₂₁, h₁₂, h₁₁⟩
    · exact hQ.2.1 (Fin.rev_lt_rev.mpr hi) (Fin.rev_lt_rev.mpr hj) ⟨h₂₂, h₂₁, h₁₂⟩
  refine ⟨fun h ↦ ?_, fwd P⟩
  have hsub : (P.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev = P := by
    ext i j; simp
  simpa [hsub] using fwd (P.submatrix Fin.rev Fin.rev) h

/-- When every row of a double echelon pattern `P` contains a `true` entry, every column of `P`
is also a contiguous interval of `true`s. -/
theorem IsDoubleEchelonPattern.col_interval {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.IsDoubleEchelonPattern) (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true)
    (j : Fin n) {i₁ i₂ i₃ : Fin m} (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (h₁ : P i₁ j = true) (h₃ : P i₃ j = true) : P i₂ j = true := by
  rcases eq_or_lt_of_le h₁₂ with rfl | hi₁₂
  · exact h₁
  rcases eq_or_lt_of_le h₂₃ with rfl | hi₂₃
  · exact h₃
  by_contra h₂
  have h₂f : P i₂ j = false := Bool.eq_false_iff.mpr h₂
  obtain ⟨j', hj'⟩ := hrow i₂
  rcases lt_trichotomy j' j with hlt | rfl | hgt
  · exact hP.2.2 hi₁₂ hlt ⟨h₁, hj', h₂f⟩
  · exact absurd hj' (by simp [h₂f])
  · exact hP.2.1 hi₂₃ hgt ⟨h₂f, hj', h₃⟩

/-- When `P` has no zero row and no zero column, `Pᵀ` is a double echelon pattern if and only if
`P` is. -/
theorem HasNoZeroRowCol.isDoubleEchelonPattern_transpose_iff {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.HasNoZeroRowCol) : Pᵀ.IsDoubleEchelonPattern ↔ P.IsDoubleEchelonPattern := by
  have fwd : ∀ {a b : ℕ} (Q : Matrix (Fin a) (Fin b) Bool),
      Q.HasNoZeroRowCol → Q.IsDoubleEchelonPattern → Qᵀ.IsDoubleEchelonPattern := by
    intro a b Q hQ hQde
    refine ⟨fun j i₁ i₂ i₃ h₁₂ h₂₃ h₁ h₃ ↦
        hQde.col_interval hQ.row_exists j h₁₂ h₂₃ h₁ h₃,
      fun j₁ j₂ i₁ i₂ hj hi h ↦ hQde.2.1 hi hj ⟨h.1, h.2.2, h.2.1⟩,
      fun j₁ j₂ i₁ i₂ hj hi h ↦ hQde.2.2 hi hj ⟨h.2.1, h.1, h.2.2⟩⟩
  exact ⟨fun h ↦ by simpa using fwd Pᵀ ((hasNoZeroRowCol_transpose_iff P).mpr hP) h,
    fwd P hP⟩

theorem rowSupport_nonempty {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ P i j = true).Nonempty := by
  obtain ⟨j, hj⟩ := hrow i
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- First (minimum) column index `j` in row `i` with `P i j = true`, given that row `i` has at
least one `true` entry. -/
def rowFirstCol (P : Matrix (Fin m) (Fin n) Bool)
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) : Fin n :=
  (Finset.univ.filter fun j : Fin n ↦ P i j = true).min' (rowSupport_nonempty hrow i)

theorem rowFirstCol_def (P : Matrix (Fin m) (Fin n) Bool)
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) :
    P.rowFirstCol hrow i =
      (Finset.univ.filter fun j : Fin n ↦ P i j = true).min'
        (rowSupport_nonempty hrow i) :=
  rfl

theorem rowFirstCol_spec {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) :
    P i (P.rowFirstCol hrow i) = true :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (rowSupport_nonempty hrow i))).2

theorem rowFirstCol_le {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) {i : Fin m} {j : Fin n}
    (hij : P i j = true) : P.rowFirstCol hrow i ≤ j :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

theorem eq_false_of_lt_rowFirstCol {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) {i : Fin m} {j : Fin n}
    (hj : j < P.rowFirstCol hrow i) : P i j = false := by
  by_contra htrue
  exact not_le_of_gt hj (rowFirstCol_le hrow (Bool.eq_true_of_not_eq_false htrue))

/-- Last (maximum) column index `j` in row `i` with `P i j = true`, given that row `i` has at
least one `true` entry. -/
def rowLastCol (P : Matrix (Fin m) (Fin n) Bool)
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) : Fin n :=
  (Finset.univ.filter fun j : Fin n ↦ P i j = true).max' (rowSupport_nonempty hrow i)

theorem rowLastCol_def (P : Matrix (Fin m) (Fin n) Bool)
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) :
    P.rowLastCol hrow i =
      (Finset.univ.filter fun j : Fin n ↦ P i j = true).max'
        (rowSupport_nonempty hrow i) :=
  rfl

theorem rowLastCol_spec {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) :
    P i (P.rowLastCol hrow i) = true :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (rowSupport_nonempty hrow i))).2

theorem le_rowLastCol {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) {i : Fin m} {j : Fin n}
    (hij : P i j = true) : j ≤ P.rowLastCol hrow i :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

theorem eq_false_of_rowLastCol_lt {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) {i : Fin m} {j : Fin n}
    (hj : P.rowLastCol hrow i < j) : P i j = false := by
  by_contra htrue
  exact not_le_of_gt hj (le_rowLastCol hrow (Bool.eq_true_of_not_eq_false htrue))

theorem rowFirstCol_le_rowLastCol {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) (i : Fin m) :
    P.rowFirstCol hrow i ≤ P.rowLastCol hrow i :=
  rowFirstCol_le hrow (rowLastCol_spec hrow i)

private lemma isDoubleEchelonPattern_of_monotone_bounds {P : Matrix (Fin m) (Fin n) Bool}
    {α β : Fin m → Fin n} (hα : Monotone α) (hβ : Monotone β)
    (hmem : ∀ i j, P i j = true ↔ α i ≤ j ∧ j ≤ β i) : P.IsDoubleEchelonPattern := by
  refine ⟨fun i j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃ ↦ ?_,
    fun i₁ i₂ j₁ j₂ hi hj ⟨h₁₁, h₁₂, h₂₁⟩ ↦ ?_,
    fun i₁ i₂ j₁ j₂ hi hj ⟨h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  · have ⟨ha, _⟩ := (hmem i j₁).mp h₁
    have ⟨_, hb⟩ := (hmem i j₃).mp h₃
    exact (hmem i j₂).mpr ⟨ha.trans h₁₂, h₂₃.trans hb⟩
  · have ⟨_, h₁₂b⟩ := (hmem i₁ j₂).mp h₁₂
    have ⟨h₂₁a, _⟩ := (hmem i₂ j₁).mp h₂₁
    have htrue : P i₁ j₁ = true :=
      (hmem i₁ j₁).mpr ⟨(hα hi.le).trans h₂₁a, hj.le.trans h₁₂b⟩
    simp [htrue] at h₁₁
  · have ⟨_, h₁₂b⟩ := (hmem i₁ j₂).mp h₁₂
    have ⟨h₂₁a, _⟩ := (hmem i₂ j₁).mp h₂₁
    have htrue : P i₂ j₂ = true :=
      (hmem i₂ j₂).mpr ⟨h₂₁a.trans hj.le, h₁₂b.trans (hβ hi.le)⟩
    simp [htrue] at h₂₂

/-- Explicit first- and last-nonzero column-index characterization of double echelon patterns when
every row is nonzero: `P` is double echelon if and only if each row `i` equals the interval
`[rowFirstCol P hrow i, rowLastCol P hrow i]` and both endpoint functions are monotone. -/
theorem isDoubleEchelonPattern_iff_rowFirstCol_rowLastCol {P : Matrix (Fin m) (Fin n) Bool}
    (hrow : ∀ i : Fin m, ∃ j : Fin n, P i j = true) :
    P.IsDoubleEchelonPattern ↔
      (∀ i j, P i j = true ↔ P.rowFirstCol hrow i ≤ j ∧ j ≤ P.rowLastCol hrow i) ∧
        Monotone (P.rowFirstCol hrow) ∧ Monotone (P.rowLastCol hrow) := by
  constructor
  · intro hP
    refine ⟨fun i j ↦ ⟨fun hij ↦ ⟨rowFirstCol_le hrow hij, le_rowLastCol hrow hij⟩,
        fun ⟨h1, h2⟩ ↦ hP.row_interval i h1 h2 (rowFirstCol_spec hrow i)
          (rowLastCol_spec hrow i)⟩, ?_, ?_⟩
    · intro i₁ i₂ hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact le_rfl
      · by_contra hnot
        have hltc : P.rowFirstCol hrow i₂ < P.rowFirstCol hrow i₁ := lt_of_not_ge hnot
        exact hP.2.1 hlt hltc
          ⟨eq_false_of_lt_rowFirstCol hrow hltc, rowFirstCol_spec hrow i₁,
            rowFirstCol_spec hrow i₂⟩
    · intro i₁ i₂ hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact le_rfl
      · by_contra hnot
        have hltc : P.rowLastCol hrow i₂ < P.rowLastCol hrow i₁ := lt_of_not_ge hnot
        exact hP.2.2 hlt hltc
          ⟨rowLastCol_spec hrow i₁, rowLastCol_spec hrow i₂,
            eq_false_of_rowLastCol_lt hrow hltc⟩
  · rintro ⟨hmem, hα, hβ⟩
    exact isDoubleEchelonPattern_of_monotone_bounds hα hβ hmem

/-- Explicit first- and last-nonzero column-index characterization of double echelon patterns under
`HasNoZeroRowCol`. -/
theorem HasNoZeroRowCol.isDoubleEchelonPattern_iff {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.HasNoZeroRowCol) :
    P.IsDoubleEchelonPattern ↔
      (∀ i j, P i j = true ↔
          P.rowFirstCol hP.row_exists i ≤ j ∧ j ≤ P.rowLastCol hP.row_exists i) ∧
        Monotone (P.rowFirstCol hP.row_exists) ∧ Monotone (P.rowLastCol hP.row_exists) :=
  isDoubleEchelonPattern_iff_rowFirstCol_rowLastCol hP.row_exists

/-- Existential monotone-interval characterization of double echelon patterns under
`HasNoZeroRowCol`. -/
theorem HasNoZeroRowCol.isDoubleEchelonPattern_iff_exists {P : Matrix (Fin m) (Fin n) Bool}
    (hP : P.HasNoZeroRowCol) :
    P.IsDoubleEchelonPattern ↔
      ∃ α β : Fin m → Fin n,
        Monotone α ∧ Monotone β ∧ ∀ i j, P i j = true ↔ α i ≤ j ∧ j ≤ β i :=
  ⟨fun hDE ↦
    let h := hP.isDoubleEchelonPattern_iff.mp hDE
    ⟨P.rowFirstCol hP.row_exists, P.rowLastCol hP.row_exists, h.2.1, h.2.2, h.1⟩,
   fun ⟨_, _, hα, hβ, hmem⟩ ↦ isDoubleEchelonPattern_of_monotone_bounds hα hβ hmem⟩

end DoubleEchelonPattern

/-! ### 3. Fallat–Johnson `TN_2` zero-pattern theorem -/

section FallatJohnsonTN2

variable {m n : ℕ}

theorem realizesZeroPosPattern_support_of_isTotallyNonnegOfOrder {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegOfOrder r) :
    A.RealizesZeroPosPattern (Matrix.of fun i j ↦ decide (0 < A i j)) :=
  (realizesZeroPosPattern_decide_pos_iff A).mpr fun i j ↦ hA.entry_nonneg hr i j

theorem hasNoZeroRowCol_support_of_isTotallyNonnegOfOrder {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegOfOrder r)
    (hnz : (∀ i, ∃ j, A i j ≠ 0) ∧ (∀ j, ∃ i, A i j ≠ 0)) :
    (Matrix.of fun i j ↦ decide (0 < A i j)).HasNoZeroRowCol :=
  ((realizesZeroPosPattern_support_of_isTotallyNonnegOfOrder hr hA).hasNoZeroRowCol_iff).mpr hnz

/-- If a real matrix `A` realizing a zero-row/column-free pattern `P` is totally nonnegative of
order `2`, then `P` is a double echelon pattern. -/
theorem IsDoubleEchelonPattern.of_realizesZeroPosPattern {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin n) Bool} (hreal : A.RealizesZeroPosPattern P)
    (hTN : A.IsTotallyNonnegOfOrder 2) (hP : P.HasNoZeroRowCol) : P.IsDoubleEchelonPattern := by
  refine ⟨fun i j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃ ↦ ?_,
    fun i₁ i₂ j₁ j₂ hi hj ⟨h₁₁, h₁₂, h₂₁⟩ ↦ ?_,
    fun i₁ i₂ j₁ j₂ hi hj ⟨h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le h₁₂ with rfl | hj₁₂
    · exact h₁
    rcases eq_or_lt_of_le h₂₃ with rfl | hj₂₃
    · exact h₃
    by_contra h₂
    have h₂f : P i j₂ = false := Bool.eq_false_iff.mpr h₂
    have hA1 : 0 < A i j₁ := hreal.pos_of_true h₁
    have hA2 : A i j₂ = 0 := hreal.eq_zero_of_false h₂f
    have hA3 : 0 < A i j₃ := hreal.pos_of_true h₃
    obtain ⟨i', hi'⟩ := hP.col_exists j₂
    have hAi' : 0 < A i' j₂ := hreal.pos_of_true hi'
    rcases lt_trichotomy i' i with hlt | rfl | hgt
    · have hminor := hTN.pairMinor_nonneg le_rfl hlt hj₁₂
      have hpos : 0 < A i' j₂ * A i j₁ := mul_pos hAi' hA1
      linarith [show A i' j₁ * A i j₂ = 0 by simp [hA2]]
    · linarith
    · have hminor := hTN.pairMinor_nonneg le_rfl hgt hj₂₃
      have hpos : 0 < A i j₃ * A i' j₂ := mul_pos hA3 hAi'
      linarith [show A i j₂ * A i' j₃ = 0 by simp [hA2]]
  · have hminor := hTN.pairMinor_nonneg le_rfl hi hj
    have hpos : 0 < A i₁ j₂ * A i₂ j₁ :=
      mul_pos (hreal.pos_of_true h₁₂) (hreal.pos_of_true h₂₁)
    have hzero : A i₁ j₁ * A i₂ j₂ = 0 := by simp [hreal.eq_zero_of_false h₁₁]
    linarith
  · have hminor := hTN.pairMinor_nonneg le_rfl hi hj
    have hpos : 0 < A i₁ j₂ * A i₂ j₁ :=
      mul_pos (hreal.pos_of_true h₁₂) (hreal.pos_of_true h₂₁)
    have hzero : A i₁ j₁ * A i₂ j₂ = 0 := by simp [hreal.eq_zero_of_false h₂₂]
    linarith

/-- **Fallat–Johnson `TN_2` zero-pattern theorem (forward direction)**: the support pattern
`(fun i j ↦ decide (0 < A i j))` of any order-`2` totally nonnegative matrix `A` with no zero row
and no zero column is a double echelon pattern. -/
theorem isDoubleEchelonPattern_of_isTotallyNonnegOfOrder_two {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegOfOrder 2)
    (hnz : (∀ i, ∃ j, A i j ≠ 0) ∧ (∀ j, ∃ i, A i j ≠ 0)) :
    (Matrix.of fun i j ↦ decide (0 < A i j)).IsDoubleEchelonPattern :=
  IsDoubleEchelonPattern.of_realizesZeroPosPattern
    (realizesZeroPosPattern_support_of_isTotallyNonnegOfOrder (by decide) hA) hA
    (hasNoZeroRowCol_support_of_isTotallyNonnegOfOrder (by decide) hA hnz)

/-- **Fallat–Johnson `TN_2` zero-pattern theorem (backward direction)**: every double echelon
pattern `P` is realized by the masked exponential-kernel matrix
`A i j := if P i j then Real.exp ((i : ℝ) * (j : ℝ)) else 0`, which is totally nonnegative of
order `2`. -/
theorem exists_isTotallyNonnegOfOrder_two_of_isDoubleEchelonPattern
    {P : Matrix (Fin m) (Fin n) Bool} (hP : P.IsDoubleEchelonPattern) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      A.RealizesZeroPosPattern P ∧ A.IsTotallyNonnegOfOrder 2 := by
  let A : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if P i j then Real.exp ((i : ℝ) * (j : ℝ)) else 0
  have hreal : A.RealizesZeroPosPattern P := fun i j ↦ by
    cases hPij : P i j <;> simp [A, hPij, Real.exp_pos]
  refine ⟨A, hreal, fun k hk rows cols hrows hcols ↦ ?_⟩
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one]
    exact hreal.nonneg (rows 0) (cols 0)
  · rw [det_fin_two, sub_nonneg]
    have hi : rows 0 < rows 1 := hrows (show (0 : Fin 2) < 1 by decide)
    have hj : cols 0 < cols 1 := hcols (show (0 : Fin 2) < 1 by decide)
    change A (rows 0) (cols 1) * A (rows 1) (cols 0) ≤
      A (rows 0) (cols 0) * A (rows 1) (cols 1)
    by_cases h12 : P (rows 0) (cols 1) = true
    · by_cases h21 : P (rows 1) (cols 0) = true
      · have h11 : P (rows 0) (cols 0) = true := hP.eq_true_top_left hi hj h12 h21
        have h22 : P (rows 1) (cols 1) = true := hP.eq_true_bottom_right hi hj h12 h21
        simp only [A, Matrix.of_apply, h11, h12, h21, h22, ↓reduceIte, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hiR : ((rows 0 : ℕ) : ℝ) < ((rows 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hi
        have hjR : ((cols 0 : ℕ) : ℝ) < ((cols 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hj
        nlinarith
      · have h21f : P (rows 1) (cols 0) = false := Bool.eq_false_iff.mpr h21
        simp only [A, Matrix.of_apply, h21f, Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact mul_nonneg (hreal.nonneg _ _) (hreal.nonneg _ _)
    · have h12f : P (rows 0) (cols 1) = false := Bool.eq_false_iff.mpr h12
      simp only [A, Matrix.of_apply, h12f, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonneg (hreal.nonneg _ _) (hreal.nonneg _ _)

/-- **Fallat–Johnson `TN_2` zero-pattern theorem**: a `(0, +)`-pattern `P` with no zero row and no
zero column allows an order-`2` totally nonnegative realization if and only if `P` is a double
echelon pattern. -/
theorem allowsTotallyNonnegOfOrder_two_iff_isDoubleEchelonPattern
    {P : Matrix (Fin m) (Fin n) Bool} (hP : P.HasNoZeroRowCol) :
    P.AllowsTotallyNonnegOfOrder 2 ↔ P.IsDoubleEchelonPattern :=
  ⟨fun ⟨_, hreal, hTN⟩ ↦ IsDoubleEchelonPattern.of_realizesZeroPosPattern hreal hTN hP,
   exists_isTotallyNonnegOfOrder_two_of_isDoubleEchelonPattern⟩

end FallatJohnsonTN2

/-! ### 4. Concrete `Fin 2`, `Fin 3`, and `Fin 4` witnesses -/

section Witnesses

/-- Active `Fin 3` witness: the `3 × 3` tridiagonal `(0, +)`-pattern has no zero row or column, is
a double echelon pattern, and allows an order-`2` totally nonnegative realization. -/
theorem exists_doubleEchelon_tridiagonal_finThree :
    ∃ P : Matrix (Fin 3) (Fin 3) Bool,
      P.HasNoZeroRowCol ∧ P.IsDoubleEchelonPattern ∧ P.AllowsTotallyNonnegOfOrder 2 := by
  let P : Matrix (Fin 3) (Fin 3) Bool :=
    Matrix.of fun i j ↦ decide (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1)
  have hnz : P.HasNoZeroRowCol :=
    ⟨fun i ↦ ⟨i, by simp [P]⟩, fun j ↦ ⟨j, by simp [P]⟩⟩
  let α : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
  let β : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 2
  have hDE : P.IsDoubleEchelonPattern := by
    refine (hnz.isDoubleEchelonPattern_iff_exists).mpr ⟨α, β, ?_, ?_, fun i j ↦ ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [α]
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [β]
    · fin_cases i <;> fin_cases j <;> decide
  exact ⟨P, hnz, hDE, (allowsTotallyNonnegOfOrder_two_iff_isDoubleEchelonPattern hnz).mpr hDE⟩

/-- Active `Fin 4` witness: an asymmetric `4 × 4` banded `(0, +)`-pattern has no zero row or
column, is a double echelon pattern, and allows an order-`2` totally nonnegative realization. -/
theorem exists_doubleEchelon_banded_finFour :
    ∃ P : Matrix (Fin 4) (Fin 4) Bool,
      P.HasNoZeroRowCol ∧ P.IsDoubleEchelonPattern ∧ P.AllowsTotallyNonnegOfOrder 2 := by
  let α : Fin 4 → Fin 4 := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  let β : Fin 4 → Fin 4 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3
  let P : Matrix (Fin 4) (Fin 4) Bool := Matrix.of fun i j ↦ decide (α i ≤ j ∧ j ≤ β i)
  have hnz : P.HasNoZeroRowCol := by
    refine ⟨fun i ↦ ⟨α i, ?_⟩, fun j ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases j
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
  have hDE : P.IsDoubleEchelonPattern := by
    refine (hnz.isDoubleEchelonPattern_iff_exists).mpr ⟨α, β, ?_, ?_, fun i j ↦ ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [α]
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [β]
    · simp [P]
  exact ⟨P, hnz, hDE, (allowsTotallyNonnegOfOrder_two_iff_isDoubleEchelonPattern hnz).mpr hDE⟩

/-- Negative `Fin 2` witness: the `2 × 2` anti-diagonal `(0, +)`-pattern has no zero row or
column, is not a double echelon pattern, and does not allow any order-`2` totally nonnegative
realization. -/
theorem exists_not_doubleEchelon_finTwo :
    ∃ P : Matrix (Fin 2) (Fin 2) Bool,
      P.HasNoZeroRowCol ∧ ¬ P.IsDoubleEchelonPattern ∧ ¬ P.AllowsTotallyNonnegOfOrder 2 := by
  let P : Matrix (Fin 2) (Fin 2) Bool := Matrix.of fun i j ↦ decide (i.1 ≠ j.1)
  have hnz : P.HasNoZeroRowCol := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
    · fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
  have hnot : ¬ P.IsDoubleEchelonPattern := fun hDE ↦ by
    have hfalse : P 0 0 = true :=
      hDE.eq_true_top_left (by decide : (0 : Fin 2) < 1) (by decide : (0 : Fin 2) < 1)
        (by decide) (by decide)
    simp [P] at hfalse
  exact ⟨P, hnz, hnot, fun hTN ↦
    hnot ((allowsTotallyNonnegOfOrder_two_iff_isDoubleEchelonPattern hnz).mp hTN)⟩

end Witnesses

end Matrix
