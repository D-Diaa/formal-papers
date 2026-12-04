module

public import PaperLib.LinearAlgebra.Multilinear.PiezoelectricTensor.SphereMax

/-!
# Biquadratic Tensors: Symmetries, Contractions, Half-Gradients, and Positivity

Algebraic and order-theoretic foundations for fourth-order biquadratic tensors
`PaperLib.BiquadraticTensor I J R := I → J → I → J → R` over general scalar types `R` (semirings,
commutative semirings, fields of characteristic zero, strict ordered fields, and `ℝ`): structural
predicates (`IsWeaklySymm`, `IsSymm`, `IsNonneg`, `IsPos`, `IsDiagonal`), canonical constructions
(`idTensor`, `allOnesTensor`, `kronMatrix`, `symmetrize`, `HasSymmKronDecomp`, `reindex`),
biquadratic evaluation `eval`, four mode contractions (`contractXRight`, `contractXLeft`,
`contractYRight`, `contractYLeft`), symmetrized half-gradients (`gradX`, `gradY`), associated
symmetric quadratic-form matrices (`matX`, `matY`), real positive (semi)definiteness
(`IsPosSemidef`, `IsPosDef`), and explicit `Fin 2` non-vacuity and separation witnesses.

## Main declarations

* `PaperLib.BiquadraticTensor`: `abbrev` for `I → J → I → J → R`.
* `PaperLib.BiquadraticTensor.IsWeaklySymm`, `PaperLib.BiquadraticTensor.IsSymm`,
  `PaperLib.BiquadraticTensor.IsNonneg`, `PaperLib.BiquadraticTensor.IsPos`,
  `PaperLib.BiquadraticTensor.IsDiagonal`: structural predicates with characterization equivalences,
  implication bridges, linear closure, and `reindex` invariance.
* `PaperLib.BiquadraticTensor.idTensor`, `PaperLib.BiquadraticTensor.allOnesTensor`,
  `PaperLib.BiquadraticTensor.kronMatrix`, `PaperLib.BiquadraticTensor.symmetrize`,
  `PaperLib.BiquadraticTensor.HasSymmKronDecomp`, `PaperLib.BiquadraticTensor.reindex`: canonical
  constructions, symmetrization, symmetric Kronecker-product decomposition, and index reindexing.
* `PaperLib.BiquadraticTensor.eval`, `PaperLib.BiquadraticTensor.contractXRight`,
  `PaperLib.BiquadraticTensor.contractXLeft`, `PaperLib.BiquadraticTensor.contractYRight`,
  `PaperLib.BiquadraticTensor.contractYLeft`: biquadratic form and four directional contractions.
* `PaperLib.BiquadraticTensor.gradX`, `PaperLib.BiquadraticTensor.gradY`,
  `PaperLib.BiquadraticTensor.matX`, `PaperLib.BiquadraticTensor.matY`: half-gradients, symmetric
  quadratic-form matrices, `matX_mulVec`, `matY_mulVec`, `dotProduct_gradX`, `dotProduct_gradY`,
  `symmetrize_eval`, `symmetrize_gradX`, `symmetrize_gradY`, `HasSymmKronDecomp.eval_eq`, and
  `IsNonneg.abs_eval_le_eval_abs`.
* `PaperLib.BiquadraticTensor.IsPosSemidef`, `PaperLib.BiquadraticTensor.IsPosDef`: real positive
  semidefiniteness and positive definiteness on `PaperLib.Matrix.unitDotSphere`.
* `PaperLib.BiquadraticTensor.exists_isSymm_fin_two`,
  `PaperLib.BiquadraticTensor.exists_isWeaklySymm_not_isSymm`,
  `PaperLib.BiquadraticTensor.exists_not_isWeaklySymm`,
  `PaperLib.BiquadraticTensor.exists_isPos_fin_two`,
  `PaperLib.BiquadraticTensor.exists_isNonneg_not_isPos`,
  `PaperLib.BiquadraticTensor.exists_not_isNonneg`,
  `PaperLib.BiquadraticTensor.exists_isDiagonal_fin_two`,
  `PaperLib.BiquadraticTensor.exists_not_isDiagonal`,
  `PaperLib.BiquadraticTensor.exists_isPosDef_fin_two`,
  `PaperLib.BiquadraticTensor.exists_isPosSemidef_not_isPosDef`,
  `PaperLib.BiquadraticTensor.exists_not_isPosSemidef`: nontrivial `Fin 2` witnesses.
-/

public section

open scoped Matrix

namespace PaperLib

/-- A fourth-order biquadratic tensor indexed by `I` and `J` with entries in `R`, represented as
`I → J → I → J → R`. -/
abbrev BiquadraticTensor (I J R : Type*) := I → J → I → J → R

namespace BiquadraticTensor

/-! ### Structural Predicates -/

section Predicates
variable {I J R : Type*}

/-- Weak symmetry of a biquadratic tensor: `A i₁ j₁ i₂ j₂ = A i₂ j₂ i₁ j₁`. -/
def IsWeaklySymm (A : BiquadraticTensor I J R) : Prop :=
  ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ = A i₂ j₂ i₁ j₁

theorem isWeaklySymm_def (A : BiquadraticTensor I J R) :
    A.IsWeaklySymm = (∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ = A i₂ j₂ i₁ j₁) := by rfl

@[grind =] theorem isWeaklySymm_iff (A : BiquadraticTensor I J R) :
    A.IsWeaklySymm ↔ ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ = A i₂ j₂ i₁ j₁ := by rfl

/-- Symmetry of a biquadratic tensor: invariance under independently swapping `i₁, i₂` and
independently swapping `j₁, j₂`. -/
def IsSymm (A : BiquadraticTensor I J R) : Prop :=
  ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ = A i₂ j₁ i₁ j₂ ∧ A i₁ j₁ i₂ j₂ = A i₁ j₂ i₂ j₁

theorem isSymm_def (A : BiquadraticTensor I J R) :
    A.IsSymm = (∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ = A i₂ j₁ i₁ j₂ ∧ A i₁ j₁ i₂ j₂ = A i₁ j₂ i₂ j₁) :=
  by rfl

@[grind =] theorem isSymm_iff (A : BiquadraticTensor I J R) :
    A.IsSymm ↔ ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ = A i₂ j₁ i₁ j₂ ∧ A i₁ j₁ i₂ j₂ = A i₁ j₂ i₂ j₁ :=
  by rfl

/-- Swapping `i₁, i₂` preserves entries of a symmetric biquadratic tensor. -/
theorem IsSymm.swap_left {A : BiquadraticTensor I J R} (hA : A.IsSymm) (i₁ : I) (j₁ : J)
    (i₂ : I) (j₂ : J) : A i₁ j₁ i₂ j₂ = A i₂ j₁ i₁ j₂ := (hA i₁ j₁ i₂ j₂).1

/-- Swapping `j₁, j₂` preserves entries of a symmetric biquadratic tensor. -/
theorem IsSymm.swap_right {A : BiquadraticTensor I J R} (hA : A.IsSymm) (i₁ : I) (j₁ : J)
    (i₂ : I) (j₂ : J) : A i₁ j₁ i₂ j₂ = A i₁ j₂ i₂ j₁ := (hA i₁ j₁ i₂ j₂).2

/-- Swapping both pairs of indices preserves entries of a symmetric biquadratic tensor. -/
theorem IsSymm.swap_both {A : BiquadraticTensor I J R} (hA : A.IsSymm) (i₁ : I) (j₁ : J)
    (i₂ : I) (j₂ : J) : A i₁ j₁ i₂ j₂ = A i₂ j₂ i₁ j₁ :=
  (hA.swap_left i₁ j₁ i₂ j₂).trans (hA.swap_right i₂ j₁ i₁ j₂)

/-- Every symmetric biquadratic tensor is weakly symmetric. -/
theorem IsSymm.isWeaklySymm {A : BiquadraticTensor I J R} (hA : A.IsSymm) : A.IsWeaklySymm :=
  hA.swap_both

/-- Entrywise nonnegativity of a biquadratic tensor. -/
def IsNonneg [LE R] [Zero R] (A : BiquadraticTensor I J R) : Prop :=
  ∀ i₁ j₁ i₂ j₂, 0 ≤ A i₁ j₁ i₂ j₂

theorem isNonneg_def [LE R] [Zero R] (A : BiquadraticTensor I J R) :
    A.IsNonneg = (∀ i₁ j₁ i₂ j₂, 0 ≤ A i₁ j₁ i₂ j₂) := by rfl

@[grind =] theorem isNonneg_iff [LE R] [Zero R] (A : BiquadraticTensor I J R) :
    A.IsNonneg ↔ ∀ i₁ j₁ i₂ j₂, 0 ≤ A i₁ j₁ i₂ j₂ := by rfl

/-- Entrywise positivity of a biquadratic tensor. -/
def IsPos [LT R] [Zero R] (A : BiquadraticTensor I J R) : Prop :=
  ∀ i₁ j₁ i₂ j₂, 0 < A i₁ j₁ i₂ j₂

theorem isPos_def [LT R] [Zero R] (A : BiquadraticTensor I J R) :
    A.IsPos = (∀ i₁ j₁ i₂ j₂, 0 < A i₁ j₁ i₂ j₂) := by rfl

@[grind =] theorem isPos_iff [LT R] [Zero R] (A : BiquadraticTensor I J R) :
    A.IsPos ↔ ∀ i₁ j₁ i₂ j₂, 0 < A i₁ j₁ i₂ j₂ := by rfl

/-- Every entrywise positive biquadratic tensor is entrywise nonnegative. -/
theorem IsPos.isNonneg [Preorder R] [Zero R] {A : BiquadraticTensor I J R} (hA : A.IsPos) :
    A.IsNonneg := fun i₁ j₁ i₂ j₂ ↦ (hA i₁ j₁ i₂ j₂).le

/-- Diagonality of a biquadratic tensor: `A i₁ j₁ i₂ j₂ = 0` whenever `i₁ ≠ i₂` or `j₁ ≠ j₂`. -/
def IsDiagonal [Zero R] (A : BiquadraticTensor I J R) : Prop :=
  ∀ i₁ j₁ i₂ j₂, (i₁ ≠ i₂ ∨ j₁ ≠ j₂) → A i₁ j₁ i₂ j₂ = 0

theorem isDiagonal_def [Zero R] (A : BiquadraticTensor I J R) :
    A.IsDiagonal = (∀ i₁ j₁ i₂ j₂, (i₁ ≠ i₂ ∨ j₁ ≠ j₂) → A i₁ j₁ i₂ j₂ = 0) := by rfl

@[grind =] theorem isDiagonal_iff [Zero R] (A : BiquadraticTensor I J R) :
    A.IsDiagonal ↔ ∀ i₁ j₁ i₂ j₂, (i₁ ≠ i₂ ∨ j₁ ≠ j₂) → A i₁ j₁ i₂ j₂ = 0 := by rfl

/-- A diagonal biquadratic tensor vanishes when the `I`-indices differ. -/
theorem IsDiagonal.eq_zero_of_ne_left [Zero R] {A : BiquadraticTensor I J R}
    (hA : A.IsDiagonal) {i₁ i₂ : I} (hi : i₁ ≠ i₂) (j₁ j₂ : J) : A i₁ j₁ i₂ j₂ = 0 :=
  hA i₁ j₁ i₂ j₂ (Or.inl hi)

/-- A diagonal biquadratic tensor vanishes when the `J`-indices differ. -/
theorem IsDiagonal.eq_zero_of_ne_right [Zero R] {A : BiquadraticTensor I J R}
    (hA : A.IsDiagonal) (i₁ i₂ : I) {j₁ j₂ : J} (hj : j₁ ≠ j₂) : A i₁ j₁ i₂ j₂ = 0 :=
  hA i₁ j₁ i₂ j₂ (Or.inr hj)

/-- Every diagonal biquadratic tensor is symmetric. -/
theorem IsDiagonal.isSymm [Zero R] {A : BiquadraticTensor I J R} (hA : A.IsDiagonal) :
    A.IsSymm := by
  classical
  intro i₁ j₁ i₂ j₂
  refine ⟨?_, ?_⟩
  · by_cases hi : i₁ = i₂
    · subst hi; rfl
    · rw [hA.eq_zero_of_ne_left hi, hA.eq_zero_of_ne_left (Ne.symm hi)]
  · by_cases hj : j₁ = j₂
    · subst hj; rfl
    · rw [hA.eq_zero_of_ne_right _ _ hj, hA.eq_zero_of_ne_right _ _ (Ne.symm hj)]

/-- The zero tensor is weakly symmetric. -/
theorem isWeaklySymm_zero [Zero R] : (0 : BiquadraticTensor I J R).IsWeaklySymm :=
  fun _ _ _ _ ↦ rfl

/-- Weak symmetry is closed under addition. -/
theorem IsWeaklySymm.add [Add R] {A B : BiquadraticTensor I J R} (hA : A.IsWeaklySymm)
    (hB : B.IsWeaklySymm) : (A + B).IsWeaklySymm :=
  fun i₁ j₁ i₂ j₂ ↦ congrArg₂ (· + ·) (hA i₁ j₁ i₂ j₂) (hB i₁ j₁ i₂ j₂)

/-- Weak symmetry is closed under negation. -/
theorem IsWeaklySymm.neg [Neg R] {A : BiquadraticTensor I J R} (hA : A.IsWeaklySymm) :
    (-A).IsWeaklySymm := fun i₁ j₁ i₂ j₂ ↦ congrArg (- ·) (hA i₁ j₁ i₂ j₂)

/-- Weak symmetry is closed under subtraction. -/
theorem IsWeaklySymm.sub [Sub R] {A B : BiquadraticTensor I J R} (hA : A.IsWeaklySymm)
    (hB : B.IsWeaklySymm) : (A - B).IsWeaklySymm :=
  fun i₁ j₁ i₂ j₂ ↦ congrArg₂ (· - ·) (hA i₁ j₁ i₂ j₂) (hB i₁ j₁ i₂ j₂)

/-- Weak symmetry is closed under scalar multiplication. -/
theorem IsWeaklySymm.smul {α : Type*} [SMul α R] {A : BiquadraticTensor I J R}
    (hA : A.IsWeaklySymm) (c : α) : (c • A).IsWeaklySymm :=
  fun i₁ j₁ i₂ j₂ ↦ congrArg (c • ·) (hA i₁ j₁ i₂ j₂)

/-- The zero tensor is symmetric. -/
theorem isSymm_zero [Zero R] : (0 : BiquadraticTensor I J R).IsSymm :=
  fun _ _ _ _ ↦ ⟨rfl, rfl⟩

/-- Symmetry is closed under addition. -/
theorem IsSymm.add [Add R] {A B : BiquadraticTensor I J R} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A + B).IsSymm := fun i₁ j₁ i₂ j₂ ↦
  ⟨congrArg₂ (· + ·) (hA.swap_left i₁ j₁ i₂ j₂) (hB.swap_left i₁ j₁ i₂ j₂),
    congrArg₂ (· + ·) (hA.swap_right i₁ j₁ i₂ j₂) (hB.swap_right i₁ j₁ i₂ j₂)⟩

/-- Symmetry is closed under negation. -/
theorem IsSymm.neg [Neg R] {A : BiquadraticTensor I J R} (hA : A.IsSymm) : (-A).IsSymm :=
  fun i₁ j₁ i₂ j₂ ↦
    ⟨congrArg (- ·) (hA.swap_left i₁ j₁ i₂ j₂), congrArg (- ·) (hA.swap_right i₁ j₁ i₂ j₂)⟩

/-- Symmetry is closed under subtraction. -/
theorem IsSymm.sub [Sub R] {A B : BiquadraticTensor I J R} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A - B).IsSymm := fun i₁ j₁ i₂ j₂ ↦
  ⟨congrArg₂ (· - ·) (hA.swap_left i₁ j₁ i₂ j₂) (hB.swap_left i₁ j₁ i₂ j₂),
    congrArg₂ (· - ·) (hA.swap_right i₁ j₁ i₂ j₂) (hB.swap_right i₁ j₁ i₂ j₂)⟩

/-- Symmetry is closed under scalar multiplication. -/
theorem IsSymm.smul {α : Type*} [SMul α R] {A : BiquadraticTensor I J R} (hA : A.IsSymm)
    (c : α) : (c • A).IsSymm := fun i₁ j₁ i₂ j₂ ↦
  ⟨congrArg (c • ·) (hA.swap_left i₁ j₁ i₂ j₂), congrArg (c • ·) (hA.swap_right i₁ j₁ i₂ j₂)⟩

/-- The zero tensor is nonnegative. -/
theorem isNonneg_zero [Preorder R] [Zero R] : (0 : BiquadraticTensor I J R).IsNonneg :=
  fun _ _ _ _ ↦ le_rfl

/-- Entrywise nonnegativity is closed under addition. -/
theorem IsNonneg.add [AddMonoid R] [Preorder R] [AddLeftMono R]
    {A B : BiquadraticTensor I J R} (hA : A.IsNonneg) (hB : B.IsNonneg) : (A + B).IsNonneg :=
  fun i₁ j₁ i₂ j₂ ↦ add_nonneg (hA i₁ j₁ i₂ j₂) (hB i₁ j₁ i₂ j₂)

/-- Entrywise nonnegativity is preserved under nonnegative scalar multiplication. -/
theorem IsNonneg.smul [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : BiquadraticTensor I J R} (hA : A.IsNonneg) {c : R} (hc : 0 ≤ c) : (c • A).IsNonneg :=
  fun i₁ j₁ i₂ j₂ ↦ mul_nonneg hc (hA i₁ j₁ i₂ j₂)

/-- Entrywise positivity is closed under addition. -/
theorem IsPos.add [AddMonoid R] [Preorder R] [AddLeftStrictMono R]
    {A B : BiquadraticTensor I J R} (hA : A.IsPos) (hB : B.IsPos) : (A + B).IsPos :=
  fun i₁ j₁ i₂ j₂ ↦ add_pos (hA i₁ j₁ i₂ j₂) (hB i₁ j₁ i₂ j₂)

/-- Entrywise positivity is preserved under positive scalar multiplication. -/
theorem IsPos.smul [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : BiquadraticTensor I J R} (hA : A.IsPos) {c : R} (hc : 0 < c) : (c • A).IsPos :=
  fun i₁ j₁ i₂ j₂ ↦ mul_pos hc (hA i₁ j₁ i₂ j₂)

/-- The zero tensor is diagonal. -/
theorem isDiagonal_zero [Zero R] : (0 : BiquadraticTensor I J R).IsDiagonal :=
  fun _ _ _ _ _ ↦ rfl

/-- Diagonality is closed under addition. -/
theorem IsDiagonal.add [AddZeroClass R] {A B : BiquadraticTensor I J R} (hA : A.IsDiagonal)
    (hB : B.IsDiagonal) : (A + B).IsDiagonal :=
  fun i₁ j₁ i₂ j₂ h ↦ by simp [hA i₁ j₁ i₂ j₂ h, hB i₁ j₁ i₂ j₂ h]

/-- Diagonality is closed under negation. -/
theorem IsDiagonal.neg [SubtractionMonoid R] {A : BiquadraticTensor I J R} (hA : A.IsDiagonal) :
    (-A).IsDiagonal := fun i₁ j₁ i₂ j₂ h ↦ by simp [hA i₁ j₁ i₂ j₂ h]

/-- Diagonality is closed under subtraction. -/
theorem IsDiagonal.sub [SubNegZeroMonoid R] {A B : BiquadraticTensor I J R}
    (hA : A.IsDiagonal) (hB : B.IsDiagonal) : (A - B).IsDiagonal :=
  fun i₁ j₁ i₂ j₂ h ↦ by simp [hA i₁ j₁ i₂ j₂ h, hB i₁ j₁ i₂ j₂ h]

/-- Diagonality is closed under scalar multiplication. -/
theorem IsDiagonal.smul {α : Type*} [Zero R] [SMulZeroClass α R] {A : BiquadraticTensor I J R}
    (hA : A.IsDiagonal) (c : α) : (c • A).IsDiagonal :=
  fun i₁ j₁ i₂ j₂ h ↦ by simp [hA i₁ j₁ i₂ j₂ h]

end Predicates

/-! ### Canonical Constructions and Reindexing -/

section Constructions
variable {I J I' J' R : Type*}

/-- The **identity biquadratic tensor** `I_{i₁ j₁ i₂ j₂} = 1` if `i₁ = i₂ ∧ j₁ = j₂` and `0`
otherwise. -/
def idTensor [DecidableEq I] [DecidableEq J] [Zero R] [One R] : BiquadraticTensor I J R :=
  fun i₁ j₁ i₂ j₂ ↦ if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0

theorem idTensor_def [DecidableEq I] [DecidableEq J] [Zero R] [One R] :
    (idTensor : BiquadraticTensor I J R) =
      fun i₁ j₁ i₂ j₂ ↦ if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by rfl

@[simp, grind =] theorem idTensor_apply [DecidableEq I] [DecidableEq J] [Zero R] [One R]
    (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) :
    (idTensor : BiquadraticTensor I J R) i₁ j₁ i₂ j₂ =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by rfl

/-- The identity biquadratic tensor is diagonal. -/
theorem idTensor_isDiagonal [DecidableEq I] [DecidableEq J] [Zero R] [One R] :
    (idTensor : BiquadraticTensor I J R).IsDiagonal := fun i₁ j₁ i₂ j₂ h ↦ by
  simp only [idTensor_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact h.elim (absurd rfl) (absurd rfl)

/-- The identity biquadratic tensor is symmetric. -/
theorem idTensor_isSymm [DecidableEq I] [DecidableEq J] [Zero R] [One R] :
    (idTensor : BiquadraticTensor I J R).IsSymm := idTensor_isDiagonal.isSymm

/-- The identity biquadratic tensor is weakly symmetric. -/
theorem idTensor_isWeaklySymm [DecidableEq I] [DecidableEq J] [Zero R] [One R] :
    (idTensor : BiquadraticTensor I J R).IsWeaklySymm := idTensor_isSymm.isWeaklySymm

/-- The identity biquadratic tensor is entrywise nonnegative. -/
theorem idTensor_isNonneg [DecidableEq I] [DecidableEq J] [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] : (idTensor : BiquadraticTensor I J R).IsNonneg := fun i₁ j₁ i₂ j₂ ↦ by
  simp only [idTensor_apply]; split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The **all-ones biquadratic tensor** with every entry equal to `1`. -/
def allOnesTensor [One R] : BiquadraticTensor I J R := fun _ _ _ _ ↦ 1

theorem allOnesTensor_def [One R] :
    (allOnesTensor : BiquadraticTensor I J R) = fun _ _ _ _ ↦ 1 := by rfl

@[simp, grind =] theorem allOnesTensor_apply [One R] (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) :
    (allOnesTensor : BiquadraticTensor I J R) i₁ j₁ i₂ j₂ = 1 := by rfl

/-- The all-ones biquadratic tensor is symmetric. -/
theorem allOnesTensor_isSymm [One R] : (allOnesTensor : BiquadraticTensor I J R).IsSymm :=
  fun _ _ _ _ ↦ ⟨rfl, rfl⟩

/-- The all-ones biquadratic tensor is entrywise positive over any strict ordered semiring. -/
theorem allOnesTensor_isPos [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    (allOnesTensor : BiquadraticTensor I J R).IsPos := fun _ _ _ _ ↦ zero_lt_one

/-- The all-ones biquadratic tensor is entrywise nonnegative. -/
theorem allOnesTensor_isNonneg [Zero R] [One R] [LE R] [ZeroLEOneClass R] :
    (allOnesTensor : BiquadraticTensor I J R).IsNonneg := fun _ _ _ _ ↦ zero_le_one

/-- The **Kronecker-product biquadratic tensor** `(B ⊗ C)_{i₁ j₁ i₂ j₂} = B i₁ i₂ * C j₁ j₂`. -/
def kronMatrix [Mul R] (B : Matrix I I R) (C : Matrix J J R) : BiquadraticTensor I J R :=
  fun i₁ j₁ i₂ j₂ ↦ B i₁ i₂ * C j₁ j₂

theorem kronMatrix_def [Mul R] (B : Matrix I I R) (C : Matrix J J R) :
    kronMatrix B C = fun i₁ j₁ i₂ j₂ ↦ B i₁ i₂ * C j₁ j₂ := by rfl

@[simp, grind =] theorem kronMatrix_apply [Mul R] (B : Matrix I I R) (C : Matrix J J R)
    (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) : kronMatrix B C i₁ j₁ i₂ j₂ = B i₁ i₂ * C j₁ j₂ := by rfl

/-- The Kronecker-product tensor of two symmetric matrices is symmetric. -/
theorem kronMatrix_isSymm [Mul R] {B : Matrix I I R} {C : Matrix J J R} (hB : B.IsSymm)
    (hC : C.IsSymm) : (kronMatrix B C).IsSymm := fun i₁ j₁ i₂ j₂ ↦
  ⟨by rw [kronMatrix_apply, kronMatrix_apply, hB.apply i₂ i₁],
    by rw [kronMatrix_apply, kronMatrix_apply, hC.apply j₂ j₁]⟩

/-- The Kronecker-product tensor of two entrywise nonnegative matrices is nonnegative. -/
theorem kronMatrix_isNonneg [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {B : Matrix I I R} {C : Matrix J J R} (hB : ∀ i₁ i₂, 0 ≤ B i₁ i₂)
    (hC : ∀ j₁ j₂, 0 ≤ C j₁ j₂) : (kronMatrix B C).IsNonneg :=
  fun i₁ j₁ i₂ j₂ ↦ mul_nonneg (hB i₁ i₂) (hC j₁ j₂)

/-- The Kronecker-product tensor of two entrywise positive matrices is positive. -/
theorem kronMatrix_isPos [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {B : Matrix I I R} {C : Matrix J J R} (hB : ∀ i₁ i₂, 0 < B i₁ i₂)
    (hC : ∀ j₁ j₂, 0 < C j₁ j₂) : (kronMatrix B C).IsPos :=
  fun i₁ j₁ i₂ j₂ ↦ mul_pos (hB i₁ i₂) (hC j₁ j₂)

/-- The **biquadratic symmetrization** averaging over independent swaps of `(i₁, i₂)` and
`(j₁, j₂)`. -/
def symmetrize [Field R] (A : BiquadraticTensor I J R) : BiquadraticTensor I J R :=
  fun i₁ j₁ i₂ j₂ ↦ (4 : R)⁻¹ * (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁)

theorem symmetrize_def [Field R] (A : BiquadraticTensor I J R) :
    A.symmetrize = fun i₁ j₁ i₂ j₂ ↦
      (4 : R)⁻¹ * (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁) := by rfl

@[simp, grind =] theorem symmetrize_apply [Field R] (A : BiquadraticTensor I J R)
    (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) :
    A.symmetrize i₁ j₁ i₂ j₂ =
      (4 : R)⁻¹ * (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁) := by rfl

/-- The symmetrization of any biquadratic tensor over a field is symmetric. -/
theorem symmetrize_isSymm [Field R] (A : BiquadraticTensor I J R) : A.symmetrize.IsSymm :=
  fun i₁ j₁ i₂ j₂ ↦ ⟨by simp only [symmetrize_apply]; ring, by simp only [symmetrize_apply]; ring⟩

/-- Over a field of characteristic zero, `symmetrize` fixes every symmetric biquadratic tensor. -/
theorem IsSymm.symmetrize_eq [Field R] [CharZero R] {A : BiquadraticTensor I J R}
    (hA : A.IsSymm) : A.symmetrize = A := by
  funext i₁ j₁ i₂ j₂
  simp only [symmetrize_apply, ← hA.swap_left i₁ j₁ i₂ j₂, ← hA.swap_right i₁ j₁ i₂ j₂,
    ← hA.swap_both i₁ j₁ i₂ j₂]
  have h4 : (4 : R) ≠ 0 := by norm_num
  field_simp [h4]; ring

/-- Symmetrization preserves entrywise nonnegativity over a strict ordered field. -/
theorem IsNonneg.symmetrize [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : BiquadraticTensor I J R} (hA : A.IsNonneg) : A.symmetrize.IsNonneg :=
  fun i₁ j₁ i₂ j₂ ↦ mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (add_nonneg (hA i₁ j₁ i₂ j₂) (hA i₂ j₁ i₁ j₂)) (hA i₁ j₂ i₂ j₁))
      (hA i₂ j₂ i₁ j₁))

/-- Predicate asserting that the symmetrization of `A` decomposes as a Kronecker product of two
symmetric matrices `B` and `C`:
`A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁ = 4 * (B i₁ i₂ * C j₁ j₂)`. -/
def HasSymmKronDecomp [CommSemiring R] (A : BiquadraticTensor I J R) (B : Matrix I I R)
    (C : Matrix J J R) : Prop :=
  B.IsSymm ∧ C.IsSymm ∧
    ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁ =
      4 * (B i₁ i₂ * C j₁ j₂)

theorem hasSymmKronDecomp_def [CommSemiring R] (A : BiquadraticTensor I J R) (B : Matrix I I R)
    (C : Matrix J J R) :
    A.HasSymmKronDecomp B C = (B.IsSymm ∧ C.IsSymm ∧
      ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁ =
        4 * (B i₁ i₂ * C j₁ j₂)) := by rfl

@[grind =] theorem hasSymmKronDecomp_iff [CommSemiring R] (A : BiquadraticTensor I J R)
    (B : Matrix I I R) (C : Matrix J J R) :
    A.HasSymmKronDecomp B C ↔ B.IsSymm ∧ C.IsSymm ∧
      ∀ i₁ j₁ i₂ j₂, A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁ =
        4 * (B i₁ i₂ * C j₁ j₂) := by rfl

/-- Any Kronecker product of symmetric matrices satisfies `HasSymmKronDecomp`. -/
theorem kronMatrix_hasSymmKronDecomp [CommSemiring R] {B : Matrix I I R} {C : Matrix J J R}
    (hB : B.IsSymm) (hC : C.IsSymm) : (kronMatrix B C).HasSymmKronDecomp B C :=
  ⟨hB, hC, fun i₁ j₁ i₂ j₂ ↦ by simp only [kronMatrix_apply, hB.apply i₂ i₁, hC.apply j₂ j₁]; ring⟩

/-- Over a field of characteristic zero, `HasSymmKronDecomp A B C` is equivalent to `B.IsSymm`,
`C.IsSymm`, and the quarter-averaged identity
`4⁻¹ * A i₁ j₁ i₂ j₂ + 4⁻¹ * A i₂ j₁ i₁ j₂ + 4⁻¹ * A i₁ j₂ i₂ j₁ + 4⁻¹ * A i₂ j₂ i₁ j₁ =
B i₁ i₂ * C j₁ j₂`. -/
theorem hasSymmKronDecomp_iff_quarter [Field R] [CharZero R] (A : BiquadraticTensor I J R)
    (B : Matrix I I R) (C : Matrix J J R) :
    A.HasSymmKronDecomp B C ↔ B.IsSymm ∧ C.IsSymm ∧
      ∀ i₁ j₁ i₂ j₂,
        (4 : R)⁻¹ * A i₁ j₁ i₂ j₂ + (4 : R)⁻¹ * A i₂ j₁ i₁ j₂ +
          (4 : R)⁻¹ * A i₁ j₂ i₂ j₁ + (4 : R)⁻¹ * A i₂ j₂ i₁ j₁ = B i₁ i₂ * C j₁ j₂ := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  simp only [hasSymmKronDecomp_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun i₁ j₁ i₂ j₂ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (4 : R)⁻¹ * A i₁ j₁ i₂ j₂ + (4 : R)⁻¹ * A i₂ j₁ i₁ j₂ +
            (4 : R)⁻¹ * A i₁ j₂ i₂ j₁ + (4 : R)⁻¹ * A i₂ j₂ i₁ j₁
        = (4 : R)⁻¹ * (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁) := by ring
      _ = (4 : R)⁻¹ * (4 * (B i₁ i₂ * C j₁ j₂)) := by rw [h]
      _ = B i₁ i₂ * C j₁ j₂ := by field_simp [h4]
  · calc A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂ + A i₁ j₂ i₂ j₁ + A i₂ j₂ i₁ j₁
        = 4 * ((4 : R)⁻¹ * A i₁ j₁ i₂ j₂ + (4 : R)⁻¹ * A i₂ j₁ i₁ j₂ +
            (4 : R)⁻¹ * A i₁ j₂ i₂ j₁ + (4 : R)⁻¹ * A i₂ j₂ i₁ j₁) := by field_simp [h4]
      _ = 4 * (B i₁ i₂ * C j₁ j₂) := by rw [h]

/-- If `A` satisfies `HasSymmKronDecomp B C`, then `A.symmetrize = kronMatrix B C`. -/
theorem HasSymmKronDecomp.symmetrize_eq [Field R] [CharZero R] {A : BiquadraticTensor I J R}
    {B : Matrix I I R} {C : Matrix J J R} (h : A.HasSymmKronDecomp B C) :
    A.symmetrize = kronMatrix B C := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  funext i₁ j₁ i₂ j₂
  rw [symmetrize_apply, h.2.2 i₁ j₁ i₂ j₂, kronMatrix_apply]
  field_simp [h4]

/-- Reindexing a biquadratic tensor along index equivalences `eI : I ≃ I'` and `eJ : J ≃ J'`. -/
def reindex (A : BiquadraticTensor I J R) (eI : I ≃ I') (eJ : J ≃ J') :
    BiquadraticTensor I' J' R :=
  fun i₁ j₁ i₂ j₂ ↦ A (eI.symm i₁) (eJ.symm j₁) (eI.symm i₂) (eJ.symm j₂)

theorem reindex_def (A : BiquadraticTensor I J R) (eI : I ≃ I') (eJ : J ≃ J') :
    A.reindex eI eJ = fun i₁ j₁ i₂ j₂ ↦ A (eI.symm i₁) (eJ.symm j₁) (eI.symm i₂) (eJ.symm j₂) :=
  by rfl

@[simp, grind =] theorem reindex_apply (A : BiquadraticTensor I J R) (eI : I ≃ I') (eJ : J ≃ J')
    (i₁ : I') (j₁ : J') (i₂ : I') (j₂ : J') :
    A.reindex eI eJ i₁ j₁ i₂ j₂ = A (eI.symm i₁) (eJ.symm j₁) (eI.symm i₂) (eJ.symm j₂) := by rfl

@[simp] theorem reindex_refl (A : BiquadraticTensor I J R) :
    A.reindex (Equiv.refl I) (Equiv.refl J) = A := by rfl

/-- Composition of reindexings along `Equiv.trans`. -/
theorem reindex_trans {I'' J'' : Type*} (A : BiquadraticTensor I J R) (eI : I ≃ I')
    (eJ : J ≃ J') (eI' : I' ≃ I'') (eJ' : J' ≃ J'') :
    (A.reindex eI eJ).reindex eI' eJ' = A.reindex (eI.trans eI') (eJ.trans eJ') := by rfl

theorem isWeaklySymm_reindex_iff (A : BiquadraticTensor I J R) (eI : I ≃ I') (eJ : J ≃ J') :
    (A.reindex eI eJ).IsWeaklySymm ↔ A.IsWeaklySymm :=
  ⟨fun h i₁ j₁ i₂ j₂ ↦ by simpa using h (eI i₁) (eJ j₁) (eI i₂) (eJ j₂),
    fun h _ _ _ _ ↦ h _ _ _ _⟩

theorem isSymm_reindex_iff (A : BiquadraticTensor I J R) (eI : I ≃ I') (eJ : J ≃ J') :
    (A.reindex eI eJ).IsSymm ↔ A.IsSymm :=
  ⟨fun h i₁ j₁ i₂ j₂ ↦ by simpa using h (eI i₁) (eJ j₁) (eI i₂) (eJ j₂),
    fun h _ _ _ _ ↦ h _ _ _ _⟩

theorem isNonneg_reindex_iff [LE R] [Zero R] (A : BiquadraticTensor I J R) (eI : I ≃ I')
    (eJ : J ≃ J') : (A.reindex eI eJ).IsNonneg ↔ A.IsNonneg :=
  ⟨fun h i₁ j₁ i₂ j₂ ↦ by simpa using h (eI i₁) (eJ j₁) (eI i₂) (eJ j₂),
    fun h _ _ _ _ ↦ h _ _ _ _⟩

theorem isPos_reindex_iff [LT R] [Zero R] (A : BiquadraticTensor I J R) (eI : I ≃ I')
    (eJ : J ≃ J') : (A.reindex eI eJ).IsPos ↔ A.IsPos :=
  ⟨fun h i₁ j₁ i₂ j₂ ↦ by simpa using h (eI i₁) (eJ j₁) (eI i₂) (eJ j₂),
    fun h _ _ _ _ ↦ h _ _ _ _⟩

theorem isDiagonal_reindex_iff [Zero R] (A : BiquadraticTensor I J R) (eI : I ≃ I')
    (eJ : J ≃ J') : (A.reindex eI eJ).IsDiagonal ↔ A.IsDiagonal :=
  ⟨fun h i₁ j₁ i₂ j₂ hne ↦ by
      simpa using h (eI i₁) (eJ j₁) (eI i₂) (eJ j₂)
        (hne.imp (fun hi ↦ eI.injective.ne hi) (fun hj ↦ eJ.injective.ne hj)),
    fun h _ _ _ _ hne ↦
      h _ _ _ _ (hne.imp (fun hi ↦ eI.symm.injective.ne hi) (fun hj ↦ eJ.symm.injective.ne hj))⟩

theorem hasSymmKronDecomp_reindex_iff [CommSemiring R] (A : BiquadraticTensor I J R)
    (B : Matrix I I R) (C : Matrix J J R) (eI : I ≃ I') (eJ : J ≃ J') :
    (A.reindex eI eJ).HasSymmKronDecomp (B.reindex eI eI) (C.reindex eJ eJ) ↔
      A.HasSymmKronDecomp B C := by
  have hB : (B.reindex eI eI).IsSymm ↔ B.IsSymm :=
    ⟨fun h ↦ Matrix.IsSymm.ext fun i₁ i₂ ↦ by simpa using h.apply (eI i₁) (eI i₂),
      fun h ↦ Matrix.IsSymm.ext fun i₁ i₂ ↦ by simpa using h.apply (eI.symm i₁) (eI.symm i₂)⟩
  have hC : (C.reindex eJ eJ).IsSymm ↔ C.IsSymm :=
    ⟨fun h ↦ Matrix.IsSymm.ext fun j₁ j₂ ↦ by simpa using h.apply (eJ j₁) (eJ j₂),
      fun h ↦ Matrix.IsSymm.ext fun j₁ j₂ ↦ by simpa using h.apply (eJ.symm j₁) (eJ.symm j₂)⟩
  simp only [hasSymmKronDecomp_iff, hB, hC]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i₁ j₁ i₂ j₂ ↦ by simpa using h (eI i₁) (eJ j₁) (eI i₂) (eJ j₂),
      fun h i₁ j₁ i₂ j₂ ↦ by simpa using h (eI.symm i₁) (eJ.symm j₁) (eI.symm i₂) (eJ.symm j₂)⟩

end Constructions

/-! ### Biquadratic Form and Mode Contractions over Commutative Semirings -/

section CommSemiring
variable {I J I' J' R : Type*} [CommSemiring R] [Fintype I] [Fintype J]

private theorem sum4_congr {f g : I → I → J → J → R}
    (h : ∀ i₁ i₂ j₁ j₂, f i₁ i₂ j₁ j₂ = g i₁ i₂ j₁ j₂) :
    ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, f i₁ i₂ j₁ j₂ = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, g i₁ i₂ j₁ j₂ :=
  Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ h i₁ i₂ j₁ j₂

private theorem sum3_IJJ_congr {f g : I → J → J → R} (h : ∀ i j₁ j₂, f i j₁ j₂ = g i j₁ j₂) :
    ∑ i, ∑ j₁, ∑ j₂, f i j₁ j₂ = ∑ i, ∑ j₁, ∑ j₂, g i j₁ j₂ :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ h i j₁ j₂

private theorem sum3_IIJ_congr {f g : I → I → J → R} (h : ∀ i₁ i₂ j, f i₁ i₂ j = g i₁ i₂ j) :
    ∑ i₁, ∑ i₂, ∑ j, f i₁ i₂ j = ∑ i₁, ∑ i₂, ∑ j, g i₁ i₂ j :=
  Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun j _ ↦ h i₁ i₂ j

/-- The **biquadratic form**
`A.eval x y = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂`. -/
def eval (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : R :=
  ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂

theorem eval_def (A : BiquadraticTensor I J R) :
    A.eval = fun x y ↦ ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂ := by rfl

@[simp, grind =] theorem eval_apply (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.eval x y = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂ := by rfl

/-- Right `x`-mode contraction `i ↦ ∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * x i₁ * y j₁ * y j₂`. -/
def contractXRight (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : I → R :=
  fun i ↦ ∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * x i₁ * y j₁ * y j₂

theorem contractXRight_def (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.contractXRight x y = fun i ↦ ∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * x i₁ * y j₁ * y j₂ := by rfl

@[simp, grind =] theorem contractXRight_apply (A : BiquadraticTensor I J R) (x : I → R)
    (y : J → R) (i : I) :
    A.contractXRight x y i = ∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * x i₁ * y j₁ * y j₂ := by rfl

/-- Left `x`-mode contraction `i ↦ ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂`. -/
def contractXLeft (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : I → R :=
  fun i ↦ ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂

theorem contractXLeft_def (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.contractXLeft x y = fun i ↦ ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂ := by rfl

@[simp, grind =] theorem contractXLeft_apply (A : BiquadraticTensor I J R) (x : I → R)
    (y : J → R) (i : I) :
    A.contractXLeft x y i = ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂ := by rfl

/-- Right `y`-mode contraction `j ↦ ∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * x i₁ * y j₁ * x i₂`. -/
def contractYRight (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : J → R :=
  fun j ↦ ∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * x i₁ * y j₁ * x i₂

theorem contractYRight_def (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.contractYRight x y = fun j ↦ ∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * x i₁ * y j₁ * x i₂ := by rfl

@[simp, grind =] theorem contractYRight_apply (A : BiquadraticTensor I J R) (x : I → R)
    (y : J → R) (j : J) :
    A.contractYRight x y j = ∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * x i₁ * y j₁ * x i₂ := by rfl

/-- Left `y`-mode contraction `j ↦ ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂`. -/
def contractYLeft (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : J → R :=
  fun j ↦ ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂

theorem contractYLeft_def (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.contractYLeft x y = fun j ↦ ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂ := by rfl

@[simp, grind =] theorem contractYLeft_apply (A : BiquadraticTensor I J R) (x : I → R)
    (y : J → R) (j : J) :
    A.contractYLeft x y j = ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂ := by rfl

/-- Evaluating the zero biquadratic tensor yields zero. -/
theorem eval_zero (x : I → R) (y : J → R) : (0 : BiquadraticTensor I J R).eval x y = 0 := by simp

/-- Evaluation is additive in the tensor argument. -/
theorem eval_add (A B : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    (A + B).eval x y = A.eval x y + B.eval x y := by
  simp only [eval_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Evaluation is linear in scalar multiplication of the tensor. -/
theorem eval_smul (c : R) (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    (c • A).eval x y = c * A.eval x y := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluation is quadratic (degree `2` homogeneous) in `x`. -/
theorem eval_smul_left (A : BiquadraticTensor I J R) (c : R) (x : I → R) (y : J → R) :
    A.eval (c • x) y = c ^ 2 * A.eval x y := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum4_congr fun _ _ _ _ ↦ by ring

/-- Evaluation is quadratic (degree `2` homogeneous) in `y`. -/
theorem eval_smul_right (A : BiquadraticTensor I J R) (x : I → R) (c : R) (y : J → R) :
    A.eval x (c • y) = c ^ 2 * A.eval x y := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum4_congr fun _ _ _ _ ↦ by ring

/-- Evaluation vanishes when the first vector is zero. -/
theorem eval_zero_left (A : BiquadraticTensor I J R) (y : J → R) : A.eval 0 y = 0 := by simp

/-- Evaluation vanishes when the second vector is zero. -/
theorem eval_zero_right (A : BiquadraticTensor I J R) (x : I → R) : A.eval x 0 = 0 := by simp

/-- Reindexing commutes with biquadratic evaluation. -/
theorem eval_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J R)
    (eI : I ≃ I') (eJ : J ≃ J') (x : I' → R) (y : J' → R) :
    (A.reindex eI eJ).eval x y = A.eval (x ∘ eI) (y ∘ eJ) := by
  simp only [eval_apply, reindex_apply, Function.comp_apply]
  rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← eJ.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← eJ.sum_comp]; simp

/-- Pairing `x` with `A.contractXRight x y` recovers `A.eval x y`. -/
theorem dotProduct_contractXRight (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    x ⬝ᵥ A.contractXRight x y = A.eval x y := by
  simp only [dotProduct, contractXRight_apply, eval_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact sum4_congr fun _ _ _ _ ↦ by ring

/-- Pairing `x` with `A.contractXLeft x y` recovers `A.eval x y`. -/
theorem dotProduct_contractXLeft (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    x ⬝ᵥ A.contractXLeft x y = A.eval x y := by
  simp only [dotProduct, contractXLeft_apply, eval_apply, Finset.mul_sum]
  exact sum4_congr fun _ _ _ _ ↦ by ring

/-- Pairing `y` with `A.contractYRight x y` recovers `A.eval x y`. -/
theorem dotProduct_contractYRight (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    y ⬝ᵥ A.contractYRight x y = A.eval x y := by
  simp only [dotProduct, contractYRight_apply, eval_apply, Finset.mul_sum]
  calc ∑ j₂, ∑ i₁, ∑ i₂, ∑ j₁, y j₂ * (A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂)
      = ∑ i₁, ∑ j₂, ∑ i₂, ∑ j₁, y j₂ * (A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂) := Finset.sum_comm
    _ = ∑ i₁, ∑ i₂, ∑ j₂, ∑ j₁, y j₂ * (A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, y j₂ * (A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂ :=
        sum4_congr fun _ _ _ _ ↦ by ring

/-- Pairing `y` with `A.contractYLeft x y` recovers `A.eval x y`. -/
theorem dotProduct_contractYLeft (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    y ⬝ᵥ A.contractYLeft x y = A.eval x y := by
  simp only [dotProduct, contractYLeft_apply, eval_apply, Finset.mul_sum]
  calc ∑ j₁, ∑ i₁, ∑ i₂, ∑ j₂, y j₁ * (A i₁ j₁ i₂ j₂ * x i₁ * x i₂ * y j₂)
      = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, y j₁ * (A i₁ j₁ i₂ j₂ * x i₁ * x i₂ * y j₂) := Finset.sum_comm
    _ = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, y j₁ * (A i₁ j₁ i₂ j₂ * x i₁ * x i₂ * y j₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂ :=
        sum4_congr fun _ _ _ _ ↦ by ring

/-- For a symmetric biquadratic tensor, `contractXRight` and `contractXLeft` coincide. -/
theorem IsSymm.contractXRight_eq_contractXLeft {A : BiquadraticTensor I J R} (hA : A.IsSymm)
    (x : I → R) (y : J → R) : A.contractXRight x y = A.contractXLeft x y := by
  funext i; simp only [contractXRight_apply, contractXLeft_apply]
  exact sum3_IJJ_congr fun i₁ j₁ j₂ ↦ by rw [hA.swap_left i₁ j₁ i j₂]; ring

/-- For a symmetric biquadratic tensor, `contractYRight` and `contractYLeft` coincide. -/
theorem IsSymm.contractYRight_eq_contractYLeft {A : BiquadraticTensor I J R} (hA : A.IsSymm)
    (x : I → R) (y : J → R) : A.contractYRight x y = A.contractYLeft x y := by
  funext j; simp only [contractYRight_apply, contractYLeft_apply]
  exact sum3_IIJ_congr fun i₁ i₂ j₁ ↦ by rw [hA.swap_right i₁ j₁ i₂ j]; ring

/-- Evaluating `idTensor` at `(x, y)` yields `(x ⬝ᵥ x) * (y ⬝ᵥ y)`. -/
theorem idTensor_eval [DecidableEq I] [DecidableEq J] (x : I → R) (y : J → R) :
    (idTensor : BiquadraticTensor I J R).eval x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [eval_apply, idTensor_apply, dotProduct]
  calc ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, (if i₁ = i₂ ∧ j₁ = j₂ then (1 : R) else 0) *
          x i₁ * y j₁ * x i₂ * y j₂
      = ∑ i₁, ∑ j₁, x i₁ * x i₁ * (y j₁ * y j₁) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_eq_single i₁]
          · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.sum_eq_single j₁]
            · simp only [and_self, ↓reduceIte, one_mul]; ring
            · intro j₂ _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro i₂ _ hne
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ i₁) h
    _ = (∑ i₁, x i₁ * x i₁) * (∑ j₁, y j₁ * y j₁) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Evaluating a diagonal biquadratic tensor collapses to a double sum over diagonal entries. -/
theorem IsDiagonal.eval_eq {A : BiquadraticTensor I J R} (hA : A.IsDiagonal) (x : I → R)
    (y : J → R) : A.eval x y = ∑ i, ∑ j, A i j i j * (x i) ^ 2 * (y j) ^ 2 := by
  classical
  simp only [eval_apply]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_eq_single i₁]
  · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₁]
    · ring
    · intro j₂ _ hne; simp [hA.eq_zero_of_ne_right i₁ i₁ hne.symm]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · intro i₂ _ hne
    exact Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
      simp [hA.eq_zero_of_ne_left hne.symm j₁ j₂]
  · intro h; exact absurd (Finset.mem_univ i₁) h

end CommSemiring

/-! ### Half-Gradients and Symmetric Quadratic-Form Matrices over Fields -/

section FieldMatrices
variable {I J R : Type*} [Field R]

/-- Symmetrized `I × I` quadratic-form matrix associated with `A` at fixed `y`. -/
def matX [Fintype J] (A : BiquadraticTensor I J R) (y : J → R) : Matrix I I R :=
  fun i₁ i₂ ↦ (2 : R)⁻¹ * ∑ j₁, ∑ j₂, (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂) * y j₁ * y j₂

theorem matX_def [Fintype J] (A : BiquadraticTensor I J R) (y : J → R) :
    A.matX y = fun i₁ i₂ ↦
      (2 : R)⁻¹ * ∑ j₁, ∑ j₂, (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂) * y j₁ * y j₂ := by rfl

@[simp, grind =] theorem matX_apply [Fintype J] (A : BiquadraticTensor I J R) (y : J → R)
    (i₁ i₂ : I) :
    A.matX y i₁ i₂ = (2 : R)⁻¹ * ∑ j₁, ∑ j₂, (A i₁ j₁ i₂ j₂ + A i₂ j₁ i₁ j₂) * y j₁ * y j₂ := by rfl

/-- Symmetrized `J × J` quadratic-form matrix associated with `A` at fixed `x`. -/
def matY [Fintype I] (A : BiquadraticTensor I J R) (x : I → R) : Matrix J J R :=
  fun j₁ j₂ ↦ (2 : R)⁻¹ * ∑ i₁, ∑ i₂, (A i₁ j₁ i₂ j₂ + A i₁ j₂ i₂ j₁) * x i₁ * x i₂

theorem matY_def [Fintype I] (A : BiquadraticTensor I J R) (x : I → R) :
    A.matY x = fun j₁ j₂ ↦
      (2 : R)⁻¹ * ∑ i₁, ∑ i₂, (A i₁ j₁ i₂ j₂ + A i₁ j₂ i₂ j₁) * x i₁ * x i₂ := by rfl

@[simp, grind =] theorem matY_apply [Fintype I] (A : BiquadraticTensor I J R) (x : I → R)
    (j₁ j₂ : J) :
    A.matY x j₁ j₂ = (2 : R)⁻¹ * ∑ i₁, ∑ i₂, (A i₁ j₁ i₂ j₂ + A i₁ j₂ i₂ j₁) * x i₁ * x i₂ := by rfl

/-- `A.matX y` is always a symmetric matrix. -/
theorem matX_isSymm [Fintype J] (A : BiquadraticTensor I J R) (y : J → R) : (A.matX y).IsSymm := by
  ext i₁ i₂; simp only [Matrix.transpose_apply, matX_apply, add_comm (A i₂ _ i₁ _)]

/-- `A.matY x` is always a symmetric matrix. -/
theorem matY_isSymm [Fintype I] (A : BiquadraticTensor I J R) (x : I → R) : (A.matY x).IsSymm := by
  ext j₁ j₂; simp only [Matrix.transpose_apply, matY_apply, add_comm (A _ j₂ _ j₁)]

end FieldMatrices

section Field
variable {I J I' J' R : Type*} [Field R] [Fintype I] [Fintype J]

/-- Half-gradient with respect to `x`:
`gradX A x y i = 2⁻¹ * (contractXRight A x y i + contractXLeft A x y i)`. -/
def gradX (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : I → R :=
  fun i ↦ (2 : R)⁻¹ * (A.contractXRight x y i + A.contractXLeft x y i)

theorem gradX_def (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.gradX x y = fun i ↦ (2 : R)⁻¹ * (A.contractXRight x y i + A.contractXLeft x y i) := by rfl

@[simp, grind =] theorem gradX_apply (A : BiquadraticTensor I J R) (x : I → R) (y : J → R)
    (i : I) :
    A.gradX x y i = (2 : R)⁻¹ * (A.contractXRight x y i + A.contractXLeft x y i) := by rfl

/-- Half-gradient with respect to `y`:
`gradY A x y j = 2⁻¹ * (contractYRight A x y j + contractYLeft A x y j)`. -/
def gradY (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) : J → R :=
  fun j ↦ (2 : R)⁻¹ * (A.contractYRight x y j + A.contractYLeft x y j)

theorem gradY_def (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.gradY x y = fun j ↦ (2 : R)⁻¹ * (A.contractYRight x y j + A.contractYLeft x y j) := by rfl

@[simp, grind =] theorem gradY_apply (A : BiquadraticTensor I J R) (x : I → R) (y : J → R)
    (j : J) :
    A.gradY x y j = (2 : R)⁻¹ * (A.contractYRight x y j + A.contractYLeft x y j) := by rfl

/-- Multiplying `A.matX y` by `x` recovers the half-gradient `A.gradX x y`. -/
theorem matX_mulVec (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.matX y *ᵥ x = A.gradX x y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, matX_apply, gradX_apply, contractXRight_apply,
    contractXLeft_apply]
  have hsum : ∑ i₂, (2 : R)⁻¹ * (∑ j₁, ∑ j₂, (A i j₁ i₂ j₂ + A i₂ j₁ i j₂) * y j₁ * y j₂) * x i₂ =
      (2 : R)⁻¹ * ∑ i₂, ∑ j₁, ∑ j₂,
        (A i₂ j₁ i j₂ * x i₂ * y j₁ * y j₂ + A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [hsum]; simp only [Finset.sum_add_distrib]

/-- Multiplying `A.matY x` by `y` recovers the half-gradient `A.gradY x y`. -/
theorem matY_mulVec (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.matY x *ᵥ y = A.gradY x y := by
  funext j
  simp only [Matrix.mulVec, dotProduct, matY_apply, gradY_apply, contractYRight_apply,
    contractYLeft_apply]
  have hsum : ∑ j₂, (2 : R)⁻¹ * (∑ i₁, ∑ i₂, (A i₁ j i₂ j₂ + A i₁ j₂ i₂ j) * x i₁ * x i₂) * y j₂ =
      (2 : R)⁻¹ * ∑ j₂, ∑ i₁, ∑ i₂,
        (A i₁ j₂ i₂ j * x i₁ * y j₂ * x i₂ + A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
  rw [hsum]; simp only [Finset.sum_add_distrib]
  congr 1; congr 1
  · calc ∑ j₂, ∑ i₁, ∑ i₂, A i₁ j₂ i₂ j * x i₁ * y j₂ * x i₂
        = ∑ i₁, ∑ j₂, ∑ i₂, A i₁ j₂ i₂ j * x i₁ * y j₂ * x i₂ := Finset.sum_comm
      _ = ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j₂ i₂ j * x i₁ * y j₂ * x i₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · calc ∑ j₂, ∑ i₁, ∑ i₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂
        = ∑ i₁, ∑ j₂, ∑ i₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂ := Finset.sum_comm
      _ = ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- `gradX` is additive in the tensor argument. -/
theorem gradX_add (A B : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    (A + B).gradX x y = A.gradX x y + B.gradX x y := by
  funext i
  simp only [gradX_apply, Pi.add_apply, contractXRight_apply, contractXLeft_apply, add_mul,
    Finset.sum_add_distrib]; ring

/-- `gradY` is additive in the tensor argument. -/
theorem gradY_add (A B : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    (A + B).gradY x y = A.gradY x y + B.gradY x y := by
  funext j
  simp only [gradY_apply, Pi.add_apply, contractYRight_apply, contractYLeft_apply, add_mul,
    Finset.sum_add_distrib]; ring

/-- `gradX` is linear in `x`. -/
theorem gradX_smul_left (A : BiquadraticTensor I J R) (c : R) (x : I → R) (y : J → R) :
    A.gradX (c • x) y = c • A.gradX x y := by
  rw [← matX_mulVec, Matrix.mulVec_smul, matX_mulVec]

/-- `gradX` is quadratic (degree `2` homogeneous) in `y`. -/
theorem gradX_smul_right (A : BiquadraticTensor I J R) (x : I → R) (c : R) (y : J → R) :
    A.gradX x (c • y) = (c ^ 2) • A.gradX x y := by
  funext i
  simp only [gradX_apply, Pi.smul_apply, smul_eq_mul, contractXRight_apply, contractXLeft_apply]
  have hr : ∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * x i₁ * (c * y j₁) * (c * y j₂) =
      c ^ 2 * ∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * x i₁ * y j₁ * y j₂ := by
    simp_rw [Finset.mul_sum]; exact sum3_IJJ_congr fun _ _ _ ↦ by ring
  have hl : ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * (c * y j₁) * x i₂ * (c * y j₂) =
      c ^ 2 * ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂ := by
    simp_rw [Finset.mul_sum]; exact sum3_IJJ_congr fun _ _ _ ↦ by ring
  rw [hr, hl]; ring

/-- `gradY` is quadratic (degree `2` homogeneous) in `x`. -/
theorem gradY_smul_left (A : BiquadraticTensor I J R) (c : R) (x : I → R) (y : J → R) :
    A.gradY (c • x) y = (c ^ 2) • A.gradY x y := by
  funext j
  simp only [gradY_apply, Pi.smul_apply, smul_eq_mul, contractYRight_apply, contractYLeft_apply]
  have hr : ∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * (c * x i₁) * y j₁ * (c * x i₂) =
      c ^ 2 * ∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * x i₁ * y j₁ * x i₂ := by
    simp_rw [Finset.mul_sum]; exact sum3_IIJ_congr fun _ _ _ ↦ by ring
  have hl : ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * (c * x i₁) * (c * x i₂) * y j₂ =
      c ^ 2 * ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂ := by
    simp_rw [Finset.mul_sum]; exact sum3_IIJ_congr fun _ _ _ ↦ by ring
  rw [hr, hl]; ring

/-- `gradY` is linear in `y`. -/
theorem gradY_smul_right (A : BiquadraticTensor I J R) (x : I → R) (c : R) (y : J → R) :
    A.gradY x (c • y) = c • A.gradY x y := by
  rw [← matY_mulVec, Matrix.mulVec_smul, matY_mulVec]

/-- `gradX` is odd in `x`. -/
theorem gradX_neg_left (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.gradX (-x) y = -A.gradX x y := by simpa using A.gradX_smul_left (-1 : R) x y

/-- `gradX` is even in `y`. -/
theorem gradX_neg_right (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.gradX x (-y) = A.gradX x y := by simpa using A.gradX_smul_right x (-1 : R) y

/-- `gradY` is even in `x`. -/
theorem gradY_neg_left (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.gradY (-x) y = A.gradY x y := by simpa using A.gradY_smul_left (-1 : R) x y

/-- `gradY` is odd in `y`. -/
theorem gradY_neg_right (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.gradY x (-y) = -A.gradY x y := by simpa using A.gradY_smul_right x (-1 : R) y

/-- Reindexing commutes with `gradX`. -/
theorem gradX_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J R)
    (eI : I ≃ I') (eJ : J ≃ J') (x : I' → R) (y : J' → R) :
    (A.reindex eI eJ).gradX x y = (A.gradX (x ∘ eI) (y ∘ eJ)) ∘ eI.symm := by
  funext i'
  simp only [gradX_apply, contractXRight_apply, contractXLeft_apply, reindex_apply,
    Function.comp_apply]
  congr 1; congr 1
  · rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eJ.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eJ.sum_comp]; simp
  · rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eJ.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eJ.sum_comp]; simp

/-- Reindexing commutes with `gradY`. -/
theorem gradY_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J R)
    (eI : I ≃ I') (eJ : J ≃ J') (x : I' → R) (y : J' → R) :
    (A.reindex eI eJ).gradY x y = (A.gradY (x ∘ eI) (y ∘ eJ)) ∘ eJ.symm := by
  funext j'
  simp only [gradY_apply, contractYRight_apply, contractYLeft_apply, reindex_apply,
    Function.comp_apply]
  congr 1; congr 1
  · rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eJ.sum_comp]; simp
  · rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eI.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← eJ.sum_comp]; simp

section CharZero
variable [CharZero R]

private lemma inv_two_mul_add_self (a : R) : (2 : R)⁻¹ * (a + a) = a := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  field_simp [h2]; ring

/-- Pairing `x` with `A.gradX x y` recovers `A.eval x y`. -/
theorem dotProduct_gradX (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    x ⬝ᵥ A.gradX x y = A.eval x y := by
  have hdot : x ⬝ᵥ A.gradX x y =
      (2 : R)⁻¹ * (x ⬝ᵥ A.contractXRight x y + x ⬝ᵥ A.contractXLeft x y) := by
    simp only [dotProduct, gradX_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, dotProduct_contractXRight, dotProduct_contractXLeft, inv_two_mul_add_self]

/-- Pairing `y` with `A.gradY x y` recovers `A.eval x y`. -/
theorem dotProduct_gradY (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    y ⬝ᵥ A.gradY x y = A.eval x y := by
  have hdot : y ⬝ᵥ A.gradY x y =
      (2 : R)⁻¹ * (y ⬝ᵥ A.contractYRight x y + y ⬝ᵥ A.contractYLeft x y) := by
    simp only [dotProduct, gradY_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, dotProduct_contractYRight, dotProduct_contractYLeft, inv_two_mul_add_self]

/-- Quadratic-form representation in `x`: `x ⬝ᵥ (A.matX y *ᵥ x) = A.eval x y`. -/
theorem dotProduct_matX_mulVec (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    x ⬝ᵥ (A.matX y *ᵥ x) = A.eval x y := by rw [matX_mulVec, dotProduct_gradX]

/-- Quadratic-form representation in `y`: `y ⬝ᵥ (A.matY x *ᵥ y) = A.eval x y`. -/
theorem dotProduct_matY_mulVec (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    y ⬝ᵥ (A.matY x *ᵥ y) = A.eval x y := by rw [matY_mulVec, dotProduct_gradY]

/-- For a symmetric biquadratic tensor, `gradX` coincides with `contractXLeft`. -/
theorem IsSymm.gradX_eq_contractXLeft {A : BiquadraticTensor I J R} (hA : A.IsSymm) (x : I → R)
    (y : J → R) : A.gradX x y = A.contractXLeft x y := by
  funext i; rw [gradX_apply, hA.contractXRight_eq_contractXLeft, inv_two_mul_add_self]

/-- For a symmetric biquadratic tensor, `gradX` coincides with `contractXRight`. -/
theorem IsSymm.gradX_eq_contractXRight {A : BiquadraticTensor I J R} (hA : A.IsSymm) (x : I → R)
    (y : J → R) : A.gradX x y = A.contractXRight x y := by
  rw [hA.gradX_eq_contractXLeft, hA.contractXRight_eq_contractXLeft]

/-- For a symmetric biquadratic tensor, `gradY` coincides with `contractYLeft`. -/
theorem IsSymm.gradY_eq_contractYLeft {A : BiquadraticTensor I J R} (hA : A.IsSymm) (x : I → R)
    (y : J → R) : A.gradY x y = A.contractYLeft x y := by
  funext j; rw [gradY_apply, hA.contractYRight_eq_contractYLeft, inv_two_mul_add_self]

/-- For a symmetric biquadratic tensor, `gradY` coincides with `contractYRight`. -/
theorem IsSymm.gradY_eq_contractYRight {A : BiquadraticTensor I J R} (hA : A.IsSymm) (x : I → R)
    (y : J → R) : A.gradY x y = A.contractYRight x y := by
  rw [hA.gradY_eq_contractYLeft, hA.contractYRight_eq_contractYLeft]

/-- Entrywise formula for `gradX` of a diagonal biquadratic tensor. -/
theorem IsDiagonal.gradX_apply {A : BiquadraticTensor I J R} (hA : A.IsDiagonal) (x : I → R)
    (y : J → R) (i : I) : A.gradX x y i = (∑ j, A i j i j * (y j) ^ 2) * x i := by
  classical
  rw [hA.isSymm.gradX_eq_contractXLeft, contractXLeft_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₁]
    · ring
    · intro j₂ _ hne; simp [hA.eq_zero_of_ne_right i i hne.symm]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · intro i₂ _ hne
    exact Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
      simp [hA.eq_zero_of_ne_left hne.symm j₁ j₂]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Entrywise formula for `gradY` of a diagonal biquadratic tensor. -/
theorem IsDiagonal.gradY_apply {A : BiquadraticTensor I J R} (hA : A.IsDiagonal) (x : I → R)
    (y : J → R) (j : J) : A.gradY x y j = (∑ i, A i j i j * (x i) ^ 2) * y j := by
  classical
  rw [hA.isSymm.gradY_eq_contractYLeft, contractYLeft_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single j]
    · ring
    · intro j₂ _ hne; simp [hA.eq_zero_of_ne_right i₁ i₁ hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i₂ _ hne
    exact Finset.sum_eq_zero fun j₂ _ ↦ by simp [hA.eq_zero_of_ne_left hne.symm j j₂]
  · intro h; exact absurd (Finset.mem_univ i₁) h

/-- Half-gradient `gradX` of `idTensor` equals `(y ⬝ᵥ y) • x`. -/
theorem idTensor_gradX [DecidableEq I] [DecidableEq J] (x : I → R) (y : J → R) :
    (idTensor : BiquadraticTensor I J R).gradX x y = (y ⬝ᵥ y) • x := by
  funext i; rw [idTensor_isDiagonal.gradX_apply]
  simp only [idTensor_apply, and_self, ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul, dotProduct,
    sq]

/-- Half-gradient `gradY` of `idTensor` equals `(x ⬝ᵥ x) • y`. -/
theorem idTensor_gradY [DecidableEq I] [DecidableEq J] (x : I → R) (y : J → R) :
    (idTensor : BiquadraticTensor I J R).gradY x y = (x ⬝ᵥ x) • y := by
  funext j; rw [idTensor_isDiagonal.gradY_apply]
  simp only [idTensor_apply, and_self, ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul, dotProduct,
    sq]

/-- Symmetrization preserves the biquadratic form `eval`. -/
theorem symmetrize_eval (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.symmetrize.eval x y = A.eval x y := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  have hexp : A.symmetrize.eval x y =
      (4 : R)⁻¹ * (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * x i₁ * y j₁ * x i₂ * y j₂ +
        ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₁ i₁ j₂ * x i₁ * y j₁ * x i₂ * y j₂ +
        ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₂ i₂ j₁ * x i₁ * y j₁ * x i₂ * y j₂ +
        ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₂ i₁ j₁ * x i₁ * y j₁ * x i₂ * y j₂) := by
    simp only [eval_apply, symmetrize_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum4_congr fun _ _ _ _ ↦ by ring
  have hswapI :
      ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₁ i₁ j₂ * x i₁ * y j₁ * x i₂ * y j₂ = A.eval x y := by
    rw [Finset.sum_comm]; exact sum4_congr fun _ _ _ _ ↦ by ring
  have hswapJ :
      ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₂ i₂ j₁ * x i₁ * y j₁ * x i₂ * y j₂ = A.eval x y := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswapIJ :
      ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₂ i₁ j₁ * x i₁ * y j₁ * x i₂ * y j₂ = A.eval x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, ← eval_apply, hswapI, hswapJ, hswapIJ]; field_simp [h4]; ring

/-- Symmetrization preserves the half-gradient `gradX`. -/
theorem symmetrize_gradX (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.symmetrize.gradX x y = A.gradX x y := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  rw [A.symmetrize_isSymm.gradX_eq_contractXLeft]
  funext i
  simp only [contractXLeft_apply, symmetrize_apply, gradX_apply, contractXRight_apply]
  have hsplit : ∑ i₂, ∑ j₁, ∑ j₂,
      (4 : R)⁻¹ * (A i j₁ i₂ j₂ + A i₂ j₁ i j₂ + A i j₂ i₂ j₁ + A i₂ j₂ i j₁) *
        y j₁ * x i₂ * y j₂ =
      (4 : R)⁻¹ * ((∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂) +
        (∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₁ i j₂ * x i₂ * y j₁ * y j₂) +
        (∑ i₂, ∑ j₁, ∑ j₂, A i j₂ i₂ j₁ * y j₁ * x i₂ * y j₂) +
        (∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₂ i j₁ * x i₂ * y j₁ * y j₂)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum3_IJJ_congr fun _ _ _ ↦ by ring
  have hJ1 : ∑ i₂, ∑ j₁, ∑ j₂, A i j₂ i₂ j₁ * y j₁ * x i₂ * y j₂ =
      ∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * y j₁ * x i₂ * y j₂ := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hJ2 : ∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₂ i j₁ * x i₂ * y j₁ * y j₂ =
      ∑ i₂, ∑ j₁, ∑ j₂, A i₂ j₁ i j₂ * x i₂ * y j₁ * y j₂ := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hJ1, hJ2]; field_simp [h4, h2]; ring

/-- Symmetrization preserves the half-gradient `gradY`. -/
theorem symmetrize_gradY (A : BiquadraticTensor I J R) (x : I → R) (y : J → R) :
    A.symmetrize.gradY x y = A.gradY x y := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  rw [A.symmetrize_isSymm.gradY_eq_contractYLeft]
  funext j
  simp only [contractYLeft_apply, symmetrize_apply, gradY_apply, contractYRight_apply]
  have hsplit : ∑ i₁, ∑ i₂, ∑ j₂,
      (4 : R)⁻¹ * (A i₁ j i₂ j₂ + A i₂ j i₁ j₂ + A i₁ j₂ i₂ j + A i₂ j₂ i₁ j) *
        x i₁ * x i₂ * y j₂ =
      (4 : R)⁻¹ * ((∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂) +
        (∑ i₁, ∑ i₂, ∑ j₂, A i₂ j i₁ j₂ * x i₁ * x i₂ * y j₂) +
        (∑ i₁, ∑ i₂, ∑ j₂, A i₁ j₂ i₂ j * x i₁ * y j₂ * x i₂) +
        (∑ i₁, ∑ i₂, ∑ j₂, A i₂ j₂ i₁ j * x i₁ * y j₂ * x i₂)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum3_IIJ_congr fun _ _ _ ↦ by ring
  have hI1 : ∑ i₁, ∑ i₂, ∑ j₂, A i₂ j i₁ j₂ * x i₁ * x i₂ * y j₂ =
      ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * x i₁ * x i₂ * y j₂ := by
    rw [Finset.sum_comm]; exact sum3_IIJ_congr fun _ _ _ ↦ by ring
  have hI2 : ∑ i₁, ∑ i₂, ∑ j₂, A i₂ j₂ i₁ j * x i₁ * y j₂ * x i₂ =
      ∑ i₁, ∑ i₂, ∑ j₂, A i₁ j₂ i₂ j * x i₁ * y j₂ * x i₂ := by
    rw [Finset.sum_comm]; exact sum3_IIJ_congr fun _ _ _ ↦ by ring
  rw [hsplit, hI1, hI2]; field_simp [h4, h2]; ring

/-- Evaluation of a tensor with symmetric Kronecker decomposition `(B, C)` factors as
`(x ⬝ᵥ (B *ᵥ x)) * (y ⬝ᵥ (C *ᵥ y))`. -/
theorem HasSymmKronDecomp.eval_eq {A : BiquadraticTensor I J R} {B : Matrix I I R}
    {C : Matrix J J R} (h : A.HasSymmKronDecomp B C) (x : I → R) (y : J → R) :
    A.eval x y = (x ⬝ᵥ (B *ᵥ x)) * (y ⬝ᵥ (C *ᵥ y)) := by
  rw [← symmetrize_eval, h.symmetrize_eq]
  simp only [eval_apply, kronMatrix_apply, dotProduct, Matrix.mulVec]
  calc ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, B i₁ i₂ * C j₁ j₂ * x i₁ * y j₁ * x i₂ * y j₂
      = ∑ i₁, ∑ i₂, (x i₁ * (B i₁ i₂ * x i₂)) * (∑ j₁, ∑ j₂, y j₁ * (C j₁ j₂ * y j₂)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i₁, x i₁ * ∑ i₂, B i₁ i₂ * x i₂) * (∑ j₁, y j₁ * ∑ j₂, C j₁ j₂ * y j₂) := by
          simp_rw [← Finset.sum_mul, Finset.mul_sum]

/-- Half-gradient `gradX` of a tensor with symmetric Kronecker decomposition `(B, C)` equals
`(y ⬝ᵥ (C *ᵥ y)) • (B *ᵥ x)`. -/
theorem HasSymmKronDecomp.gradX_eq {A : BiquadraticTensor I J R} {B : Matrix I I R}
    {C : Matrix J J R} (h : A.HasSymmKronDecomp B C) (x : I → R) (y : J → R) :
    A.gradX x y = (y ⬝ᵥ (C *ᵥ y)) • (B *ᵥ x) := by
  rw [← symmetrize_gradX, h.symmetrize_eq, (kronMatrix_isSymm h.1 h.2.1).gradX_eq_contractXLeft]
  funext i
  simp only [contractXLeft_apply, kronMatrix_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec]
  calc ∑ i₂, ∑ j₁, ∑ j₂, B i i₂ * C j₁ j₂ * y j₁ * x i₂ * y j₂
      = ∑ i₂, (B i i₂ * x i₂) * (∑ j₁, ∑ j₂, y j₁ * (C j₁ j₂ * y j₂)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ j₁, y j₁ * ∑ j₂, C j₁ j₂ * y j₂) * (∑ i₂, B i i₂ * x i₂) := by
          rw [← Finset.sum_mul, mul_comm]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

/-- Half-gradient `gradY` of a tensor with symmetric Kronecker decomposition `(B, C)` equals
`(x ⬝ᵥ (B *ᵥ x)) • (C *ᵥ y)`. -/
theorem HasSymmKronDecomp.gradY_eq {A : BiquadraticTensor I J R} {B : Matrix I I R}
    {C : Matrix J J R} (h : A.HasSymmKronDecomp B C) (x : I → R) (y : J → R) :
    A.gradY x y = (x ⬝ᵥ (B *ᵥ x)) • (C *ᵥ y) := by
  rw [← symmetrize_gradY, h.symmetrize_eq, (kronMatrix_isSymm h.1 h.2.1).gradY_eq_contractYLeft]
  funext j
  simp only [contractYLeft_apply, kronMatrix_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec]
  calc ∑ i₁, ∑ i₂, ∑ j₂, B i₁ i₂ * C j j₂ * x i₁ * x i₂ * y j₂
      = ∑ i₁, ∑ i₂, (x i₁ * (B i₁ i₂ * x i₂)) * (∑ j₂, C j j₂ * y j₂) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i₁, x i₁ * ∑ i₂, B i₁ i₂ * x i₂) * (∑ j₂, C j j₂ * y j₂) := by
          simp_rw [← Finset.sum_mul, Finset.mul_sum]

end CharZero

end Field

/-! ### Nonnegativity Inequalities over Strict Ordered Fields -/

section StrictOrderedFieldMatrices
variable {I J R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `matX` of a nonnegative tensor at a nonnegative vector is entrywise nonnegative. -/
theorem IsNonneg.matX_nonneg [Fintype J] {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    {y : J → R} (hy : ∀ j, 0 ≤ y j) (i₁ i₂ : I) : 0 ≤ A.matX y i₁ i₂ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j₁ _ ↦ Finset.sum_nonneg fun j₂ _ ↦
    mul_nonneg (mul_nonneg (add_nonneg (hA i₁ j₁ i₂ j₂) (hA i₂ j₁ i₁ j₂)) (hy j₁)) (hy j₂))

/-- `matY` of a nonnegative tensor at a nonnegative vector is entrywise nonnegative. -/
theorem IsNonneg.matY_nonneg [Fintype I] {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    {x : I → R} (hx : ∀ i, 0 ≤ x i) (j₁ j₂ : J) : 0 ≤ A.matY x j₁ j₂ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦
    mul_nonneg (mul_nonneg (add_nonneg (hA i₁ j₁ i₂ j₂) (hA i₁ j₂ i₂ j₁)) (hx i₁)) (hx i₂))

end StrictOrderedFieldMatrices

section StrictOrderedField
variable {I J R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype I] [Fintype J]

/-- A nonnegative biquadratic tensor evaluates nonnegatively on nonnegative vectors. -/
theorem IsNonneg.eval_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg) {x : I → R}
    {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) : 0 ≤ A.eval x y :=
  Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦
    Finset.sum_nonneg fun j₁ _ ↦ Finset.sum_nonneg fun j₂ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hA i₁ j₁ i₂ j₂) (hx i₁)) (hy j₁)) (hx i₂))
        (hy j₂)

/-- `contractXRight` of a nonnegative tensor on nonnegative vectors is entrywise nonnegative. -/
theorem IsNonneg.contractXRight_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    {x : I → R} {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (i : I) :
    0 ≤ A.contractXRight x y i :=
  Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun j₁ _ ↦ Finset.sum_nonneg fun j₂ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hA i₁ j₁ i j₂) (hx i₁)) (hy j₁)) (hy j₂)

/-- `contractXLeft` of a nonnegative tensor on nonnegative vectors is entrywise nonnegative. -/
theorem IsNonneg.contractXLeft_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    {x : I → R} {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (i : I) :
    0 ≤ A.contractXLeft x y i :=
  Finset.sum_nonneg fun i₂ _ ↦ Finset.sum_nonneg fun j₁ _ ↦ Finset.sum_nonneg fun j₂ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hA i j₁ i₂ j₂) (hy j₁)) (hx i₂)) (hy j₂)

/-- `gradX` of a nonnegative tensor on nonnegative vectors is entrywise nonnegative. -/
theorem IsNonneg.gradX_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg) {x : I → R}
    {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (i : I) : 0 ≤ A.gradX x y i :=
  mul_nonneg (by positivity)
    (add_nonneg (hA.contractXRight_nonneg hx hy i) (hA.contractXLeft_nonneg hx hy i))

/-- `contractYRight` of a nonnegative tensor on nonnegative vectors is entrywise nonnegative. -/
theorem IsNonneg.contractYRight_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    {x : I → R} {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (j : J) :
    0 ≤ A.contractYRight x y j :=
  Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hA i₁ j₁ i₂ j) (hx i₁)) (hy j₁)) (hx i₂)

/-- `contractYLeft` of a nonnegative tensor on nonnegative vectors is entrywise nonnegative. -/
theorem IsNonneg.contractYLeft_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    {x : I → R} {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (j : J) :
    0 ≤ A.contractYLeft x y j :=
  Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦ Finset.sum_nonneg fun j₂ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hA i₁ j i₂ j₂) (hx i₁)) (hx i₂)) (hy j₂)

/-- `gradY` of a nonnegative tensor on nonnegative vectors is entrywise nonnegative. -/
theorem IsNonneg.gradY_nonneg {A : BiquadraticTensor I J R} (hA : A.IsNonneg) {x : I → R}
    {y : J → R} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (j : J) : 0 ≤ A.gradY x y j :=
  mul_nonneg (by positivity)
    (add_nonneg (hA.contractYRight_nonneg hx hy j) (hA.contractYLeft_nonneg hx hy j))

/-- Triangle-inequality domination for nonnegative biquadratic tensors:
`|A.eval x y| ≤ A.eval (fun i ↦ |x i|) (fun j ↦ |y j|)`. -/
theorem IsNonneg.abs_eval_le_eval_abs {A : BiquadraticTensor I J R} (hA : A.IsNonneg)
    (x : I → R) (y : J → R) :
    |A.eval x y| ≤ A.eval (fun i ↦ |x i|) (fun j ↦ |y j|) := by
  simp only [eval_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_)
  simp only [abs_mul, abs_of_nonneg (hA i₁ j₁ i₂ j₂)]; exact le_rfl

end StrictOrderedField

/-! ### Real Positive Semidefiniteness and Positive Definiteness -/

section RealDefiniteness
variable {I J I' J' : Type*} [Fintype I] [Fintype J]

/-- A real biquadratic tensor `A` is **positive semidefinite** if `0 ≤ A.eval x y` for all
`x : I → ℝ` and `y : J → ℝ`. -/
def IsPosSemidef (A : BiquadraticTensor I J ℝ) : Prop :=
  ∀ x y, 0 ≤ A.eval x y

theorem isPosSemidef_def (A : BiquadraticTensor I J ℝ) :
    A.IsPosSemidef = (∀ x y, 0 ≤ A.eval x y) := by rfl

@[grind =] theorem isPosSemidef_iff (A : BiquadraticTensor I J ℝ) :
    A.IsPosSemidef ↔ ∀ x y, 0 ≤ A.eval x y := by rfl

/-- A real biquadratic tensor `A` is **positive definite** if `0 < A.eval x y` for all unit
vectors `x ∈ PaperLib.Matrix.unitDotSphere I` and `y ∈ PaperLib.Matrix.unitDotSphere J`. -/
def IsPosDef (A : BiquadraticTensor I J ℝ) : Prop :=
  ∀ x ∈ PaperLib.Matrix.unitDotSphere I, ∀ y ∈ PaperLib.Matrix.unitDotSphere J, 0 < A.eval x y

theorem isPosDef_def (A : BiquadraticTensor I J ℝ) :
    A.IsPosDef =
      (∀ x ∈ PaperLib.Matrix.unitDotSphere I, ∀ y ∈ PaperLib.Matrix.unitDotSphere J,
        0 < A.eval x y) :=
  by rfl

@[grind =] theorem isPosDef_iff (A : BiquadraticTensor I J ℝ) :
    A.IsPosDef ↔
      ∀ x ∈ PaperLib.Matrix.unitDotSphere I, ∀ y ∈ PaperLib.Matrix.unitDotSphere J,
        0 < A.eval x y :=
  by rfl

/-- Every positive definite real biquadratic tensor is positive semidefinite. -/
theorem IsPosDef.isPosSemidef {A : BiquadraticTensor I J ℝ} (hA : A.IsPosDef) :
    A.IsPosSemidef := by
  intro x y
  by_cases hx : x = 0; · subst hx; rw [eval_zero_left]
  by_cases hy : y = 0; · subst hy; rw [eval_zero_right]
  have hunit := hA _ (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hx)
    _ (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hy)
  rw [eval_smul_left, eval_smul_right] at hunit
  have hrx : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr <| by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  have hry : 0 < Real.sqrt (y ⬝ᵥ y) := Real.sqrt_pos.mpr <| by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy
  have hpos : 0 < ((Real.sqrt (x ⬝ᵥ x))⁻¹) ^ 2 * ((Real.sqrt (y ⬝ᵥ y))⁻¹) ^ 2 := by positivity
  exact (pos_of_mul_pos_right (by simpa [mul_assoc] using hunit) hpos.le).le

private lemma comp_equiv_mem_unitDotSphere_iff [Fintype I'] (eI : I ≃ I') (x : I' → ℝ) :
    x ∘ eI ∈ PaperLib.Matrix.unitDotSphere I ↔ x ∈ PaperLib.Matrix.unitDotSphere I' := by
  simp only [PaperLib.Matrix.mem_unitDotSphere_iff, dotProduct, Function.comp_apply]
  rw [eI.sum_comp (fun i' ↦ x i' * x i')]

/-- Positive semidefiniteness is invariant under reindexing. -/
theorem isPosSemidef_reindex_iff [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') : (A.reindex eI eJ).IsPosSemidef ↔ A.IsPosSemidef := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ by rw [eval_reindex]; exact h _ _⟩
  have h' := h (x ∘ eI.symm) (y ∘ eJ.symm); rw [eval_reindex] at h'
  simpa [Function.comp_def] using h'

/-- Positive definiteness is invariant under reindexing. -/
theorem isPosDef_reindex_iff [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') : (A.reindex eI eJ).IsPosDef ↔ A.IsPosDef := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have h' := h (x ∘ eI.symm) ((comp_equiv_mem_unitDotSphere_iff eI.symm x).mpr hx)
      (y ∘ eJ.symm) ((comp_equiv_mem_unitDotSphere_iff eJ.symm y).mpr hy)
    rw [eval_reindex] at h'; simpa [Function.comp_def] using h'
  · rw [eval_reindex]
    exact h _ ((comp_equiv_mem_unitDotSphere_iff eI x).mpr hx)
      _ ((comp_equiv_mem_unitDotSphere_iff eJ y).mpr hy)

end RealDefiniteness

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for `IsSymm` (and `IsWeaklySymm`) on `Fin 2` via `idTensor`. -/
theorem exists_isSymm_fin_two :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ A ≠ 0 := by
  refine ⟨idTensor, idTensor_isSymm, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0; simp at h0

/-- Witness on `Fin 2` separating `IsWeaklySymm` from `IsSymm`. -/
theorem exists_isWeaklySymm_not_isSymm :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsWeaklySymm ∧ ¬ A.IsSymm := by
  let A : BiquadraticTensor (Fin 2) (Fin 2) ℝ := fun i₁ j₁ i₂ j₂ ↦
    if (i₁ = 0 ∧ j₁ = 0 ∧ i₂ = 1 ∧ j₂ = 1) ∨ (i₁ = 1 ∧ j₁ = 1 ∧ i₂ = 0 ∧ j₂ = 0) then 1 else 0
  refine ⟨A, fun i₁ j₁ i₂ j₂ ↦ ?_, fun h ↦ by have h01 := h.swap_left 0 0 1 1; simp [A] at h01⟩
  simp only [A]; split_ifs with h1 h2
  · rfl
  · exact absurd (by tauto) h2
  · exact absurd (by tauto) h1
  · rfl

/-- Negative witness for `IsWeaklySymm` (and `IsSymm`) on `Fin 2`. -/
theorem exists_not_isWeaklySymm :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, ¬ A.IsWeaklySymm := by
  let A : BiquadraticTensor (Fin 2) (Fin 2) ℝ :=
    fun i₁ j₁ i₂ j₂ ↦ if i₁ = 0 ∧ j₁ = 0 ∧ i₂ = 1 ∧ j₂ = 1 then 1 else 0
  exact ⟨A, fun h ↦ by have h01 := h 0 0 1 1; simp [A] at h01⟩

/-- Positive witness for `IsPos` (and `IsNonneg`) on `Fin 2` via `allOnesTensor`. -/
theorem exists_isPos_fin_two :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsPos :=
  ⟨allOnesTensor, allOnesTensor_isPos⟩

/-- Witness on `Fin 2` separating `IsNonneg` from `IsPos` via `idTensor`. -/
theorem exists_isNonneg_not_isPos :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsNonneg ∧ ¬ A.IsPos :=
  ⟨idTensor, idTensor_isNonneg, fun h ↦ by have h01 := h 0 0 1 0; simp at h01⟩

/-- Negative witness for `IsNonneg` on `Fin 2` via `-idTensor`. -/
theorem exists_not_isNonneg :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, ¬ A.IsNonneg :=
  ⟨-idTensor, fun h ↦ by have h00 := h 0 0 0 0; simp at h00; norm_num at h00⟩

/-- Positive witness for `IsDiagonal` on `Fin 2` via `idTensor`. -/
theorem exists_isDiagonal_fin_two :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsDiagonal ∧ A ≠ 0 := by
  refine ⟨idTensor, idTensor_isDiagonal, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0; simp at h0

/-- Negative witness for `IsDiagonal` on `Fin 2` via `allOnesTensor`. -/
theorem exists_not_isDiagonal :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, ¬ A.IsDiagonal :=
  ⟨allOnesTensor, fun h ↦ by
    have h01 := h.eq_zero_of_ne_left (by decide : (0 : Fin 2) ≠ 1) 0 0; simp at h01⟩

/-- Positive witness for `IsPosDef` (and `IsPosSemidef`) on `Fin 2` via `idTensor`. -/
theorem exists_isPosDef_fin_two :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsPosDef :=
  ⟨idTensor, fun x hx y hy ↦ by
    rw [idTensor_eval, PaperLib.Matrix.mem_unitDotSphere_iff.mp hx,
      PaperLib.Matrix.mem_unitDotSphere_iff.mp hy, one_mul]
    exact zero_lt_one⟩

/-- Witness on `Fin 2` separating `IsPosSemidef` from `IsPosDef` via the zero tensor. -/
theorem exists_isPosSemidef_not_isPosDef :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, A.IsPosSemidef ∧ ¬ A.IsPosDef :=
  ⟨0, fun x y ↦ by rw [eval_zero], fun h ↦ by
    have hpos := h (Pi.single 0 1) (PaperLib.Matrix.single_one_mem_unitDotSphere 0)
      (Pi.single 0 1) (PaperLib.Matrix.single_one_mem_unitDotSphere 0)
    rw [eval_zero] at hpos; exact lt_irrefl 0 hpos⟩

/-- Negative witness for `IsPosSemidef` on `Fin 2` via `-idTensor`. -/
theorem exists_not_isPosSemidef :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ, ¬ A.IsPosSemidef := by
  refine ⟨-idTensor, fun h ↦ ?_⟩
  have h0 := h (Pi.single 0 1) (Pi.single 0 1)
  have hneg : (-idTensor : BiquadraticTensor (Fin 2) (Fin 2) ℝ).eval (Pi.single 0 1)
      (Pi.single 0 1) = -1 := by
    have hev := eval_smul (-1 : ℝ) (idTensor : BiquadraticTensor (Fin 2) (Fin 2) ℝ)
      (Pi.single 0 1) (Pi.single 0 1)
    rw [neg_one_smul, idTensor_eval,
      PaperLib.Matrix.mem_unitDotSphere_iff.mp
        (PaperLib.Matrix.single_one_mem_unitDotSphere (0 : Fin 2))] at hev
    linarith
  linarith

end Witnesses

end BiquadraticTensor

end PaperLib
