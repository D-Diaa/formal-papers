module

public import PaperLib.RepresentationTheory.KazhdanLusztig.CellPreorder.Basic
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Lusztig's $a$-Function, Cell Rigidity, and Concrete Cell Witnesses

This module develops Lusztig's $a$-function monotonicity, quotient descent, and cell rigidity
theorems on top of `PaperLib.RepresentationTheory.KazhdanLusztig.CellPreorder.Basic`, together
with concrete `[Nontrivial R]` positive and negative witnesses on `Fin 2 → R` and
`Matrix (Fin 2) (Fin 2) R`:

1. **Lusztig's $a$-function and cell rigidity (`IsMonotoneOnTwoSidedCells`, `HasCellRigidity`,
   `HasRightCellRigidity`, `IsLusztigAInvariant`, `twoSidedCellA`)**: constancy on two-sided, left,
   and right cells, quotient descent to `TwoSidedCellQuot`, left and right cell rigidity within a
   two-sided cell, and anti-involution transfer of rigidity.
2. **Concrete `[Nontrivial R]` positive and negative witnesses (`unitalPiBasis`,
   `isLusztigAInvariant_piBasisFun`, `isLusztigAInvariant_matrixStdBasis_const`,
   `not_isMonotoneOnTwoSidedCells_matrixStdBasis_fst`, `not_leftCellEquiv_matrixStdBasis_zero_one`,
   `not_hasCellRigidity_unitalPiBasis_const`, `not_hasRightCellRigidity_unitalPiBasis_const`)**:
   explicit cell characterizations on `Pi.basisFun R (Fin 2)`, `Matrix.stdBasis R (Fin 2) (Fin 2)`,
   and the upper-triangular basis `unitalPiBasis R`.

## Main declarations

* `IsMonotoneOnTwoSidedCells`, `HasCellRigidity`, `HasRightCellRigidity`, `IsLusztigAInvariant`:
  monotonicity and cell-rigidity invariants for Lusztig's $a$-function.
* `IsMonotoneOnTwoSidedCells.eq_of_twoSidedCellEquiv`,
  `IsMonotoneOnTwoSidedCells.eq_of_leftCellEquiv`,
  `IsMonotoneOnTwoSidedCells.eq_of_rightCellEquiv`, `twoSidedCellA`, `twoSidedCellA_mk`:
  constancy of `a` on cells and descent to `TwoSidedCellQuot`.
* `HasCellRigidity.leftCellEquiv_of_leftCellLe_of_twoSidedCellEquiv`,
  `HasRightCellRigidity.rightCellEquiv_of_rightCellLe_of_twoSidedCellEquiv`,
  `IsLusztigAInvariant.leftCellEquiv_of_leftCellLe_of_twoSidedCellEquiv`,
  `IsLusztigAInvariant.rightCellEquiv_of_rightCellLe_of_twoSidedCellEquiv`,
  `HasCellRigidity.hasRightCellRigidity_of_antiInvolution`: cell rigidity theorems and
  anti-involution transfer.
* `unitalPiBasis`, `twoSidedCellLe_piBasisFun_iff`, `leftCellLe_matrixStdBasis_iff`,
  `rightCellLe_matrixStdBasis_iff`, `twoSidedCellEquiv_matrixStdBasis`: concrete witnesses.
-/

@[expose] public section

section LusztigAFunction

variable {R A W : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Predicate asserting that `a : W → ℕ` is order-reversing along `TwoSidedCellLe C`
(`y ≤_{LR} x → a x ≤ a y`), as satisfied by Lusztig's $a$-function on Coxeter groups. -/
def IsMonotoneOnTwoSidedCells (C : Module.Basis W R A) (a : W → ℕ) : Prop :=
  ∀ x y : W, TwoSidedCellLe C y x → a x ≤ a y

/-- Definitional characterization of `IsMonotoneOnTwoSidedCells C a`. -/
@[simp, grind =]
theorem isMonotoneOnTwoSidedCells_iff (C : Module.Basis W R A) (a : W → ℕ) :
    IsMonotoneOnTwoSidedCells C a ↔ ∀ x y : W, TwoSidedCellLe C y x → a x ≤ a y := Iff.rfl

/-- Left cell rigidity with respect to `a : W → ℕ`: if `y ≤_L x` and `a x = a y`, then `x` and `y`
lie in the same left cell (`LeftCellEquiv C x y`). -/
def HasCellRigidity (C : Module.Basis W R A) (a : W → ℕ) : Prop :=
  ∀ x y : W, LeftCellLe C y x → a x = a y → LeftCellEquiv C x y

/-- Definitional characterization of `HasCellRigidity C a`. -/
@[simp, grind =]
theorem hasCellRigidity_iff (C : Module.Basis W R A) (a : W → ℕ) :
    HasCellRigidity C a ↔ ∀ x y : W, LeftCellLe C y x → a x = a y → LeftCellEquiv C x y := Iff.rfl

/-- Right cell rigidity with respect to `a : W → ℕ`: if `y ≤_R x` and `a x = a y`, then `x` and `y`
lie in the same right cell (`RightCellEquiv C x y`). -/
def HasRightCellRigidity (C : Module.Basis W R A) (a : W → ℕ) : Prop :=
  ∀ x y : W, RightCellLe C y x → a x = a y → RightCellEquiv C x y

/-- Definitional characterization of `HasRightCellRigidity C a`. -/
@[simp, grind =]
theorem hasRightCellRigidity_iff (C : Module.Basis W R A) (a : W → ℕ) :
    HasRightCellRigidity C a ↔
      ∀ x y : W, RightCellLe C y x → a x = a y → RightCellEquiv C x y := Iff.rfl

/-- Combined Lusztig $a$-invariant predicate packaging two-sided monotonicity together with left
and right cell rigidity. -/
def IsLusztigAInvariant (C : Module.Basis W R A) (a : W → ℕ) : Prop :=
  IsMonotoneOnTwoSidedCells C a ∧ HasCellRigidity C a ∧ HasRightCellRigidity C a

/-- Definitional characterization of `IsLusztigAInvariant C a`. -/
@[simp, grind =]
theorem isLusztigAInvariant_iff (C : Module.Basis W R A) (a : W → ℕ) :
    IsLusztigAInvariant C a ↔
      IsMonotoneOnTwoSidedCells C a ∧ HasCellRigidity C a ∧ HasRightCellRigidity C a := Iff.rfl

/-- Under `IsMonotoneOnTwoSidedCells C a`, `a` is nondecreasing down `LeftCellLe`. -/
theorem IsMonotoneOnTwoSidedCells.le_of_leftCellLe {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) {x y : W} (h : LeftCellLe C y x) :
    a x ≤ a y := ha x y h.to_twoSidedCellLe

/-- Under `IsMonotoneOnTwoSidedCells C a`, `a` is nondecreasing down `RightCellLe`. -/
theorem IsMonotoneOnTwoSidedCells.le_of_rightCellLe {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) {x y : W} (h : RightCellLe C y x) :
    a x ≤ a y := ha x y h.to_twoSidedCellLe

/-- **Constancy on two-sided cells**: under `IsMonotoneOnTwoSidedCells C a`, `a` is constant on
every two-sided cell (`TwoSidedCellEquiv C x y → a x = a y`). -/
theorem IsMonotoneOnTwoSidedCells.eq_of_twoSidedCellEquiv {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) {x y : W} (h : TwoSidedCellEquiv C x y) :
    a x = a y := by
  rcases (twoSidedCellEquiv_iff C x y).mp h with ⟨hxy, hyx⟩
  exact le_antisymm (ha x y hyx) (ha y x hxy)

/-- **Constancy on left cells**: under `IsMonotoneOnTwoSidedCells C a`, `a` is constant on every
left cell. -/
theorem IsMonotoneOnTwoSidedCells.eq_of_leftCellEquiv {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) {x y : W} (h : LeftCellEquiv C x y) :
    a x = a y := ha.eq_of_twoSidedCellEquiv h.to_twoSidedCellEquiv

/-- **Constancy on right cells**: under `IsMonotoneOnTwoSidedCells C a`, `a` is constant on every
right cell. -/
theorem IsMonotoneOnTwoSidedCells.eq_of_rightCellEquiv {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) {x y : W} (h : RightCellEquiv C x y) :
    a x = a y := ha.eq_of_twoSidedCellEquiv h.to_twoSidedCellEquiv

/-- Descent of a two-sided monotone function `a : W → ℕ` to the quotient of two-sided cells
`TwoSidedCellQuot C`. -/
def twoSidedCellA {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) : TwoSidedCellQuot C → ℕ :=
  Quotient.lift a fun _ _ hxy ↦
    ha.eq_of_twoSidedCellEquiv ((twoSidedCellSetoid_rel_iff C _ _).mp hxy)

/-- Evaluation of `twoSidedCellA ha` on the two-sided cell class of `w`. -/
@[simp, grind =]
theorem twoSidedCellA_mk {C : Module.Basis W R A} {a : W → ℕ}
    (ha : IsMonotoneOnTwoSidedCells C a) (w : W) :
    twoSidedCellA ha (Quotient.mk (twoSidedCellSetoid C) w) = a w := rfl

/-- **Lusztig's Left Cell Rigidity Theorem**: under `IsMonotoneOnTwoSidedCells C a` and
`HasCellRigidity C a`, any two elements comparable in the left cell preorder (`LeftCellLe C y x`)
that belong to the same two-sided cell (`TwoSidedCellEquiv C x y`) belong to the same left cell
(`LeftCellEquiv C x y`). -/
theorem HasCellRigidity.leftCellEquiv_of_leftCellLe_of_twoSidedCellEquiv
    {C : Module.Basis W R A} {a : W → ℕ}
    (hmono : IsMonotoneOnTwoSidedCells C a) (hrig : HasCellRigidity C a)
    {x y : W} (hle : LeftCellLe C y x) (htwo : TwoSidedCellEquiv C x y) :
    LeftCellEquiv C x y := hrig x y hle (hmono.eq_of_twoSidedCellEquiv htwo)

/-- **Lusztig's Right Cell Rigidity Theorem**: under `IsMonotoneOnTwoSidedCells C a` and
`HasRightCellRigidity C a`, any two elements comparable in the right cell preorder
(`RightCellLe C y x`) that belong to the same two-sided cell (`TwoSidedCellEquiv C x y`) belong to
the same right cell (`RightCellEquiv C x y`). -/
theorem HasRightCellRigidity.rightCellEquiv_of_rightCellLe_of_twoSidedCellEquiv
    {C : Module.Basis W R A} {a : W → ℕ}
    (hmono : IsMonotoneOnTwoSidedCells C a) (hrig : HasRightCellRigidity C a)
    {x y : W} (hle : RightCellLe C y x) (htwo : TwoSidedCellEquiv C x y) :
    RightCellEquiv C x y := hrig x y hle (hmono.eq_of_twoSidedCellEquiv htwo)

/-- Left cell rigidity within a two-sided cell from `IsLusztigAInvariant C a`. -/
theorem IsLusztigAInvariant.leftCellEquiv_of_leftCellLe_of_twoSidedCellEquiv
    {C : Module.Basis W R A} {a : W → ℕ} (ha : IsLusztigAInvariant C a)
    {x y : W} (hle : LeftCellLe C y x) (htwo : TwoSidedCellEquiv C x y) :
    LeftCellEquiv C x y := ha.2.1.leftCellEquiv_of_leftCellLe_of_twoSidedCellEquiv ha.1 hle htwo

/-- Right cell rigidity within a two-sided cell from `IsLusztigAInvariant C a`. -/
theorem IsLusztigAInvariant.rightCellEquiv_of_rightCellLe_of_twoSidedCellEquiv
    {C : Module.Basis W R A} {a : W → ℕ} (ha : IsLusztigAInvariant C a)
    {x y : W} (hle : RightCellLe C y x) (htwo : TwoSidedCellEquiv C x y) :
    RightCellEquiv C x y := ha.2.2.rightCellEquiv_of_rightCellLe_of_twoSidedCellEquiv ha.1 hle htwo

/-- Anti-involution transfer of `HasCellRigidity` to `HasRightCellRigidity` when `a` is
`starIdx`-invariant (`∀ w, a (starIdx w) = a w`). -/
theorem HasCellRigidity.hasRightCellRigidity_of_antiInvolution
    {C : Module.Basis W R A} {a : W → ℕ} (hrig : HasCellRigidity C a)
    (ι : A ≃ₐ[R] Aᵐᵒᵖ) (starIdx : W → W) (hinv : Function.Involutive starIdx)
    (hbasis : ∀ w : W, (ι (C w)).unop = C (starIdx w))
    (ha_star : ∀ w : W, a (starIdx w) = a w) :
    HasRightCellRigidity C a := by
  intro x y hle heq
  have hle_left : LeftCellLe C (starIdx y) (starIdx x) := by
    rw [leftCellLe_iff_rightCellLe_of_antiInvolution C ι starIdx hinv hbasis, hinv, hinv]
    exact hle
  have heq_star : a (starIdx x) = a (starIdx y) := by
    rw [ha_star, ha_star, heq]
  have hequiv := hrig (starIdx x) (starIdx y) hle_left heq_star
  rwa [leftCellEquiv_iff_rightCellEquiv_of_antiInvolution C ι starIdx hinv hbasis,
    hinv, hinv] at hequiv

end LusztigAFunction

/-! ### Concrete `[Nontrivial R]` Positive and Negative Witnesses -/

section ConcreteWitnesses

variable {R : Type*} [CommRing R]

/-- On the product algebra `Fin 2 → R` with standard idempotent basis `Pi.basisFun R (Fin 2)`,
`TwoSidedCellStep` holds only on the diagonal (`y = x`) over a nontrivial ring. -/
theorem twoSidedCellStep_piBasisFun_iff [Nontrivial R] (y x : Fin 2) :
    TwoSidedCellStep (Pi.basisFun R (Fin 2)) y x ↔ y = x := by
  refine ⟨fun h ↦ by_contra fun hyx ↦ ?_, ?_⟩
  · rcases (twoSidedCellStep_iff _ _ _).mp h with ⟨h₁, h₂, hne⟩
    exact hne (by simp [Pi.basisFun_apply, hyx])
  · rintro rfl
    exact TwoSidedCellStep.refl _ y

/-- Exact characterization of `TwoSidedCellLe (Pi.basisFun R (Fin 2))` as equality. -/
@[simp]
theorem twoSidedCellLe_piBasisFun_iff [Nontrivial R] (y x : Fin 2) :
    TwoSidedCellLe (Pi.basisFun R (Fin 2)) y x ↔ y = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [twoSidedCellLe_def] at h
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans ((twoSidedCellStep_piBasisFun_iff _ _).mp hstep)
  · rintro rfl
    exact TwoSidedCellLe.refl _ y

/-- Exact characterization of `LeftCellLe (Pi.basisFun R (Fin 2))` as equality. -/
@[simp]
theorem leftCellLe_piBasisFun_iff [Nontrivial R] (y x : Fin 2) :
    LeftCellLe (Pi.basisFun R (Fin 2)) y x ↔ y = x :=
  ⟨fun h ↦ (twoSidedCellLe_piBasisFun_iff y x).mp h.to_twoSidedCellLe,
    by rintro rfl; exact LeftCellLe.refl _ y⟩

/-- Exact characterization of `RightCellLe (Pi.basisFun R (Fin 2))` as equality. -/
@[simp]
theorem rightCellLe_piBasisFun_iff [Nontrivial R] (y x : Fin 2) :
    RightCellLe (Pi.basisFun R (Fin 2)) y x ↔ y = x :=
  ⟨fun h ↦ (twoSidedCellLe_piBasisFun_iff y x).mp h.to_twoSidedCellLe,
    by rintro rfl; exact RightCellLe.refl _ y⟩

/-- Non-tautology witness: on `Fin 2 → R` over a nontrivial ring, indices `0` and `1` are not
two-sided cell comparable (`¬ TwoSidedCellLe (Pi.basisFun R (Fin 2)) 0 1`). -/
theorem not_twoSidedCellLe_piBasisFun_zero_one [Nontrivial R] :
    ¬ TwoSidedCellLe (Pi.basisFun R (Fin 2)) 0 1 := by simp

/-- Positive witness: on `Fin 2 → R` over a nontrivial ring, ANY function `a : Fin 2 → ℕ` (in
particular the non-constant function `Fin.val`) satisfies `IsLusztigAInvariant`. -/
theorem isLusztigAInvariant_piBasisFun [Nontrivial R] (a : Fin 2 → ℕ) :
    IsLusztigAInvariant (Pi.basisFun R (Fin 2)) a := by
  refine ⟨fun x y h ↦ ?_, fun x y h _ ↦ ?_, fun x y h _ ↦ ?_⟩
  · obtain rfl := (twoSidedCellLe_piBasisFun_iff y x).mp h
    exact le_rfl
  · obtain rfl := (leftCellLe_piBasisFun_iff y x).mp h
    exact LeftCellEquiv.refl _ y
  · obtain rfl := (rightCellLe_piBasisFun_iff y x).mp h
    exact RightCellEquiv.refl _ y

/-- On the `2 × 2` matrix algebra `Matrix (Fin 2) (Fin 2) R` with standard matrix-unit basis
`Matrix.stdBasis R (Fin 2) (Fin 2)`, left multiplication reaches every row in the same column:
`LeftCellStep` holds whenever the column indices match (`p.2 = q.2`). -/
theorem leftCellStep_matrixStdBasis_of_snd_eq [Nontrivial R] (p q : Fin 2 × Fin 2)
    (hcol : p.2 = q.2) :
    LeftCellStep (Matrix.stdBasis R (Fin 2) (Fin 2)) p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  subst hcol
  refine (leftCellStep_iff _ _ _).mpr ⟨Matrix.single i k 1, ?_⟩
  have hmul : Matrix.single i k (1 : R) * Matrix.stdBasis R (Fin 2) (Fin 2) (k, j) =
      Matrix.stdBasis R (Fin 2) (Fin 2) (i, j) := by
    simp [Matrix.stdBasis_eq_single]
  rw [hmul, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

/-- Conversely, left multiplication on `Matrix.stdBasis R (Fin 2) (Fin 2)` preserves the column
index: `LeftCellStep` implies `p.2 = q.2`. -/
theorem snd_eq_of_leftCellStep_matrixStdBasis (p q : Fin 2 × Fin 2)
    (h : LeftCellStep (Matrix.stdBasis R (Fin 2) (Fin 2)) p q) :
    p.2 = q.2 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  rcases (leftCellStep_iff _ _ _).mp h with ⟨a, hne⟩
  by_contra hjl
  apply hne
  have hexp : a * Matrix.stdBasis R (Fin 2) (Fin 2) (k, l) =
      ∑ u : Fin 2, a u k • Matrix.stdBasis R (Fin 2) (Fin 2) (u, l) := by
    ext r c
    simp [Matrix.stdBasis_eq_single, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply,
      ite_and]
  rw [hexp, map_sum]
  simp [hjl]

/-- Exact characterization of `LeftCellLe` on `Matrix (Fin 2) (Fin 2) R` over a nontrivial ring:
`LeftCellLe` holds if and only if the column indices match (`p.2 = q.2`). -/
@[simp]
theorem leftCellLe_matrixStdBasis_iff [Nontrivial R] (p q : Fin 2 × Fin 2) :
    LeftCellLe (Matrix.stdBasis R (Fin 2) (Fin 2)) p q ↔ p.2 = q.2 := by
  refine ⟨fun h ↦ ?_, fun hcol ↦ (leftCellStep_matrixStdBasis_of_snd_eq p q hcol).to_leftCellLe⟩
  rw [leftCellLe_def] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (snd_eq_of_leftCellStep_matrixStdBasis _ _ hstep)

/-- All four matrix units in `Matrix (Fin 2) (Fin 2) R` lie in a single two-sided cell over a
nontrivial ring (`TwoSidedCellStep` holds for every pair `p, q`). -/
theorem twoSidedCellStep_matrixStdBasis [Nontrivial R] (p q : Fin 2 × Fin 2) :
    TwoSidedCellStep (Matrix.stdBasis R (Fin 2) (Fin 2)) p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  refine (twoSidedCellStep_iff _ _ _).mpr ⟨Matrix.single i k 1, Matrix.single l j 1, ?_⟩
  have hmul :
      Matrix.single i k (1 : R) * Matrix.stdBasis R (Fin 2) (Fin 2) (k, l) *
          Matrix.single l j (1 : R) =
        Matrix.stdBasis R (Fin 2) (Fin 2) (i, j) := by
    simp [Matrix.stdBasis_eq_single]
  rw [hmul, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

/-- Every pair of matrix units in `Matrix (Fin 2) (Fin 2) R` is two-sided cell equivalent over a
nontrivial ring. -/
theorem twoSidedCellEquiv_matrixStdBasis [Nontrivial R] (p q : Fin 2 × Fin 2) :
    TwoSidedCellEquiv (Matrix.stdBasis R (Fin 2) (Fin 2)) p q :=
  (twoSidedCellEquiv_iff _ _ _).mpr
    ⟨(twoSidedCellStep_matrixStdBasis p q).to_twoSidedCellLe,
      (twoSidedCellStep_matrixStdBasis q p).to_twoSidedCellLe⟩

/-- Non-tautology witness for `IsMonotoneOnTwoSidedCells`: on `Matrix (Fin 2) (Fin 2) R` over a
nontrivial ring, the non-constant function `p ↦ p.1.val` fails `IsMonotoneOnTwoSidedCells` because
all matrix units lie in a single two-sided cell! -/
theorem not_isMonotoneOnTwoSidedCells_matrixStdBasis_fst [Nontrivial R] :
    ¬ IsMonotoneOnTwoSidedCells (Matrix.stdBasis R (Fin 2) (Fin 2)) (fun p ↦ p.1.val) := by
  intro hmono
  have heq := hmono.eq_of_twoSidedCellEquiv (twoSidedCellEquiv_matrixStdBasis (0, 0) (1, 0))
  simp at heq

/-- Non-trivial separation witness between `LeftCellEquiv` and `TwoSidedCellEquiv`: in
`Matrix (Fin 2) (Fin 2) R` over a nontrivial ring, `(0, 0)` and `(0, 1)` lie in the same two-sided
cell (`twoSidedCellEquiv_matrixStdBasis`) but in distinct left cells! -/
theorem not_leftCellEquiv_matrixStdBasis_zero_one [Nontrivial R] :
    ¬ LeftCellEquiv (Matrix.stdBasis R (Fin 2) (Fin 2)) (0, 0) (0, 1) := by simp

/-- Exact characterization of `RightCellStep` on `Matrix (Fin 2) (Fin 2) R`: right multiplication
preserves the row index (`p.1 = q.1`) and reaches every column over a nontrivial ring. -/
theorem rightCellStep_matrixStdBasis_iff [Nontrivial R] (p q : Fin 2 × Fin 2) :
    RightCellStep (Matrix.stdBasis R (Fin 2) (Fin 2)) p q ↔ p.1 = q.1 := by
  have hbasis : ∀ w : Fin 2 × Fin 2,
      (Matrix.transposeAlgEquiv (Fin 2) R R (Matrix.stdBasis R (Fin 2) (Fin 2) w)).unop =
        Matrix.stdBasis R (Fin 2) (Fin 2) w.swap := by
    rintro ⟨i, j⟩
    simp [Matrix.stdBasis_eq_single, Matrix.transpose_single]
  have hdual := leftCellStep_iff_rightCellStep_of_antiInvolution
    (Matrix.stdBasis R (Fin 2) (Fin 2)) (Matrix.transposeAlgEquiv (Fin 2) R R) Prod.swap
    Prod.swap_swap hbasis p.swap q.swap
  rw [Prod.swap_swap, Prod.swap_swap] at hdual
  refine hdual.symm.trans ⟨fun h ↦ ?_, fun hrow ↦ leftCellStep_matrixStdBasis_of_snd_eq _ _ hrow⟩
  exact snd_eq_of_leftCellStep_matrixStdBasis p.swap q.swap h

/-- Exact characterization of `RightCellLe` on `Matrix (Fin 2) (Fin 2) R` over a nontrivial ring:
`RightCellLe` holds if and only if the row indices match (`p.1 = q.1`). -/
@[simp]
theorem rightCellLe_matrixStdBasis_iff [Nontrivial R] (p q : Fin 2 × Fin 2) :
    RightCellLe (Matrix.stdBasis R (Fin 2) (Fin 2)) p q ↔ p.1 = q.1 := by
  refine ⟨fun h ↦ ?_, fun hrow ↦ ((rightCellStep_matrixStdBasis_iff p q).mpr hrow).to_rightCellLe⟩
  rw [rightCellLe_def] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans ((rightCellStep_matrixStdBasis_iff _ _).mp hstep)

/-- Positive witness on a non-commutative algebra: every constant function on
`Matrix (Fin 2) (Fin 2) R` satisfies `IsLusztigAInvariant` over a nontrivial ring. -/
theorem isLusztigAInvariant_matrixStdBasis_const [Nontrivial R] (c : ℕ) :
    IsLusztigAInvariant (Matrix.stdBasis R (Fin 2) (Fin 2)) (fun _ ↦ c) := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun x y hle _ ↦ ?_, fun x y hle _ ↦ ?_⟩
  · have hcol : y.2 = x.2 := (leftCellLe_matrixStdBasis_iff y x).mp hle
    exact (leftCellEquiv_iff _ _ _).mpr ⟨(leftCellLe_matrixStdBasis_iff x y).mpr hcol.symm, hle⟩
  · have hrow : y.1 = x.1 := (rightCellLe_matrixStdBasis_iff y x).mp hle
    exact (rightCellEquiv_iff _ _ _).mpr ⟨(rightCellLe_matrixStdBasis_iff x y).mpr hrow.symm, hle⟩

variable (R) in
/-- Unital triangular basis on `Fin 2 → R` sending `0 ↦ (1, 1)` and `1 ↦ (0, 1)`. -/
noncomputable def unitalPiBasis : Module.Basis (Fin 2) R (Fin 2 → R) := (Pi.basisFun R (Fin 2)).map
    { toFun := fun f i ↦ if i = 0 then f 0 else f 0 + f 1
      invFun := fun g i ↦ if i = 0 then g 0 else g 1 - g 0
      map_add' := fun f g ↦ by
        ext i
        simp only [Pi.add_apply]
        split_ifs <;> abel
      map_smul' := fun r f ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [mul_add]
      left_inv := fun f ↦ by ext i; fin_cases i <;> simp
      right_inv := fun g ↦ by ext i; fin_cases i <;> simp }

/-- In `unitalPiBasis R`, index `1` is reached in one left step from index `0` over any nontrivial
ring (`Pi.single 1 1 * (1, 1) = (0, 1)`). -/
theorem leftCellStep_unitalPiBasis_one_zero [Nontrivial R] :
    LeftCellStep (unitalPiBasis R) 1 0 := by
  refine (leftCellStep_iff _ _ _).mpr ⟨Pi.single 1 1, ?_⟩
  have hmul : (Pi.single 1 1 : Fin 2 → R) * unitalPiBasis R 0 = unitalPiBasis R 1 := by
    ext i
    fin_cases i <;> simp [unitalPiBasis, Pi.basisFun_apply]
  rw [hmul, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

/-- In `unitalPiBasis R`, index `0` is not reachable from index `1` in `LeftCellLe`:
`unitalPiBasis R 1` spans an ideal not containing `unitalPiBasis R 0`. -/
theorem not_leftCellLe_unitalPiBasis_zero_one [Nontrivial R] :
    ¬ LeftCellLe (unitalPiBasis R) 0 1 := by
  intro hle
  have hle_sub : leftCellSubmodule (unitalPiBasis R) 1 ≤ R ∙ unitalPiBasis R 1 := by
    rw [leftCellSubmodule_def, Submodule.span_le]
    rintro _ ⟨y, hy1, rfl⟩
    have hmem : ∀ z : Fin 2, LeftCellLe (unitalPiBasis R) y z →
        unitalPiBasis R z ∈ R ∙ unitalPiBasis R 1 →
          unitalPiBasis R y ∈ R ∙ unitalPiBasis R 1 := by
      intro z hyz
      rw [leftCellLe_def] at hyz
      induction hyz with
      | refl => exact id
      | @tail u v _ hstep ih =>
        intro hv
        apply ih
        rcases Submodule.mem_span_singleton.mp hv with ⟨r, hr⟩
        rcases (leftCellStep_iff _ _ _).mp hstep with ⟨h, hne⟩
        have hexp : h * unitalPiBasis R v = (r * h 1) • unitalPiBasis R 1 := by
          rw [← hr]
          ext i
          fin_cases i <;> simp [unitalPiBasis, Pi.basisFun_apply, mul_comm, mul_left_comm]
        have huv1 : u = 1 := by
          by_contra hu1
          apply hne
          have hu0 : u = 0 := by omega
          subst hu0
          rw [hexp, map_smul, Module.Basis.repr_self]
          simp
        subst huv1
        exact Submodule.mem_span_singleton_self _
    exact hmem 1 hy1 (Submodule.mem_span_singleton_self _)
  have h0_mem := hle_sub (basis_mem_leftCellSubmodule hle)
  rcases Submodule.mem_span_singleton.mp h0_mem with ⟨r, hr⟩
  have h0 := congrFun hr 0
  simp [unitalPiBasis, Pi.basisFun_apply] at h0

/-- Non-tautology witness for `HasCellRigidity` (and `IsLusztigAInvariant`): on `(Fin 2 → R)` with
`unitalPiBasis R` over a nontrivial ring, the constant function `0` fails `HasCellRigidity` because
`1 ≤_L 0` whereas `¬ (0 ≤_L 1)`. -/
theorem not_hasCellRigidity_unitalPiBasis_const [Nontrivial R] (c : ℕ) :
    ¬ HasCellRigidity (unitalPiBasis R) (fun _ ↦ c) := by
  intro hrig
  have heq := hrig 0 1 leftCellStep_unitalPiBasis_one_zero.to_leftCellLe rfl
  exact not_leftCellLe_unitalPiBasis_zero_one ((leftCellEquiv_iff _ _ _).mp heq).1

/-- Non-tautology witness for `HasRightCellRigidity`: on `(Fin 2 → R)` with `unitalPiBasis R` over a
nontrivial ring, the constant function `c` fails `HasRightCellRigidity`. -/
theorem not_hasRightCellRigidity_unitalPiBasis_const [Nontrivial R] (c : ℕ) :
    ¬ HasRightCellRigidity (unitalPiBasis R) (fun _ ↦ c) := by
  intro hrig
  have hstep : RightCellStep (unitalPiBasis R) 1 0 := by
    rcases (leftCellStep_iff _ _ _).mp (leftCellStep_unitalPiBasis_one_zero (R := R)) with ⟨h, hne⟩
    exact (rightCellStep_iff _ _ _).mpr ⟨h, by simpa [mul_comm] using hne⟩
  have heq := hrig 0 1 hstep.to_rightCellLe rfl
  have hleft : LeftCellLe (unitalPiBasis R) 0 1 := by
    rw [leftCellLe_def]
    exact Relation.ReflTransGen.mono
      (fun _ _ hr ↦ by
        rcases (rightCellStep_iff _ _ _).mp hr with ⟨h, hne⟩
        exact (leftCellStep_iff _ _ _).mpr ⟨h, by simpa [mul_comm] using hne⟩)
      0 1 ((rightCellLe_def _ _ _).mp ((rightCellEquiv_iff _ _ _).mp heq).1)
  exact not_leftCellLe_unitalPiBasis_zero_one hleft

end ConcreteWitnesses
