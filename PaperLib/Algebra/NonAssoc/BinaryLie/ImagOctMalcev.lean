module

public import PaperLib.Algebra.NonAssoc.BinaryLie.SuperalgebraB2
public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import TauCeti.Algebra.CayleyDickson.Imaginary

import Mathlib.Tactic.LinearCombination

/-!
# Purely Even Binary Lie Superalgebras, Lie/Malcev Bridges, and `ImagOctMalcev`

Purely even superalgebra bridges for Lie algebras, Malcev algebras, and binary Lie algebras,
together with the seven-dimensional imaginary octonion cross-product Malcev algebra
`ImagOctMalcev R`:

1. **Purely even binary Lie superalgebras and Lie/Malcev bridges**: every binary Lie algebra `L`
   over `R` carries a canonical `IsBinaryLieSuperalgebra R (purelyEvenGrading R L)` instance; any
   superalgebra with `Subsingleton ↥(ℬ 1)` is canonically equivalent via
   `SuperAlgEquiv.ofSubsingletonOdd` to `purelyEvenGrading R B`; `CommutatorRing L` turns any
   `LieRing L` (and `LieAlgebra R L`) into a binary Lie algebra (and purely even Lie superalgebra);
   `MalcevBracketRing M` turns any `MalcevRing M` satisfying `SatisfiesSagle M` (in particular any
   torsion-free Malcev ring or any Malcev `R`-algebra with `2` invertible in `R`) into a binary Lie
   algebra; and `isSolvable_purelyEvenZero_iff` identifies solvability of
   `↥((purelyEvenGrading R L) 0)` with solvability of `L`.
2. **The imaginary octonion Malcev algebra (`ImagOctMalcev R`)**: built on the trace-zero
   submodule `TauCeti.CayleyDickson.imaginary R` equipped with `TauCeti.CayleyDickson.cross` over
   any commutative ring `R` with `2` invertible, deduced from `AltMalcev.satisfiesSagle` on
   `TauCeti.CayleyDickson ℍ[R]` and proved under standard Lean axioms to be:
   - a `MalcevRing`, `MalcevAlgebra R`, `IsBinaryLieAlgebra`, and purely even
     `IsBinaryLieSuperalgebra`;
   - `7`-dimensional over any field `K` with `2` invertible (`finrank_imagOctMalcev`);
   - perfect (`derivedSeries R (ImagOctMalcev R) n = ⊤`) and hence not solvable whenever `R` is
     nontrivial (`not_isSolvable_imagOctMalcev`);
   - a simple superalgebra over any field `K` with `2` invertible
     (`isSimpleSuperalgebra_imagOctMalcev`);
   - not a Lie superalgebra whenever `(3 : R) ≠ 0` (`not_isLieSuperalgebra_imagOctMalcev`).

## Main declarations

- `BinaryLie.instIsBinaryLieSuperalgebraPurelyEven`,
  `BinaryLie.instIsLieSuperalgebraPurelyEvenCommutatorRing`,
  `MalcevBracketRing.isBinaryLieAlgebra_of_satisfiesSagle`,
  `MalcevBracketRing.instIsBinaryLieAlgebraOfIsAddTorsionFree`,
  `MalcevBracketRing.isBinaryLieAlgebra_of_invertible_two`,
  `BinaryLie.SuperAlgEquiv.ofSubsingletonOdd`,
  `BinaryLie.purelyEvenZeroLinearEquiv`,
  `BinaryLie.isSolvable_purelyEvenZero_iff`
- `BinaryLie.ImagOctMalcev`, `BinaryLie.ImagOctMalcev.of`, `BinaryLie.ImagOctMalcev.toImag`,
  `BinaryLie.ImagOctMalcev.linearEquiv`, `BinaryLie.ImagOctMalcev.satisfiesSagle`,
  `BinaryLie.ImagOctMalcev.instMalcevRing`, `BinaryLie.ImagOctMalcev.instMalcevAlgebra`,
  `BinaryLie.ImagOctMalcev.instIsBinaryLieAlgebra`, `BinaryLie.ImagOctMalcev.unitVec`,
  `BinaryLie.ImagOctMalcev.mul_mul_self_left`
- `BinaryLie.finrank_imagOctMalcev`, `BinaryLie.derivedSeries_imagOctMalcev_eq_top`,
  `BinaryLie.not_isSolvable_imagOctMalcev`, `BinaryLie.isSimpleSuperalgebra_imagOctMalcev`,
  `BinaryLie.not_isLieSuperalgebra_imagOctMalcev`
-/

@[expose] public section

namespace BinaryLie

open Superalgebra
open scoped Quaternion

/-! ### 1. Purely even binary Lie superalgebras and ungraded algebra bridges -/

/-- Every binary Lie algebra `L` over a commutative ring `R` is a binary Lie superalgebra when
equipped with its purely even grading `purelyEvenGrading R L`. -/
instance instIsBinaryLieSuperalgebraPurelyEven (R L : Type*) [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    [IsBinaryLieAlgebra L] : IsBinaryLieSuperalgebra R (purelyEvenGrading R L) where
  mul_mem_grading := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact mem_purelyEvenGrading_zero R L (x * y)
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hy, mul_zero]; exact zero_mem _
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx, zero_mul]; exact zero_mem _
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx, zero_mul]; exact zero_mem _
  mul_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]; exact IsBinaryLieAlgebra.mul_skew x y
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hy, mul_zero, zero_mul, smul_zero, neg_zero]
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx, zero_mul, mul_zero, smul_zero, neg_zero]
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx, zero_mul, mul_zero, smul_zero, neg_zero]
  sbl_eq_zero := fun {i j k l x y z t} hx hy hz ht ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · rcases eq_zero_or_eq_one k with rfl | rfl
        · rcases eq_zero_or_eq_one l with rfl | rfl
          · exact IsBinaryLieAlgebra.sbl_eq_zero x y z t
          · rw [(mem_purelyEvenGrading_one_iff R L).mp ht]
            simp [sblExpr_apply]
        · rw [(mem_purelyEvenGrading_one_iff R L).mp hz]
          simp [sblExpr_apply]
      · rw [(mem_purelyEvenGrading_one_iff R L).mp hy]
        simp [sblExpr_apply]
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx]
      simp [sblExpr_apply]

namespace SuperAlgEquiv

/-- When the odd part `↥(ℬ 1)` of a `ZMod 2`-graded `R`-algebra `(B, ℬ)` is a subsingleton, the
identity map gives a canonical `SuperAlgEquiv R ℬ (purelyEvenGrading R B)`. -/
def ofSubsingletonOdd (R : Type*) {B : Type*} [CommRing R] [NonUnitalNonAssocRing B] [Module R B]
    (ℬ : ZMod 2 → Submodule R B) [DirectSum.Decomposition ℬ] [Subsingleton ↥(ℬ 1)] :
    SuperAlgEquiv R ℬ (purelyEvenGrading R B) where
  toLinearEquiv := LinearEquiv.refl R B
  map_mul' _ _ := rfl
  map_grading' i x := by
    have hp1 : proj ℬ 1 x = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨proj ℬ 1 x, proj_mem ℬ 1 x⟩ : ↥(ℬ 1)) 0)
    rcases eq_zero_or_eq_one i with rfl | rfl
    · refine ⟨fun _ ↦ mem_purelyEvenGrading_zero R B x, fun _ ↦ ?_⟩
      have hx := proj_zero_add_proj_one ℬ x
      rw [hp1, add_zero] at hx
      exact hx ▸ proj_mem ℬ 0 x
    · change x ∈ ℬ 1 ↔ x ∈ purelyEvenGrading R B 1
      rw [mem_purelyEvenGrading_one_iff]
      exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥(ℬ 1)) 0),
        fun hx ↦ hx ▸ zero_mem (ℬ 1)⟩

@[simp, grind =] theorem ofSubsingletonOdd_apply (R : Type*) {B : Type*} [CommRing R]
    [NonUnitalNonAssocRing B] [Module R B] (ℬ : ZMod 2 → Submodule R B)
    [DirectSum.Decomposition ℬ] [Subsingleton ↥(ℬ 1)] (x : B) :
    ofSubsingletonOdd R ℬ x = x := rfl

end SuperAlgEquiv

/-- Canonical `R`-linear equivalence identifying the even part `↥(purelyEvenGrading R L 0)` of a
purely even binary Lie superalgebra with `L`. -/
def purelyEvenZeroLinearEquiv (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    ↥(purelyEvenGrading R L 0) ≃ₗ[R] L where
  toFun x := x.1
  invFun y := ⟨y, mem_purelyEvenGrading_zero R L y⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[grind =] theorem purelyEvenZeroLinearEquiv_apply (R L : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] (x : ↥(purelyEvenGrading R L 0)) :
    purelyEvenZeroLinearEquiv R L x = x.1 := rfl

@[grind =] theorem purelyEvenZeroLinearEquiv_symm_apply (R L : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] (y : L) :
    ((purelyEvenZeroLinearEquiv R L).symm y : L) = y := rfl

/-- Over a commutative ring `R`, `↥(purelyEvenGrading R L 0)` is solvable if and only if `L` is
solvable. -/
theorem isSolvable_purelyEvenZero_iff (R L : Type*) [CommRing R] [NonUnitalNonAssocRing L]
    [Module R L] [IsScalarTower R L L] [SMulCommClass R L L] [IsBinaryLieAlgebra L] :
    IsSolvable R ↥(purelyEvenGrading R L 0) ↔ IsSolvable R L := by
  let e := purelyEvenZeroLinearEquiv R L
  let f : ↥(purelyEvenGrading R L 0) →ₗ[R] L := e.toLinearMap
  have hmap : ∀ n : ℕ,
      (derivedSeries R ↥(purelyEvenGrading R L 0) n).map f = derivedSeries R L n := fun n ↦ by
    induction n with
    | zero =>
      rw [derivedSeries_zero, derivedSeries_zero, eq_top_iff]
      intro y _
      exact ⟨e.symm y, trivial, rfl⟩
    | succ n ih =>
      rw [derivedSeries_succ, derivedSeries_succ]
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
        intro a ha b hb
        have ha' : f a ∈ derivedSeries R L n := by rw [← ih]; exact Submodule.mem_map_of_mem ha
        have hb' : f b ∈ derivedSeries R L n := by rw [← ih]; exact Submodule.mem_map_of_mem hb
        exact mul_mem_mulSubmodule ha' hb'
      · rw [mulSubmodule_le_iff]
        intro x hx y hy
        rw [← ih] at hx hy
        obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
        exact ⟨a * b, mul_mem_mulSubmodule ha hb, rfl⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← hmap n, hn, Submodule.map_bot]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [eq_bot_iff]
    intro a ha
    have h0 : f a ∈ derivedSeries R L n := by rw [← hmap n]; exact Submodule.mem_map_of_mem ha
    rw [hn, Submodule.mem_bot] at h0
    rw [Submodule.mem_bot]
    exact Subtype.ext h0

/-! ### 2. Sagle--commutator identity and Lie/Malcev bridges to binary Lie algebras -/

/-- Sagle's four-variable Malcev expression on a `NonUnitalNonAssocRing`. -/
private def sagleExpr {L : Type*} [NonUnitalNonAssocRing L] (x y z t : L) : L :=
  (x * z) * (y * t) - ((x * y) * z) * t - ((y * z) * t) * x -
    ((z * t) * x) * y - ((t * x) * y) * z

/-- On any skew-symmetric `NonUnitalNonAssocRing`, `sblExpr 0 0 0 0 x y z t` decomposes as the sum
`sagleExpr x y t z + sagleExpr y x z t`. -/
private theorem sblExpr_zero_eq_sagleExpr_add {L : Type*} [NonUnitalNonAssocRing L]
    (hskew : ∀ a b : L, a * b = -(b * a)) (x y z t : L) :
    sblExpr 0 0 0 0 x y z t = sagleExpr x y t z + sagleExpr y x z t := by
  simp only [sblExpr_apply, koszulSign_zero_left, one_smul, sagleExpr]
  have h1 : x * (y * (z * t)) = -(((t * z) * y) * x) := by
    rw [hskew z t, mul_neg, mul_neg, hskew y (t * z), mul_neg, neg_neg, hskew x ((t * z) * y)]
  have h2 : y * ((x * z) * t) = -(((x * z) * t) * y) := hskew y ((x * z) * t)
  have h3 : y * (x * (z * t)) = -(((t * z) * x) * y) := by
    rw [hskew z t, mul_neg, mul_neg, hskew x (t * z), mul_neg, neg_neg, hskew y ((t * z) * x)]
  have h4 : (y * (x * z)) * t = -(((x * z) * y) * t) := by rw [hskew y (x * z), neg_mul]
  have h5 : x * ((y * t) * z) = -(((y * t) * z) * x) := hskew x ((y * t) * z)
  have h6 : (x * (y * t)) * z = -(((y * t) * x) * z) := by rw [hskew x (y * t), neg_mul]
  have h7 : (y * z) * (x * t) = -((x * t) * (y * z)) := hskew (y * z) (x * t)
  have h8 : ((y * x) * z) * t = -(((x * y) * z) * t) := by rw [hskew y x, neg_mul, neg_mul]
  have h9 : ((z * x) * y) * t = -(((x * z) * y) * t) := by rw [hskew z x, neg_mul, neg_mul]
  have h10 : ((t * y) * x) * z = -(((y * t) * x) * z) := by rw [hskew t y, neg_mul, neg_mul]
  have h11 : ((z * t) * y) * x = -(((t * z) * y) * x) := by rw [hskew z t, neg_mul, neg_mul]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  abel

/-- Every Mathlib `LieAlgebra R L` (viewed as a `NonUnitalNonAssocRing` via `CommutatorRing L` with
its purely even grading) is a multiplicative Lie superalgebra. -/
instance instIsLieSuperalgebraPurelyEvenCommutatorRing (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsLieSuperalgebra R (purelyEvenGrading R (CommutatorRing L)) where
  mul_mem_grading := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact mem_purelyEvenGrading_zero R (CommutatorRing L) (x * y)
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hy, mul_zero]; exact zero_mem _
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hx, zero_mul]; exact zero_mem _
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hx, zero_mul]; exact zero_mem _
  mul_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]; exact (lie_skew (x : L) (y : L)).symm
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hy, mul_zero, zero_mul,
        smul_zero, neg_zero]
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hx, zero_mul, mul_zero,
        smul_zero, neg_zero]
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hx, zero_mul, mul_zero,
        smul_zero, neg_zero]
  mul_jacobi := fun {i j k x y z} hx hy hz ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · rcases eq_zero_or_eq_one k with rfl | rfl
        · simp only [koszulSign_zero_left, one_smul]
          exact LieRing.malcevJacobian_eq_zero (x : L) (y : L) (z : L)
        · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hz]; simp
      · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hy]; simp
    · rw [(mem_purelyEvenGrading_one_iff R (CommutatorRing L)).mp hx]; simp

private theorem sub_four_eq {α : Type*} [AddCommGroup α] (a b₁ b₂ b₃ b₄ : α) :
    a - b₁ - b₂ - b₃ - b₄ = a - (b₁ + b₂ + b₃ + b₄) := by abel

/-- Every `MalcevRing M` satisfying Sagle's four-variable identity `SatisfiesSagle M` is a binary
Lie algebra when viewed as a `NonUnitalNonAssocRing` via `MalcevBracketRing M`. -/
theorem _root_.MalcevBracketRing.isBinaryLieAlgebra_of_satisfiesSagle {M : Type*} [MalcevRing M]
    (hS : SatisfiesSagle M) : IsBinaryLieAlgebra (MalcevBracketRing M) := by
  have hskew : ∀ a b : MalcevBracketRing M, a * b = -(b * a) := fun a b ↦
    MalcevRing.lie_skew (MalcevBracketRing.toMalcev a) (MalcevBracketRing.toMalcev b)
  have hsagle : ∀ x y z t : MalcevBracketRing M, sagleExpr x y z t = 0 := fun x y z t ↦ by
    have h0 := hS x.toMalcev y.toMalcev z.toMalcev t.toMalcev
    rw [sagleDefect_apply] at h0
    change MalcevBracketRing.of (⁅⁅x.toMalcev, z.toMalcev⁆, ⁅y.toMalcev, t.toMalcev⁆⁆ -
      ⁅⁅⁅x.toMalcev, y.toMalcev⁆, z.toMalcev⁆, t.toMalcev⁆ -
      ⁅⁅⁅y.toMalcev, z.toMalcev⁆, t.toMalcev⁆, x.toMalcev⁆ -
      ⁅⁅⁅z.toMalcev, t.toMalcev⁆, x.toMalcev⁆, y.toMalcev⁆ -
      ⁅⁅⁅t.toMalcev, x.toMalcev⁆, y.toMalcev⁆, z.toMalcev⁆) = 0
    rw [sub_four_eq, h0, MalcevBracketRing.of_zero]
  exact
    { mul_skew := hskew
      sbl_eq_zero := fun x y z t ↦ by
        rw [sblExpr_zero_eq_sagleExpr_add hskew x y z t, hsagle, hsagle, add_zero] }

/-- Every additive-torsion-free `MalcevRing M` is a binary Lie algebra on `MalcevBracketRing M`. -/
instance _root_.MalcevBracketRing.instIsBinaryLieAlgebraOfIsAddTorsionFree (M : Type*)
    [MalcevRing M] [IsAddTorsionFree M] : IsBinaryLieAlgebra (MalcevBracketRing M) :=
  MalcevBracketRing.isBinaryLieAlgebra_of_satisfiesSagle
    MalcevRing.satisfiesSagle_of_isAddTorsionFree

/-- Every `MalcevAlgebra R M` over a commutative ring `R` with `2` invertible is a binary Lie
algebra on `MalcevBracketRing M`. -/
theorem _root_.MalcevBracketRing.isBinaryLieAlgebra_of_invertible_two (R : Type*) {M : Type*}
    [CommRing R] [Invertible (2 : R)] [MalcevRing M] [MalcevAlgebra R M] :
    IsBinaryLieAlgebra (MalcevBracketRing M) :=
  MalcevBracketRing.isBinaryLieAlgebra_of_satisfiesSagle
    (MalcevAlgebra.satisfiesSagle_of_invertible_two R)

private theorem commutator_sagle_eq_zero {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]
    (x y z t : A) :
    let c := fun a b : A ↦ a * b - b * a
    c (c x z) (c y t) - c (c (c x y) z) t - c (c (c y z) t) x -
      c (c (c z t) x) y - c (c (c t x) y) z = 0 := by
  dsimp only
  rw [sub_four_eq]
  have hs := congrArg AltMalcev.toRing
    (AltMalcev.satisfiesSagle (AltMalcev.of x) (AltMalcev.of y) (AltMalcev.of z) (AltMalcev.of t))
  rw [sagleDefect_apply, AltMalcev.toRing_sub, AltMalcev.toRing_add, AltMalcev.toRing_add,
    AltMalcev.toRing_add, AltMalcev.toRing_zero] at hs
  simp only [AltMalcev.lie_def, AltMalcev.toRing_of] at hs
  exact hs

/-! ### 3. The imaginary octonion Malcev algebra `ImagOctMalcev R` -/

/-- The seven-dimensional imaginary octonion Malcev algebra over a commutative ring `R` in which
`2` is invertible, carried by the trace-zero submodule `TauCeti.CayleyDickson.imaginary R` equipped
with the cross product `TauCeti.CayleyDickson.cross`. -/
@[nolint unusedArguments]
def ImagOctMalcev (R : Type*) [CommRing R] [Invertible (2 : R)] : Type _ :=
  ↥(TauCeti.CayleyDickson.imaginary R)

namespace ImagOctMalcev

section Module
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Wraps an element of `TauCeti.CayleyDickson.imaginary R` in `ImagOctMalcev R`. -/
def of (v : ↥(TauCeti.CayleyDickson.imaginary R)) : ImagOctMalcev R := v

/-- Extracts the underlying imaginary octonion in `TauCeti.CayleyDickson.imaginary R`. -/
def toImag (v : ImagOctMalcev R) : ↥(TauCeti.CayleyDickson.imaginary R) := v

@[simp, grind =] theorem toImag_of (v : ↥(TauCeti.CayleyDickson.imaginary R)) :
    toImag (of v) = v := rfl

@[simp, grind =] theorem of_toImag (v : ImagOctMalcev R) : of (toImag v) = v := rfl

@[ext] theorem ext {u v : ImagOctMalcev R} (h : u.toImag = v.toImag) : u = v := h

/-- Additive commutative group structure on `ImagOctMalcev R` inherited from imaginary octonions. -/
instance instAddCommGroup : AddCommGroup (ImagOctMalcev R) :=
  inferInstanceAs (AddCommGroup ↥(TauCeti.CayleyDickson.imaginary R))

/-- `R`-module structure on `ImagOctMalcev R` inherited from imaginary octonions. -/
instance instModule : Module R (ImagOctMalcev R) :=
  inferInstanceAs (Module R ↥(TauCeti.CayleyDickson.imaginary R))

/-- `FiniteDimensional` instance on `ImagOctMalcev K` over any field `K` with `2` invertible. -/
instance instFiniteDimensional {K : Type*} [Field K] [Invertible (2 : K)] :
    FiniteDimensional K (ImagOctMalcev K) :=
  inferInstanceAs (FiniteDimensional K ↥(TauCeti.CayleyDickson.imaginary K))

@[simp] theorem toImag_zero : toImag (0 : ImagOctMalcev R) = 0 := rfl

@[simp] theorem toImag_add (u v : ImagOctMalcev R) : toImag (u + v) = toImag u + toImag v := rfl

@[simp] theorem toImag_neg (u : ImagOctMalcev R) : toImag (-u) = -toImag u := rfl

@[simp] theorem toImag_sub (u v : ImagOctMalcev R) : toImag (u - v) = toImag u - toImag v := rfl

@[simp] theorem toImag_smul (c : R) (u : ImagOctMalcev R) : toImag (c • u) = c • toImag u := rfl

end Module

/-- Canonical `R`-linear equivalence identifying `ImagOctMalcev R` with
`TauCeti.CayleyDickson.imaginary R`. -/
def linearEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    ImagOctMalcev R ≃ₗ[R] ↥(TauCeti.CayleyDickson.imaginary R) where
  toFun := toImag
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquiv_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v : ImagOctMalcev R) :
    linearEquiv R v = v.toImag := rfl

@[simp, grind =] theorem linearEquiv_symm_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (v : ↥(TauCeti.CayleyDickson.imaginary R)) :
    (linearEquiv R).symm v = of v := rfl

/-- The seven standard imaginary octonion basis elements `i, j, k, ℓ, iℓ, jℓ, kℓ` in
`ImagOctMalcev R`. -/
def unitVec (R : Type*) [CommRing R] [Invertible (2 : R)] : Fin 7 → ImagOctMalcev R
  | ⟨0, _⟩ => of ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  | ⟨1, _⟩ => of ⟨⟨⟨0, 0, 1, 0⟩, 0⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  | ⟨2, _⟩ => of ⟨⟨⟨0, 0, 0, 1⟩, 0⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  | ⟨3, _⟩ => of ⟨⟨0, ⟨1, 0, 0, 0⟩⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  | ⟨4, _⟩ => of ⟨⟨0, ⟨0, 1, 0, 0⟩⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  | ⟨5, _⟩ => of ⟨⟨0, ⟨0, 0, 1, 0⟩⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  | ⟨6, _⟩ => of ⟨⟨0, ⟨0, 0, 0, 1⟩⟩, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩

section CrossProduct
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Non-unital non-associative ring structure on `ImagOctMalcev R` given by the octonion cross
product `TauCeti.CayleyDickson.cross`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (ImagOctMalcev R) :=
  { (inferInstance : AddCommGroup (ImagOctMalcev R)) with
    mul := fun u v ↦ of ⟨TauCeti.CayleyDickson.cross u.toImag.1 v.toImag.1,
      TauCeti.CayleyDickson.cross_mem_imaginary u.toImag.1 v.toImag.1⟩
    left_distrib := fun _ _ _ ↦ ext (Subtype.ext (map_add _ _ _))
    right_distrib := fun u v w ↦ ext (Subtype.ext (by
      change TauCeti.CayleyDickson.cross (u.toImag.1 + v.toImag.1) w.toImag.1 =
        TauCeti.CayleyDickson.cross u.toImag.1 w.toImag.1 +
          TauCeti.CayleyDickson.cross v.toImag.1 w.toImag.1
      rw [map_add, LinearMap.add_apply]))
    zero_mul := fun v ↦ ext (Subtype.ext (by
      change TauCeti.CayleyDickson.cross (0 : TauCeti.CayleyDickson ℍ[R]) v.toImag.1 = 0
      rw [map_zero, LinearMap.zero_apply]))
    mul_zero := fun u ↦ ext (Subtype.ext (by
      change TauCeti.CayleyDickson.cross u.toImag.1 (0 : TauCeti.CayleyDickson ℍ[R]) = 0
      rw [map_zero])) }

@[simp, grind =] theorem coe_toImag_mul (u v : ImagOctMalcev R) :
    ((u * v).toImag : TauCeti.CayleyDickson ℍ[R]) =
      TauCeti.CayleyDickson.cross u.toImag.1 v.toImag.1 := rfl

/-- Bracket `⁅u, v⁆ = u * v` on `ImagOctMalcev R` given by the octonion cross product. -/
instance instBracket : Bracket (ImagOctMalcev R) (ImagOctMalcev R) := ⟨(· * ·)⟩

/-- Evaluation of the bracket on `ImagOctMalcev R` as the cross-product multiplication. -/
@[grind =] theorem lie_def (u v : ImagOctMalcev R) : ⁅u, v⁆ = u * v := rfl

/-- Left `R`-scalar compatibility for the cross product on `ImagOctMalcev R`. -/
instance instIsScalarTower : IsScalarTower R (ImagOctMalcev R) (ImagOctMalcev R) :=
  ⟨fun c u v ↦ ext (Subtype.ext (by
    change TauCeti.CayleyDickson.cross (c • u.toImag.1) v.toImag.1 =
      c • TauCeti.CayleyDickson.cross u.toImag.1 v.toImag.1
    rw [map_smul, LinearMap.smul_apply]))⟩

/-- Right `R`-scalar compatibility for the cross product on `ImagOctMalcev R`. -/
instance instSMulCommClass : SMulCommClass R (ImagOctMalcev R) (ImagOctMalcev R) :=
  ⟨fun c u v ↦ ext (Subtype.ext (by
    change c • TauCeti.CayleyDickson.cross u.toImag.1 v.toImag.1 =
      TauCeti.CayleyDickson.cross u.toImag.1 (c • v.toImag.1)
    rw [map_smul]))⟩

private theorem mul_skew_imagOctMalcev (u v : ImagOctMalcev R) : u * v = -(v * u) :=
  ext <| Subtype.ext <| by
    rw [coe_toImag_mul, toImag_neg, Submodule.coe_neg, coe_toImag_mul,
      TauCeti.CayleyDickson.cross_swap v.toImag.1 u.toImag.1]

private theorem sagleExpr_eq_zero (x y z t : ImagOctMalcev R) : sagleExpr x y z t = 0 := by
  refine ext <| Subtype.ext ?_
  change ((sagleExpr x y z t).toImag : TauCeti.CayleyDickson ℍ[R]) = 0
  simp only [sagleExpr, toImag_sub, Submodule.coe_sub, coe_toImag_mul,
    TauCeti.CayleyDickson.cross_apply]
  set X := x.toImag.1
  set Y := y.toImag.1
  set Z := z.toImag.1
  set T := t.toImag.1
  have hc_smul_l : ∀ (r : R) (a b : TauCeti.CayleyDickson ℍ[R]),
      (r • a) * b - b * (r • a) = r • (a * b - b * a) := fun r a b ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have hc_smul_r : ∀ (r : R) (a b : TauCeti.CayleyDickson ℍ[R]),
      a * (r • b) - (r • b) * a = r • (a * b - b * a) := fun r a b ↦ by
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  simp only [hc_smul_l, hc_smul_r, smul_smul, ← smul_sub]
  have hcomm := commutator_sagle_eq_zero X Y Z T
  dsimp only at hcomm
  rw [show ⅟(2 : R) * (⅟(2 : R) * ⅟(2 : R)) = ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) from
    (mul_assoc _ _ _).symm, hcomm, smul_zero]

/-- `ImagOctMalcev R` is a binary Lie algebra over any commutative ring `R` with `2` invertible. -/
instance instIsBinaryLieAlgebra : IsBinaryLieAlgebra (ImagOctMalcev R) where
  mul_skew := mul_skew_imagOctMalcev
  sbl_eq_zero x y z t := by
    rw [sblExpr_zero_eq_sagleExpr_add mul_skew_imagOctMalcev x y z t,
      sagleExpr_eq_zero, sagleExpr_eq_zero, add_zero]

/-- The cross product of any imaginary octonion with itself vanishes. -/
@[simp] theorem mul_self (u : ImagOctMalcev R) : u * u = 0 :=
  BinaryLie.mul_self_eq_zero (R := R) u

/-- `ImagOctMalcev R` satisfies Sagle's four-variable Malcev identity over any commutative ring `R`
with `2` invertible. -/
theorem satisfiesSagle : SatisfiesSagle (ImagOctMalcev R) := fun x y z t ↦ by
  rw [sagleDefect_apply, lie_def, lie_def, lie_def, lie_def, lie_def, lie_def, lie_def, lie_def,
    lie_def, lie_def, lie_def, lie_def, lie_def, lie_def, lie_def, ← sub_four_eq]
  exact sagleExpr_eq_zero x y z t

/-- `ImagOctMalcev R` is a `MalcevRing` over any commutative ring `R` with `2` invertible. -/
instance instMalcevRing : MalcevRing (ImagOctMalcev R) :=
  MalcevRing.ofSagle add_mul mul_add mul_self satisfiesSagle

/-- `ImagOctMalcev R` is a `MalcevAlgebra R` over any commutative ring `R` with `2` invertible. -/
instance instMalcevAlgebra : MalcevAlgebra R (ImagOctMalcev R) where
  smul_lie r u v := smul_mul_assoc r u v
  lie_smul r u v := mul_smul_comm r u v

/-- Double cross-product identity on `ImagOctMalcev R`:
`u * (u * v) = g u v • u - g u u • v`. -/
theorem mul_mul_self_left (u v : ImagOctMalcev R) :
    u * (u * v) =
      TauCeti.CayleyDickson.imaginaryForm u.toImag.1 v.toImag.1 • u -
        TauCeti.CayleyDickson.imaginaryForm u.toImag.1 u.toImag.1 • v :=
  ext (Subtype.ext (TauCeti.CayleyDickson.cross_cross_eq_smul_sub_smul u.toImag.2 v.toImag.2))

@[simp] theorem imaginaryForm_unitVec_self (i : Fin 7) :
    TauCeti.CayleyDickson.imaginaryForm (unitVec R i).toImag.1 (unitVec R i).toImag.1 = 1 := by
  fin_cases i <;>
    simp [unitVec, TauCeti.CayleyDickson.imaginaryForm_apply, TauCeti.CayleyDickson.mul_fst]

theorem imaginaryForm_unitVec_of_ne {i j : Fin 7} (hij : i ≠ j) :
    TauCeti.CayleyDickson.imaginaryForm (unitVec R i).toImag.1 (unitVec R j).toImag.1 = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [unitVec, TauCeti.CayleyDickson.imaginaryForm_apply, TauCeti.CayleyDickson.mul_fst]

/-- Orthogonal expansion of every element of `ImagOctMalcev R` along the seven standard imaginary
units `unitVec R i`. -/
theorem sum_imaginaryForm_smul_unitVec (v : ImagOctMalcev R) :
    (∑ i : Fin 7,
      TauCeti.CayleyDickson.imaginaryForm (unitVec R i).toImag.1 v.toImag.1 • unitVec R i) =
      v := by
  have hre : v.toImag.1.fst.re = 0 := TauCeti.CayleyDickson.mem_imaginary_iff_re.mp v.toImag.2
  refine ext <| Subtype.ext ?_
  change (∑ i : Fin 7,
    TauCeti.CayleyDickson.imaginaryForm (unitVec R i).toImag.1 v.toImag.1 •
      (unitVec R i).toImag.1) = v.toImag.1
  rw [Fin.sum_univ_seven]
  apply TauCeti.CayleyDickson.ext <;> ext <;>
    simp [unitVec, TauCeti.CayleyDickson.imaginaryForm_apply, TauCeti.CayleyDickson.mul_fst, hre]

/-- Key Fano-table-free generation identity: for distinct standard imaginary units `i ≠ j`,
`unitVec R i * (unitVec R j * unitVec R i) = unitVec R j`. -/
theorem mul_mul_unitVec_of_ne {i j : Fin 7} (hij : i ≠ j) :
    unitVec R i * (unitVec R j * unitVec R i) = unitVec R j := by
  rw [IsBinaryLieAlgebra.mul_skew (unitVec R j) (unitVec R i), mul_neg, mul_mul_self_left,
    imaginaryForm_unitVec_of_ne hij, imaginaryForm_unitVec_self, zero_smul, one_smul, zero_sub,
    neg_neg]

end CrossProduct
end ImagOctMalcev

/-! ### 4. Dimension, perfectness, non-solvability, simplicity, and non-Lie-ness -/

/-- Over any field `K` in which `2` is invertible, `ImagOctMalcev K` has dimension `7`. -/
theorem finrank_imagOctMalcev (K : Type*) [Field K] [Invertible (2 : K)] :
    Module.finrank K (ImagOctMalcev K) = 7 := by
  rw [(ImagOctMalcev.linearEquiv K).finrank_eq, TauCeti.CayleyDickson.finrank_imaginary K]

/-- Over any commutative ring `R` with `2` invertible, every term of the derived series of
`ImagOctMalcev R` equals `⊤` (`ImagOctMalcev R` is perfect). -/
theorem derivedSeries_imagOctMalcev_eq_top (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    derivedSeries R (ImagOctMalcev R) n = ⊤ := by
  induction n with
  | zero => exact derivedSeries_zero R (ImagOctMalcev R)
  | succ n ih =>
    rw [derivedSeries_succ, ih, eq_top_iff]
    intro v _
    rw [← ImagOctMalcev.sum_imaginaryForm_smul_unitVec v]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hj : j + 1 ≠ j := by intro h; simp at h
    rw [← ImagOctMalcev.mul_mul_unitVec_of_ne (R := R) hj]
    exact mul_mem_mulSubmodule trivial trivial

/-- Over any nontrivial commutative ring `R` with `2` invertible, `ImagOctMalcev R` is not
solvable. -/
theorem not_isSolvable_imagOctMalcev (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] : ¬ IsSolvable R (ImagOctMalcev R) := by
  rintro ⟨n, hn⟩
  rw [derivedSeries_imagOctMalcev_eq_top R n] at hn
  have hu : ImagOctMalcev.unitVec R 0 ∈ (⊤ : Submodule R (ImagOctMalcev R)) := trivial
  rw [hn, Submodule.mem_bot] at hu
  have h1 := congrArg (fun v : ImagOctMalcev R ↦
    TauCeti.CayleyDickson.imaginaryForm (ImagOctMalcev.unitVec R 0).toImag.1 v.toImag.1) hu
  simp only [ImagOctMalcev.imaginaryForm_unitVec_self, ImagOctMalcev.toImag_zero,
    Submodule.coe_zero, map_zero] at h1
  exact one_ne_zero h1

/-- Over any field `K` in which `2` is invertible, `ImagOctMalcev K` (with its purely even grading)
is a simple binary Lie superalgebra. -/
theorem isSimpleSuperalgebra_imagOctMalcev (K : Type*) [Field K] [Invertible (2 : K)] :
    IsSimpleSuperalgebra K (purelyEvenGrading K (ImagOctMalcev K)) := by
  refine ⟨⟨ImagOctMalcev.unitVec K 1 * ImagOctMalcev.unitVec K 0, ImagOctMalcev.unitVec K 0, ?_⟩,
    fun I hI ↦ ?_⟩
  · intro h0
    rw [IsBinaryLieAlgebra.mul_skew _ (ImagOctMalcev.unitVec K 0),
      ImagOctMalcev.mul_mul_unitVec_of_ne (by decide : (0 : Fin 7) ≠ 1)] at h0
    have h1 := congrArg (fun v : ImagOctMalcev K ↦
      TauCeti.CayleyDickson.imaginaryForm (ImagOctMalcev.unitVec K 1).toImag.1 (-v).toImag.1) h0
    simp only [neg_neg, neg_zero, ImagOctMalcev.imaginaryForm_unitVec_self,
      ImagOctMalcev.toImag_zero, Submodule.coe_zero, map_zero] at h1
    exact one_ne_zero h1
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvI, hv0⟩ := (Submodule.ne_bot_iff I).mp hbot
      have hex_coeff : ∃ i : Fin 7,
          TauCeti.CayleyDickson.imaginaryForm
            (ImagOctMalcev.unitVec K i).toImag.1 v.toImag.1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv0
        rw [← ImagOctMalcev.sum_imaginaryForm_smul_unitVec v]
        simp [hall]
      obtain ⟨i, hci⟩ := hex_coeff
      set c := TauCeti.CayleyDickson.imaginaryForm (ImagOctMalcev.unitVec K i).toImag.1 v.toImag.1
      have hci_mem : c • ImagOctMalcev.unitVec K i ∈ I := by
        have hmul : ImagOctMalcev.unitVec K i * (ImagOctMalcev.unitVec K i * v) + v =
            c • ImagOctMalcev.unitVec K i := by
          rw [ImagOctMalcev.mul_mul_self_left, ImagOctMalcev.imaginaryForm_unitVec_self,
            one_smul, sub_add_cancel]
        rw [← hmul]
        exact I.add_mem (hI.2.1 _ _ (hI.2.1 _ _ hvI)) hvI
      have hui_mem : ImagOctMalcev.unitVec K i ∈ I := by
        simpa [inv_smul_smul₀ hci] using I.smul_mem c⁻¹ hci_mem
      have hall_units : ∀ j : Fin 7, ImagOctMalcev.unitVec K j ∈ I := fun j ↦ by
        by_cases hij : i = j
        · exact hij ▸ hui_mem
        · rw [← ImagOctMalcev.mul_mul_unitVec_of_ne hij]
          exact hI.2.1 _ _ (hI.2.1 _ _ hui_mem)
      rw [eq_top_iff]
      intro w _
      rw [← ImagOctMalcev.sum_imaginaryForm_smul_unitVec w]
      exact Submodule.sum_mem I fun j _ ↦ I.smul_mem _ (hall_units j)

/-- Over any commutative ring `R` with `2` invertible and `(3 : R) ≠ 0`, `ImagOctMalcev R` (viewed
as a purely even superalgebra) is not a Lie superalgebra. -/
theorem not_isLieSuperalgebra_imagOctMalcev (R : Type*) [CommRing R] [Invertible (2 : R)]
    (h3 : (3 : R) ≠ 0) : ¬ IsLieSuperalgebra R (purelyEvenGrading R (ImagOctMalcev R)) := by
  intro hLie
  let x : TauCeti.CayleyDickson ℍ[R] := ⟨⟨0, 1, 0, 0⟩, 0⟩
  let y : TauCeti.CayleyDickson ℍ[R] := ⟨⟨0, 0, 1, 0⟩, 0⟩
  let z : TauCeti.CayleyDickson ℍ[R] := ⟨0, ⟨1, 0, 0, 0⟩⟩
  let u : ImagOctMalcev R :=
    ImagOctMalcev.of ⟨x, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  let v : ImagOctMalcev R :=
    ImagOctMalcev.of ⟨y, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  let w : ImagOctMalcev R :=
    ImagOctMalcev.of ⟨z, TauCeti.CayleyDickson.mem_imaginary_iff_re.mpr rfl⟩
  have hjac := hLie.mul_jacobi (mem_purelyEvenGrading_zero R (ImagOctMalcev R) u)
    (mem_purelyEvenGrading_zero R (ImagOctMalcev R) v)
    (mem_purelyEvenGrading_zero R (ImagOctMalcev R) w)
  simp only [koszulSign_zero_left, one_smul] at hjac
  have hval := congrArg
    (fun p : ImagOctMalcev R ↦ (p.toImag : TauCeti.CayleyDickson ℍ[R]).snd.imK) hjac
  have h0 : ((0 : ImagOctMalcev R).toImag : TauCeti.CayleyDickson ℍ[R]).snd.imK = 0 := rfl
  simp only [ImagOctMalcev.toImag_add, Submodule.coe_add, ImagOctMalcev.coe_toImag_mul, h0] at hval
  change (TauCeti.CayleyDickson.cross (TauCeti.CayleyDickson.cross x y) z +
      TauCeti.CayleyDickson.cross (TauCeti.CayleyDickson.cross y z) x +
      TauCeti.CayleyDickson.cross (TauCeti.CayleyDickson.cross z x) y).snd.imK = 0 at hval
  have heval : (TauCeti.CayleyDickson.cross (TauCeti.CayleyDickson.cross x y) z +
      TauCeti.CayleyDickson.cross (TauCeti.CayleyDickson.cross y z) x +
      TauCeti.CayleyDickson.cross (TauCeti.CayleyDickson.cross z x) y).snd.imK =
      ⅟(2 : R) * (⅟(2 : R) * (1 + 1) - ⅟(2 : R) * (-1 - 1)) +
        ⅟(2 : R) * (⅟(2 : R) * (1 + 1) - ⅟(2 : R) * (-1 - 1)) +
        ⅟(2 : R) * (⅟(2 : R) * (1 + 1) - ⅟(2 : R) * (-1 - 1)) := by
    simp [TauCeti.CayleyDickson.cross_apply, x, y, z, TauCeti.CayleyDickson.mul_fst,
      TauCeti.CayleyDickson.mul_snd]
  rw [heval] at hval
  have htwo := mul_invOf_self (2 : R)
  have hfour : (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
    calc (4 : R) * (⅟(2 : R) * ⅟(2 : R))
        = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) := by ring
      _ = 1 * 1 := by rw [htwo]
      _ = 1 := mul_one 1
  have h30 : (3 : R) = 0 := by linear_combination hval - 3 * hfour
  exact h3 h30

end BinaryLie
