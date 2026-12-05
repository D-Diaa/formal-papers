module

public import PaperLib.Algebra.NonAssoc.Admissible.Akivis
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import Mathlib.Algebra.Lie.Abelian

/-!
# Separation Witnesses for Lie-Admissible, Pre-Lie, Alternative, and Jordan-Admissible Algebras

Concrete witnesses and non-vacuity results separating the classes of nonassociative algebras
introduced in `PaperLib.Algebra.NonAssoc.Admissible.Akivis` and
`PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible`:

- Every commutative nonassociative ring is Lie-admissible with abelian commutator bracket.
- The two-dimensional commutative algebra `CommLieAdmissibleWitness R` is Lie-admissible over any
  nontrivial commutative ring `R`, fails both left and right pre-Lie symmetry, and fails
  Jordan-admissibility whenever `(8 : R) ≠ 0`.
- Zorn's split octonion algebra `TauCeti.Octonion ℤ` is alternative, flexible, and
  Jordan-admissible, yet admits no `LieAdmissibleRing` structure extending its ring operations.
- `CommutatorAkivis (TauCeti.Octonion ℤ)` witnesses non-vacuity of Akivis rings with nonzero
  ternary associator, while an explicit tri-additive map on `Fin 3 → ℤ` witnesses non-tautology of
  the Teichmüller–Akivis identity.

## Main declarations

- `NonUnitalNonAssocCommRing.commutator_eq_zero`,
  `NonUnitalNonAssocCommRing.instLieAdmissibleRing`,
  `NonUnitalNonAssocCommRing.instLieAdmissibleAlgebra`,
  `NonUnitalNonAssocCommRing.isLieAbelian`: Lie-admissibility of commutative nonassociative rings.
- `CommLieAdmissibleWitness`, `CommLieAdmissibleWitness.exists_associator_ne_swap_left`,
  `CommLieAdmissibleWitness.exists_associator_ne_swap_right`,
  `CommLieAdmissibleWitness.not_isJordanAdmissible_of_eight_ne_zero`,
  `CommLieAdmissibleWitness.not_isJordanAdmissible_int`: two-dimensional witness separating
  Lie-admissible algebras from pre-Lie and Jordan-admissible algebras.
- `TauCeti.Octonion.exists_associator_lieAdmissible_ne`,
  `TauCeti.Octonion.not_exists_lieAdmissibleRing`, `akivis_nonvacuous_and_nontautological`:
  split octonion separation and positive/negative Akivis witnesses.
-/

@[expose] public section

universe u

/-! ### Separation of Lie-admissible, pre-Lie, alternative, and Jordan-admissible classes -/

namespace NonUnitalNonAssocCommRing

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]

/-- Every commutative nonassociative ring has identically zero commutator bracket. -/
theorem commutator_eq_zero (x y : A) : x * y - y * x = 0 := sub_eq_zero.mpr (mul_comm x y)

/-- Every commutative nonassociative ring is Lie-admissible with abelian commutator bracket.
Marked `abbrev` (following `Ring.instLieAdmissibleRing`) to avoid diamond synthesis paths. -/
abbrev instLieAdmissibleRing : LieAdmissibleRing A :=
  lieAdmissibleRingOfJacobian fun a b c ↦ by simp [commutator_eq_zero]

attribute [local instance] instLieAdmissibleRing in
/-- Every commutative nonassociative `R`-algebra is a `LieAdmissibleAlgebra R`. -/
abbrev instLieAdmissibleAlgebra [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    LieAdmissibleAlgebra R A where

attribute [local instance] instLieAdmissibleRing in
/-- The Lie ring induced by a commutative nonassociative ring is abelian (`IsLieAbelian`). -/
theorem isLieAbelian : IsLieAbelian A := ⟨fun x y ↦ commutator_eq_zero x y⟩

end NonUnitalNonAssocCommRing

/-- Two-dimensional commutative nonassociative `R`-algebra `R × R` with multiplication
`(a₁, a₂) * (b₁, b₂) = (a₁ * b₂ + a₂ * b₁, a₁ * b₁)`, separating `LieAdmissibleRing` from
`LeftPreLieRing`, `RightPreLieRing`, and `IsJordanAdmissible`. -/
@[ext]
structure CommLieAdmissibleWitness (R : Type u) where
  /-- First coordinate in `R`. -/
  fst : R
  /-- Second coordinate in `R`. -/
  snd : R

namespace CommLieAdmissibleWitness

section Ring

variable {S R : Type*}

/-- Zero element `⟨0, 0⟩` of `CommLieAdmissibleWitness R`. -/
instance instZero [Zero R] : Zero (CommLieAdmissibleWitness R) := ⟨⟨0, 0⟩⟩

/-- Default inhabited witness `0` on `CommLieAdmissibleWitness R`. -/
instance instInhabited [Zero R] : Inhabited (CommLieAdmissibleWitness R) := ⟨0⟩

/-- Coordinatewise addition on `CommLieAdmissibleWitness R`. -/
instance instAdd [Add R] : Add (CommLieAdmissibleWitness R) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Coordinatewise negation on `CommLieAdmissibleWitness R`. -/
instance instNeg [Neg R] : Neg (CommLieAdmissibleWitness R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Coordinatewise subtraction on `CommLieAdmissibleWitness R`. -/
instance instSub [Sub R] : Sub (CommLieAdmissibleWitness R) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Coordinatewise scalar action on `CommLieAdmissibleWitness R`. -/
instance instSMul [SMul S R] : SMul S (CommLieAdmissibleWitness R) :=
  ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

/-- Commutative bilinear product `⟨a₁, a₂⟩ * ⟨b₁, b₂⟩ = ⟨a₁ * b₂ + a₂ * b₁, a₁ * b₁⟩`. -/
instance instMul [Add R] [Mul R] : Mul (CommLieAdmissibleWitness R) :=
  ⟨fun x y ↦ ⟨x.fst * y.snd + x.snd * y.fst, x.fst * y.fst⟩⟩

/-- First coordinate of `0` in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem zero_fst [Zero R] : (0 : CommLieAdmissibleWitness R).fst = 0 := rfl

/-- Second coordinate of `0` in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem zero_snd [Zero R] : (0 : CommLieAdmissibleWitness R).snd = 0 := rfl

/-- First coordinate of a sum in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem add_fst [Add R] (x y : CommLieAdmissibleWitness R) :
    (x + y).fst = x.fst + y.fst := rfl

/-- Second coordinate of a sum in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem add_snd [Add R] (x y : CommLieAdmissibleWitness R) :
    (x + y).snd = x.snd + y.snd := rfl

/-- First coordinate of a negation in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem neg_fst [Neg R] (x : CommLieAdmissibleWitness R) : (-x).fst = -x.fst := rfl

/-- Second coordinate of a negation in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem neg_snd [Neg R] (x : CommLieAdmissibleWitness R) : (-x).snd = -x.snd := rfl

/-- First coordinate of a difference in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem sub_fst [Sub R] (x y : CommLieAdmissibleWitness R) :
    (x - y).fst = x.fst - y.fst := rfl

/-- Second coordinate of a difference in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem sub_snd [Sub R] (x y : CommLieAdmissibleWitness R) :
    (x - y).snd = x.snd - y.snd := rfl

/-- First coordinate of a scalar multiple in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem smul_fst [SMul S R] (s : S) (x : CommLieAdmissibleWitness R) :
    (s • x).fst = s • x.fst := rfl

/-- Second coordinate of a scalar multiple in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem smul_snd [SMul S R] (s : S) (x : CommLieAdmissibleWitness R) :
    (s • x).snd = s • x.snd := rfl

/-- First coordinate of a product in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem mul_fst [Add R] [Mul R] (x y : CommLieAdmissibleWitness R) :
    (x * y).fst = x.fst * y.snd + x.snd * y.fst := rfl

/-- Second coordinate of a product in `CommLieAdmissibleWitness R`. -/
@[simp, grind =] theorem mul_snd [Add R] [Mul R] (x y : CommLieAdmissibleWitness R) :
    (x * y).snd = x.fst * y.fst := rfl

/-- `Nontrivial` transfers from `R` to `CommLieAdmissibleWitness R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (CommLieAdmissibleWitness R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨a, a⟩, ⟨b, b⟩, fun h ↦ hab (congrArg fst h)⟩

/-- Coordinatewise `AddCommGroup` structure on `CommLieAdmissibleWitness R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (CommLieAdmissibleWitness R) :=
  Function.Injective.addCommGroup (fun x : CommLieAdmissibleWitness R ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `Module` structure on `CommLieAdmissibleWitness R`. -/
instance instModule [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (CommLieAdmissibleWitness R) :=
  Function.Injective.module S
    ⟨⟨fun x : CommLieAdmissibleWitness R ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- `NonUnitalNonAssocCommRing` structure on `CommLieAdmissibleWitness R`. -/
instance instNonUnitalNonAssocCommRing [CommRing R] :
    NonUnitalNonAssocCommRing (CommLieAdmissibleWitness R) where
  __ := (inferInstance : AddCommGroup (CommLieAdmissibleWitness R))
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring

/-- Left scalar tower compatibility on `CommLieAdmissibleWitness R`. -/
instance instIsScalarTower [CommRing R] :
    IsScalarTower R (CommLieAdmissibleWitness R) (CommLieAdmissibleWitness R) where
  smul_assoc r x y := by ext <;> simp <;> ring

/-- Right scalar commutativity on `CommLieAdmissibleWitness R`. -/
instance instSMulCommClass [CommRing R] :
    SMulCommClass R (CommLieAdmissibleWitness R) (CommLieAdmissibleWitness R) where
  smul_comm r x y := by ext <;> simp <;> ring

/-- `CommLieAdmissibleWitness R` is a `LieAdmissibleRing` by commutativity. -/
instance instLieAdmissibleRing [CommRing R] : LieAdmissibleRing (CommLieAdmissibleWitness R) :=
  NonUnitalNonAssocCommRing.instLieAdmissibleRing

/-- `CommLieAdmissibleWitness R` is a `LieAdmissibleAlgebra R`. -/
instance instLieAdmissibleAlgebra [CommRing R] :
    LieAdmissibleAlgebra R (CommLieAdmissibleWitness R) where

end Ring

open PaperLib (IsJordanAdmissible isJordanAdmissible_iff)

section Separation

variable {R : Type*} [CommRing R]

/-- Over any nontrivial commutative ring `R`, `CommLieAdmissibleWitness R` fails left pre-Lie
symmetry (`∃ x y z, associator x y z ≠ associator y x z`). -/
theorem exists_associator_ne_swap_left [Nontrivial R] :
    ∃ x y z : CommLieAdmissibleWitness R, associator x y z ≠ associator y x z := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, fun h ↦ ?_⟩
  have hsnd := congrArg snd h; simp [associator_apply] at hsnd

/-- Over any nontrivial commutative ring `R`, `CommLieAdmissibleWitness R` fails right pre-Lie
symmetry (`∃ x y z, associator x y z ≠ associator x z y`). -/
theorem exists_associator_ne_swap_right [Nontrivial R] :
    ∃ x y z : CommLieAdmissibleWitness R, associator x y z ≠ associator x z y := by
  refine ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hsnd := congrArg snd h; simp [associator_apply] at hsnd

/-- Whenever `(8 : R) ≠ 0`, `CommLieAdmissibleWitness R` is not Jordan-admissible. -/
theorem not_isJordanAdmissible_of_eight_ne_zero (h8 : (8 : R) ≠ 0) :
    ¬ IsJordanAdmissible (CommLieAdmissibleWitness R) := by
  rw [isJordanAdmissible_iff]; intro h
  let x : CommLieAdmissibleWitness R := ⟨1, 1⟩
  let y : CommLieAdmissibleWitness R := ⟨0, 1⟩
  have hfst := congrArg fst (h x y)
  have hlhs : ((x * y + y * x) * (x * x) + (x * x) * (x * y + y * x)).fst = (4 : R) := by
    simp only [x, y, mul_fst, mul_snd, add_fst, add_snd]; ring
  have hrhs : (x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x).fst =
      (8 : R) := by
    simp only [x, y, mul_fst, mul_snd, add_fst, add_snd]; ring
  rw [hlhs, hrhs] at hfst
  apply h8
  calc (8 : R) = 2 * (8 - 4) := by ring
    _ = 0 := by rw [← hfst, sub_self, mul_zero]

/-- Over `ℤ`, `CommLieAdmissibleWitness ℤ` is Lie-admissible yet not Jordan-admissible. -/
theorem not_isJordanAdmissible_int : ¬ IsJordanAdmissible (CommLieAdmissibleWitness ℤ) :=
  not_isJordanAdmissible_of_eight_ne_zero (by decide)

end Separation

end CommLieAdmissibleWitness

section OctonionAndAkivisWitnesses

open PaperLib (IsJordanAdmissible)

private lemma octonion_basis_associator_v1 :
    (associator (⟨0, 0, ![1, 0, 0], 0⟩ : TauCeti.Octonion ℤ)
      ⟨0, 0, 0, ![1, 0, 0]⟩ ⟨0, 0, ![0, 1, 0], 0⟩).v 1 = 1 := by
  simp only [associator_apply, TauCeti.Octonion.sub_v, TauCeti.Octonion.mul_v,
    TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_w, mul_zero,
    Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty,
    mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero, LinearMap.zero_apply, map_zero,
    sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Over `ℤ`, Zorn's split octonion algebra `TauCeti.Octonion ℤ` is alternative, flexible, and
Jordan-admissible, yet fails the six-term Lie-admissible associator identity. -/
theorem TauCeti.Octonion.exists_associator_lieAdmissible_ne :
    IsAlternative (TauCeti.Octonion ℤ) ∧ IsFlexible (TauCeti.Octonion ℤ) ∧
      IsJordanAdmissible (TauCeti.Octonion ℤ) ∧
      ∃ x y z : TauCeti.Octonion ℤ,
        associator x y z + associator y z x + associator z x y ≠
          associator y x z + associator x z y + associator z y x := by
  let x : TauCeti.Octonion ℤ := ⟨0, 0, ![1, 0, 0], 0⟩
  let y : TauCeti.Octonion ℤ := ⟨0, 0, 0, ![1, 0, 0]⟩
  let z : TauCeti.Octonion ℤ := ⟨0, 0, ![0, 1, 0], 0⟩
  refine ⟨inferInstance, inferInstance, inferInstance, x, y, z, fun h ↦ ?_⟩
  have hassoc : associator x y z + associator y z x + associator z x y -
      (associator y x z + associator x z y + associator z y x) = (6 : ℤ) • associator x y z := by
    rw [associator_cycle_left x y z, associator_cycle_right x y z, associator_swap_left x y z,
      associator_swap_right x y z, associator_swap_outer x y z]; module
  have hzero : (6 : ℤ) • associator x y z = 0 := by rw [← hassoc, h, sub_self]
  have hv1 := congrArg (fun w : TauCeti.Octonion ℤ ↦ w.v 1) hzero
  simp only [TauCeti.Octonion.smul_v, TauCeti.Octonion.zero_v, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, x, y, z, octonion_basis_associator_v1] at hv1
  omega

/-- Consequently, `TauCeti.Octonion ℤ` admits no `LieAdmissibleRing` instance extending its
nonassociative ring structure. -/
theorem TauCeti.Octonion.not_exists_lieAdmissibleRing :
    ¬ ∃ inst : LieAdmissibleRing (TauCeti.Octonion ℤ),
      inst.toNonUnitalNonAssocRing =
        TauCeti.Octonion.instNonAssocRing.toNonUnitalNonAssocRing := by
  rw [nonempty_lieAdmissibleRing_iff]
  push Not
  exact TauCeti.Octonion.exists_associator_lieAdmissible_ne.2.2.2

/-- Non-vacuity and non-tautology witness for Akivis rings: `CommutatorAkivis (TauCeti.Octonion ℤ)`
is a nontrivial Akivis ring with nonzero ternary associator (`∃ x y z, akivisAssoc x y z ≠ 0`),
while on the nontrivial abelian group `Fin 3 → ℤ` with zero bracket `⁅x, y⁆ = 0`, the tri-additive
map `t x y z = ![x 0 * y 1 * z 2, 0, 0]` violates the Teichmüller–Akivis identity. -/
theorem akivis_nonvacuous_and_nontautological :
    (∃ x y z : CommutatorAkivis (TauCeti.Octonion ℤ), akivisAssoc x y z ≠ 0) ∧
      ∃ (t : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ)),
        (∀ x₁ x₂ y z, t (x₁ + x₂) y z = t x₁ y z + t x₂ y z) ∧
        (∀ x y₁ y₂ z, t x (y₁ + y₂) z = t x y₁ z + t x y₂ z) ∧
        (∀ x y z₁ z₂, t x y (z₁ + z₂) = t x y z₁ + t x y z₂) ∧
        ∃ x y z : Fin 3 → ℤ,
          0 ≠ t x y z + t y z x + t z x y - t y x z - t x z y - t z y x := by
  refine ⟨⟨CommutatorAkivis.toCommAkivis ⟨0, 0, ![1, 0, 0], 0⟩,
    CommutatorAkivis.toCommAkivis ⟨0, 0, 0, ![1, 0, 0]⟩,
    CommutatorAkivis.toCommAkivis ⟨0, 0, ![0, 1, 0], 0⟩, fun h ↦ ?_⟩,
    fun x y z ↦ ![x 0 * y 1 * z 2, 0, 0], ?_, ?_, ?_, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    fun h ↦ ?_⟩
  · have hv1 := congrArg (fun w : TauCeti.Octonion ℤ ↦ w.v 1)
      (congrArg CommutatorAkivis.ofCommAkivis h)
    simp only [CommutatorAkivis.ofCommAkivis_akivisAssoc,
      CommutatorAkivis.ofCommAkivis_toCommAkivis, CommutatorAkivis.ofCommAkivis_zero,
      TauCeti.Octonion.zero_v, Pi.zero_apply, octonion_basis_associator_v1] at hv1
    omega
  · intro x₁ x₂ y z; ext i; fin_cases i
    · simp [add_mul]
    · simp
    · simp
  · intro x y₁ y₂ z; ext i; fin_cases i
    · simp [mul_add, add_mul]
    · simp
    · simp
  · intro x y z₁ z₂; ext i; fin_cases i
    · simp [mul_add]
    · simp
    · simp
  · have h0 := congrFun h 0; simp at h0

end OctonionAndAkivisWitnesses

end
