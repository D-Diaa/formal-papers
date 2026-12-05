module

public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor

/-!
# Malcev–Poisson–Jordan Algebras: Foundations, Ideals, and Concrete Realizations

Foundational definitions, operator identities, subalgebra and ideal lattices, centers, simplicity,
and concrete realizations for Malcev–Poisson–Jordan (MPJ) algebras over commutative rings:

1. **Bilinear Malcev, Leibniz, and MPJ brackets (`PaperLib.LinearMap` namespace)**: diamond-free
   bilinear MPJ brackets `B : P →ₗ[R] P →ₗ[R] P` (`PaperLib.LinearMap.IsMalcevPoissonJordan`),
   Sagle's four-variable identity `PaperLib.LinearMap.IsMalcevBracket.sagle_eq_zero` via
   `PaperLib.LinearMap.OfMalcevBracket`, and bridges from `LieAlgebra`
   (`PaperLib.LinearMap.lieBracket`) and `MalcevAlgebra` (`PaperLib.LinearMap.malcevBilinBracket`).
2. **Subalgebras, ideals, center, and simplicity (`PaperLib.MalcevPoissonJordan` namespace)**:
   bundled `MPJSubalgebra` and `MPJIdeal` lattices, `MPJSubalgebra.IsAbelian`, `restrictBracket`,
   `center`, and `IsSimple` / `IsMalcevSimple`.
3. **Canonical constructions and witnesses (`PaperLib.MalcevPoissonJordan` namespace)**: `ZeroMul`
   (`zeroMulBracket`), `zeroBracket`, `MPJProd` (`prodBracket`), `octonionSpinBracket`, and
   `not_isMalcevPoissonJordan_nonMalcevWitness`.

## Main declarations
- `PaperLib.LinearMap.malcevJacobian`, `PaperLib.LinearMap.IsMalcevBracket`,
  `PaperLib.LinearMap.OfMalcevBracket`, `PaperLib.LinearMap.IsMalcevBracket.sagle_eq_zero`,
  `PaperLib.LinearMap.lieBracket`, `PaperLib.LinearMap.malcevBilinBracket`,
  `PaperLib.LinearMap.IsLeibnizBracket`, `PaperLib.LinearMap.IsMalcevPoissonJordan`
- `PaperLib.MalcevPoissonJordan.MPJSubalgebra`,
  `PaperLib.MalcevPoissonJordan.MPJSubalgebra.IsAbelian`,
  `PaperLib.MalcevPoissonJordan.MPJSubalgebra.restrictBracket`,
  `PaperLib.MalcevPoissonJordan.MPJIdeal`, `PaperLib.MalcevPoissonJordan.center`,
  `PaperLib.MalcevPoissonJordan.IsSimple`, `PaperLib.MalcevPoissonJordan.IsMalcevSimple`
- `PaperLib.MalcevPoissonJordan.ZeroMul`, `PaperLib.MalcevPoissonJordan.zeroMulBracket`,
  `PaperLib.MalcevPoissonJordan.zeroBracket`, `PaperLib.MalcevPoissonJordan.MPJProd`,
  `PaperLib.MalcevPoissonJordan.prodBracket`, `PaperLib.MalcevPoissonJordan.octonionSpinBracket`,
  `PaperLib.MalcevPoissonJordan.not_isMalcevPoissonJordan_nonMalcevWitness`
-/

public section

namespace PaperLib

/-! ### 1. Bilinear Malcev, Leibniz, and Malcev–Poisson–Jordan brackets -/

namespace LinearMap
section MalcevBracket
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section Jacobian
variable (B : M →ₗ[R] M →ₗ[R] M)
/-- The Jacobian `J_B(x, y, z) = B (B x y) z + B (B y z) x + B (B z x) y` of `B`. -/
@[expose] def malcevJacobian (x y z : M) : M := B (B x y) z + B (B y z) x + B (B z x) y

theorem malcevJacobian_def :
    malcevJacobian B = fun x y z ↦ B (B x y) z + B (B y z) x + B (B z x) y := rfl

theorem malcevJacobian_apply (x y z : M) :
    malcevJacobian B x y z = B (B x y) z + B (B y z) x + B (B z x) y := rfl

/-- Cyclic invariance `J_B(y, z, x) = J_B(x, y, z)` of `PaperLib.LinearMap.malcevJacobian`. -/
theorem malcevJacobian_cycle (x y z : M) :
    malcevJacobian B y z x = malcevJacobian B x y z := by
  simp only [malcevJacobian_apply]; abel

/-- Two-step cyclic invariance `J_B(z, x, y) = J_B(x, y, z)` of
`PaperLib.LinearMap.malcevJacobian`. -/
theorem malcevJacobian_cycle_right (x y z : M) :
    malcevJacobian B z x y = malcevJacobian B x y z := (malcevJacobian_cycle B z x y).symm

/-- Additivity of `PaperLib.LinearMap.malcevJacobian` in its first argument. -/
theorem malcevJacobian_add_left (x₁ x₂ y z : M) :
    malcevJacobian B (x₁ + x₂) y z = malcevJacobian B x₁ y z + malcevJacobian B x₂ y z := by
  simp only [malcevJacobian_apply, map_add, _root_.LinearMap.add_apply]; abel

/-- Additivity of `PaperLib.LinearMap.malcevJacobian` in its second argument. -/
theorem malcevJacobian_add_middle (x y₁ y₂ z : M) :
    malcevJacobian B x (y₁ + y₂) z = malcevJacobian B x y₁ z + malcevJacobian B x y₂ z := by
  simp only [malcevJacobian_apply, map_add, _root_.LinearMap.add_apply]; abel

/-- Additivity of `PaperLib.LinearMap.malcevJacobian` in its third argument. -/
theorem malcevJacobian_add_right (x y z₁ z₂ : M) :
    malcevJacobian B x y (z₁ + z₂) = malcevJacobian B x y z₁ + malcevJacobian B x y z₂ := by
  simp only [malcevJacobian_apply, map_add, _root_.LinearMap.add_apply]; abel

@[simp, grind =] theorem malcevJacobian_smul_left (r : R) (x y z : M) :
    malcevJacobian B (r • x) y z = r • malcevJacobian B x y z := by
  simp only [malcevJacobian_apply, map_smul, _root_.LinearMap.smul_apply, smul_add]

@[simp, grind =] theorem malcevJacobian_smul_middle (r : R) (x y z : M) :
    malcevJacobian B x (r • y) z = r • malcevJacobian B x y z := by
  simp only [malcevJacobian_apply, map_smul, _root_.LinearMap.smul_apply, smul_add]

@[simp, grind =] theorem malcevJacobian_smul_right (r : R) (x y z : M) :
    malcevJacobian B x y (r • z) = r • malcevJacobian B x y z := by
  simp only [malcevJacobian_apply, map_smul, _root_.LinearMap.smul_apply, smul_add]

@[simp, grind =] theorem malcevJacobian_neg_left (x y z : M) :
    malcevJacobian B (-x) y z = -malcevJacobian B x y z := by
  simp only [malcevJacobian_apply, map_neg, _root_.LinearMap.neg_apply]; abel

@[simp, grind =] theorem malcevJacobian_neg_middle (x y z : M) :
    malcevJacobian B x (-y) z = -malcevJacobian B x y z := by
  simp only [malcevJacobian_apply, map_neg, _root_.LinearMap.neg_apply]; abel

@[simp, grind =] theorem malcevJacobian_neg_right (x y z : M) :
    malcevJacobian B x y (-z) = -malcevJacobian B x y z := by
  simp only [malcevJacobian_apply, map_neg, _root_.LinearMap.neg_apply]; abel

@[simp, grind =] theorem malcevJacobian_zero_left (y z : M) : malcevJacobian B 0 y z = 0 := by
  simp [malcevJacobian_apply]

@[simp, grind =] theorem malcevJacobian_zero_middle (x z : M) : malcevJacobian B x 0 z = 0 := by
  simp [malcevJacobian_apply]

@[simp, grind =] theorem malcevJacobian_zero_right (x y : M) : malcevJacobian B x y 0 = 0 := by
  simp [malcevJacobian_apply]
end Jacobian

@[simp, grind =] theorem malcevJacobian_zero_bracket (x y z : M) :
    malcevJacobian (0 : M →ₗ[R] M →ₗ[R] M) x y z = 0 := by simp [malcevJacobian_apply]

/-- An `R`-bilinear map `B : M →ₗ[R] M →ₗ[R] M` is a *Malcev bracket* if `B x x = 0` and
`malcevJacobian B x y (B x z) = B (malcevJacobian B x y z) x` for all `x, y, z : M`. -/
@[expose] def IsMalcevBracket (B : M →ₗ[R] M →ₗ[R] M) : Prop :=
  (∀ x : M, B x x = 0) ∧ ∀ x y z : M, malcevJacobian B x y (B x z) = B (malcevJacobian B x y z) x

theorem isMalcevBracket_def (B : M →ₗ[R] M →ₗ[R] M) :
    IsMalcevBracket B = ((∀ x : M, B x x = 0) ∧
      ∀ x y z : M, malcevJacobian B x y (B x z) = B (malcevJacobian B x y z) x) := rfl

section IsMalcevBracketAPI
variable {B : M →ₗ[R] M →ₗ[R] M}
@[grind =] theorem isMalcevBracket_iff :
    IsMalcevBracket B ↔ (∀ x : M, B x x = 0) ∧
      ∀ x y z : M, malcevJacobian B x y (B x z) = B (malcevJacobian B x y z) x := Iff.rfl

theorem IsMalcevBracket.apply_self (hB : IsMalcevBracket B) (x : M) : B x x = 0 := hB.1 x

theorem IsMalcevBracket.malcev_jacobi (hB : IsMalcevBracket B) (x y z : M) :
    malcevJacobian B x y (B x z) = B (malcevJacobian B x y z) x := hB.2 x y z

/-- Characteristic-free skew-symmetry `B x y = -B y x` of a bilinear Malcev bracket. -/
theorem IsMalcevBracket.skew (hB : IsMalcevBracket B) (x y : M) : B x y = -B y x := by
  have h := hB.apply_self (x + y)
  simp only [map_add, _root_.LinearMap.add_apply, hB.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Polarized diagonal vanishing `B x y + B y x = 0` of a bilinear Malcev bracket. -/
theorem IsMalcevBracket.add_swap (hB : IsMalcevBracket B) (x y : M) : B x y + B y x = 0 := by
  rw [hB.skew x y, neg_add_cancel]

/-- Subtraction form `J_B(x, y, z) = B (B x y) z - B (B x z) y - B x (B y z)` of the Jacobian. -/
theorem IsMalcevBracket.malcevJacobian_eq_sub (hB : IsMalcevBracket B) (x y z : M) :
    malcevJacobian B x y z = B (B x y) z - B (B x z) y - B x (B y z) := by
  rw [malcevJacobian_apply, hB.skew (B y z) x, hB.skew z x, map_neg, _root_.LinearMap.neg_apply]
  abel

/-- Swapping the first two arguments of `malcevJacobian` negates it for any Malcev bracket. -/
theorem IsMalcevBracket.malcevJacobian_swap_left (hB : IsMalcevBracket B) (x y z : M) :
    malcevJacobian B y x z = -malcevJacobian B x y z := by
  rw [malcevJacobian_apply, malcevJacobian_apply, hB.skew y x, hB.skew x z, hB.skew z y]
  simp only [map_neg, _root_.LinearMap.neg_apply]; abel

/-- Swapping the last two arguments of `malcevJacobian` negates it for any Malcev bracket. -/
theorem IsMalcevBracket.malcevJacobian_swap_right (hB : IsMalcevBracket B) (x y z : M) :
    malcevJacobian B x z y = -malcevJacobian B x y z :=
  (malcevJacobian_cycle B x z y).symm.trans <|
    (hB.malcevJacobian_swap_left y z x).trans (congrArg Neg.neg (malcevJacobian_cycle B x y z))

/-- Swapping the outer arguments of `malcevJacobian` negates it for any Malcev bracket. -/
theorem IsMalcevBracket.malcevJacobian_swap_outer (hB : IsMalcevBracket B) (x y z : M) :
    malcevJacobian B z y x = -malcevJacobian B x y z :=
  (malcevJacobian_cycle_right B y x z).trans (hB.malcevJacobian_swap_left x y z)

/-- Characteristic-free alternating law `J_B(x, x, y) = 0` for any bilinear Malcev bracket. -/
theorem IsMalcevBracket.malcevJacobian_self_left (hB : IsMalcevBracket B) (x y : M) :
    malcevJacobian B x x y = 0 := by
  rw [malcevJacobian_apply, hB.apply_self, map_zero, _root_.LinearMap.zero_apply, zero_add,
    hB.skew y x, map_neg, _root_.LinearMap.neg_apply, add_neg_cancel]

/-- Characteristic-free alternating law `J_B(x, y, x) = 0` for any bilinear Malcev bracket. -/
theorem IsMalcevBracket.malcevJacobian_self_outer (hB : IsMalcevBracket B) (x y : M) :
    malcevJacobian B x y x = 0 := by
  rw [malcevJacobian_cycle B x x y, hB.malcevJacobian_self_left]

/-- Characteristic-free alternating law `J_B(y, x, x) = 0` for any bilinear Malcev bracket. -/
theorem IsMalcevBracket.malcevJacobian_self_right (hB : IsMalcevBracket B) (y x : M) :
    malcevJacobian B y x x = 0 := by
  rw [malcevJacobian_cycle_right B, hB.malcevJacobian_self_left]
end IsMalcevBracketAPI

/-- The zero `R`-bilinear map is a Malcev bracket. -/
theorem isMalcevBracket_zero : IsMalcevBracket (0 : M →ₗ[R] M →ₗ[R] M) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩
end MalcevBracket

section OfMalcevBracket
/-- Type wrapper equipping an `R`-module `M` with `B : M →ₗ[R] M →ₗ[R] M` as its `Bracket`
operation, inducing `MalcevRing` and `MalcevAlgebra R` whenever `[Fact (IsMalcevBracket B)]`. -/
@[ext] structure OfMalcevBracket {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) where
  /-- Underlying vector in `M`. -/
  val : M

namespace OfMalcevBracket
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : M →ₗ[R] M →ₗ[R] M}
/-- Wraps an element of `M` into `OfMalcevBracket B`. -/
@[expose] def of (B : M →ₗ[R] M →ₗ[R] M) (x : M) : OfMalcevBracket B := ⟨x⟩

@[simp, grind =] theorem val_of (x : M) : (of B x).val = x := rfl

@[simp] theorem of_val (x : OfMalcevBracket B) : of B x.val = x := rfl

/-- Zero element of `OfMalcevBracket B`. -/
instance instZero : Zero (OfMalcevBracket B) := ⟨⟨0⟩⟩

/-- Default inhabited witness `0` on `OfMalcevBracket B`. -/
instance instInhabited : Inhabited (OfMalcevBracket B) := ⟨0⟩

/-- Addition on `OfMalcevBracket B`. -/
instance instAdd : Add (OfMalcevBracket B) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `OfMalcevBracket B`. -/
instance instNeg : Neg (OfMalcevBracket B) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `OfMalcevBracket B`. -/
instance instSub : Sub (OfMalcevBracket B) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar action on `OfMalcevBracket B`. -/
instance instSMul {S : Type*} [SMul S M] : SMul S (OfMalcevBracket B) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Binary bracket `⁅x, y⁆ = ⟨B x.val y.val⟩` on `OfMalcevBracket B`. -/
instance instBracket : Bracket (OfMalcevBracket B) (OfMalcevBracket B) :=
  ⟨fun x y ↦ ⟨B x.val y.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : OfMalcevBracket B).val = 0 := rfl

@[simp, grind =] theorem add_val (x y : OfMalcevBracket B) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val (x : OfMalcevBracket B) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val (x y : OfMalcevBracket B) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S M] (s : S) (x : OfMalcevBracket B) :
    (s • x).val = s • x.val := rfl

@[simp, grind =] theorem lie_val (x y : OfMalcevBracket B) : ⁅x, y⁆.val = B x.val y.val := rfl

/-- Underlying `AddCommGroup` structure on `OfMalcevBracket B`. -/
instance instAddCommGroup : AddCommGroup (OfMalcevBracket B) :=
  Function.Injective.addCommGroup val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Underlying `Module R` structure on `OfMalcevBracket B`. -/
instance instModule : Module R (OfMalcevBracket B) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h) fun _ _ ↦ rfl

@[simp, grind =] theorem malcevJacobian_val (x y z : OfMalcevBracket B) :
    (_root_.malcevJacobian x y z).val = malcevJacobian B x.val y.val z.val := rfl

@[simp, grind =] theorem sagleDefect_val (x y z t : OfMalcevBracket B) :
    (sagleDefect x y z t).val = B (B x.val z.val) (B y.val t.val) -
      (B (B (B x.val y.val) z.val) t.val + B (B (B y.val z.val) t.val) x.val +
        B (B (B z.val t.val) x.val) y.val + B (B (B t.val x.val) y.val) z.val) := rfl

/-- When `IsMalcevBracket B` holds, `OfMalcevBracket B` is a `MalcevRing`. -/
instance instMalcevRing [Fact (IsMalcevBracket B)] :
    MalcevRing (OfMalcevBracket B) where
  add_lie _ _ _ := by ext; simp
  lie_add _ _ _ := by ext; simp
  lie_self x := by ext; exact (Fact.out : IsMalcevBracket B).apply_self x.val
  malcev_jacobi x y z := by
    ext; exact (Fact.out : IsMalcevBracket B).malcev_jacobi x.val y.val z.val

/-- When `IsMalcevBracket B` holds, `OfMalcevBracket B` is a `MalcevAlgebra R`. -/
instance instMalcevAlgebra [Fact (IsMalcevBracket B)] :
    MalcevAlgebra R (OfMalcevBracket B) where
  smul_lie _ _ _ := by ext; simp
  lie_smul _ _ _ := by ext; simp
end OfMalcevBracket

/-- **Sagle's four-variable identity** for a bilinear Malcev bracket when `2` is invertible in `R`:
`B (B x z) (B y t) = B (B (B x y) z) t + B (B (B y z) t) x + B (B (B z t) x) y +
B (B (B t x) y) z`. -/
theorem IsMalcevBracket.sagle_eq_zero {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {B : M →ₗ[R] M →ₗ[R] M} (hB : IsMalcevBracket B) (x y z t : M) :
    B (B x z) (B y t) =
      B (B (B x y) z) t + B (B (B y z) t) x + B (B (B z t) x) y + B (B (B t x) y) z := by
  let _ : Fact (IsMalcevBracket B) := ⟨hB⟩
  have hs := congrArg OfMalcevBracket.val
    (MalcevAlgebra.satisfiesSagle_of_invertible_two R (M := OfMalcevBracket B) ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨t⟩)
  rw [OfMalcevBracket.sagleDefect_val, OfMalcevBracket.zero_val] at hs; exact sub_eq_zero.mp hs

/-- The `R`-bilinear bracket `L →ₗ[R] L →ₗ[R] L` of a Lie `R`-algebra `L`. -/
def lieBracket (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : L →ₗ[R] L →ₗ[R] L :=
  _root_.LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie (fun r x y ↦ smul_lie r x y) lie_add
    fun r x y ↦ lie_smul r x y

theorem lieBracket_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    lieBracket R L x y = ⁅x, y⁆ := by rfl

@[simp, grind =] theorem lieBracket_apply (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : lieBracket R L x y = ⁅x, y⁆ := by rfl

@[simp, grind =] theorem malcevJacobian_lieBracket (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y z : L) : malcevJacobian (lieBracket R L) x y z = 0 :=
  LieRing.malcevJacobian_eq_zero x y z

/-- Every Lie `R`-algebra bracket `PaperLib.LinearMap.lieBracket R L` satisfies
`IsMalcevBracket`. -/
theorem isMalcevBracket_of_lieAlgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsMalcevBracket (lieBracket R L) := ⟨lie_self, fun _ _ _ ↦ by simp⟩

/-- The `R`-bilinear bracket `M →ₗ[R] M →ₗ[R] M` of a Malcev `R`-algebra `M`. -/
def malcevBilinBracket (R M : Type*) [CommRing R] [MalcevRing M] [MalcevAlgebra R M] :
    M →ₗ[R] M →ₗ[R] M :=
  _root_.LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) MalcevRing.add_lie MalcevAlgebra.smul_lie
    MalcevRing.lie_add MalcevAlgebra.lie_smul

theorem malcevBilinBracket_def (R M : Type*) [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
    (x y : M) : malcevBilinBracket R M x y = ⁅x, y⁆ := by rfl

@[simp, grind =] theorem malcevBilinBracket_apply (R M : Type*) [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (x y : M) : malcevBilinBracket R M x y = ⁅x, y⁆ := by rfl

theorem malcevJacobian_malcevBilinBracket (R M : Type*) [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (x y z : M) :
    malcevJacobian (malcevBilinBracket R M) x y z = _root_.malcevJacobian x y z := by rfl

/-- Every Malcev `R`-algebra bracket `PaperLib.LinearMap.malcevBilinBracket R M` satisfies
`IsMalcevBracket`. -/
theorem isMalcevBracket_of_malcevAlgebra (R M : Type*) [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] : IsMalcevBracket (malcevBilinBracket R M) :=
  ⟨MalcevRing.lie_self, MalcevRing.malcev_jacobi⟩
end OfMalcevBracket

section LeibnizAndMPJ
variable {R P : Type*} [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]

/-- `B : P →ₗ[R] P →ₗ[R] P` satisfies the *Leibniz condition* if
`B x (y * z) = B x y * z + y * B x z` for all `x, y, z : P`. -/
@[expose] def IsLeibnizBracket (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  ∀ x y z : P, B x (y * z) = B x y * z + y * B x z

theorem isLeibnizBracket_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsLeibnizBracket B = ∀ x y z : P, B x (y * z) = B x y * z + y * B x z := rfl

@[grind =] theorem isLeibnizBracket_iff {B : P →ₗ[R] P →ₗ[R] P} :
    IsLeibnizBracket B ↔ ∀ x y z : P, B x (y * z) = B x y * z + y * B x z := Iff.rfl

theorem IsLeibnizBracket.leibniz_right {B : P →ₗ[R] P →ₗ[R] P} (hB : IsLeibnizBracket B)
    (x y z : P) : B x (y * z) = B x y * z + y * B x z := hB x y z

/-- Left Leibniz derivation rule `B (x * y) z = B x z * y + x * B y z` for skew-symmetric `B`. -/
theorem IsLeibnizBracket.leibniz_left {B : P →ₗ[R] P →ₗ[R] P} (hB : IsLeibnizBracket B)
    (hskew : ∀ u v : P, B u v = -B v u) (x y z : P) :
    B (x * y) z = B x z * y + x * B y z := by
  rw [hskew (x * y) z, hB z x y, hskew z x, hskew z y, neg_mul, mul_neg, neg_add, neg_neg, neg_neg]

/-- The zero `R`-bilinear map satisfies `IsLeibnizBracket`. -/
theorem isLeibnizBracket_zero : IsLeibnizBracket (0 : P →ₗ[R] P →ₗ[R] P) := fun _ _ _ ↦ by simp

/-- `B : P →ₗ[R] P →ₗ[R] P` on a commutative Jordan `R`-algebra `P` defines a
*Malcev–Poisson–Jordan (MPJ) algebra* if `B` is both Malcev and Leibniz. -/
@[expose] def IsMalcevPoissonJordan (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  IsMalcevBracket B ∧ IsLeibnizBracket B

theorem isMalcevPoissonJordan_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsMalcevPoissonJordan B = (IsMalcevBracket B ∧ IsLeibnizBracket B) := rfl

section MPJAPI
variable {B : P →ₗ[R] P →ₗ[R] P}
@[simp, grind =] theorem isMalcevPoissonJordan_iff :
    IsMalcevPoissonJordan B ↔ IsMalcevBracket B ∧ IsLeibnizBracket B := Iff.rfl

theorem IsMalcevPoissonJordan.isMalcevBracket (hB : IsMalcevPoissonJordan B) :
    IsMalcevBracket B := hB.1

theorem IsMalcevPoissonJordan.isLeibnizBracket (hB : IsMalcevPoissonJordan B) :
    IsLeibnizBracket B := hB.2

theorem IsMalcevPoissonJordan.apply_self (hB : IsMalcevPoissonJordan B) (x : P) :
    B x x = 0 := hB.1.apply_self x

theorem IsMalcevPoissonJordan.skew (hB : IsMalcevPoissonJordan B) (x y : P) :
    B x y = -B y x := hB.1.skew x y

theorem IsMalcevPoissonJordan.malcev_jacobi (hB : IsMalcevPoissonJordan B) (x y z : P) :
    malcevJacobian B x y (B x z) = B (malcevJacobian B x y z) x := hB.1.malcev_jacobi x y z

/-- Left Leibniz derivation rule `B (x * y) z = B x z * y + x * B y z` for an MPJ bracket. -/
theorem IsMalcevPoissonJordan.leibniz_left (hB : IsMalcevPoissonJordan B) (x y z : P) :
    B (x * y) z = B x z * y + x * B y z := hB.2.leibniz_left hB.skew x y z

theorem IsMalcevPoissonJordan.leibniz_right (hB : IsMalcevPoissonJordan B) (x y z : P) :
    B x (y * z) = B x y * z + y * B x z := hB.2.leibniz_right x y z

/-- Sagle's four-variable identity for an MPJ bracket when `2` is invertible in `R`. -/
theorem IsMalcevPoissonJordan.sagle_eq_zero [Invertible (2 : R)]
    (hB : IsMalcevPoissonJordan B) (x y z t : P) :
    B (B x z) (B y t) =
      B (B (B x y) z) t + B (B (B y z) t) x + B (B (B z t) x) y + B (B (B t x) y) z :=
  hB.1.sagle_eq_zero x y z t
end MPJAPI
/-- The zero `R`-bilinear map satisfies `IsMalcevPoissonJordan`. -/
theorem isMalcevPoissonJordan_zero : IsMalcevPoissonJordan (0 : P →ₗ[R] P →ₗ[R] P) :=
  ⟨isMalcevBracket_zero, isLeibnizBracket_zero⟩
end LeibnizAndMPJ

end LinearMap

/-! ### 2. MPJ subalgebras, ideals, complete lattices, center, and simplicity -/

namespace MalcevPoissonJordan

/-- An *MPJ subalgebra* of `(P, *, B)` over `R` is an `R`-submodule closed under `B` and `*`. -/
structure MPJSubalgebra (R P : Type*) [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]
    (B : P →ₗ[R] P →ₗ[R] P) extends Submodule R P where
  /-- Closure of the underlying carrier under the bracket `B`. -/
  lie_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → B x y ∈ carrier
  /-- Closure of the underlying carrier under the multiplication `*`. -/
  mul_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace MPJSubalgebra
section Basic
variable {R P : Type*} [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]
  {B : P →ₗ[R] P →ₗ[R] P}

/-- `SetLike` membership on `MPJSubalgebra R P B`. -/
instance instSetLike : SetLike (MPJSubalgebra R P B) P where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨p, _, _⟩; rcases S₂ with ⟨q, _, _⟩; congr; exact SetLike.coe_injective h

/-- Partial order on `MPJSubalgebra R P B` by set inclusion. -/
instance instPartialOrder : PartialOrder (MPJSubalgebra R P B) := .ofSetLike _

/-- Additive subgroup class instance on `MPJSubalgebra R P B`. -/
instance instAddSubgroupClass : AddSubgroupClass (MPJSubalgebra R P B) P where
  add_mem {S} := S.toSubmodule.add_mem; zero_mem S := S.toSubmodule.zero_mem
  neg_mem {S} {_} hx := S.toSubmodule.neg_mem hx

/-- `R`-scalar closure class on `MPJSubalgebra R P B`. -/
instance instSMulMemClass : SMulMemClass (MPJSubalgebra R P B) R P where
  smul_mem {S} r _ hx := S.toSubmodule.smul_mem r hx

/-- Multiplicative closure class on `MPJSubalgebra R P B`. -/
instance instMulMemClass : MulMemClass (MPJSubalgebra R P B) P where
  mul_mem {S} {_ _} hx hy := S.mul_mem' hx hy

/-- Two MPJ subalgebras are equal if and only if they have the same elements. -/
@[ext] theorem ext {S₁ S₂ : MPJSubalgebra R P B} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

theorem toSubmodule_injective :
    Function.Injective (toSubmodule : MPJSubalgebra R P B → Submodule R P) :=
  fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.mp h x

@[simp, grind =] theorem mem_toSubmodule {S : MPJSubalgebra R P B} {x : P} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

@[simp] theorem coe_toSubmodule (S : MPJSubalgebra R P B) : (S.toSubmodule : Set P) = S := rfl

@[simp] theorem mem_mk {p : Submodule R P} {hl hm} {x : P} :
    x ∈ (⟨p, hl, hm⟩ : MPJSubalgebra R P B) ↔ x ∈ p := Iff.rfl

theorem lie_mem (S : MPJSubalgebra R P B) {x y : P} (hx : x ∈ S) (hy : y ∈ S) : B x y ∈ S :=
  S.lie_mem' hx hy

theorem mul_mem (S : MPJSubalgebra R P B) {x y : P} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

/-- Bottom MPJ subalgebra `⊥ = {0}`. -/
instance instBot : Bot (MPJSubalgebra R P B) :=
  ⟨⟨⊥, fun hx _ ↦ by
      rw [(Submodule.mem_bot R).mp hx, map_zero, _root_.LinearMap.zero_apply]
      exact Submodule.zero_mem ⊥,
    fun hx _ ↦ by rw [(Submodule.mem_bot R).mp hx, zero_mul]; exact Submodule.zero_mem ⊥⟩⟩

/-- Top MPJ subalgebra `⊤ = P`. -/
instance instTop : Top (MPJSubalgebra R P B) :=
  ⟨⟨⊤, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩⟩

/-- Default `Inhabited` instance `⊥` on `MPJSubalgebra R P B`. -/
instance instInhabited : Inhabited (MPJSubalgebra R P B) := ⟨⊥⟩

/-- Binary intersection `S₁ ⊓ S₂` of MPJ subalgebras. -/
instance instMin : Min (MPJSubalgebra R P B) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.toSubmodule ⊓ S₂.toSubmodule,
    fun hx hy ↦ ⟨S₁.lie_mem hx.1 hy.1, S₂.lie_mem hx.2 hy.2⟩,
    fun hx hy ↦ ⟨S₁.mul_mem hx.1 hy.1, S₂.mul_mem hx.2 hy.2⟩⟩⟩

/-- Arbitrary intersection `sInf S` of MPJ subalgebras. -/
instance instInfSet : InfSet (MPJSubalgebra R P B) :=
  ⟨fun S ↦ ⟨⨅ T : S, (T : MPJSubalgebra R P B).toSubmodule,
    fun hx hy ↦ (Submodule.mem_iInf _).mpr fun T ↦
      T.1.lie_mem ((Submodule.mem_iInf _).mp hx T) ((Submodule.mem_iInf _).mp hy T),
    fun hx hy ↦ (Submodule.mem_iInf _).mpr fun T ↦
      T.1.mul_mem ((Submodule.mem_iInf _).mp hx T) ((Submodule.mem_iInf _).mp hy T)⟩⟩

/-- Arbitrary supremum `sSup S` of MPJ subalgebras. -/
instance instSupSet : SupSet (MPJSubalgebra R P B) :=
  ⟨fun S ↦ sInf {T : MPJSubalgebra R P B | ∀ U ∈ S, U ≤ T}⟩

/-- Binary join `S₁ ⊔ S₂` of MPJ subalgebras. -/
instance instMax : Max (MPJSubalgebra R P B) := ⟨fun S₁ S₂ ↦ sSup {S₁, S₂}⟩

@[simp, grind =] theorem mem_bot {x : P} : x ∈ (⊥ : MPJSubalgebra R P B) ↔ x = 0 :=
  Submodule.mem_bot R

@[simp] theorem mem_top (x : P) : x ∈ (⊤ : MPJSubalgebra R P B) := trivial

@[simp, grind =] theorem mem_inf {S₁ S₂ : MPJSubalgebra R P B} {x : P} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (MPJSubalgebra R P B)} {x : P} :
    x ∈ sInf S ↔ ∀ T ∈ S, x ∈ T := by
  change x ∈ (⨅ T : S, (T : MPJSubalgebra R P B).toSubmodule) ↔ ∀ T ∈ S, x ∈ T
  rw [Submodule.mem_iInf]; exact ⟨fun h T hT ↦ h ⟨T, hT⟩, fun h ⟨T, hT⟩ ↦ h T hT⟩

@[simp] theorem toSubmodule_bot : (⊥ : MPJSubalgebra R P B).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_top : (⊤ : MPJSubalgebra R P B).toSubmodule = ⊤ := rfl

@[simp] theorem toSubmodule_inf (S₁ S₂ : MPJSubalgebra R P B) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl

/-- Complete lattice structure on `MPJSubalgebra R P B` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (MPJSubalgebra R P B) where
  __ := completeLatticeOfInf (MPJSubalgebra R P B) fun _ ↦
    ⟨fun T hT _ hx ↦ mem_sInf.mp hx T hT, fun _ hU _ hx ↦ mem_sInf.mpr fun T hT ↦ hU hT hx⟩
  top := ⊤; le_top _ _ _ := trivial
  bot := ⊥; bot_le S _ hx := by rw [mem_bot.mp hx]; exact zero_mem S
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup := SupSet.sSup; sup := (· ⊔ ·)
  le_sup_left S₁ S₂ _ hx :=
    mem_sInf.mpr fun T (hT : ∀ V ∈ ({S₁, S₂} : Set _), V ≤ T) ↦ hT S₁ (Or.inl rfl) hx
  le_sup_right S₁ S₂ _ hx :=
    mem_sInf.mpr fun T (hT : ∀ V ∈ ({S₁, S₂} : Set _), V ≤ T) ↦ hT S₂ (Or.inr rfl) hx
  sup_le _ _ T _ _ _ hx :=
    mem_sInf.mp hx T (fun U hU ↦ by rcases hU with rfl | rfl <;> assumption)

/-- An MPJ subalgebra `S` is *abelian* if `B x y = 0` and `x * y = 0` for all `x, y ∈ S`. -/
@[expose] def IsAbelian (S : MPJSubalgebra R P B) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, B x y = 0 ∧ x * y = 0

theorem isAbelian_def (S : MPJSubalgebra R P B) :
    S.IsAbelian = ∀ x ∈ S, ∀ y ∈ S, B x y = 0 ∧ x * y = 0 := rfl

@[grind =] theorem isAbelian_iff {S : MPJSubalgebra R P B} :
    S.IsAbelian ↔ ∀ x ∈ S, ∀ y ∈ S, B x y = 0 ∧ x * y = 0 := Iff.rfl

theorem IsAbelian.lie_eq_zero {S : MPJSubalgebra R P B} (hS : S.IsAbelian) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) : B x y = 0 := (hS x hx y hy).1

theorem IsAbelian.mul_eq_zero {S : MPJSubalgebra R P B} (hS : S.IsAbelian) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) : x * y = 0 := (hS x hx y hy).2

/-- The zero MPJ subalgebra `⊥` is abelian. -/
theorem isAbelian_bot : (⊥ : MPJSubalgebra R P B).IsAbelian := by
  intro x hx y _
  rw [mem_bot.mp hx, map_zero, _root_.LinearMap.zero_apply, zero_mul]
  exact ⟨rfl, rfl⟩

/-- Restricted multiplication on `S : MPJSubalgebra R P B`. -/
instance instMul (S : MPJSubalgebra R P B) : Mul S :=
  ⟨fun x y ↦ ⟨x.1 * y.1, S.mul_mem x.2 y.2⟩⟩

@[simp, grind =] theorem coe_mul (S : MPJSubalgebra R P B) (x y : S) :
    ((x * y : S) : P) = x * y := rfl

/-- Induced commutative non-unital non-associative ring structure on `S : MPJSubalgebra R P B`. -/
instance instNonUnitalNonAssocCommRing (S : MPJSubalgebra R P B) :
    NonUnitalNonAssocCommRing S :=
  { (inferInstance : AddCommGroup S), (inferInstance : Mul S) with
    left_distrib := fun x y z ↦ Subtype.ext (mul_add x.1 y.1 z.1),
    right_distrib := fun x y z ↦ Subtype.ext (add_mul x.1 y.1 z.1),
    zero_mul := fun x ↦ Subtype.ext (zero_mul x.1),
    mul_zero := fun x ↦ Subtype.ext (mul_zero x.1),
    mul_comm := fun x y ↦ Subtype.ext (mul_comm x.1 y.1) }

/-- Induced `IsScalarTower R S S` instance on `S : MPJSubalgebra R P B`. -/
instance instIsScalarTower [IsScalarTower R P P] (S : MPJSubalgebra R P B) :
    IsScalarTower R S S := ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r x.1 y.1)⟩

/-- Induced `SMulCommClass R S S` instance on `S : MPJSubalgebra R P B`. -/
instance instSMulCommClass [SMulCommClass R P P] (S : MPJSubalgebra R P B) :
    SMulCommClass R S S := ⟨fun r x y ↦ Subtype.ext (mul_smul_comm r x.1 y.1).symm⟩

/-- Induced commutative Jordan algebra structure on `S : MPJSubalgebra R P B`. -/
instance instIsCommJordan [IsCommJordan P] (S : MPJSubalgebra R P B) : IsCommJordan S where
  lmul_comm_rmul_rmul x y := Subtype.ext (IsCommJordan.lmul_comm_rmul_rmul x.1 y.1)

/-- Restriction of the `R`-bilinear bracket `B` to an MPJ subalgebra `S`. -/
def restrictBracket (S : MPJSubalgebra R P B) : S →ₗ[R] S →ₗ[R] S :=
  _root_.LinearMap.mk₂ R (fun x y ↦ ⟨B x.1 y.1, S.lie_mem x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) fun _ _ _ ↦ Subtype.ext (by simp)

theorem restrictBracket_def (S : MPJSubalgebra R P B) (x y : S) :
    S.restrictBracket x y = ⟨B x.1 y.1, S.lie_mem x.2 y.2⟩ := by rfl

@[simp, grind =] theorem coe_restrictBracket_apply (S : MPJSubalgebra R P B) (x y : S) :
    ((S.restrictBracket x y : S) : P) = B x y := by rfl

@[simp] theorem coe_malcevJacobian_restrictBracket (S : MPJSubalgebra R P B) (x y z : S) :
    ((LinearMap.malcevJacobian S.restrictBracket x y z : S) : P) =
      LinearMap.malcevJacobian B x y z := by rfl

/-- Restriction of a Malcev bracket to an MPJ subalgebra is a Malcev bracket. -/
theorem isMalcevBracket_restrictBracket (S : MPJSubalgebra R P B)
    (hB : LinearMap.IsMalcevBracket B) : LinearMap.IsMalcevBracket S.restrictBracket :=
  ⟨fun x ↦ Subtype.ext (hB.apply_self x.1),
    fun x y z ↦ Subtype.ext (hB.malcev_jacobi x.1 y.1 z.1)⟩

/-- Restriction of a Leibniz bracket to an MPJ subalgebra is a Leibniz bracket. -/
theorem isLeibnizBracket_restrictBracket (S : MPJSubalgebra R P B)
    (hB : LinearMap.IsLeibnizBracket B) : LinearMap.IsLeibnizBracket S.restrictBracket :=
  fun x y z ↦ Subtype.ext (hB x.1 y.1 z.1)

/-- Restriction of an MPJ bracket to an MPJ subalgebra satisfies
`PaperLib.LinearMap.IsMalcevPoissonJordan`. -/
theorem isMalcevPoissonJordan_restrictBracket (S : MPJSubalgebra R P B)
    (hB : LinearMap.IsMalcevPoissonJordan B) :
    LinearMap.IsMalcevPoissonJordan S.restrictBracket :=
  ⟨S.isMalcevBracket_restrictBracket hB.1, S.isLeibnizBracket_restrictBracket hB.2⟩
end Basic
end MPJSubalgebra

/-- An *MPJ ideal* of `(P, *, B)` over `R` is an `R`-submodule absorbing ambient elements on the
right under both `B` (`x ∈ I → B x y ∈ I`) and `*` (`x ∈ I → x * y ∈ I`). -/
structure MPJIdeal (R P : Type*) [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]
    (B : P →ₗ[R] P →ₗ[R] P) extends Submodule R P where
  /-- Left-slot ideal absorption under `B`: `x ∈ carrier → B x y ∈ carrier`. -/
  lie_mem' : ∀ {x y : P}, x ∈ carrier → B x y ∈ carrier
  /-- Left-slot ideal absorption under `*`: `x ∈ carrier → x * y ∈ carrier`. -/
  mul_mem' : ∀ {x y : P}, x ∈ carrier → x * y ∈ carrier

namespace MPJIdeal
section Basic
variable {R P : Type*} [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]
  {B : P →ₗ[R] P →ₗ[R] P}

/-- `SetLike` membership on `MPJIdeal R P B`. -/
instance instSetLike : SetLike (MPJIdeal R P B) P where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨p, _, _⟩; rcases I₂ with ⟨q, _, _⟩; congr; exact SetLike.coe_injective h

/-- Partial order on `MPJIdeal R P B` by set inclusion. -/
instance instPartialOrder : PartialOrder (MPJIdeal R P B) := .ofSetLike _

/-- Additive subgroup class instance on `MPJIdeal R P B`. -/
instance instAddSubgroupClass : AddSubgroupClass (MPJIdeal R P B) P where
  add_mem {I} := I.toSubmodule.add_mem; zero_mem I := I.toSubmodule.zero_mem
  neg_mem {I} {_} hx := I.toSubmodule.neg_mem hx

/-- `R`-scalar closure class on `MPJIdeal R P B`. -/
instance instSMulMemClass : SMulMemClass (MPJIdeal R P B) R P where
  smul_mem {I} r _ hx := I.toSubmodule.smul_mem r hx

/-- Multiplicative closure class on `MPJIdeal R P B`. -/
instance instMulMemClass : MulMemClass (MPJIdeal R P B) P where
  mul_mem {I} {_ _} hx _ := I.mul_mem' hx

/-- Two MPJ ideals are equal if and only if they have the same elements. -/
@[ext] theorem ext {I₁ I₂ : MPJIdeal R P B} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ := SetLike.ext h

theorem toSubmodule_injective :
    Function.Injective (toSubmodule : MPJIdeal R P B → Submodule R P) :=
  fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.mp h x

@[simp, grind =] theorem mem_toSubmodule {I : MPJIdeal R P B} {x : P} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem coe_toSubmodule (I : MPJIdeal R P B) : (I.toSubmodule : Set P) = I := rfl

@[simp] theorem mem_mk {p : Submodule R P} {hl hm} {x : P} :
    x ∈ (⟨p, hl, hm⟩ : MPJIdeal R P B) ↔ x ∈ p := Iff.rfl

/-- Left-slot bracket absorption: if `x ∈ I`, then `B x y ∈ I` for every `y : P`. -/
theorem lie_mem_left (I : MPJIdeal R P B) {x y : P} (hx : x ∈ I) : B x y ∈ I := I.lie_mem' hx

/-- Right-slot bracket absorption for a Malcev bracket: if `y ∈ I`, then `B x y ∈ I`. -/
theorem lie_mem_right (I : MPJIdeal R P B) (hB : LinearMap.IsMalcevBracket B) {x y : P}
    (hy : y ∈ I) : B x y ∈ I := by
  rw [hB.skew x y]; exact neg_mem (I.lie_mem_left hy)

/-- Left-slot multiplicative absorption: if `x ∈ I`, then `x * y ∈ I` for every `y : P`. -/
theorem mul_mem_left (I : MPJIdeal R P B) {x y : P} (hx : x ∈ I) : x * y ∈ I := I.mul_mem' hx

/-- Right-slot multiplicative absorption (via `mul_comm`): if `y ∈ I`, then `x * y ∈ I`. -/
theorem mul_mem_right (I : MPJIdeal R P B) {x y : P} (hy : y ∈ I) : x * y ∈ I := by
  rw [mul_comm]; exact I.mul_mem_left hy

/-- Every MPJ ideal is canonically an MPJ subalgebra. -/
def toMPJSubalgebra (I : MPJIdeal R P B) : MPJSubalgebra R P B :=
  ⟨I.toSubmodule, fun hx _ ↦ I.lie_mem_left hx, fun hx _ ↦ I.mul_mem_left hx⟩

theorem toMPJSubalgebra_def (I : MPJIdeal R P B) :
    I.toMPJSubalgebra.toSubmodule = I.toSubmodule := by rfl

@[simp, grind =] theorem mem_toMPJSubalgebra {I : MPJIdeal R P B} {x : P} :
    x ∈ I.toMPJSubalgebra ↔ x ∈ I := by rfl

@[simp] theorem coe_toMPJSubalgebra (I : MPJIdeal R P B) : (I.toMPJSubalgebra : Set P) = I := by
  rfl

/-- Bottom MPJ ideal `⊥ = {0}`. -/
instance instBot : Bot (MPJIdeal R P B) :=
  ⟨⟨⊥, fun hx ↦ by
      rw [(Submodule.mem_bot R).mp hx, map_zero, _root_.LinearMap.zero_apply]
      exact Submodule.zero_mem ⊥,
    fun hx ↦ by rw [(Submodule.mem_bot R).mp hx, zero_mul]; exact Submodule.zero_mem ⊥⟩⟩

/-- Top MPJ ideal `⊤ = P`. -/
instance instTop : Top (MPJIdeal R P B) := ⟨⟨⊤, fun _ ↦ trivial, fun _ ↦ trivial⟩⟩

/-- Default `Inhabited` instance `⊥` on `MPJIdeal R P B`. -/
instance instInhabited : Inhabited (MPJIdeal R P B) := ⟨⊥⟩

/-- Binary intersection `I₁ ⊓ I₂` of MPJ ideals. -/
instance instMin : Min (MPJIdeal R P B) :=
  ⟨fun I₁ I₂ ↦ ⟨I₁.toSubmodule ⊓ I₂.toSubmodule,
    fun hx ↦ ⟨I₁.lie_mem_left hx.1, I₂.lie_mem_left hx.2⟩,
    fun hx ↦ ⟨I₁.mul_mem_left hx.1, I₂.mul_mem_left hx.2⟩⟩⟩

/-- Binary sum `I₁ ⊔ I₂` of MPJ ideals, equal on submodules to `I₁.toSubmodule ⊔ I₂.toSubmodule`. -/
instance instMax : Max (MPJIdeal R P B) :=
  ⟨fun I₁ I₂ ↦ ⟨I₁.toSubmodule ⊔ I₂.toSubmodule,
    fun hx ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, _root_.LinearMap.add_apply]
      exact Submodule.add_mem_sup (I₁.lie_mem_left ha) (I₂.lie_mem_left hb),
    fun hx ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul]; exact Submodule.add_mem_sup (I₁.mul_mem_left ha) (I₂.mul_mem_left hb)⟩⟩

/-- Arbitrary intersection `sInf S` of MPJ ideals. -/
instance instInfSet : InfSet (MPJIdeal R P B) :=
  ⟨fun S ↦ ⟨⨅ I : S, (I : MPJIdeal R P B).toSubmodule,
    fun hx ↦ (Submodule.mem_iInf _).mpr fun I ↦ I.1.lie_mem_left ((Submodule.mem_iInf _).mp hx I),
    fun hx ↦ (Submodule.mem_iInf _).mpr fun I ↦ I.1.mul_mem_left ((Submodule.mem_iInf _).mp hx I)⟩⟩

/-- Arbitrary supremum `sSup S` of MPJ ideals. -/
instance instSupSet : SupSet (MPJIdeal R P B) :=
  ⟨fun S ↦ sInf {J : MPJIdeal R P B | ∀ I ∈ S, I ≤ J}⟩

@[simp, grind =] theorem mem_bot {x : P} : x ∈ (⊥ : MPJIdeal R P B) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem mem_top (x : P) : x ∈ (⊤ : MPJIdeal R P B) := trivial

@[simp, grind =] theorem mem_inf {I₁ I₂ : MPJIdeal R P B} {x : P} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (MPJIdeal R P B)} {x : P} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ (⨅ I : S, (I : MPJIdeal R P B).toSubmodule) ↔ ∀ I ∈ S, x ∈ I
  rw [Submodule.mem_iInf]; exact ⟨fun h I hI ↦ h ⟨I, hI⟩, fun h ⟨I, hT⟩ ↦ h I hT⟩

@[simp] theorem toSubmodule_bot : (⊥ : MPJIdeal R P B).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_top : (⊤ : MPJIdeal R P B).toSubmodule = ⊤ := rfl

@[simp] theorem toSubmodule_inf (I₁ I₂ : MPJIdeal R P B) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := rfl

@[simp] theorem toSubmodule_sup (I₁ I₂ : MPJIdeal R P B) :
    (I₁ ⊔ I₂).toSubmodule = I₁.toSubmodule ⊔ I₂.toSubmodule := rfl

/-- Complete lattice structure on `MPJIdeal R P B` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (MPJIdeal R P B) where
  __ := completeLatticeOfInf (MPJIdeal R P B) fun _ ↦
    ⟨fun I hI _ hx ↦ mem_sInf.mp hx I hI, fun _ hU _ hx ↦ mem_sInf.mpr fun I hI ↦ hU hI hx⟩
  top := ⊤; le_top _ _ _ := trivial
  bot := ⊥; bot_le I _ hx := by rw [mem_bot.mp hx]; exact zero_mem I
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup := SupSet.sSup; sup := (· ⊔ ·)
  le_sup_left _ _ _ hx := Submodule.mem_sup_left hx
  le_sup_right _ _ _ hx := Submodule.mem_sup_right hx
  sup_le _ _ _ h₁ h₂ _ hx := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx; exact add_mem (h₁ ha) (h₂ hb)
end Basic
end MPJIdeal

section CenterAndSimplicity
variable {R P : Type*} [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]
/-- The *center* `Z(P) = {v : P | ∀ w : P, B v w = 0 ∧ v * w = 0}` bundled as `MPJIdeal R P B`. -/
def center [IsScalarTower R P P] (B : P →ₗ[R] P →ₗ[R] P) : MPJIdeal R P B where
  carrier := {v : P | ∀ w : P, B v w = 0 ∧ v * w = 0}
  add_mem' {u v} hu hv w := ⟨by simp [(hu w).1, (hv w).1], by simp [add_mul, (hu w).2, (hv w).2]⟩
  zero_mem' w := by simp
  smul_mem' r {v} hv w := ⟨by simp [(hv w).1], by rw [smul_mul_assoc, (hv w).2, smul_zero]⟩
  lie_mem' {v y} hv w := by rw [(hv y).1]; simp
  mul_mem' {v y} hv w := by rw [(hv y).2]; simp

theorem center_def [IsScalarTower R P P] (B : P →ₗ[R] P →ₗ[R] P) :
    (center B : Set P) = {v : P | ∀ w : P, B v w = 0 ∧ v * w = 0} := by rfl

@[grind =] theorem mem_center_iff [IsScalarTower R P P] {B : P →ₗ[R] P →ₗ[R] P} {v : P} :
    v ∈ center B ↔ ∀ w : P, B v w = 0 ∧ v * w = 0 := by rfl

/-- The center `(center B).toMPJSubalgebra` is an abelian MPJ subalgebra. -/
theorem isAbelian_center [IsScalarTower R P P] (B : P →ₗ[R] P →ₗ[R] P) :
    (center B).toMPJSubalgebra.IsAbelian := fun _ hv y _ ↦ hv y

/-- `(P, *, B)` is *simple* if both `B` and `*` are nontrivial and all MPJ ideals are `⊥` or `⊤`. -/
@[expose] def IsSimple (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∃ x y : P, B x y ≠ 0) ∧ (∃ x y : P, x * y ≠ 0) ∧ ∀ I : MPJIdeal R P B, I = ⊥ ∨ I = ⊤

theorem isSimple_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsSimple B = ((∃ x y : P, B x y ≠ 0) ∧ (∃ x y : P, x * y ≠ 0) ∧
      ∀ I : MPJIdeal R P B, I = ⊥ ∨ I = ⊤) := rfl

@[grind =] theorem isSimple_iff {B : P →ₗ[R] P →ₗ[R] P} :
    IsSimple B ↔ (∃ x y : P, B x y ≠ 0) ∧ (∃ x y : P, x * y ≠ 0) ∧
      ∀ I : MPJIdeal R P B, I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- `(P, *, B)` is *Malcev-simple* if `B` is nontrivial and all MPJ ideals are `⊥` or `⊤`. -/
@[expose] def IsMalcevSimple (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∃ x y : P, B x y ≠ 0) ∧ ∀ I : MPJIdeal R P B, I = ⊥ ∨ I = ⊤

theorem isMalcevSimple_def (B : P →ₗ[R] P →ₗ[R] P) :
    IsMalcevSimple B = ((∃ x y : P, B x y ≠ 0) ∧ ∀ I : MPJIdeal R P B, I = ⊥ ∨ I = ⊤) := rfl

@[grind =] theorem isMalcevSimple_iff {B : P →ₗ[R] P →ₗ[R] P} :
    IsMalcevSimple B ↔ (∃ x y : P, B x y ≠ 0) ∧ ∀ I : MPJIdeal R P B, I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every simple MPJ algebra is Malcev-simple. -/
theorem IsSimple.toIsMalcevSimple {B : P →ₗ[R] P →ₗ[R] P} (h : IsSimple B) : IsMalcevSimple B :=
  ⟨h.1, h.2.2⟩

/-- Every Malcev-simple MPJ algebra has trivial center `center B = ⊥`. -/
theorem IsMalcevSimple.center_eq_bot [IsScalarTower R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (h : IsMalcevSimple B) : center B = ⊥ := by
  rcases h.2 (center B) with hbot | htop
  · exact hbot
  · obtain ⟨x, y, hxy⟩ := h.1; exact absurd ((by rw [htop]; trivial : x ∈ center B) y).1 hxy

/-- Every simple MPJ algebra has trivial center `center B = ⊥`. -/
theorem IsSimple.center_eq_bot [IsScalarTower R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (h : IsSimple B) : center B = ⊥ := h.toIsMalcevSimple.center_eq_bot
end CenterAndSimplicity

/-! ### 3. Concrete constructions and non-vacuity / sharpness witnesses -/
/-- Type synonym equipping an `R`-module `M` with identically zero multiplication `x * y = 0` as a
commutative Jordan `R`-algebra. -/
@[expose] def ZeroMul (M : Type*) : Type _ := M

namespace ZeroMul
variable {R M : Type*}
/-- Wraps an element of `M` into `ZeroMul M`. -/
@[expose] def of (x : M) : ZeroMul M := x

/-- Unwraps an element of `ZeroMul M` to `M`. -/
@[expose] def val (x : ZeroMul M) : M := x

@[simp, grind =] theorem val_of (x : M) : (of x).val = x := rfl

@[simp] theorem of_val (x : ZeroMul M) : of x.val = x := rfl

/-- Extensionality on `ZeroMul M`. -/
@[ext] theorem ext {x y : ZeroMul M} (h : x.val = y.val) : x = y := h

/-- Default `Inhabited` instance on `ZeroMul M`. -/
instance instInhabited [Inhabited M] : Inhabited (ZeroMul M) := ‹Inhabited M›

/-- `Nontrivial` instance on `ZeroMul M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (ZeroMul M) := ‹Nontrivial M›

section AddGroup
variable [AddCommGroup M]
/-- Underlying `AddCommGroup` structure on `ZeroMul M`. -/
instance instAddCommGroup : AddCommGroup (ZeroMul M) := inferInstanceAs (AddCommGroup M)

/-- Identically zero multiplication `x * y = 0` on `ZeroMul M`. -/
instance instMul : Mul (ZeroMul M) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem zero_val : (0 : ZeroMul M).val = 0 := rfl

@[simp, grind =] theorem add_val (x y : ZeroMul M) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val (x : ZeroMul M) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val (x y : ZeroMul M) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem mul_eq_zero (x y : ZeroMul M) : x * y = 0 := rfl

/-- Commutative non-unital non-associative ring structure on `ZeroMul M` with `x * y = 0`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (ZeroMul M) :=
  { (inferInstance : AddCommGroup (ZeroMul M)), (inferInstance : Mul (ZeroMul M)) with
    left_distrib := fun _ _ _ ↦ (add_zero (0 : M)).symm,
    right_distrib := fun _ _ _ ↦ (add_zero (0 : M)).symm,
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl, mul_comm := fun _ _ ↦ rfl }

/-- Trivial multiplication makes `ZeroMul M` a commutative Jordan algebra. -/
instance instIsCommJordan : IsCommJordan (ZeroMul M) := ⟨fun _ _ ↦ rfl⟩
end AddGroup

section Module
variable [Semiring R] [AddCommGroup M] [Module R M]
/-- Underlying `Module R` structure on `ZeroMul M`. -/
instance instModule : Module R (ZeroMul M) := inferInstanceAs (Module R M)

@[simp, grind =] theorem smul_val (r : R) (x : ZeroMul M) : (r • x).val = r • x.val := rfl

/-- Trivial multiplication satisfies `IsScalarTower R (ZeroMul M) (ZeroMul M)`. -/
instance instIsScalarTower : IsScalarTower R (ZeroMul M) (ZeroMul M) :=
  ⟨fun r _ _ ↦ (smul_zero r).symm⟩

/-- Trivial multiplication satisfies `SMulCommClass R (ZeroMul M) (ZeroMul M)`. -/
instance instSMulCommClass : SMulCommClass R (ZeroMul M) (ZeroMul M) := ⟨fun r _ _ ↦ smul_zero r⟩
end Module

section LiftBracket
variable [CommRing R] [AddCommGroup M] [Module R M]
/-- Transports an `R`-bilinear bracket `B : M →ₗ[R] M →ₗ[R] M` across `ZeroMul M`. -/
def liftBracket (B : M →ₗ[R] M →ₗ[R] M) : ZeroMul M →ₗ[R] ZeroMul M →ₗ[R] ZeroMul M := B

@[simp, grind =] theorem val_liftBracket (B : M →ₗ[R] M →ₗ[R] M) (x y : ZeroMul M) :
    (liftBracket B x y).val = B x.val y.val := by rfl

@[simp, grind =] theorem val_malcevJacobian_liftBracket (B : M →ₗ[R] M →ₗ[R] M)
    (x y z : ZeroMul M) :
    (LinearMap.malcevJacobian (liftBracket B) x y z).val =
      LinearMap.malcevJacobian B x.val y.val z.val := by rfl

theorem isLeibnizBracket_liftBracket (B : M →ₗ[R] M →ₗ[R] M) :
    LinearMap.IsLeibnizBracket (liftBracket B) := fun _ _ _ ↦ by simp

theorem isMalcevBracket_liftBracket_iff {B : M →ₗ[R] M →ₗ[R] M} :
    LinearMap.IsMalcevBracket (liftBracket B) ↔ LinearMap.IsMalcevBracket B := by rfl

theorem isMalcevPoissonJordan_liftBracket_iff {B : M →ₗ[R] M →ₗ[R] M} :
    LinearMap.IsMalcevPoissonJordan (liftBracket B) ↔ LinearMap.IsMalcevBracket B :=
  and_iff_left (isLeibnizBracket_liftBracket B)
end LiftBracket
end ZeroMul

section ZeroMulBracket
variable (R M : Type*) [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
/-- Canonical `R`-bilinear bracket on `ZeroMul M` induced by a Malcev `R`-algebra `M`. -/
def zeroMulBracket : ZeroMul M →ₗ[R] ZeroMul M →ₗ[R] ZeroMul M :=
  ZeroMul.liftBracket (LinearMap.malcevBilinBracket R M)

theorem zeroMulBracket_def :
    zeroMulBracket R M = ZeroMul.liftBracket (LinearMap.malcevBilinBracket R M) := by rfl

@[simp, grind =] theorem zeroMulBracket_apply (x y : ZeroMul M) :
    zeroMulBracket R M x y = ZeroMul.of ⁅x.val, y.val⁆ := by rfl

@[simp, grind =] theorem val_malcevJacobian_zeroMulBracket (x y z : ZeroMul M) :
    (LinearMap.malcevJacobian (zeroMulBracket R M) x y z).val =
      _root_.malcevJacobian x.val y.val z.val := by rfl

/-- Every Malcev `R`-algebra `M` becomes an MPJ algebra on `ZeroMul M` via `zeroMulBracket R M`. -/
theorem isMalcevPoissonJordan_zeroMulBracket :
    LinearMap.IsMalcevPoissonJordan (zeroMulBracket R M) :=
  ZeroMul.isMalcevPoissonJordan_liftBracket_iff.mpr
    (LinearMap.isMalcevBracket_of_malcevAlgebra R M)
end ZeroMulBracket

section ZeroBracket
variable (R P : Type*) [CommRing R] [NonUnitalNonAssocCommRing P] [Module R P]
/-- Identically zero `R`-bilinear bracket on a commutative Jordan `R`-algebra `P`. -/
def zeroBracket : P →ₗ[R] P →ₗ[R] P := 0

theorem zeroBracket_def : zeroBracket R P = 0 := by rfl

@[simp, grind =] theorem zeroBracket_apply (x y : P) : zeroBracket R P x y = 0 := by rfl

/-- Every commutative Jordan `R`-algebra `P` becomes an MPJ algebra under `zeroBracket R P`. -/
theorem isMalcevPoissonJordan_zeroBracket : LinearMap.IsMalcevPoissonJordan (zeroBracket R P) :=
  LinearMap.isMalcevPoissonJordan_zero
end ZeroBracket

/-- Thin direct-product wrapper equipping `P₁ × P₂` with componentwise Jordan `R`-algebra
operations. -/
@[expose] def MPJProd (P₁ P₂ : Type*) : Type _ := P₁ × P₂

namespace MPJProd
variable {R P₁ P₂ : Type*}
/-- Constructs an element of `MPJProd P₁ P₂` from its components. -/
@[expose] def mk (x : P₁) (y : P₂) : MPJProd P₁ P₂ := (x, y)

/-- First component of `MPJProd P₁ P₂`. -/
@[expose] def fst (z : MPJProd P₁ P₂) : P₁ := z.1

/-- Second component of `MPJProd P₁ P₂`. -/
@[expose] def snd (z : MPJProd P₁ P₂) : P₂ := z.2

@[simp, grind =] theorem fst_mk (x : P₁) (y : P₂) : (mk x y).fst = x := rfl

@[simp, grind =] theorem snd_mk (x : P₁) (y : P₂) : (mk x y).snd = y := rfl

/-- Componentwise extensionality on `MPJProd P₁ P₂`. -/
@[ext] theorem ext {x y : MPJProd P₁ P₂} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Prod.ext h₁ h₂

/-- Default `Inhabited` instance on `MPJProd P₁ P₂`. -/
instance instInhabited [Zero P₁] [Zero P₂] : Inhabited (MPJProd P₁ P₂) := ⟨mk 0 0⟩

/-- Componentwise multiplication on `MPJProd P₁ P₂`. -/
instance instMul [Mul P₁] [Mul P₂] : Mul (MPJProd P₁ P₂) :=
  inferInstanceAs (Mul (P₁ × P₂))

@[simp, grind =] theorem mul_fst [Mul P₁] [Mul P₂] (x y : MPJProd P₁ P₂) :
    (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem mul_snd [Mul P₁] [Mul P₂] (x y : MPJProd P₁ P₂) :
    (x * y).snd = x.snd * y.snd := rfl

section AddGroup
variable [AddCommGroup P₁] [AddCommGroup P₂]
/-- Componentwise `AddCommGroup` structure on `MPJProd P₁ P₂`. -/
instance instAddCommGroup : AddCommGroup (MPJProd P₁ P₂) :=
  inferInstanceAs (AddCommGroup (P₁ × P₂))

@[simp, grind =] theorem zero_fst : (0 : MPJProd P₁ P₂).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : MPJProd P₁ P₂).snd = 0 := rfl

@[simp, grind =] theorem add_fst (x y : MPJProd P₁ P₂) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd (x y : MPJProd P₁ P₂) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst (x : MPJProd P₁ P₂) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd (x : MPJProd P₁ P₂) : (-x).snd = -x.snd := rfl
end AddGroup

/-- Componentwise `NonUnitalNonAssocCommRing` structure on `MPJProd P₁ P₂`. -/
instance instNonUnitalNonAssocCommRing [NonUnitalNonAssocCommRing P₁]
    [NonUnitalNonAssocCommRing P₂] : NonUnitalNonAssocCommRing (MPJProd P₁ P₂) :=
  { (inferInstance : AddCommGroup (MPJProd P₁ P₂)), (inferInstance : Mul (MPJProd P₁ P₂)) with
    left_distrib := fun x y z ↦ MPJProd.ext (mul_add x.fst y.fst z.fst) (mul_add x.snd y.snd z.snd),
    right_distrib := fun x y z ↦
      MPJProd.ext (add_mul x.fst y.fst z.fst) (add_mul x.snd y.snd z.snd),
    zero_mul := fun x ↦ MPJProd.ext (zero_mul x.fst) (zero_mul x.snd),
    mul_zero := fun x ↦ MPJProd.ext (mul_zero x.fst) (mul_zero x.snd),
    mul_comm := fun x y ↦ MPJProd.ext (mul_comm x.fst y.fst) (mul_comm x.snd y.snd) }

section Module
variable [Semiring R] [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
/-- Componentwise `Module R` structure on `MPJProd P₁ P₂`. -/
instance instModule : Module R (MPJProd P₁ P₂) := inferInstanceAs (Module R (P₁ × P₂))

@[simp, grind =] theorem smul_fst (r : R) (x : MPJProd P₁ P₂) : (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem smul_snd (r : R) (x : MPJProd P₁ P₂) : (r • x).snd = r • x.snd := rfl
end Module

/-- Componentwise `IsScalarTower R (MPJProd P₁ P₂) (MPJProd P₁ P₂)` instance. -/
instance instIsScalarTower [Semiring R] [NonUnitalNonAssocCommRing P₁] [Module R P₁]
    [IsScalarTower R P₁ P₁] [NonUnitalNonAssocCommRing P₂] [Module R P₂]
    [IsScalarTower R P₂ P₂] : IsScalarTower R (MPJProd P₁ P₂) (MPJProd P₁ P₂) :=
  ⟨fun r x y ↦ MPJProd.ext (smul_mul_assoc r x.fst y.fst) (smul_mul_assoc r x.snd y.snd)⟩

/-- Componentwise `SMulCommClass R (MPJProd P₁ P₂) (MPJProd P₁ P₂)` instance. -/
instance instSMulCommClass [Semiring R] [NonUnitalNonAssocCommRing P₁] [Module R P₁]
    [SMulCommClass R P₁ P₁] [NonUnitalNonAssocCommRing P₂] [Module R P₂]
    [SMulCommClass R P₂ P₂] : SMulCommClass R (MPJProd P₁ P₂) (MPJProd P₁ P₂) :=
  ⟨fun r x y ↦ MPJProd.ext (mul_smul_comm r x.fst y.fst).symm (mul_smul_comm r x.snd y.snd).symm⟩

/-- Componentwise `IsCommJordan` instance on `MPJProd P₁ P₂`. -/
instance instIsCommJordan [NonUnitalNonAssocCommRing P₁] [IsCommJordan P₁]
    [NonUnitalNonAssocCommRing P₂] [IsCommJordan P₂] : IsCommJordan (MPJProd P₁ P₂) where
  lmul_comm_rmul_rmul x y :=
    MPJProd.ext (IsCommJordan.lmul_comm_rmul_rmul x.fst y.fst)
      (IsCommJordan.lmul_comm_rmul_rmul x.snd y.snd)
end MPJProd

section ProdBracketMod
variable {R P₁ P₂ : Type*} [CommRing R] [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂]
  [Module R P₂]
/-- Componentwise `R`-bilinear bracket on `MPJProd P₁ P₂` built from `B₁` and `B₂`. -/
def prodBracket (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    MPJProd P₁ P₂ →ₗ[R] MPJProd P₁ P₂ →ₗ[R] MPJProd P₁ P₂ :=
  _root_.LinearMap.mk₂ R (fun x y ↦ MPJProd.mk (B₁ x.fst y.fst) (B₂ x.snd y.snd))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) fun _ _ _ ↦ by ext <;> simp

theorem prodBracket_def (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (x y : MPJProd P₁ P₂) : prodBracket B₁ B₂ x y =
      MPJProd.mk (B₁ x.fst y.fst) (B₂ x.snd y.snd) := by
  rfl

@[simp, grind =] theorem fst_prodBracket (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (x y : MPJProd P₁ P₂) : (prodBracket B₁ B₂ x y).fst = B₁ x.fst y.fst := by rfl

@[simp, grind =] theorem snd_prodBracket (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (x y : MPJProd P₁ P₂) : (prodBracket B₁ B₂ x y).snd = B₂ x.snd y.snd := by rfl

@[simp, grind =] theorem fst_malcevJacobian_prodBracket (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁)
    (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) (x y z : MPJProd P₁ P₂) :
    (LinearMap.malcevJacobian (prodBracket B₁ B₂) x y z).fst =
      LinearMap.malcevJacobian B₁ x.fst y.fst z.fst := by rfl

@[simp, grind =] theorem snd_malcevJacobian_prodBracket (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁)
    (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) (x y z : MPJProd P₁ P₂) :
    (LinearMap.malcevJacobian (prodBracket B₁ B₂) x y z).snd =
      LinearMap.malcevJacobian B₂ x.snd y.snd z.snd := by rfl

/-- The product of two Malcev brackets on `MPJProd P₁ P₂` is a Malcev bracket. -/
theorem isMalcevBracket_prodBracket {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (h₁ : LinearMap.IsMalcevBracket B₁) (h₂ : LinearMap.IsMalcevBracket B₂) :
    LinearMap.IsMalcevBracket (prodBracket B₁ B₂) :=
  ⟨fun x ↦ MPJProd.ext (h₁.apply_self x.fst) (h₂.apply_self x.snd),
    fun x y z ↦ MPJProd.ext (h₁.malcev_jacobi x.fst y.fst z.fst)
      (h₂.malcev_jacobi x.snd y.snd z.snd)⟩
end ProdBracketMod

section ProdBracketRing
variable {R P₁ P₂ : Type*} [CommRing R] [NonUnitalNonAssocCommRing P₁] [Module R P₁]
  [NonUnitalNonAssocCommRing P₂] [Module R P₂]
/-- The product of two Leibniz brackets on `MPJProd P₁ P₂` is a Leibniz bracket. -/
theorem isLeibnizBracket_prodBracket {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (h₁ : LinearMap.IsLeibnizBracket B₁) (h₂ : LinearMap.IsLeibnizBracket B₂) :
    LinearMap.IsLeibnizBracket (prodBracket B₁ B₂) :=
  fun x y z ↦ MPJProd.ext (h₁ x.fst y.fst z.fst) (h₂ x.snd y.snd z.snd)

/-- The direct product of two MPJ algebras on `MPJProd P₁ P₂` satisfies
`PaperLib.LinearMap.IsMalcevPoissonJordan`. -/
theorem isMalcevPoissonJordan_prodBracket {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (h₁ : LinearMap.IsMalcevPoissonJordan B₁) (h₂ : LinearMap.IsMalcevPoissonJordan B₂) :
    LinearMap.IsMalcevPoissonJordan (prodBracket B₁ B₂) :=
  ⟨isMalcevBracket_prodBracket h₁.1 h₂.1, isLeibnizBracket_prodBracket h₁.2 h₂.2⟩
end ProdBracketRing

section ConcreteWitnesses
open scoped PaperLib.CommJordan
/-- Concrete `R`-bilinear MPJ bracket on the direct product of Zorn's split octonion commutator
Malcev algebra `ZeroMul (AltMalcev (TauCeti.Octonion R))` and the plane quadratic spin factor
`PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R)`. -/
def octonionSpinBracket (R : Type*) [CommRing R] :
    MPJProd (ZeroMul (AltMalcev (TauCeti.Octonion R)))
        (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R)) →ₗ[R]
      MPJProd (ZeroMul (AltMalcev (TauCeti.Octonion R)))
          (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R)) →ₗ[R]
        MPJProd (ZeroMul (AltMalcev (TauCeti.Octonion R)))
          (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R)) :=
  prodBracket (zeroMulBracket R (AltMalcev (TauCeti.Octonion R)))
    (zeroBracket R (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R)))

theorem octonionSpinBracket_def (R : Type*) [CommRing R] :
    octonionSpinBracket R = prodBracket
      (zeroMulBracket R (AltMalcev (TauCeti.Octonion R)))
      (zeroBracket R (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R))) := by rfl

/-- Over any commutative ring `R`, `octonionSpinBracket R` defines an MPJ algebra. -/
theorem isMalcevPoissonJordan_octonionSpinBracket (R : Type*) [CommRing R] :
    LinearMap.IsMalcevPoissonJordan (octonionSpinBracket R) :=
  isMalcevPoissonJordan_prodBracket
    (isMalcevPoissonJordan_zeroMulBracket R (AltMalcev (TauCeti.Octonion R)))
    (isMalcevPoissonJordan_zeroBracket R
      (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin R)))

/-- **Genuine non-Lie, non-associative MPJ witness over `ℚ`**: on the commutative Jordan
`ℚ`-algebra `MPJProd (ZeroMul (AltMalcev (TauCeti.Octonion ℚ)))
(PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ))`, `octonionSpinBracket ℚ`
satisfies
`PaperLib.LinearMap.IsMalcevPoissonJordan`, has nonvanishing Malcev Jacobian (`¬ Lie`), has
non-associative Jordan multiplication, and has both nontrivial bracket and nontrivial
multiplication. -/
private theorem isMalcevPoissonJordan_octonionSpin_witness :
    let B := octonionSpinBracket ℚ
    LinearMap.IsMalcevPoissonJordan B ∧ (∃ x y z, LinearMap.malcevJacobian B x y z ≠ 0) ∧
      (∃ x y z : MPJProd (ZeroMul (AltMalcev (TauCeti.Octonion ℚ)))
          (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)),
          (x * y) * z ≠ x * (y * z)) ∧
      (∃ x y, B x y ≠ 0) ∧
      (∃ x y : MPJProd (ZeroMul (AltMalcev (TauCeti.Octonion ℚ)))
        (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)), x * y ≠ 0) := by
  dsimp only
  obtain ⟨u, v, w, hJ⟩ := TauCeti.Octonion.exists_malcevJacobian_ne_zero_rat
  obtain ⟨a, b, c, hassoc⟩ := PaperLib.CommJordan.exists_mul_assoc_ne_spinFactor_dotBilin ℚ
  let p (z : AltMalcev (TauCeti.Octonion ℚ)) :=
    MPJProd.mk (ZeroMul.of z) (0 : PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ))
  let q (s : PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)) :=
    MPJProd.mk (0 : ZeroMul (AltMalcev (TauCeti.Octonion ℚ))) s
  have hJ' :
      LinearMap.malcevJacobian (octonionSpinBracket ℚ) (p u) (p v) (p w) ≠ 0 := fun h0 ↦
    hJ (congrArg ZeroMul.val (congrArg MPJProd.fst h0))
  have hassoc' : (q a * q b) * q c ≠ q a * (q b * q c) := fun h0 ↦ hassoc (congrArg MPJProd.snd h0)
  refine ⟨isMalcevPoissonJordan_octonionSpinBracket ℚ,
    ⟨p u, p v, p w, hJ'⟩, ⟨q a, q b, q c, hassoc'⟩, ?_, ?_⟩
  · by_contra! hB0; exact hJ' (by simp [LinearMap.malcevJacobian_apply, hB0])
  · by_contra! hM0; exact hassoc' (by simp [hM0])

/-- Skew-symmetric `R`-bilinear bracket on `NonMalcevWitness R` lifted to
`ZeroMul (NonMalcevWitness R)`, satisfying `B x x = 0` and `IsLeibnizBracket` while violating
Malcev's identity over nontrivial rings. -/
def nonMalcevZeroMulBracket (R : Type*) [CommRing R] :
    ZeroMul (NonMalcevWitness R) →ₗ[R] ZeroMul (NonMalcevWitness R) →ₗ[R]
      ZeroMul (NonMalcevWitness R) :=
  ZeroMul.liftBracket <| _root_.LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) NonMalcevWitness.add_lie
    NonMalcevWitness.smul_lie NonMalcevWitness.lie_add NonMalcevWitness.lie_smul

@[simp, grind =] theorem val_nonMalcevZeroMulBracket (R : Type*) [CommRing R]
    (x y : ZeroMul (NonMalcevWitness R)) :
    (nonMalcevZeroMulBracket R x y).val = ⁅x.val, y.val⁆ := by rfl

/-- Over `ℚ`, `nonMalcevZeroMulBracket ℚ` on `ZeroMul (NonMalcevWitness ℚ)` fails
`PaperLib.LinearMap.IsMalcevPoissonJordan` because `NonMalcevWitness ℚ` violates Malcev's
identity. -/
theorem not_isMalcevPoissonJordan_nonMalcevWitness :
    ¬ LinearMap.IsMalcevPoissonJordan (nonMalcevZeroMulBracket ℚ) := by
  rw [nonMalcevZeroMulBracket, ZeroMul.isMalcevPoissonJordan_liftBracket_iff,
    LinearMap.isMalcevBracket_iff]
  rintro ⟨-, hmalcev⟩; exact NonMalcevWitness.not_malcev_jacobi (R := ℚ) hmalcev
end ConcreteWitnesses
end MalcevPoissonJordan
end PaperLib
end
