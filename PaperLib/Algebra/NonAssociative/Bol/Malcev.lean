module

public import PaperLib.Algebra.NonAssociative.Bol.Basic
public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import PaperLib.Algebra.NonAssoc.Malcev.Sagle

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases

/-!
# Malcev-Induced Bol Algebras, Quadratic Alternative Bridges, and Non-Malcev Witnesses

Algebraic theory connecting Malcev algebras, alternative algebras, and quadratic left Bol algebras:

1. **Alternating angle brackets and invariance**: `PaperLib.LinearMap.malcevAngleMul`,
   `PaperLib.LinearMap.malcevAngleMul_swap_left`,
   `PaperLib.LinearMap.isRightInvariant_malcevAngleMul`,
   `PaperLib.LinearMap.isLeftInvariant_malcevAngleMul` (valid over any commutative ring for any
   symmetric `mul`-associative bilinear form without assuming Malcev's identity or `3` invertible).
2. **Malcev-induced left Bol algebras and invariant forms**: `PaperLib.MalcevAlgebra.lieBracket`,
   `PaperLib.MalcevAlgebra.malcevAngle`, `PaperLib.MalcevAlgebra.malcevTriple`,
   `PaperLib.MalcevAlgebra.isLeftBol_malcevTriple`, and
   `PaperLib.MalcevAlgebra.isQuadraticBol_malcevTriple`, plus the induced bridge
   `PaperLib.AltMalcev.altBilinForm` / `PaperLib.AltMalcev.isQuadraticBol_malcevTriple` from
   associative bilinear forms on non-unital alternative algebras and on `TauCeti.Octonion R`.
3. **Separation witnesses**: the non-Lie quadratic left Bol witness
   `PaperLib.Octonion.isQuadraticBol_nonLie` and the two-dimensional Type II(i) non-Lie non-Malcev
   left Bol algebra (`PaperLib.BolAlgebra.typeIIiMul`, `PaperLib.BolAlgebra.typeIIiTri`,
   `PaperLib.BolAlgebra.isLeftBol_typeIIi`, `PaperLib.BolAlgebra.typeIIi_nonLie_nonMalcev`).

## Main declarations

* `PaperLib.LinearMap.malcevAngleMul`, `PaperLib.LinearMap.malcevAngleMul_swap_left`,
  `PaperLib.LinearMap.isRightInvariant_malcevAngleMul`,
  `PaperLib.LinearMap.isLeftInvariant_malcevAngleMul`
* `PaperLib.MalcevAlgebra.lieBracket`, `PaperLib.MalcevAlgebra.malcevAngle`,
  `PaperLib.MalcevAlgebra.malcevTriple`, `PaperLib.MalcevAlgebra.isLeftBol_malcevTriple`,
  `PaperLib.MalcevAlgebra.isLeftBol_malcevTriple_of_invertible_two_three`,
  `PaperLib.MalcevAlgebra.isLeftBol_malcevTriple_of_isAddTorsionFree`,
  `PaperLib.MalcevAlgebra.isRightInvariant_malcevAngle`,
  `PaperLib.MalcevAlgebra.isLeftInvariant_malcevAngle`,
  `PaperLib.MalcevAlgebra.isQuadraticBol_malcevTriple`
* `PaperLib.AltMalcev.toRingLinearMap`, `PaperLib.AltMalcev.altBilinForm`,
  `PaperLib.AltMalcev.isMulAssociative_altBilinForm`,
  `PaperLib.AltMalcev.isQuadraticBol_malcevTriple`,
  `PaperLib.Octonion.traceBilinForm`, `PaperLib.Octonion.isQuadraticBol_nonLie`
* `PaperLib.BolAlgebra.typeIIiMul`, `PaperLib.BolAlgebra.typeIIiTri`,
  `PaperLib.BolAlgebra.isLeftBol_typeIIi`, `PaperLib.BolAlgebra.typeIIi_nonLie_nonMalcev`
-/

public section

open _root_.LinearMap (BilinForm mk₂ mk₂_apply isLieTripleSystem_iff)

/-! ### Part 1: Alternating Ternary Angle Maps and Invariance -/

namespace PaperLib.LinearMap

section MalcevAngleMul

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma mul_skew_of_alternating {mul : M →ₗ[R] M →ₗ[R] M} (h : ∀ x : M, mul x x = 0)
    (x y : M) : mul x y = -mul y x := by
  have hxy := h (x + y)
  simp only [map_add, _root_.LinearMap.add_apply, h x, h y, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_left (by rw [← hxy]; abel)

/-- The unscaled ternary angle map
`(x, y, z) ↦ (2 : ℕ) • mul (mul x y) z - mul (mul y z) x - mul (mul z x) y` for `mul`. -/
@[expose] def malcevAngleMul (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M where
  toFun x := mk₂ R
    (fun y z ↦ (2 : ℕ) • mul (mul x y) z - mul (mul y z) x - mul (mul z x) y)
    (fun _ _ _ ↦ by simp only [map_add, _root_.LinearMap.add_apply, nsmul_add]; abel)
    (fun r _ _ ↦ by
      simp only [map_smul, _root_.LinearMap.smul_apply, smul_comm r (2 : ℕ), smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, _root_.LinearMap.add_apply, nsmul_add]; abel)
    (fun r _ _ ↦ by
      simp only [map_smul, _root_.LinearMap.smul_apply, smul_comm r (2 : ℕ), smul_sub])
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.add_apply, mk₂_apply, map_add, nsmul_add]; abel
  map_smul' r _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.smul_apply, mk₂_apply, map_smul, RingHom.id_apply,
      smul_comm r (2 : ℕ), smul_sub]

theorem malcevAngleMul_def (mul : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    malcevAngleMul mul x y z = (2 : ℕ) • mul (mul x y) z - mul (mul y z) x - mul (mul z x) y :=
  rfl

@[simp, grind =] theorem malcevAngleMul_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    malcevAngleMul mul x y z = (2 : ℕ) • mul (mul x y) z - mul (mul y z) x - mul (mul z x) y :=
  rfl

/-- Skew-symmetry of `PaperLib.LinearMap.malcevAngleMul` in its first two arguments whenever
`mul x x = 0`. -/
theorem malcevAngleMul_swap_left {mul : M →ₗ[R] M →ₗ[R] M} (hself : ∀ x : M, mul x x = 0)
    (x y z : M) : malcevAngleMul mul y x z = -malcevAngleMul mul x y z := by
  have hsk := mul_skew_of_alternating hself
  simp only [malcevAngleMul_apply]
  rw [hsk y x, hsk x z, hsk z y]
  simp only [map_neg, _root_.LinearMap.neg_apply, smul_neg]
  abel

/-- Characteristic-free right-invariance of `PaperLib.LinearMap.malcevAngleMul` for any symmetric
`mul`-associative bilinear form `b` when `mul x x = 0`. -/
theorem isRightInvariant_malcevAngleMul {mul : M →ₗ[R] M →ₗ[R] M} (hself : ∀ x : M, mul x x = 0)
    {b : BilinForm R M} (hbs : b.IsSymm) (hba : IsMulAssociative b mul) :
    IsRightInvariant b (malcevAngleMul mul) := fun x y z u ↦ by
  have hsk := mul_skew_of_alternating hself
  simp only [malcevAngleMul_apply, map_sub, map_nsmul, _root_.LinearMap.sub_apply,
    _root_.LinearMap.smul_apply]
  have t1 : b (mul (mul x y) z) u = b (mul (mul z u) x) y := by
    rw [hba (mul x y) z u, hbs.eq (mul x y) (mul z u), hba (mul z u) x y]
  have t2 : b (mul (mul y z) x) u = b (mul (mul u x) z) y := by
    rw [hba (mul y z) x u, hbs.eq (mul y z) (mul x u), hsk x u, hsk y z]
    simp only [map_neg, _root_.LinearMap.neg_apply, neg_neg, ← hba (mul u x) z y]
  have t3 : b (mul (mul z x) y) u = b (mul (mul x z) u) y := by
    rw [hba (mul z x) y u, hsk z x, hsk y u]
    simp only [map_neg, _root_.LinearMap.neg_apply, neg_neg, ← hba (mul x z) u y]
  rw [t1, t2, t3]

/-- Characteristic-free left-invariance of `PaperLib.LinearMap.malcevAngleMul` for any symmetric
`mul`-associative bilinear form `b` when `mul x x = 0`. -/
theorem isLeftInvariant_malcevAngleMul {mul : M →ₗ[R] M →ₗ[R] M} (hself : ∀ x : M, mul x x = 0)
    {b : BilinForm R M} (hbs : b.IsSymm) (hba : IsMulAssociative b mul) :
    IsLeftInvariant b (malcevAngleMul mul) :=
  (isRightInvariant_malcevAngleMul hself hbs hba).isLeftInvariant hbs
    (malcevAngleMul_swap_left hself)

end MalcevAngleMul

end PaperLib.LinearMap

/-! ### Part 2: Malcev-Induced Left Bol Algebras and Quadratic Forms -/

namespace PaperLib.MalcevAlgebra

section MalcevBol

variable (R M : Type*) [CommRing R] [MalcevRing M] [_root_.MalcevAlgebra R M]

/-- The Malcev Lie bracket `⁅·, ·⁆` as an `R`-bilinear map `M →ₗ[R] M →ₗ[R] M`. -/
@[expose] def lieBracket : M →ₗ[R] M →ₗ[R] M :=
  mk₂ R (fun x y : M ↦ ⁅x, y⁆)
    MalcevRing.add_lie _root_.MalcevAlgebra.smul_lie
    MalcevRing.lie_add _root_.MalcevAlgebra.lie_smul

theorem lieBracket_def (x y : M) : lieBracket R M x y = ⁅x, y⁆ := rfl

@[simp, grind =] theorem lieBracket_apply (x y : M) : lieBracket R M x y = ⁅x, y⁆ := rfl

/-- The unscaled Malcev ternary angle map `(2 : ℕ) • ⁅⁅x, y⁆, z⁆ - ⁅⁅y, z⁆, x⁆ - ⁅⁅z, x⁆, y⁆`.
-/
@[expose] def malcevAngle : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  PaperLib.LinearMap.malcevAngleMul (lieBracket R M)

theorem malcevAngle_def :
    malcevAngle R M = PaperLib.LinearMap.malcevAngleMul (lieBracket R M) := rfl

@[simp, grind =] theorem malcevAngle_apply (x y z : M) :
    malcevAngle R M x y z = (2 : ℕ) • ⁅⁅x, y⁆, z⁆ - ⁅⁅y, z⁆, x⁆ - ⁅⁅z, x⁆, y⁆ := rfl

/-- The Malcev-induced left Bol ternary product `⅟(3 : R) • malcevAngle R M`. -/
@[expose] def malcevTriple [Invertible (3 : R)] : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  ⅟(3 : R) • malcevAngle R M

theorem malcevTriple_def [Invertible (3 : R)] :
    malcevTriple R M = ⅟(3 : R) • malcevAngle R M := rfl

@[simp, grind =] theorem malcevTriple_apply [Invertible (3 : R)] (x y z : M) :
    malcevTriple R M x y z = ⅟(3 : R) • malcevAngle R M x y z := rfl

variable {R M}

private lemma ad_malcevAngle_sub_eq (a x y z : M) :
    ⁅a, malcevAngle R M x y z⁆ - malcevAngle R M ⁅a, x⁆ y z - malcevAngle R M x ⁅a, y⁆ z -
        malcevAngle R M x y ⁅a, z⁆ =
      sagleDefect a x y z + sagleDefect a x z y - sagleDefect a y x z - sagleDefect a y z x := by
  have sk := @MalcevRing.lie_skew M _
  have t1 : ⁅a, malcevAngle R M x y z⁆ =
      -((2 : ℕ) • ⁅⁅⁅x, y⁆, z⁆, a⁆) + ⁅⁅⁅y, z⁆, x⁆, a⁆ + ⁅⁅⁅z, x⁆, y⁆, a⁆ := by
    simp only [malcevAngle_apply, MalcevRing.lie_sub, MalcevRing.lie_nsmul]
    rw [sk a ⁅⁅x, y⁆, z⁆, sk a ⁅⁅y, z⁆, x⁆, sk a ⁅⁅z, x⁆, y⁆, smul_neg]; abel
  have t2 : malcevAngle R M ⁅a, x⁆ y z =
      (2 : ℕ) • ⁅⁅⁅a, x⁆, y⁆, z⁆ + ⁅⁅a, x⁆, ⁅y, z⁆⁆ + ⁅⁅⁅a, x⁆, z⁆, y⁆ := by
    simp only [malcevAngle_apply]
    rw [sk ⁅y, z⁆ ⁅a, x⁆, sk z ⁅a, x⁆, MalcevRing.neg_lie]; abel
  have t3 : malcevAngle R M x ⁅a, y⁆ z =
      -((2 : ℕ) • ⁅⁅⁅a, y⁆, x⁆, z⁆) - ⁅⁅⁅a, y⁆, z⁆, x⁆ + ⁅⁅a, y⁆, ⁅z, x⁆⁆ := by
    simp only [malcevAngle_apply]
    rw [sk x ⁅a, y⁆, MalcevRing.neg_lie, smul_neg, sk ⁅z, x⁆ ⁅a, y⁆]; abel
  have t4 : malcevAngle R M x y ⁅a, z⁆ =
      -((2 : ℕ) • ⁅⁅a, z⁆, ⁅x, y⁆⁆) + ⁅⁅⁅a, z⁆, y⁆, x⁆ - ⁅⁅⁅a, z⁆, x⁆, y⁆ := by
    simp only [malcevAngle_apply]
    rw [sk ⁅x, y⁆ ⁅a, z⁆, sk y ⁅a, z⁆, MalcevRing.neg_lie, smul_neg]; abel
  have sd1 : sagleDefect a x y z =
      ⁅⁅a, y⁆, ⁅x, z⁆⁆ - ⁅⁅⁅a, x⁆, y⁆, z⁆ - ⁅⁅⁅x, y⁆, z⁆, a⁆ - ⁅⁅⁅y, z⁆, a⁆, x⁆ +
        ⁅⁅⁅a, z⁆, x⁆, y⁆ := by
    simp only [sagleDefect_apply]; rw [sk z a, MalcevRing.neg_lie, MalcevRing.neg_lie]; abel
  have sd2 : sagleDefect a x z y =
      ⁅⁅a, z⁆, ⁅x, y⁆⁆ - ⁅⁅⁅a, x⁆, z⁆, y⁆ + ⁅⁅⁅z, x⁆, y⁆, a⁆ + ⁅⁅⁅y, z⁆, a⁆, x⁆ +
        ⁅⁅⁅a, y⁆, x⁆, z⁆ := by
    simp only [sagleDefect_apply]
    rw [sk x z, MalcevRing.neg_lie, MalcevRing.neg_lie, sk z y, MalcevRing.neg_lie,
      MalcevRing.neg_lie, sk y a, MalcevRing.neg_lie, MalcevRing.neg_lie]; abel
  have sd3 : sagleDefect a y x z =
      ⁅⁅a, x⁆, ⁅y, z⁆⁆ - ⁅⁅⁅a, y⁆, x⁆, z⁆ + ⁅⁅⁅x, y⁆, z⁆, a⁆ - ⁅⁅⁅x, z⁆, a⁆, y⁆ +
        ⁅⁅⁅a, z⁆, y⁆, x⁆ := by
    simp only [sagleDefect_apply]
    rw [sk y x, MalcevRing.neg_lie, MalcevRing.neg_lie, sk z a, MalcevRing.neg_lie,
      MalcevRing.neg_lie]; abel
  have sd4 : sagleDefect a y z x =
      -⁅⁅a, z⁆, ⁅x, y⁆⁆ - ⁅⁅⁅a, y⁆, z⁆, x⁆ - ⁅⁅⁅y, z⁆, x⁆, a⁆ + ⁅⁅⁅x, z⁆, a⁆, y⁆ +
        ⁅⁅⁅a, x⁆, y⁆, z⁆ := by
    simp only [sagleDefect_apply]
    rw [sk y x, MalcevRing.lie_neg, sk z x, MalcevRing.neg_lie, MalcevRing.neg_lie,
      sk x a, MalcevRing.neg_lie, MalcevRing.neg_lie]; abel
  have hxy : ⁅⁅a, y⁆, ⁅x, z⁆⁆ = -⁅⁅a, y⁆, ⁅z, x⁆⁆ := by rw [sk x z, MalcevRing.lie_neg]
  rw [t1, t2, t3, t4, sd1, sd2, sd3, sd4, hxy, two_nsmul]
  abel

private lemma sagleInnerAddEnd_malcevAngle (a b x y z : M) (hs : SatisfiesSagle M) :
    sagleInnerAddEnd MalcevRing.lie_add a b (malcevAngle R M x y z) =
      malcevAngle R M (sagleInnerAddEnd MalcevRing.lie_add a b x) y z +
        malcevAngle R M x (sagleInnerAddEnd MalcevRing.lie_add a b y) z +
        malcevAngle R M x y (sagleInnerAddEnd MalcevRing.lie_add a b z) := by
  have hd := sagleInnerAddEnd_map_lie_of_sagle MalcevRing.add_lie MalcevRing.lie_add
    MalcevRing.lie_self hs a b
  simp only [malcevAngle_apply, two_nsmul, map_sub, map_add]
  simp_rw [hd]
  simp only [MalcevRing.add_lie]
  abel

private lemma malcevAngle_eq_sagleInner_add (u v w : M) :
    malcevAngle R M u v w = sagleInnerAddEnd MalcevRing.lie_add u v w + ⁅⁅u, v⁆, w⁆ := by
  simp only [malcevAngle_apply, sagleInnerAddEnd_apply, two_nsmul]
  rw [MalcevRing.lie_skew u ⁅v, w⁆, MalcevRing.lie_skew v ⁅u, w⁆, MalcevRing.lie_skew v w,
    MalcevRing.lie_skew u w, MalcevRing.neg_lie, MalcevRing.neg_lie]
  abel

/-- **Malcev-induced left Bol algebra**: under Sagle's identity `SatisfiesSagle M` and
`[Invertible (3 : R)]`, `(PaperLib.MalcevAlgebra.lieBracket R M,
PaperLib.MalcevAlgebra.malcevTriple R M)` is a left Bol algebra. -/
theorem isLeftBol_malcevTriple (hs : SatisfiesSagle M) [Invertible (3 : R)] :
    PaperLib.LinearMap.IsLeftBol (lieBracket R M) (malcevTriple R M) where
  mul_self x := MalcevRing.lie_self x
  toIsLieTripleSystem := by
    rw [isLieTripleSystem_iff]
    refine ⟨fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_⟩
    · simp only [malcevTriple_apply, malcevAngle_apply, MalcevRing.lie_self, MalcevRing.zero_lie,
        smul_zero, zero_sub, MalcevRing.lie_skew z x, MalcevRing.neg_lie, sub_neg_eq_add,
        neg_add_cancel]
    · simp only [malcevTriple_apply, ← smul_add, malcevAngle_apply, two_nsmul]
      have hsum : (⁅⁅x, y⁆, z⁆ + ⁅⁅x, y⁆, z⁆ - ⁅⁅y, z⁆, x⁆ - ⁅⁅z, x⁆, y⁆) +
          (⁅⁅y, z⁆, x⁆ + ⁅⁅y, z⁆, x⁆ - ⁅⁅z, x⁆, y⁆ - ⁅⁅x, y⁆, z⁆) +
          (⁅⁅z, x⁆, y⁆ + ⁅⁅z, x⁆, y⁆ - ⁅⁅x, y⁆, z⁆ - ⁅⁅y, z⁆, x⁆) = 0 := by abel
      rw [hsum, smul_zero]
    · simp only [malcevTriple_apply, map_smul, _root_.LinearMap.smul_apply, smul_smul, ← smul_add]
      congr 1
      have hD := sagleInnerAddEnd_malcevAngle (R := R) u v x y z hs
      have hA := ad_malcevAngle_sub_eq (R := R) ⁅u, v⁆ x y z
      rw [hs ⁅u, v⁆ x y z, hs ⁅u, v⁆ x z y, hs ⁅u, v⁆ y x z, hs ⁅u, v⁆ y z x,
        add_zero, sub_zero, sub_zero] at hA
      rw [malcevAngle_eq_sagleInner_add u v (malcevAngle R M x y z),
        malcevAngle_eq_sagleInner_add u v x, malcevAngle_eq_sagleInner_add u v y,
        malcevAngle_eq_sagleInner_add u v z]
      simp only [map_add, _root_.LinearMap.add_apply]
      rw [hD, show ⁅⁅u, v⁆, malcevAngle R M x y z⁆ =
        malcevAngle R M ⁅⁅u, v⁆, x⁆ y z + malcevAngle R M x ⁅⁅u, v⁆, y⁆ z +
          malcevAngle R M x y ⁅⁅u, v⁆, z⁆ from sub_eq_zero.mp (by rw [← hA]; abel)]
      abel
  bol_id u v x y := by
    have hd := sagleInnerAddEnd_map_lie_of_sagle MalcevRing.add_lie MalcevRing.lie_add
      MalcevRing.lie_self hs u v x y
    have hscale : ∀ z : M, z = ⅟(3 : R) • ((3 : ℕ) • z) := fun z ↦ by
      rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat, ← mul_smul, invOf_mul_self, one_smul]
    simp only [lieBracket_apply, malcevTriple_apply, _root_.MalcevAlgebra.smul_lie,
      _root_.MalcevAlgebra.lie_smul]
    conv_rhs => rw [hscale (⁅⁅x, y⁆, ⁅u, v⁆⁆)]
    rw [← smul_add, ← smul_add, ← smul_sub]
    congr 1
    simp only [malcevAngle_eq_sagleInner_add u v, MalcevRing.add_lie, MalcevRing.lie_add,
      malcevAngle_apply, two_nsmul, three_nsmul]
    rw [hd, MalcevRing.lie_skew ⁅u, v⁆ ⁅x, y⁆, MalcevRing.lie_skew x ⁅⁅u, v⁆, y⁆,
      MalcevRing.lie_skew ⁅u, v⁆ y, MalcevRing.neg_lie]
    abel

/-- Malcev-induced left Bol algebra when `2` and `3` are invertible in `R`. -/
theorem isLeftBol_malcevTriple_of_invertible_two_three [Invertible (2 : R)] [Invertible (3 : R)] :
    PaperLib.LinearMap.IsLeftBol (lieBracket R M) (malcevTriple R M) :=
  isLeftBol_malcevTriple (_root_.MalcevAlgebra.satisfiesSagle_of_invertible_two R)

/-- Malcev-induced left Bol algebra when `M` is additive-torsion-free and `3` is invertible. -/
theorem isLeftBol_malcevTriple_of_isAddTorsionFree [IsAddTorsionFree M] [Invertible (3 : R)] :
    PaperLib.LinearMap.IsLeftBol (lieBracket R M) (malcevTriple R M) :=
  isLeftBol_malcevTriple MalcevRing.satisfiesSagle_of_isAddTorsionFree

/-- Right-invariance of `malcevAngle R M` for any symmetric `lieBracket`-associative form `b`. -/
theorem isRightInvariant_malcevAngle {b : BilinForm R M} (hbs : b.IsSymm)
    (hba : PaperLib.LinearMap.IsMulAssociative b (lieBracket R M)) :
    PaperLib.LinearMap.IsRightInvariant b (malcevAngle R M) :=
  PaperLib.LinearMap.isRightInvariant_malcevAngleMul MalcevRing.lie_self hbs hba

/-- Left-invariance of `malcevAngle R M` for any symmetric `lieBracket`-associative form `b`. -/
theorem isLeftInvariant_malcevAngle {b : BilinForm R M} (hbs : b.IsSymm)
    (hba : PaperLib.LinearMap.IsMulAssociative b (lieBracket R M)) :
    PaperLib.LinearMap.IsLeftInvariant b (malcevAngle R M) :=
  PaperLib.LinearMap.isLeftInvariant_malcevAngleMul MalcevRing.lie_self hbs hba

/-- Every symmetric nondegenerate `lieBracket`-associative bilinear form on a Malcev algebra
makes `(lieBracket R M, malcevTriple R M)` a quadratic Bol algebra when `3` is invertible. -/
theorem isQuadraticBol_malcevTriple [Invertible (3 : R)] {b : BilinForm R M}
    (hbs : b.IsSymm) (hbn : b.Nondegenerate)
    (hba : PaperLib.LinearMap.IsMulAssociative b (lieBracket R M)) :
    PaperLib.LinearMap.IsQuadraticBol (lieBracket R M) (malcevTriple R M) b where
  isSymm := hbs
  nondegenerate := hbn
  mul_assoc := hba
  tri_rightInv x y z u := by
    simp only [malcevTriple_apply, map_smul, _root_.LinearMap.smul_apply, smul_eq_mul]
    rw [isRightInvariant_malcevAngle hbs hba x y z u]

end MalcevBol

end PaperLib.MalcevAlgebra

/-! ### Part 3: Quadratic Alternative Algebras and Split Octonion Bol Witness -/

namespace PaperLib.AltMalcev

section Bridge

variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Canonical `R`-linear map unwrapping `AltMalcev A →ₗ[R] A`. -/
@[expose] def toRingLinearMap : _root_.AltMalcev A →ₗ[R] A where
  toFun := _root_.AltMalcev.toRing
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toRingLinearMap_apply (x : _root_.AltMalcev A) :
    toRingLinearMap R x = _root_.AltMalcev.toRing x := rfl

/-- Transfer of a bilinear form `b` on `A` to `AltMalcev A`. -/
@[expose] def altBilinForm (b : BilinForm R A) : BilinForm R (_root_.AltMalcev A) :=
  b.compl₁₂ (toRingLinearMap R) (toRingLinearMap R)

theorem altBilinForm_def (b : BilinForm R A) (x y : _root_.AltMalcev A) :
    altBilinForm R b x y = b (_root_.AltMalcev.toRing x) (_root_.AltMalcev.toRing y) := rfl

@[simp, grind =] theorem altBilinForm_apply (b : BilinForm R A) (x y : _root_.AltMalcev A) :
    altBilinForm R b x y = b (_root_.AltMalcev.toRing x) (_root_.AltMalcev.toRing y) := rfl

variable {R}

/-- Symmetry of `PaperLib.AltMalcev.altBilinForm` when `b` is symmetric. -/
theorem isSymm_altBilinForm {b : BilinForm R A} (hbs : b.IsSymm) :
    (altBilinForm R b).IsSymm := ⟨fun x y ↦ by simp only [altBilinForm_apply]; exact hbs.eq _ _⟩

/-- Nondegeneracy of `PaperLib.AltMalcev.altBilinForm` when `b` is nondegenerate. -/
theorem nondegenerate_altBilinForm {b : BilinForm R A} (hbn : b.Nondegenerate) :
    (altBilinForm R b).Nondegenerate :=
  ⟨fun x hx ↦ by
      rw [← _root_.AltMalcev.of_toRing x, ← _root_.AltMalcev.of_zero]
      exact congrArg _root_.AltMalcev.of
        (hbn.1 (_root_.AltMalcev.toRing x) fun y ↦ by simpa using hx (_root_.AltMalcev.of y)),
   fun y hy ↦ by
      rw [← _root_.AltMalcev.of_toRing y, ← _root_.AltMalcev.of_zero]
      exact congrArg _root_.AltMalcev.of
        (hbn.2 (_root_.AltMalcev.toRing y) fun x ↦ by simpa using hy (_root_.AltMalcev.of x))⟩

/-- Any symmetric `mul`-associative bilinear form on a non-unital alternative algebra `A`
transfers to a `lieBracket`-associative form on `AltMalcev A`. -/
theorem isMulAssociative_altBilinForm [IsAlternative A] {b : BilinForm R A} (hbs : b.IsSymm)
    (hba : ∀ x y z : A, b (x * y) z = b x (y * z))
    [IsScalarTower R A A] [SMulCommClass R A A] :
    PaperLib.LinearMap.IsMulAssociative (altBilinForm R b)
      (PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev A)) :=
  fun x y z ↦ by
    simp only [PaperLib.MalcevAlgebra.lieBracket_apply, _root_.AltMalcev.lie_def,
      altBilinForm_apply, _root_.AltMalcev.toRing_of]
    set rx := _root_.AltMalcev.toRing x
    set ry := _root_.AltMalcev.toRing y
    set rz := _root_.AltMalcev.toRing z
    have h1 : b (rx * ry - ry * rx) rz = b (rx * ry) rz - b (ry * rx) rz := by
      simp only [map_sub, _root_.LinearMap.sub_apply]
    have h2 : b rx (ry * rz - rz * ry) = b rx (ry * rz) - b rx (rz * ry) := by
      simp only [map_sub]
    have hswap : b (ry * rx) rz = b rx (rz * ry) := by
      rw [hbs.eq (ry * rx) rz, ← hba rz ry rx, hbs.eq (rz * ry) rx]
    rw [h1, h2, hba rx ry rz, hswap]

/-- Quadratic alternative algebra bridge: any symmetric nondegenerate multiplicative-associative
bilinear form on an alternative `R`-algebra `A` equips `AltMalcev A` with a quadratic left Bol
algebra structure whenever `3` is invertible in `R`. -/
theorem isQuadraticBol_malcevTriple [IsAlternative A] [IsScalarTower R A A]
    [SMulCommClass R A A] [Invertible (3 : R)] {b : BilinForm R A}
    (hbs : b.IsSymm) (hbn : b.Nondegenerate) (hba : ∀ x y z : A, b (x * y) z = b x (y * z)) :
    PaperLib.LinearMap.IsLeftBol (PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev A))
        (PaperLib.MalcevAlgebra.malcevTriple R (_root_.AltMalcev A)) ∧
      PaperLib.LinearMap.IsQuadraticBol
        (PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev A))
        (PaperLib.MalcevAlgebra.malcevTriple R (_root_.AltMalcev A)) (altBilinForm R b) :=
  ⟨PaperLib.MalcevAlgebra.isLeftBol_malcevTriple _root_.AltMalcev.satisfiesSagle,
   PaperLib.MalcevAlgebra.isQuadraticBol_malcevTriple (isSymm_altBilinForm hbs)
     (nondegenerate_altBilinForm hbn) (isMulAssociative_altBilinForm hbs hba)⟩

end Bridge

end PaperLib.AltMalcev

namespace PaperLib.Octonion

open TauCeti.Octonion

/-- Trace bilinear form `(x, y) ↦ trace (x * y)` on the split octonions `TauCeti.Octonion R`. -/
@[expose] def traceBilinForm (R : Type*) [CommRing R] : BilinForm R (TauCeti.Octonion R) :=
  mk₂ R (fun x y ↦ trace (x * y))
    (fun _ _ _ ↦ by rw [add_mul, map_add])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul])
    (fun _ _ _ ↦ by rw [mul_add, map_add])
    (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul])

theorem traceBilinForm_def (R : Type*) [CommRing R] (x y : TauCeti.Octonion R) :
    traceBilinForm R x y = trace (x * y) := rfl

@[simp, grind =] theorem traceBilinForm_apply (R : Type*) [CommRing R]
    (x y : TauCeti.Octonion R) : traceBilinForm R x y = trace (x * y) := rfl

/-- Symmetry of `PaperLib.Octonion.traceBilinForm`. -/
theorem isSymm_traceBilinForm (R : Type*) [CommRing R] : (traceBilinForm R).IsSymm :=
  ⟨fun x y ↦ by simp only [traceBilinForm_apply]; exact trace_mul_comm x y⟩

/-- Nondegeneracy of `PaperLib.Octonion.traceBilinForm` over every commutative ring `R`. -/
theorem nondegenerate_traceBilinForm (R : Type*) [CommRing R] :
    (traceBilinForm R).Nondegenerate := by
  refine (isSymm_traceBilinForm R).isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
  have ha := hx ⟨1, 0, 0, 0⟩
  have hb := hx ⟨0, 1, 0, 0⟩
  have hv (i : Fin 3) := hx ⟨0, 0, 0, Pi.single i 1⟩
  have hw (i : Fin 3) := hx ⟨0, 0, Pi.single i 1, 0⟩
  simp only [traceBilinForm_apply, trace_apply, mul_a, mul_b, mul_zero, mul_one, dotProduct_zero,
    add_zero, zero_add, dotProduct_single] at ha hb hv hw
  exact TauCeti.Octonion.ext ha hb (funext fun i ↦ hv i) (funext fun i ↦ hw i)

/-- **Non-Lie quadratic left Bol witness**: over any commutative ring `R` with `(6 : R) ≠ 0` and
`3` invertible (for instance `ℚ` or `ℝ`), `AltMalcev (TauCeti.Octonion R)` is a quadratic left Bol
algebra whose Malcev algebra fails the Jacobi identity and whose binary product is nonzero. -/
theorem isQuadraticBol_nonLie (R : Type*) [CommRing R] [Invertible (3 : R)] (h6 : (6 : R) ≠ 0) :
    PaperLib.LinearMap.IsLeftBol
        (PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev (TauCeti.Octonion R)))
        (PaperLib.MalcevAlgebra.malcevTriple R (_root_.AltMalcev (TauCeti.Octonion R))) ∧
      PaperLib.LinearMap.IsQuadraticBol
        (PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev (TauCeti.Octonion R)))
        (PaperLib.MalcevAlgebra.malcevTriple R (_root_.AltMalcev (TauCeti.Octonion R)))
        (PaperLib.AltMalcev.altBilinForm R (traceBilinForm R)) ∧
      (∃ x y z : _root_.AltMalcev (TauCeti.Octonion R), malcevJacobian x y z ≠ 0) ∧
      (∃ x y : _root_.AltMalcev (TauCeti.Octonion R),
        PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev (TauCeti.Octonion R)) x y ≠ 0) := by
  obtain ⟨hbol, hquad⟩ :=
    PaperLib.AltMalcev.isQuadraticBol_malcevTriple (R := R) (A := TauCeti.Octonion R)
      (isSymm_traceBilinForm R) (nondegenerate_traceBilinForm R)
      (fun x y z ↦ by simp only [traceBilinForm_apply]; exact trace_mul_assoc x y z)
  obtain ⟨x, y, z, hj⟩ := exists_malcevJacobian_ne_zero h6
  have hmul : ∃ a b : _root_.AltMalcev (TauCeti.Octonion R),
      PaperLib.MalcevAlgebra.lieBracket R (_root_.AltMalcev (TauCeti.Octonion R)) a b ≠ 0 := by
    refine ⟨_root_.AltMalcev.of ⟨1, 0, 0, 0⟩, _root_.AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩,
      fun h ↦ h6 ?_⟩
    have hv := congrArg (fun w : TauCeti.Octonion R ↦ w.v 0) (congrArg _root_.AltMalcev.toRing h)
    simp only [PaperLib.MalcevAlgebra.lieBracket_apply, _root_.AltMalcev.lie_def,
      _root_.AltMalcev.toRing_of, _root_.AltMalcev.toRing_zero, sub_v, mul_v, zero_v, Pi.sub_apply,
      Pi.zero_apply, one_smul, zero_smul, smul_zero, add_zero, cross_self, Matrix.cons_val_zero,
      sub_zero] at hv
    rw [← mul_one (6 : R), hv, mul_zero]
  exact ⟨hbol, hquad, ⟨x, y, z, hj⟩, hmul⟩

end PaperLib.Octonion

/-! ### Part 4: Two-Dimensional Type II(i) Non-Lie Non-Malcev Left Bol Witness -/

namespace PaperLib.BolAlgebra

section Witness

variable (R : Type*) [CommRing R]

/-- Binary multiplication on `Fin 2 → R` for the two-dimensional Type II(i) left Bol algebra:
`e₀ * e₁ = e₁`. -/
@[expose] def typeIIiMul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  mk₂ R (fun x y ↦ ![0, x 0 * y 1 - x 1 * y 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring)

theorem typeIIiMul_def (x y : Fin 2 → R) :
    typeIIiMul R x y = ![0, x 0 * y 1 - x 1 * y 0] := rfl

@[simp, grind =] theorem typeIIiMul_apply (x y : Fin 2 → R) :
    typeIIiMul R x y = ![0, x 0 * y 1 - x 1 * y 0] := rfl

/-- Ternary bracket on `Fin 2 → R` for the two-dimensional Type II(i) (`ε = 1, β = 1`) left Bol
algebra: `tri e₀ e₁ e₀ = e₁`, `tri e₀ e₁ e₁ = e₀`. -/
@[expose] def typeIIiTri : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun u := mk₂ R (fun v w ↦ (u 0 * v 1 - u 1 * v 0) • ![w 1, w 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ funext fun i ↦ by
    fin_cases i <;> simp <;> ring
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ funext fun i ↦ by
    fin_cases i <;> simp <;> ring

theorem typeIIiTri_def (u v w : Fin 2 → R) :
    typeIIiTri R u v w = (u 0 * v 1 - u 1 * v 0) • ![w 1, w 0] := rfl

@[simp, grind =] theorem typeIIiTri_apply (u v w : Fin 2 → R) :
    typeIIiTri R u v w = (u 0 * v 1 - u 1 * v 0) • ![w 1, w 0] := rfl

/-- The Type II(i) (`ε = 1, β = 1`) algebra on `Fin 2 → R` is a left Bol algebra over every
commutative ring `R`. -/
theorem isLeftBol_typeIIi : PaperLib.LinearMap.IsLeftBol (typeIIiMul R) (typeIIiTri R) := by
  rw [PaperLib.LinearMap.isLeftBol_iff]
  refine ⟨fun x ↦ ?_, fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_, fun u v x y ↦ ?_⟩
  · ext i; fin_cases i <;> simp; ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring

/-- Non-vanishing of the binary product, non-Lieness, and (whenever `(3 : R) ≠ 0`) non-Malcevness
of `typeIIi` over any nontrivial commutative ring `R`. -/
theorem typeIIi_nonLie_nonMalcev [Nontrivial R] :
    typeIIiMul R ![1, 0] ![0, 1] ≠ 0 ∧
      typeIIiTri R ![1, 0] ![0, 1] ![0, 1] ≠
        typeIIiMul R (typeIIiMul R ![1, 0] ![0, 1]) ![0, 1] ∧
      ((3 : R) ≠ 0 →
        (3 : ℕ) • typeIIiTri R ≠ PaperLib.LinearMap.malcevAngleMul (typeIIiMul R)) := by
  refine ⟨fun h ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h 1),
    fun h ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h 0),
    fun h3 h ↦ h3 ?_⟩
  have h011 := congrFun (DFunLike.congr_fun
    (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0]) ![0, 1]) ![0, 1]) 0
  simpa using h011

end Witness

end PaperLib.BolAlgebra
