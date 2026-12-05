module

public import PaperLib.Algebra.Lie.YangBaxter
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.FinCases

/-!
# Left and Right Bol Algebras, Invariant Forms, and Quadratic Structures

Foundational theory of left and right Bol algebras over arbitrary commutative rings `R`:

1. **Left and right Bol algebras, inner operators, morphisms, and equivalences**:
   `PaperLib.LinearMap.IsLeftBol`, `PaperLib.LinearMap.IsRightBol`,
   `PaperLib.LinearMap.rightBolOppTri`, `PaperLib.LinearMap.isRightBol_opp_iff_isLeftBol`,
   `PaperLib.LinearMap.ltsLeftMul`, `PaperLib.LinearMap.ltsRightMul`,
   `PaperLib.LinearMap.bolR`, `PaperLib.BolAlgebra.LeftBolHom`, and
   `PaperLib.BolAlgebra.LeftBolEquiv`.
2. **Helgason's four-tensor curvature symmetry**:
   `PaperLib.LinearMap.two_nsmul_sub_eq_zero_of_curvature`,
   `PaperLib.LinearMap.curvature_swap_of_invertible_two`,
   `PaperLib.LinearMap.curvature_swap_of_isAddTorsionFree`.
3. **Invariant bilinear forms and quadratic Bol algebras**:
   `PaperLib.LinearMap.IsMulAssociative`, `PaperLib.LinearMap.IsRightInvariant`,
   `PaperLib.LinearMap.IsLeftInvariant`,
   `PaperLib.LinearMap.IsRightInvariant.isLeftInvariant`,
   `PaperLib.LinearMap.two_smul_sub_eq_zero_of_isLeftInvariant`, converse invariance criteria,
   and `PaperLib.LinearMap.IsQuadraticBol` with equivalence transfer.
4. **Euclidean Lie triple system witness**: `PaperLib.BolAlgebra.euclideanLtsTri`,
   `PaperLib.BolAlgebra.euclideanDotForm`,
   `PaperLib.BolAlgebra.isLeftBol_zero_euclideanLtsTri`,
   `PaperLib.BolAlgebra.isQuadraticBol_euclideanLts`.

## Main declarations

* `PaperLib.LinearMap.IsLeftBol`, `PaperLib.LinearMap.IsRightBol`,
  `PaperLib.LinearMap.rightBolOppTri`, `PaperLib.LinearMap.isRightBol_opp_iff_isLeftBol`,
  `PaperLib.LinearMap.ltsLeftMul`, `PaperLib.LinearMap.ltsRightMul`,
  `PaperLib.LinearMap.bolR`, `PaperLib.BolAlgebra.LeftBolHom`,
  `PaperLib.BolAlgebra.LeftBolEquiv`
* `PaperLib.LinearMap.two_nsmul_sub_eq_zero_of_curvature`,
  `PaperLib.LinearMap.curvature_swap_of_invertible_two`,
  `PaperLib.LinearMap.curvature_swap_of_isAddTorsionFree`
* `PaperLib.LinearMap.IsMulAssociative`, `PaperLib.LinearMap.IsRightInvariant`,
  `PaperLib.LinearMap.IsLeftInvariant`,
  `PaperLib.LinearMap.two_smul_sub_eq_zero_of_isLeftInvariant`,
  `PaperLib.LinearMap.IsQuadraticBol`
* `PaperLib.BolAlgebra.euclideanLtsTri`, `PaperLib.BolAlgebra.euclideanDotForm`,
  `PaperLib.BolAlgebra.isLeftBol_zero_euclideanLtsTri`,
  `PaperLib.BolAlgebra.isQuadraticBol_euclideanLts`
-/

public section

open _root_.LinearMap (BilinForm IsLieTripleSystem isLieTripleSystem_iff rightMul mk₂ mk₂_apply)

/-! ### Part 1: Left and Right Bol Algebras, Inner Operators, and Morphisms -/

namespace PaperLib.LinearMap

section BolDefinitions

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

private lemma mul_add_swap_of_self {mul : T →ₗ[R] T →ₗ[R] T} (h : ∀ x : T, mul x x = 0)
    (x y : T) : mul x y + mul y x = 0 := by
  have hxy := h (x + y)
  simp only [map_add, _root_.LinearMap.add_apply, h x, h y, zero_add, add_zero] at hxy
  rw [← hxy]; abel

private lemma mul_skew_of_self {mul : T →ₗ[R] T →ₗ[R] T} (h : ∀ x : T, mul x x = 0)
    (x y : T) : mul x y = -mul y x :=
  eq_neg_of_add_eq_zero_left (mul_add_swap_of_self h x y)

/-- A *left Bol algebra* structure on an `R`-module `T` consists of an `R`-bilinear product `mul`
and an `R`-trilinear bracket `tri` such that `mul` is alternating, `tri` is a Lie triple system,
and `tri u v` acts as a Bol pseudoderivation of `mul` with companion `mul u v`. -/
class IsLeftBol (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) : Prop where
  /-- Alternating law `mul x x = 0`. -/
  mul_self : ∀ x : T, mul x x = 0
  /-- Lie triple system axioms for `tri`. -/
  toIsLieTripleSystem : IsLieTripleSystem tri
  /-- Left Bol identity relating `tri` and `mul`. -/
  bol_id : ∀ u v x y : T,
    tri u v (mul x y) =
      mul (tri u v x) y + mul x (tri u v y) + tri x y (mul u v) - mul (mul x y) (mul u v)

/-- Unfolding of `PaperLib.LinearMap.IsLeftBol` in terms of `LinearMap.IsLieTripleSystem`. -/
theorem isLeftBol_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsLeftBol mul tri ↔ (∀ x : T, mul x x = 0) ∧ IsLieTripleSystem tri ∧ ∀ u v x y : T,
      tri u v (mul x y) =
        mul (tri u v x) y + mul x (tri u v y) + tri x y (mul u v) - mul (mul x y) (mul u v) :=
  ⟨fun h ↦ ⟨h.mul_self, h.toIsLieTripleSystem, h.bol_id⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Complete pointwise characterization of `PaperLib.LinearMap.IsLeftBol`. -/
@[grind =] theorem isLeftBol_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsLeftBol mul tri ↔ (∀ x : T, mul x x = 0) ∧ (∀ x z : T, tri x x z = 0) ∧
      (∀ x y z : T, tri x y z + tri y z x + tri z x y = 0) ∧
      (∀ u v x y z : T,
        tri u v (tri x y z) = tri (tri u v x) y z + tri x (tri u v y) z + tri x y (tri u v z)) ∧
      (∀ u v x y : T, tri u v (mul x y) =
        mul (tri u v x) y + mul x (tri u v y) + tri x y (mul u v) - mul (mul x y) (mul u v)) := by
  simp only [isLeftBol_def, isLieTripleSystem_iff, and_assoc]

namespace IsLeftBol

variable {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}

/-- Polarized skew-symmetry `mul x y + mul y x = 0` in a left Bol algebra. -/
theorem mul_add_swap (h : IsLeftBol mul tri) (x y : T) : mul x y + mul y x = 0 :=
  mul_add_swap_of_self h.mul_self x y

/-- Skew-symmetry `mul x y = -mul y x` of the binary product in a left Bol algebra. -/
theorem mul_skew (h : IsLeftBol mul tri) (x y : T) : mul x y = -mul y x :=
  mul_skew_of_self h.mul_self x y

/-- Left diagonal vanishing `tri x x z = 0` in a left Bol algebra. -/
theorem tri_self_left (h : IsLeftBol mul tri) (x z : T) : tri x x z = 0 :=
  h.toIsLieTripleSystem.1 x z

/-- Skew-symmetry in the first two arguments of `tri` in a left Bol algebra. -/
theorem tri_skew_left (h : IsLeftBol mul tri) (x y z : T) : tri y x z = -tri x y z :=
  h.toIsLieTripleSystem.swap_left x y z

/-- Cyclic Jacobi identity for `tri` in a left Bol algebra. -/
theorem tri_cycle (h : IsLeftBol mul tri) (x y z : T) :
    tri x y z + tri y z x + tri z x y = 0 := h.toIsLieTripleSystem.2.1 x y z

/-- Left derivation law for `tri` in a left Bol algebra. -/
theorem tri_deriv (h : IsLeftBol mul tri) (u v x y z : T) :
    tri u v (tri x y z) = tri (tri u v x) y z + tri x (tri u v y) z + tri x y (tri u v z) :=
  h.toIsLieTripleSystem.2.2 u v x y z

/-- Constructs `PaperLib.LinearMap.IsLeftBol` from skew-symmetry whenever `T` has no `2`-torsion. -/
theorem of_skew (h2 : ∀ t : T, (2 : ℕ) • t = 0 → t = 0)
    (hmul : ∀ x y : T, mul x y = -mul y x) (htri : ∀ x y z : T, tri x y z = -tri y x z)
    (hcyc : ∀ x y z : T, tri x y z + tri y z x + tri z x y = 0)
    (hderiv : ∀ u v x y z : T,
      tri u v (tri x y z) = tri (tri u v x) y z + tri x (tri u v y) z + tri x y (tri u v z))
    (hbol : ∀ u v x y : T, tri u v (mul x y) =
      mul (tri u v x) y + mul x (tri u v y) + tri x y (mul u v) - mul (mul x y) (mul u v)) :
    IsLeftBol mul tri where
  mul_self x := h2 (mul x x) (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (hmul x x))
  toIsLieTripleSystem :=
    ⟨fun x z ↦ h2 (tri x x z) (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (htri x x z)),
     hcyc, hderiv⟩
  bol_id := hbol

/-- Constructs `PaperLib.LinearMap.IsLeftBol` from skew-symmetry when `2` is invertible in `R`. -/
theorem of_skew_of_invertible_two [Invertible (2 : R)]
    (hmul : ∀ x y : T, mul x y = -mul y x) (htri : ∀ x y z : T, tri x y z = -tri y x z)
    (hcyc : ∀ x y z : T, tri x y z + tri y z x + tri z x y = 0)
    (hderiv : ∀ u v x y z : T,
      tri u v (tri x y z) = tri (tri u v x) y z + tri x (tri u v y) z + tri x y (tri u v z))
    (hbol : ∀ u v x y : T, tri u v (mul x y) =
      mul (tri u v x) y + mul x (tri u v y) + tri x y (mul u v) - mul (mul x y) (mul u v)) :
    IsLeftBol mul tri :=
  of_skew (fun t ht ↦ by
    have ht' : (2 : R) • t = 0 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul R 2 t).trans ht
    calc t = (⅟(2 : R) * (2 : R)) • t := by rw [invOf_mul_self, one_smul]
      _ = ⅟(2 : R) • ((2 : R) • t) := mul_smul _ _ _
      _ = 0 := by rw [ht', smul_zero]) hmul htri hcyc hderiv hbol

/-- Constructs `PaperLib.LinearMap.IsLeftBol` from skew-symmetry when `T` is
additive-torsion-free. -/
theorem of_skew_of_isAddTorsionFree [IsAddTorsionFree T]
    (hmul : ∀ x y : T, mul x y = -mul y x) (htri : ∀ x y z : T, tri x y z = -tri y x z)
    (hcyc : ∀ x y z : T, tri x y z + tri y z x + tri z x y = 0)
    (hderiv : ∀ u v x y z : T,
      tri u v (tri x y z) = tri (tri u v x) y z + tri x (tri u v y) z + tri x y (tri u v z))
    (hbol : ∀ u v x y : T, tri u v (mul x y) =
      mul (tri u v x) y + mul x (tri u v y) + tri x y (mul u v) - mul (mul x y) (mul u v)) :
    IsLeftBol mul tri :=
  of_skew (fun t ht ↦ eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
    (AddCommute.zero_right t) (by rw [ht, smul_zero])) hmul htri hcyc hderiv hbol

end IsLeftBol

/-- A *right Bol algebra* structure on an `R`-module `T`, dual to `PaperLib.LinearMap.IsLeftBol`
via opposite binary product and reversed negated ternary bracket. -/
class IsRightBol (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) : Prop where
  /-- Alternating law `mul x x = 0`. -/
  mul_self : ∀ x : T, mul x x = 0
  /-- Right diagonal vanishing `tri x y y = 0`. -/
  tri_self_right : ∀ x y : T, tri x y y = 0
  /-- Cyclic Jacobi identity for `tri`. -/
  tri_cycle : ∀ x y z : T, tri x y z + tri y z x + tri z x y = 0
  /-- Right derivation law for `tri`. -/
  tri_deriv_right : ∀ x y z u v : T,
    tri (tri x y z) u v = tri (tri x u v) y z + tri x (tri y u v) z + tri x y (tri z u v)
  /-- Right Bol identity relating `tri` and `mul`. -/
  bol_id : ∀ x y u v : T, tri (mul x y) u v =
    mul (tri x u v) y + mul x (tri y u v) + tri (mul u v) x y - mul (mul u v) (mul x y)

/-- Definitional unfolding of `PaperLib.LinearMap.IsRightBol`. -/
theorem isRightBol_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsRightBol mul tri ↔ (∀ x : T, mul x x = 0) ∧ (∀ x y : T, tri x y y = 0) ∧
      (∀ x y z : T, tri x y z + tri y z x + tri z x y = 0) ∧
      (∀ x y z u v : T,
        tri (tri x y z) u v = tri (tri x u v) y z + tri x (tri y u v) z + tri x y (tri z u v)) ∧
      (∀ x y u v : T, tri (mul x y) u v =
        mul (tri x u v) y + mul x (tri y u v) + tri (mul u v) x y - mul (mul u v) (mul x y)) :=
  ⟨fun h ↦ ⟨h.mul_self, h.tri_self_right, h.tri_cycle, h.tri_deriv_right, h.bol_id⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Pointwise characterization of `PaperLib.LinearMap.IsRightBol`. -/
@[grind =] theorem isRightBol_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsRightBol mul tri ↔ (∀ x : T, mul x x = 0) ∧ (∀ x y : T, tri x y y = 0) ∧
      (∀ x y z : T, tri x y z + tri y z x + tri z x y = 0) ∧
      (∀ x y z u v : T,
        tri (tri x y z) u v = tri (tri x u v) y z + tri x (tri y u v) z + tri x y (tri z u v)) ∧
      (∀ x y u v : T, tri (mul x y) u v =
        mul (tri x u v) y + mul x (tri y u v) + tri (mul u v) x y - mul (mul u v) (mul x y)) :=
  isRightBol_def mul tri

/-- Skew-symmetry `mul x y = -mul y x` in a right Bol algebra. -/
theorem IsRightBol.mul_skew {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (h : IsRightBol mul tri) (x y : T) : mul x y = -mul y x :=
  mul_skew_of_self h.mul_self x y

/-- Skew-symmetry in the last two arguments of `tri` in a right Bol algebra. -/
theorem IsRightBol.tri_skew_right {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (h : IsRightBol mul tri) (x y z : T) :
    tri x z y = -tri x y z := by
  have hxyz := h.tri_self_right x (y + z)
  simp only [map_add, LinearMap.add_apply, h.tri_self_right x y, h.tri_self_right x z,
    zero_add, add_zero] at hxyz
  exact eq_neg_of_add_eq_zero_left hxyz

/-- Opposite right-Bol ternary bracket `(z, x, y) ↦ -tri x y z`. -/
@[expose] def rightBolOppTri (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    T →ₗ[R] T →ₗ[R] T →ₗ[R] T where
  toFun z := _root_.LinearMap.mk₂ R (fun x y ↦ -tri x y z)
    (fun _ _ _ ↦ by simp only [map_add, _root_.LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, _root_.LinearMap.smul_apply, smul_neg])
    (fun _ _ _ ↦ by simp only [map_add, _root_.LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, _root_.LinearMap.smul_apply, smul_neg])
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.add_apply, mk₂_apply, map_add]; abel
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp only [_root_.LinearMap.smul_apply, mk₂_apply, map_smul, RingHom.id_apply, smul_neg]

/-- Definitional unfolding of `PaperLib.LinearMap.rightBolOppTri`. -/
theorem rightBolOppTri_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (z x y : T) :
    rightBolOppTri tri z x y = -tri x y z := rfl

/-- Pointwise evaluation of `PaperLib.LinearMap.rightBolOppTri`. -/
@[simp, grind =] theorem rightBolOppTri_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (z x y : T) :
    rightBolOppTri tri z x y = -tri x y z := rfl

/-- Opposite correspondence between left Bol algebras `(mul, tri)` and right Bol algebras
`(-mul, rightBolOppTri tri)`. -/
theorem isRightBol_opp_iff_isLeftBol (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsRightBol (-mul) (rightBolOppTri tri) ↔ IsLeftBol mul tri := by
  rw [isRightBol_iff, isLeftBol_iff]
  have hneg : ∀ m : T →ₗ[R] T →ₗ[R] T, (∀ x : T, (-m) x x = 0) ↔ ∀ x : T, m x x = 0 := fun m ↦ by
    simp only [_root_.LinearMap.neg_apply, neg_eq_zero]
  refine ⟨fun ⟨hm, hs, hc, hd, hb⟩ ↦ ?_, fun ⟨hm, hs, hc, hd, hb⟩ ↦ ?_⟩
  · have hm' : ∀ x : T, mul x x = 0 := (hneg mul).mp hm
    refine ⟨hm', fun x z ↦ neg_eq_zero.mp (hs z x), fun x y z ↦ ?_, fun u v x y z ↦ ?_,
      fun u v x y ↦ ?_⟩
    · have h := hc z x y; simp only [rightBolOppTri_apply] at h; rw [← neg_eq_zero, ← h]; abel
    · have h := hd z x y u v
      simp only [rightBolOppTri_apply, map_neg, _root_.LinearMap.neg_apply, neg_neg] at h
      rw [h]; abel
    · have h := hb x y u v
      simp only [rightBolOppTri_apply, _root_.LinearMap.neg_apply, map_neg, neg_neg,
        sub_neg_eq_add] at h
      rw [h, mul_skew_of_self hm' (mul u v) (mul x y)]; abel
  · refine ⟨(hneg mul).mpr hm, fun x y ↦ by simp [hs y x], fun x y z ↦ ?_,
      fun x y z u v ↦ ?_, fun x y u v ↦ ?_⟩
    · simp only [rightBolOppTri_apply]; have h := hc z x y; rw [← neg_eq_zero, ← h]; abel
    · simp only [rightBolOppTri_apply, map_neg, _root_.LinearMap.neg_apply, neg_neg]
      rw [hd u v y z x]; abel
    · simp only [rightBolOppTri_apply, _root_.LinearMap.neg_apply, map_neg, neg_neg,
        sub_neg_eq_add]
      rw [hb u v x y, mul_skew_of_self hm (mul u v) (mul x y)]; abel

/-- Left multiplication operator `L(u, v) : w ↦ tri u v w` on a ternary module. -/
@[expose] def ltsLeftMul (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    T →ₗ[R] T →ₗ[R] Module.End R T := tri

/-- Definitional unfolding of `PaperLib.LinearMap.ltsLeftMul`. -/
theorem ltsLeftMul_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v : T) :
    ltsLeftMul tri u v = tri u v := rfl

/-- Pointwise evaluation of `PaperLib.LinearMap.ltsLeftMul`. -/
@[simp, grind =] theorem ltsLeftMul_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v w : T) :
    ltsLeftMul tri u v w = tri u v w := rfl

/-- Right ternary multiplication operator `R(u, v) : w ↦ tri w u v`. -/
@[expose] def ltsRightMul (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v : T) : Module.End R T where
  toFun w := tri w u v
  map_add' _ _ := by simp only [map_add, _root_.LinearMap.add_apply]
  map_smul' _ _ := by simp only [map_smul, _root_.LinearMap.smul_apply, RingHom.id_apply]

/-- Definitional unfolding of `PaperLib.LinearMap.ltsRightMul`. -/
theorem ltsRightMul_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v : T) :
    ltsRightMul tri u v =
      { toFun := fun w ↦ tri w u v
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp } := rfl

/-- Pointwise evaluation of `PaperLib.LinearMap.ltsRightMul`. -/
@[simp, grind =] theorem ltsRightMul_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (u v w : T) :
    ltsRightMul tri u v w = tri w u v := rfl

/-- The Bol companion endomorphism `R_Bol(w, χ) = ltsRightMul tri w χ - rightMul mul χ ∘ R_w`. -/
@[expose] def bolR (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (mul : T →ₗ[R] T →ₗ[R] T) (w chi : T) :
    Module.End R T :=
  ltsRightMul tri w chi - (rightMul mul chi).comp (rightMul mul w)

/-- Definitional unfolding of `PaperLib.LinearMap.bolR`. -/
theorem bolR_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (mul : T →ₗ[R] T →ₗ[R] T) (w chi : T) :
    bolR tri mul w chi = ltsRightMul tri w chi - (rightMul mul chi).comp (rightMul mul w) := rfl

/-- Pointwise evaluation of `PaperLib.LinearMap.bolR`. -/
@[simp, grind =] theorem bolR_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (mul : T →ₗ[R] T →ₗ[R] T)
    (w chi x : T) : bolR tri mul w chi x = tri x w chi - mul (mul x w) chi := rfl

end BolDefinitions

end PaperLib.LinearMap

namespace PaperLib.BolAlgebra

section HomAndEquiv

variable {R T₁ T₂ T₃ T₄ : Type*} [CommRing R]
variable [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
variable [AddCommGroup T₃] [Module R T₃] [AddCommGroup T₄] [Module R T₄]

/-- Bundled `R`-linear homomorphism preserving binary multiplication `mul` and ternary bracket
`tri`. -/
structure LeftBolHom (mul₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁) (tri₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁ →ₗ[R] T₁)
    (mul₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂) (tri₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂ →ₗ[R] T₂)
    extends T₁ →ₗ[R] T₂ where
  /-- Compatibility with the binary product `mul`. -/
  map_mul' : ∀ x y : T₁, toFun (mul₁ x y) = mul₂ (toFun x) (toFun y)
  /-- Compatibility with the ternary bracket `tri`. -/
  map_tri' : ∀ x y z : T₁, toFun (tri₁ x y z) = tri₂ (toFun x) (toFun y) (toFun z)

namespace LeftBolHom

variable {mul₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁} {tri₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁ →ₗ[R] T₁}
variable {mul₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂} {tri₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂ →ₗ[R] T₂}
variable {mul₃ : T₃ →ₗ[R] T₃ →ₗ[R] T₃} {tri₃ : T₃ →ₗ[R] T₃ →ₗ[R] T₃ →ₗ[R] T₃}
variable {mul₄ : T₄ →ₗ[R] T₄ →ₗ[R] T₄} {tri₄ : T₄ →ₗ[R] T₄ →ₗ[R] T₄ →ₗ[R] T₄}

attribute [coe] LeftBolHom.toLinearMap

/-- Coercion from `LeftBolHom` to `LinearMap`. -/
instance instCoeToLinearMap : CoeOut (LeftBolHom mul₁ tri₁ mul₂ tri₂) (T₁ →ₗ[R] T₂) :=
  ⟨LeftBolHom.toLinearMap⟩

/-- `FunLike` instance on `LeftBolHom`. -/
instance instFunLike : FunLike (LeftBolHom mul₁ tri₁ mul₂ tri₂) T₁ T₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact _root_.LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LeftBolHom`. -/
instance instLinearMapClass :
    LinearMapClass (LeftBolHom mul₁ tri₁ mul₂ tri₂) R T₁ T₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : LeftBolHom mul₁ tri₁ mul₂ tri₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : LeftBolHom mul₁ tri₁ mul₂ tri₂) :
    ⇑(f : T₁ →ₗ[R] T₂) = f := rfl

@[simp] theorem mk_apply (f : T₁ →ₗ[R] T₂) (hm ht) (x : T₁) :
    (⟨f, hm, ht⟩ : LeftBolHom mul₁ tri₁ mul₂ tri₂) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : T₁ →ₗ[R] T₂) (hm ht) :
    ((⟨f, hm, ht⟩ : LeftBolHom mul₁ tri₁ mul₂ tri₂) : T₁ →ₗ[R] T₂) = f := rfl

@[simp, grind =] theorem map_mul (f : LeftBolHom mul₁ tri₁ mul₂ tri₂) (x y : T₁) :
    f (mul₁ x y) = mul₂ (f x) (f y) := f.map_mul' x y

@[simp, grind =] theorem map_tri (f : LeftBolHom mul₁ tri₁ mul₂ tri₂) (x y z : T₁) :
    f (tri₁ x y z) = tri₂ (f x) (f y) (f z) := f.map_tri' x y z

@[ext] theorem ext {f g : LeftBolHom mul₁ tri₁ mul₂ tri₂} (h : ∀ x : T₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Identity `LeftBolHom`. -/
@[expose] def id : LeftBolHom mul₁ tri₁ mul₁ tri₁ :=
  ⟨_root_.LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, norm_cast] theorem coe_id : ⇑(id : LeftBolHom mul₁ tri₁ mul₁ tri₁) = _root_.id := rfl

theorem id_apply (x : T₁) : (id : LeftBolHom mul₁ tri₁ mul₁ tri₁) x = x := rfl

@[simp] theorem toLinearMap_id :
    ((id : LeftBolHom mul₁ tri₁ mul₁ tri₁) : T₁ →ₗ[R] T₁) = _root_.LinearMap.id := rfl

instance instZero : Zero (LeftBolHom mul₁ tri₁ mul₂ tri₂) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩

@[simp] theorem zero_apply (x : T₁) : (0 : LeftBolHom mul₁ tri₁ mul₂ tri₂) x = 0 := rfl

instance instInhabited : Inhabited (LeftBolHom mul₁ tri₁ mul₂ tri₂) := ⟨0⟩

/-- Composition of `LeftBolHom`s. -/
@[expose] def comp (f : LeftBolHom mul₂ tri₂ mul₃ tri₃) (g : LeftBolHom mul₁ tri₁ mul₂ tri₂) :
    LeftBolHom mul₁ tri₁ mul₃ tri₃ :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

@[simp, norm_cast] theorem coe_comp (f : LeftBolHom mul₂ tri₂ mul₃ tri₃)
    (g : LeftBolHom mul₁ tri₁ mul₂ tri₂) : ⇑(f.comp g) = f ∘ g := rfl

theorem comp_apply (f : LeftBolHom mul₂ tri₂ mul₃ tri₃) (g : LeftBolHom mul₁ tri₁ mul₂ tri₂)
    (x : T₁) : f.comp g x = f (g x) := rfl

@[simp] theorem toLinearMap_comp (f : LeftBolHom mul₂ tri₂ mul₃ tri₃)
    (g : LeftBolHom mul₁ tri₁ mul₂ tri₂) :
    (f.comp g : T₁ →ₗ[R] T₃) = (f : T₂ →ₗ[R] T₃).comp (g : T₁ →ₗ[R] T₂) := rfl

@[simp] theorem comp_id (f : LeftBolHom mul₁ tri₁ mul₂ tri₂) : f.comp id = f := rfl

@[simp] theorem id_comp (f : LeftBolHom mul₁ tri₁ mul₂ tri₂) : id.comp f = f := rfl

theorem comp_assoc (f : LeftBolHom mul₃ tri₃ mul₄ tri₄) (g : LeftBolHom mul₂ tri₂ mul₃ tri₃)
    (h : LeftBolHom mul₁ tri₁ mul₂ tri₂) : (f.comp g).comp h = f.comp (g.comp h) := rfl

end LeftBolHom

/-- Bundled `R`-linear equivalence preserving binary multiplication `mul` and ternary bracket
`tri`. -/
structure LeftBolEquiv (mul₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁) (tri₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁ →ₗ[R] T₁)
    (mul₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂) (tri₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂ →ₗ[R] T₂)
    extends T₁ ≃ₗ[R] T₂ where
  /-- Compatibility with the binary product `mul`. -/
  map_mul' : ∀ x y : T₁, toFun (mul₁ x y) = mul₂ (toFun x) (toFun y)
  /-- Compatibility with the ternary bracket `tri`. -/
  map_tri' : ∀ x y z : T₁, toFun (tri₁ x y z) = tri₂ (toFun x) (toFun y) (toFun z)

namespace LeftBolEquiv

variable {mul₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁} {tri₁ : T₁ →ₗ[R] T₁ →ₗ[R] T₁ →ₗ[R] T₁}
variable {mul₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂} {tri₂ : T₂ →ₗ[R] T₂ →ₗ[R] T₂ →ₗ[R] T₂}
variable {mul₃ : T₃ →ₗ[R] T₃ →ₗ[R] T₃} {tri₃ : T₃ →ₗ[R] T₃ →ₗ[R] T₃ →ₗ[R] T₃}

/-- Underlying `LeftBolHom` of a `LeftBolEquiv`. -/
@[expose] def toLeftBolHom (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) :
    LeftBolHom mul₁ tri₁ mul₂ tri₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_mul', e.map_tri'⟩
attribute [coe] LeftBolEquiv.toLinearEquiv
instance instCoeToLinearEquiv :
    CoeOut (LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (T₁ ≃ₗ[R] T₂) :=
  ⟨LeftBolEquiv.toLinearEquiv⟩

instance instEquivLike : EquivLike (LeftBolEquiv mul₁ tri₁ mul₂ tri₂) T₁ T₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

instance instLinearEquivClass :
    LinearEquivClass (LeftBolEquiv mul₁ tri₁ mul₂ tri₂) R T₁ T₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) :
    ⇑(e : T₁ ≃ₗ[R] T₂) = e := rfl

@[simp] theorem coe_toLeftBolHom (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) :
    ⇑e.toLeftBolHom = e := rfl

theorem toLeftBolHom_apply (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (x : T₁) :
    e.toLeftBolHom x = e x := rfl

@[simp] theorem mk_apply (e : T₁ ≃ₗ[R] T₂) (hm ht) (x : T₁) :
    (⟨e, hm, ht⟩ : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) x = e x := rfl

@[simp, grind =] theorem map_mul (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (x y : T₁) :
    e (mul₁ x y) = mul₂ (e x) (e y) := e.map_mul' x y

@[simp, grind =] theorem map_tri (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (x y z : T₁) :
    e (tri₁ x y z) = tri₂ (e x) (e y) (e z) := e.map_tri' x y z

@[ext] theorem ext {e₁ e₂ : LeftBolEquiv mul₁ tri₁ mul₂ tri₂} (h : ∀ x : T₁, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Identity `LeftBolEquiv`. -/
@[expose] def refl : LeftBolEquiv mul₁ tri₁ mul₁ tri₁ :=
  ⟨LinearEquiv.refl R T₁, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Alias for `LeftBolEquiv.refl`. -/
abbrev id : LeftBolEquiv mul₁ tri₁ mul₁ tri₁ := refl

@[simp] theorem refl_apply (x : T₁) : (refl : LeftBolEquiv mul₁ tri₁ mul₁ tri₁) x = x := rfl

@[simp] theorem toLeftBolHom_refl :
    (refl : LeftBolEquiv mul₁ tri₁ mul₁ tri₁).toLeftBolHom = LeftBolHom.id := rfl

instance instInhabited : Inhabited (LeftBolEquiv mul₁ tri₁ mul₁ tri₁) := ⟨refl⟩

/-- Inverse of a `LeftBolEquiv`. -/
@[expose, symm] def symm (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) :
    LeftBolEquiv mul₂ tri₂ mul₁ tri₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm (mul₂ x y)) = mul₂ x y :=
      e.toLinearEquiv.apply_symm_apply (mul₂ x y)
    change e (e.toLinearEquiv.symm (mul₂ x y)) =
      e (mul₁ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hxy, e.map_mul, hx, hy]
  map_tri' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    have hxyz : e (e.toLinearEquiv.symm (tri₂ x y z)) = tri₂ x y z :=
      e.toLinearEquiv.apply_symm_apply (tri₂ x y z)
    change e (e.toLinearEquiv.symm (tri₂ x y z)) =
      e (tri₁ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    rw [hxyz, e.map_tri, hx, hy, hz]

@[simp] theorem symm_apply_apply (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (x : T₁) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (x : T₂) :
    e (e.symm x) = x := e.toLinearEquiv.apply_symm_apply x

@[simp] theorem toLinearEquiv_symm (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) :
    (e.symm : T₂ ≃ₗ[R] T₁) = (e : T₁ ≃ₗ[R] T₂).symm := rfl

theorem symm_apply (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (x : T₂) :
    e.symm x = e.toLinearEquiv.symm x := rfl

@[simp] theorem symm_symm (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl : LeftBolEquiv mul₁ tri₁ mul₁ tri₁).symm = refl := rfl

/-- Composition of `LeftBolEquiv`s (diagrammatic order `trans`). -/
@[expose, trans] def trans (e₁ : LeftBolEquiv mul₁ tri₁ mul₂ tri₂)
    (e₂ : LeftBolEquiv mul₂ tri₂ mul₃ tri₃) : LeftBolEquiv mul₁ tri₁ mul₃ tri₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Composition of `LeftBolEquiv`s (functional order `comp`). -/
abbrev comp (e₂ : LeftBolEquiv mul₂ tri₂ mul₃ tri₃)
    (e₁ : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) : LeftBolEquiv mul₁ tri₁ mul₃ tri₃ :=
  trans e₁ e₂

@[simp] theorem trans_apply (e₁ : LeftBolEquiv mul₁ tri₁ mul₂ tri₂)
    (e₂ : LeftBolEquiv mul₂ tri₂ mul₃ tri₃) (x : T₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem toLeftBolHom_trans (e₁ : LeftBolEquiv mul₁ tri₁ mul₂ tri₂)
    (e₂ : LeftBolEquiv mul₂ tri₂ mul₃ tri₃) :
    (e₁.trans e₂).toLeftBolHom = e₂.toLeftBolHom.comp e₁.toLeftBolHom := rfl

private lemma isLeftBol_of_equiv (h : PaperLib.LinearMap.IsLeftBol mul₁ tri₁)
    (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) : PaperLib.LinearMap.IsLeftBol mul₂ tri₂ := by
  rw [PaperLib.LinearMap.isLeftBol_iff] at h ⊢
  rcases h with ⟨hm, hs, hc, hd, hb⟩
  refine ⟨fun x ↦ ?_, fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_, fun u v x y ↦ ?_⟩
  · have h' := congrArg e (hm (e.symm x)); simpa using h'
  · have h' := congrArg e (hs (e.symm x) (e.symm z)); simpa using h'
  · have h' := congrArg e (hc (e.symm x) (e.symm y) (e.symm z)); simpa using h'
  · have h' := congrArg e (hd (e.symm u) (e.symm v) (e.symm x) (e.symm y) (e.symm z))
    simpa using h'
  · have h' := congrArg e (hb (e.symm u) (e.symm v) (e.symm x) (e.symm y)); simpa using h'

/-- `PaperLib.LinearMap.IsLeftBol` transfers across a `LeftBolEquiv`. -/
theorem isLeftBol_iff_of_equiv (e : LeftBolEquiv mul₁ tri₁ mul₂ tri₂) :
    PaperLib.LinearMap.IsLeftBol mul₁ tri₁ ↔ PaperLib.LinearMap.IsLeftBol mul₂ tri₂ :=
  ⟨fun h ↦ isLeftBol_of_equiv h e, fun h ↦ isLeftBol_of_equiv h e.symm⟩

end LeftBolEquiv

end HomAndEquiv

end PaperLib.BolAlgebra

/-! ### Part 2: Helgason Four-Tensor Symmetry and Invariant Bilinear Forms -/

namespace PaperLib.LinearMap

section HelgasonSymmetry

/-- **Helgason's four-tensor curvature symmetry**: if `K : T → T → T → T → R` is skew-symmetric in
its first two slots and last two slots and satisfies the cyclic Jacobi sum identity in its first
three slots, then `2 • (K x y z u - K z u x y) = 0`. -/
theorem two_nsmul_sub_eq_zero_of_curvature {T R : Type*} [AddCommGroup R]
    (K : T → T → T → T → R)
    (h12 : ∀ a b c d : T, K b a c d = -K a b c d)
    (h34 : ∀ a b c d : T, K a b d c = -K a b c d)
    (hcyc : ∀ a b c d : T, K a b c d + K b c a d + K c a b d = 0)
    (x y z u : T) : (2 : ℕ) • (K x y z u - K z u x y) = 0 := by
  have e1 := hcyc x y z u
  have e2 := hcyc y z u x
  have e3 := hcyc z u x y
  have e4 := hcyc u x y z
  rw [h34 y z x u, h34 z u x y, h12 y u z x, h34 y u x z, neg_neg, ← sub_eq_add_neg] at e2
  rw [h34 u x y z, h12 z x u y, h34 z x y u, neg_neg, ← sub_eq_add_neg] at e3
  rw [h34 x y z u, ← sub_eq_add_neg] at e4
  have hsum : (K x y z u + K y z x u + K z x y u) +
      (-K y z x u - K z u x y + K y u x z) -
      (K z u x y - K u x y z + K z x y u) -
      (K u x y z - K x y z u + K y u x z) = 0 := by
    rw [e1, e2, e3, e4]; simp only [add_zero, sub_zero]
  rw [two_nsmul, ← hsum]; abel

/-- **Helgason's four-tensor pair-swap symmetry** when `2` is invertible in a ring `R`. -/
theorem curvature_swap_of_invertible_two {T R : Type*} [Ring R] [Invertible (2 : R)]
    (K : T → T → T → T → R)
    (h12 : ∀ a b c d : T, K b a c d = -K a b c d)
    (h34 : ∀ a b c d : T, K a b d c = -K a b c d)
    (hcyc : ∀ a b c d : T, K a b c d + K b c a d + K c a b d = 0)
    (x y z u : T) : K x y z u = K z u x y := by
  refine sub_eq_zero.mp ?_
  have h2n := two_nsmul_sub_eq_zero_of_curvature K h12 h34 hcyc x y z u
  have h2r : (2 : R) • (K x y z u - K z u x y) = 0 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul R 2 (K x y z u - K z u x y)).trans h2n
  calc K x y z u - K z u x y
      = (⅟(2 : R) * (2 : R)) • (K x y z u - K z u x y) := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • (K x y z u - K z u x y)) := mul_smul _ _ _
    _ = 0 := by rw [h2r, smul_zero]

/-- **Helgason's four-tensor pair-swap symmetry** when `R` is additive-torsion-free. -/
theorem curvature_swap_of_isAddTorsionFree {T R : Type*} [AddCommGroup R] [IsAddTorsionFree R]
    (K : T → T → T → T → R)
    (h12 : ∀ a b c d : T, K b a c d = -K a b c d)
    (h34 : ∀ a b c d : T, K a b d c = -K a b c d)
    (hcyc : ∀ a b c d : T, K a b c d + K b c a d + K c a b d = 0)
    (x y z u : T) : K x y z u = K z u x y :=
  sub_eq_zero.mp <|
    eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right _)
      (by rw [two_nsmul_sub_eq_zero_of_curvature K h12 h34 hcyc x y z u, smul_zero])

end HelgasonSymmetry

section Invariance

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Associativity of a bilinear form `b` with respect to `mul`: `b (mul x y) z = b x (mul y z)`. -/
@[expose] def IsMulAssociative (b : BilinForm R T) (mul : T →ₗ[R] T →ₗ[R] T) : Prop :=
  ∀ x y z : T, b (mul x y) z = b x (mul y z)

theorem isMulAssociative_def (b : BilinForm R T) (mul : T →ₗ[R] T →ₗ[R] T) :
    IsMulAssociative b mul ↔ ∀ x y z : T, b (mul x y) z = b x (mul y z) := Iff.rfl

@[grind =] theorem isMulAssociative_iff (b : BilinForm R T) (mul : T →ₗ[R] T →ₗ[R] T) :
    IsMulAssociative b mul ↔ ∀ x y z : T, b (mul x y) z = b x (mul y z) := Iff.rfl

/-- For a skew product `mul`, an associative form satisfies `b (mul x y) z = -b y (mul x z)`. -/
theorem IsMulAssociative.apply_skew {b : BilinForm R T} {mul : T →ₗ[R] T →ₗ[R] T}
    (hb : IsMulAssociative b mul) (hmul : ∀ x y : T, mul x y = -mul y x) (x y z : T) :
    b (mul x y) z = -b y (mul x z) := by
  rw [hmul x y, map_neg, _root_.LinearMap.neg_apply, hb y x z]

/-- Right-invariance of `b` with respect to `tri`: `b (tri x y z) u = b (tri z u x) y`. -/
@[expose] def IsRightInvariant (b : BilinForm R T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) : Prop :=
  ∀ x y z u : T, b (tri x y z) u = b (tri z u x) y

theorem isRightInvariant_def (b : BilinForm R T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsRightInvariant b tri ↔ ∀ x y z u : T, b (tri x y z) u = b (tri z u x) y := Iff.rfl

@[grind =] theorem isRightInvariant_iff (b : BilinForm R T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsRightInvariant b tri ↔ ∀ x y z u : T, b (tri x y z) u = b (tri z u x) y := Iff.rfl

/-- Left-invariance of `b` with respect to `tri`: `b (tri x y z) u = -b z (tri x y u)`. -/
@[expose] def IsLeftInvariant (b : BilinForm R T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) : Prop :=
  ∀ x y z u : T, b (tri x y z) u = -b z (tri x y u)

theorem isLeftInvariant_def (b : BilinForm R T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsLeftInvariant b tri ↔ ∀ x y z u : T, b (tri x y z) u = -b z (tri x y u) := Iff.rfl

@[grind =] theorem isLeftInvariant_iff (b : BilinForm R T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) :
    IsLeftInvariant b tri ↔ ∀ x y z u : T, b (tri x y z) u = -b z (tri x y u) := Iff.rfl

/-- Characteristic-free implication from `IsRightInvariant` to `IsLeftInvariant` when `b` is
symmetric and `tri` is skew in its first two arguments. -/
theorem IsRightInvariant.isLeftInvariant {b : BilinForm R T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (hbr : IsRightInvariant b tri) (hbs : b.IsSymm)
    (htri : ∀ x y z : T, tri y x z = -tri x y z) : IsLeftInvariant b tri := fun x y z u ↦ by
  have h1 : tri z u x = -tri u z x := htri u z x
  rw [hbr x y z u, h1, map_neg, _root_.LinearMap.neg_apply, ← hbr x y u z, hbs.eq (tri x y u) z]

private lemma leftInv_K_h12 {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (hT : IsLieTripleSystem tri) (a c d e : T) : b (tri c a d) e = -b (tri a c d) e := by
  rw [hT.swap_left a c d, map_neg, _root_.LinearMap.neg_apply]

private lemma leftInv_K_h34 {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (hbs : b.IsSymm) (hbl : IsLeftInvariant b tri) (a c d e : T) :
    b (tri a c e) d = -b (tri a c d) e := by
  rw [hbl a c e d, hbs.eq e (tri a c d)]

private lemma leftInv_K_hcyc {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (hT : IsLieTripleSystem tri) (a c d e : T) :
    b (tri a c d) e + b (tri c d a) e + b (tri d a c) e = 0 := by
  have hc := congrArg (fun t ↦ b t e) (hT.2.1 a c d)
  simpa only [map_add, _root_.LinearMap.add_apply, map_zero, _root_.LinearMap.zero_apply] using hc

/-- **Helgason's curvature-symmetry relation**: for a symmetric left-invariant bilinear form `b`
with respect to a Lie triple system `tri`, `2 • (b (tri x y z) u - b (tri z u x) y) = 0`. -/
theorem two_smul_sub_eq_zero_of_isLeftInvariant {b : BilinForm R T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (hbs : b.IsSymm) (hT : IsLieTripleSystem tri)
    (hbl : IsLeftInvariant b tri) (x y z u : T) :
    (2 : R) • (b (tri x y z) u - b (tri z u x) y) = 0 := by
  have h2n := two_nsmul_sub_eq_zero_of_curvature (fun a c d e ↦ b (tri a c d) e)
    (leftInv_K_h12 hT) (leftInv_K_h34 hbs hbl) (leftInv_K_hcyc hT) x y z u
  rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat] at h2n
  exact h2n

/-- Converse invariance criterion when `2` is invertible in `R`. -/
theorem IsLeftInvariant.isRightInvariant_of_invertible_two [Invertible (2 : R)]
    {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (hbs : b.IsSymm)
    (hT : IsLieTripleSystem tri) (hbl : IsLeftInvariant b tri) : IsRightInvariant b tri :=
  curvature_swap_of_invertible_two (fun a c d e ↦ b (tri a c d) e)
    (leftInv_K_h12 hT) (leftInv_K_h34 hbs hbl) (leftInv_K_hcyc hT)

/-- Converse invariance criterion when `R` has no additive torsion. -/
theorem IsLeftInvariant.isRightInvariant_of_isAddTorsionFree [IsAddTorsionFree R]
    {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (hbs : b.IsSymm)
    (hT : IsLieTripleSystem tri) (hbl : IsLeftInvariant b tri) : IsRightInvariant b tri :=
  curvature_swap_of_isAddTorsionFree (fun a c d e ↦ b (tri a c d) e)
    (leftInv_K_h12 hT) (leftInv_K_h34 hbs hbl) (leftInv_K_hcyc hT)

/-- Equivalence between `IsRightInvariant` and `IsLeftInvariant` when `2` is invertible in `R`. -/
theorem isRightInvariant_iff_isLeftInvariant_of_invertible_two [Invertible (2 : R)]
    {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (hbs : b.IsSymm)
    (hT : IsLieTripleSystem tri) : IsRightInvariant b tri ↔ IsLeftInvariant b tri :=
  ⟨fun h ↦ h.isLeftInvariant hbs hT.swap_left, fun h ↦ h.isRightInvariant_of_invertible_two hbs hT⟩

/-- Equivalence between `IsRightInvariant` and `IsLeftInvariant` when `R` is
additive-torsion-free. -/
theorem isRightInvariant_iff_isLeftInvariant_of_isAddTorsionFree [IsAddTorsionFree R]
    {b : BilinForm R T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} (hbs : b.IsSymm)
    (hT : IsLieTripleSystem tri) : IsRightInvariant b tri ↔ IsLeftInvariant b tri :=
  ⟨fun h ↦ h.isLeftInvariant hbs hT.swap_left,
   fun h ↦ h.isRightInvariant_of_isAddTorsionFree hbs hT⟩

/-- A *quadratic Bol algebra* pairing `(mul, tri, b)` consists of a symmetric nondegenerate
bilinear form `b` that is associative with `mul` and right-invariant with respect to `tri`. -/
class IsQuadraticBol (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) : Prop where
  /-- Symmetry of `b`. -/
  isSymm : b.IsSymm
  /-- Nondegeneracy of `b`. -/
  nondegenerate : b.Nondegenerate
  /-- Associativity of `b` with respect to `mul`. -/
  mul_assoc : IsMulAssociative b mul
  /-- Right-invariance of `b` with respect to `tri`. -/
  tri_rightInv : IsRightInvariant b tri

theorem isQuadraticBol_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) :
    IsQuadraticBol mul tri b ↔
      b.IsSymm ∧ b.Nondegenerate ∧ IsMulAssociative b mul ∧ IsRightInvariant b tri :=
  ⟨fun h ↦ ⟨h.isSymm, h.nondegenerate, h.mul_assoc, h.tri_rightInv⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[grind =] theorem isQuadraticBol_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (b : BilinForm R T) :
    IsQuadraticBol mul tri b ↔
      b.IsSymm ∧ b.Nondegenerate ∧ IsMulAssociative b mul ∧ IsRightInvariant b tri :=
  isQuadraticBol_def mul tri b

/-- Left-invariance of the bilinear form of a quadratic Bol algebra with Lie triple system
`tri`. -/
theorem IsQuadraticBol.tri_leftInv_of_isLieTripleSystem {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {b : BilinForm R T} (hb : IsQuadraticBol mul tri b)
    (hT : IsLieTripleSystem tri) : IsLeftInvariant b tri :=
  hb.tri_rightInv.isLeftInvariant hb.isSymm hT.swap_left

/-- Left-invariance of the bilinear form of a quadratic left Bol algebra. -/
theorem IsQuadraticBol.tri_leftInv {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {b : BilinForm R T} (hb : IsQuadraticBol mul tri b)
    [hL : IsLeftBol mul tri] : IsLeftInvariant b tri :=
  hb.tri_leftInv_of_isLieTripleSystem hL.toIsLieTripleSystem

private lemma isQuadraticBol_congr_aux {T' : Type*} [AddCommGroup T'] [Module R T']
    {mul₁ : T →ₗ[R] T →ₗ[R] T} {tri₁ : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {mul₂ : T' →ₗ[R] T' →ₗ[R] T'} {tri₂ : T' →ₗ[R] T' →ₗ[R] T' →ₗ[R] T'}
    (e : PaperLib.BolAlgebra.LeftBolEquiv mul₁ tri₁ mul₂ tri₂) {b : BilinForm R T}
    (hb : IsQuadraticBol mul₁ tri₁ b) :
    IsQuadraticBol mul₂ tri₂ (BilinForm.congr e.toLinearEquiv b) where
  isSymm := ⟨fun x y ↦ by simp only [BilinForm.congr_apply]; exact hb.isSymm.eq _ _⟩
  nondegenerate := (BilinForm.nondegenerate_congr_iff e.toLinearEquiv).mpr hb.nondegenerate
  mul_assoc x y z := by
    simp only [BilinForm.congr_apply]
    change b (e.symm (mul₂ x y)) (e.symm z) = b (e.symm x) (e.symm (mul₂ y z))
    rw [e.symm.map_mul x y, e.symm.map_mul y z, hb.mul_assoc]
  tri_rightInv x y z u := by
    simp only [BilinForm.congr_apply]
    change b (e.symm (tri₂ x y z)) (e.symm u) = b (e.symm (tri₂ z u x)) (e.symm y)
    rw [e.symm.map_tri x y z, e.symm.map_tri z u x, hb.tri_rightInv]

/-- Transfer of `PaperLib.LinearMap.IsQuadraticBol` along a `PaperLib.BolAlgebra.LeftBolEquiv`. -/
theorem isQuadraticBol_congr_iff {T' : Type*} [AddCommGroup T'] [Module R T']
    {mul₁ : T →ₗ[R] T →ₗ[R] T} {tri₁ : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {mul₂ : T' →ₗ[R] T' →ₗ[R] T'} {tri₂ : T' →ₗ[R] T' →ₗ[R] T' →ₗ[R] T'}
    (e : PaperLib.BolAlgebra.LeftBolEquiv mul₁ tri₁ mul₂ tri₂) (b : BilinForm R T) :
    IsQuadraticBol mul₂ tri₂ (BilinForm.congr e.toLinearEquiv b) ↔ IsQuadraticBol mul₁ tri₁ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ isQuadraticBol_congr_aux e h⟩
  have heq : b = BilinForm.congr e.symm.toLinearEquiv (BilinForm.congr e.toLinearEquiv b) := by
    ext x y
    change b x y = b (e.symm (e x)) (e.symm (e y))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [heq]; exact isQuadraticBol_congr_aux e.symm h

end Invariance

end PaperLib.LinearMap

/-! ### Part 3: Concrete Two-Dimensional Quadratic Lie Triple System Witness -/

namespace PaperLib.BolAlgebra

section Witness

variable (R : Type*) [CommRing R]

/-- Non-abelian Lie triple system on `Fin 2 → R`: `tri e₀ e₁ e₀ = e₁`, `tri e₀ e₁ e₁ = -e₀`. -/
@[expose] def euclideanLtsTri :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun u := _root_.LinearMap.mk₂ R (fun v w ↦ (u 0 * v 1 - u 1 * v 0) • ![-w 1, w 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
  map_add' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ funext fun i ↦ by
    fin_cases i <;> simp <;> ring
  map_smul' _ _ := _root_.LinearMap.ext fun _ ↦ _root_.LinearMap.ext fun _ ↦ funext fun i ↦ by
    fin_cases i <;> simp <;> ring

theorem euclideanLtsTri_def (u v w : Fin 2 → R) :
    euclideanLtsTri R u v w = (u 0 * v 1 - u 1 * v 0) • ![-w 1, w 0] := rfl

@[simp, grind =] theorem euclideanLtsTri_apply (u v w : Fin 2 → R) :
    euclideanLtsTri R u v w = (u 0 * v 1 - u 1 * v 0) • ![-w 1, w 0] := rfl

/-- Standard dot bilinear form `b(x, y) = x₀ y₀ + x₁ y₁` on `Fin 2 → R`. -/
@[expose] def euclideanDotForm : BilinForm R (Fin 2 → R) :=
  _root_.LinearMap.mk₂ R (fun x y ↦ x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem euclideanDotForm_def (x y : Fin 2 → R) :
    euclideanDotForm R x y = x 0 * y 0 + x 1 * y 1 := rfl

@[simp, grind =] theorem euclideanDotForm_apply (x y : Fin 2 → R) :
    euclideanDotForm R x y = x 0 * y 0 + x 1 * y 1 := rfl

/-- `(0, euclideanLtsTri R)` is a left Bol algebra over every commutative ring `R`. -/
theorem isLeftBol_zero_euclideanLtsTri :
    PaperLib.LinearMap.IsLeftBol (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
      (euclideanLtsTri R) := by
  rw [PaperLib.LinearMap.isLeftBol_iff]
  refine ⟨fun _ ↦ rfl, fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_, fun _ _ _ _ ↦ by simp⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring

/-- Non-abelian quadratic Lie triple system witness over any nontrivial commutative ring `R` (in
particular `ℝ` or any field). -/
theorem isQuadraticBol_euclideanLts [Nontrivial R] :
    PaperLib.LinearMap.IsQuadraticBol (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
      (euclideanLtsTri R) (euclideanDotForm R) ∧
      euclideanLtsTri R ![1, 0] ![0, 1] ![1, 0] ≠ 0 := by
  refine ⟨⟨⟨fun x y ↦ by simp [mul_comm]⟩, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
    fun _ _ _ ↦ by simp, fun x y z u ↦ ?_⟩,
    fun h ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h 1)⟩
  · ext i; fin_cases i
    · simpa using hx ![1, 0]
    · simpa using hx ![0, 1]
  · ext i; fin_cases i
    · simpa using hy ![1, 0]
    · simpa using hy ![0, 1]
  · simp only [euclideanLtsTri_apply, euclideanDotForm_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end Witness

end PaperLib.BolAlgebra
