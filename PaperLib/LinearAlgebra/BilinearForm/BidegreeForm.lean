module

public import PaperLib.Algebra.Star.Sesquilinear
public import TauCeti.LinearAlgebra.Complex.LeviForm

/-!
# Bidegree Splitting of Real Bilinear Forms, Sesquilinear Correspondence, and the Levi Form

For a complex vector space `V` equipped with a compatible real scalar action
(`[AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]`), simultaneous rotation of both
arguments by `Complex.I` defines an `ℝ`-linear involution
`PaperLib.LinearMap.BilinForm.complexRotate` on `LinearMap.BilinForm ℝ V`. Its `+1`-eigenspace
`PaperLib.LinearMap.BilinForm.oneOneSubmodule V` (`I`-invariant forms of pure bidegree `(1, 1)`)
and `-1`-eigenspace `PaperLib.LinearMap.BilinForm.antiInvariantSubmodule V` (`I`-anti-invariant
forms of type `(2, 0) + (0, 2)`) split `LinearMap.BilinForm ℝ V` without finite-dimensionality
assumptions:

1. Every real bilinear form `B` splits uniquely as `B = oneOnePart B + antiInvariantPart B`,
   preserving symmetry and alternation, with `(oneOnePart B).leviForm = B.leviForm` and
   `(antiInvariantPart B).leviForm = 0`.
2. Scaling the real part of a complex sesquilinear form by `2` gives an `ℝ`-linear isomorphism
   `PaperLib.LinearMap.sesqEquivOneOneSubmodule : (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) ≃ₗ[ℝ] oneOneSubmodule V`
   inverse to `LinearMap.BilinForm.leviForm`, matching Hermitian (`IsSymm`) forms with symmetric
   `(1, 1)`-forms and skew-Hermitian (`IsSkewHermitian`) forms with alternating `(1, 1)`-forms.
3. Taking the real part of a complex bilinear form gives an `ℝ`-linear isomorphism
   `PaperLib.LinearMap.BilinForm.complexBilinEquivAntiInvariantSubmodule` from
   `LinearMap.BilinForm ℂ V` onto `antiInvariantSubmodule V` with inverse
   `(v, w) ↦ B v w - I * B v (I • w)`, preserving symmetry and alternation.
4. Combining both pieces yields the full bidegree `ℝ`-linear isomorphism
   `PaperLib.LinearMap.BilinForm.realBilinEquivSesqProdComplexBilin` between
   `LinearMap.BilinForm ℝ V` and `(V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) × LinearMap.BilinForm ℂ V`.

## Main declarations

* `PaperLib.LinearMap.BilinForm.complexRotate`, `PaperLib.LinearMap.BilinForm.IsComplexInvariant`,
  `PaperLib.LinearMap.BilinForm.IsComplexAntiInvariant`: complex-rotation involution and `(1, 1)` vs
  `(2, 0) + (0, 2)` invariance predicates.
* `PaperLib.LinearMap.BilinForm.oneOneSubmodule`,
  `PaperLib.LinearMap.BilinForm.antiInvariantSubmodule`,
  `PaperLib.LinearMap.BilinForm.oneOnePart`, `PaperLib.LinearMap.BilinForm.antiInvariantPart`,
  `PaperLib.LinearMap.BilinForm.oneOnePartLinearMap`,
  `PaperLib.LinearMap.BilinForm.antiInvariantPartLinearMap`,
  `PaperLib.LinearMap.BilinForm.bidegreeSplitEquiv`: bidegree submodules, projections, uniqueness,
  and direct-sum equivalence.
* `PaperLib.LinearMap.sesqRealPart`, `PaperLib.LinearMap.sesqImagPart`,
  `PaperLib.LinearMap.sesqEquivOneOneSubmodule`: real and imaginary parts of complex sesquilinear
  forms and the `ℝ`-linear isomorphism with `oneOneSubmodule V` inverse to
  `LinearMap.BilinForm.leviForm`.
* `PaperLib.LinearMap.BilinForm.complexRealPart`,
  `PaperLib.LinearMap.BilinForm.IsComplexAntiInvariant.toComplexBilinForm`,
  `PaperLib.LinearMap.BilinForm.toComplexBilinForm`,
  `PaperLib.LinearMap.BilinForm.complexBilinEquivAntiInvariantSubmodule`: real-part isomorphism
  between complex bilinear forms and `I`-anti-invariant real bilinear forms.
* `PaperLib.LinearMap.BilinForm.realBilinEquivSesqProdComplexBilin`: full bidegree `ℝ`-linear
  isomorphism `LinearMap.BilinForm ℝ V ≃ₗ[ℝ] (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) × LinearMap.BilinForm ℂ V`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005,
  DOI `10.1007/b137952`.
* Raymond O. Wells, *Differential Analysis on Complex Manifolds*, Springer, 2008
  (originally 1980), DOI `10.1007/978-0-387-73892-5`.
* Nicolas Bourbaki, *Algebra. I. Chapters 1–3*, Springer, 1998 (originally 1989),
  ISBN `3-540-64243-9`.
-/

public section

open Complex ComplexConjugate
open _root_.LinearMap (map_smulₛₗ₂ map_smul₂)
open _root_.LinearMap.BilinForm (re_leviForm_apply im_leviForm_apply leviForm_add leviForm_smul)

namespace PaperLib

namespace LinearMap.BilinForm

section Invariance

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]

private lemma apply_I_smul_I_smul (B : _root_.LinearMap.BilinForm ℝ V) (v w : V) :
    B (I • (I • v)) (I • (I • w)) = B v w := by
  simp only [smul_smul, I_mul_I, neg_one_smul, map_neg, _root_.LinearMap.neg_apply, neg_neg]

/-- A real bilinear form `B` on an `(ℝ, ℂ)`-module `V` is **`I`-invariant** (of pure bidegree
`(1, 1)`) if `B (I • v) (I • w) = B v w` for all `v, w : V`. -/
@[expose]
def IsComplexInvariant (B : _root_.LinearMap.BilinForm ℝ V) : Prop :=
  ∀ v w : V, B (I • v) (I • w) = B v w

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.IsComplexInvariant`. -/
theorem isComplexInvariant_def (B : _root_.LinearMap.BilinForm ℝ V) :
    IsComplexInvariant B = ∀ v w : V, B (I • v) (I • w) = B v w := rfl

/-- Characterization of `I`-invariance as `∀ v w, B (I • v) (I • w) = B v w`. -/
@[grind =]
theorem isComplexInvariant_iff {B : _root_.LinearMap.BilinForm ℝ V} :
    IsComplexInvariant B ↔ ∀ v w : V, B (I • v) (I • w) = B v w := Iff.rfl

namespace IsComplexInvariant

/-- Skew-commutation with `I`: `B (I • v) w = -B v (I • w)` for `I`-invariant `B`. -/
theorem apply_I_smul_left {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) (v w : V) : B (I • v) w = -B v (I • w) := by
  calc B (I • v) w = B (I • v) (I • (-I • w)) := by rw [Complex.I_smul_neg_I_smul]
    _ = -B v (I • w) := by rw [hB v (-I • w), neg_smul, map_neg]

/-- Right-to-left skew-commutation with `I`: `B v (I • w) = -B (I • v) w` for `I`-invariant `B`. -/
theorem apply_I_smul_right {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) (v w : V) : B v (I • w) = -B (I • v) w := by
  rw [hB.apply_I_smul_left, neg_neg]

end IsComplexInvariant

/-- A real bilinear form `B` on an `(ℝ, ℂ)`-module `V` is **`I`-anti-invariant** (of bidegree
`(2, 0) + (0, 2)`) if `B (I • v) (I • w) = -B v w` for all `v, w : V`. -/
@[expose]
def IsComplexAntiInvariant (B : _root_.LinearMap.BilinForm ℝ V) : Prop :=
  ∀ v w : V, B (I • v) (I • w) = -B v w

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.IsComplexAntiInvariant`. -/
theorem isComplexAntiInvariant_def (B : _root_.LinearMap.BilinForm ℝ V) :
    IsComplexAntiInvariant B = ∀ v w : V, B (I • v) (I • w) = -B v w := rfl

/-- Characterization of `I`-anti-invariance as `∀ v w, B (I • v) (I • w) = -B v w`. -/
@[grind =]
theorem isComplexAntiInvariant_iff {B : _root_.LinearMap.BilinForm ℝ V} :
    IsComplexAntiInvariant B ↔ ∀ v w : V, B (I • v) (I • w) = -B v w := Iff.rfl

namespace IsComplexAntiInvariant

/-- Slot commutation of `I`: `B (I • v) w = B v (I • w)` for `I`-anti-invariant `B`. -/
theorem apply_I_smul_left {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) (v w : V) : B (I • v) w = B v (I • w) := by
  calc B (I • v) w = B (I • v) (I • (-I • w)) := by rw [Complex.I_smul_neg_I_smul]
    _ = B v (I • w) := by rw [hB v (-I • w), neg_smul, map_neg, neg_neg]

end IsComplexAntiInvariant

variable (V) in
/-- The `ℝ`-submodule of `I`-invariant (`(1, 1)`-type) real bilinear forms on `V`. -/
@[expose]
def oneOneSubmodule :
    Submodule ℝ (_root_.LinearMap.BilinForm ℝ V) where
  carrier := {B | IsComplexInvariant B}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ v w := by simp only [_root_.LinearMap.BilinForm.add_apply, h₁ v w, h₂ v w]
  smul_mem' r _ h v w := by simp only [_root_.LinearMap.smul_apply, h v w]

variable (V) in
/-- The underlying carrier of `oneOneSubmodule V` is `{B | IsComplexInvariant B}`. -/
theorem oneOneSubmodule_def :
    (oneOneSubmodule V : Set (_root_.LinearMap.BilinForm ℝ V)) = {B | IsComplexInvariant B} := rfl

/-- Membership in `oneOneSubmodule V` is equivalent to `I`-invariance. -/
@[simp, grind =]
theorem mem_oneOneSubmodule_iff {B : _root_.LinearMap.BilinForm ℝ V} :
    B ∈ oneOneSubmodule V ↔ IsComplexInvariant B := Iff.rfl

variable (V) in
/-- The `ℝ`-submodule of `I`-anti-invariant (`(2, 0) + (0, 2)`-type) real bilinear forms on `V`. -/
@[expose]
def antiInvariantSubmodule :
    Submodule ℝ (_root_.LinearMap.BilinForm ℝ V) where
  carrier := {B | IsComplexAntiInvariant B}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ v w := by
    simp only [_root_.LinearMap.BilinForm.add_apply, h₁ v w, h₂ v w, neg_add]
  smul_mem' r _ h v w := by simp only [_root_.LinearMap.smul_apply, smul_eq_mul, h v w, mul_neg]

variable (V) in
/-- The underlying carrier of `antiInvariantSubmodule V` is `{B | IsComplexAntiInvariant B}`. -/
theorem antiInvariantSubmodule_def :
    (antiInvariantSubmodule V : Set (_root_.LinearMap.BilinForm ℝ V)) =
      {B | IsComplexAntiInvariant B} := rfl

/-- Membership in `antiInvariantSubmodule V` is equivalent to `I`-anti-invariance. -/
@[simp, grind =]
theorem mem_antiInvariantSubmodule_iff {B : _root_.LinearMap.BilinForm ℝ V} :
    B ∈ antiInvariantSubmodule V ↔ IsComplexAntiInvariant B := Iff.rfl

end Invariance

section BidegreeSplitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

/-- The **complex-rotation involution** on real bilinear forms on `V`, sending `B` to
`(v, w) ↦ B (I • v) (I • w)`. -/
@[expose]
def complexRotate : _root_.LinearMap.BilinForm ℝ V ≃ₗ[ℝ] _root_.LinearMap.BilinForm ℝ V where
  toFun B := B.comp (DistribSMul.toLinearMap ℝ V I) (DistribSMul.toLinearMap ℝ V I)
  invFun B := B.comp (DistribSMul.toLinearMap ℝ V I) (DistribSMul.toLinearMap ℝ V I)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv B := by ext v w; exact apply_I_smul_I_smul B v w
  right_inv B := by ext v w; exact apply_I_smul_I_smul B v w

/-- Definitional expansion of `PaperLib.LinearMap.BilinForm.complexRotate`. -/
theorem complexRotate_def (B : _root_.LinearMap.BilinForm ℝ V) :
    complexRotate B = B.comp (DistribSMul.toLinearMap ℝ V I) (DistribSMul.toLinearMap ℝ V I) := rfl

/-- Evaluation formula for `PaperLib.LinearMap.BilinForm.complexRotate`. -/
@[simp, grind =]
theorem complexRotate_apply (B : _root_.LinearMap.BilinForm ℝ V) (v w : V) :
    complexRotate B v w = B (I • v) (I • w) := rfl

/-- Applying `complexRotate` twice returns the original real bilinear form. -/
@[simp]
theorem complexRotate_complexRotate (B : _root_.LinearMap.BilinForm ℝ V) :
    complexRotate (complexRotate B) = B := complexRotate.left_inv B

/-- As an `ℝ`-linear endomorphism of `LinearMap.BilinForm ℝ V`, `complexRotate` squares to `id`. -/
theorem complexRotate_comp_complexRotate :
    (complexRotate (V := V)).toLinearMap ∘ₗ (complexRotate (V := V)).toLinearMap =
      _root_.LinearMap.id :=
  _root_.LinearMap.ext complexRotate_complexRotate

/-- The inverse of the involutive equivalence `complexRotate` is `complexRotate` itself. -/
@[simp]
theorem complexRotate_symm : (complexRotate (V := V)).symm = complexRotate := rfl

/-- `B` is `I`-invariant if and only if `complexRotate B = B`. -/
theorem isComplexInvariant_iff_complexRotate_eq_self {B : _root_.LinearMap.BilinForm ℝ V} :
    IsComplexInvariant B ↔ complexRotate B = B := by
  rw [isComplexInvariant_iff]; simp [_root_.LinearMap.ext_iff₂]

/-- `B` is `I`-anti-invariant if and only if `complexRotate B = -B`. -/
theorem isComplexAntiInvariant_iff_complexRotate_eq_neg {B : _root_.LinearMap.BilinForm ℝ V} :
    IsComplexAntiInvariant B ↔ complexRotate B = -B := by
  rw [isComplexAntiInvariant_iff]; simp [_root_.LinearMap.ext_iff₂]

/-- `B` is `I`-anti-invariant if and only if its Levi form `B.leviForm` vanishes. -/
theorem isComplexAntiInvariant_iff_leviForm_eq_zero {B : _root_.LinearMap.BilinForm ℝ V} :
    IsComplexAntiInvariant B ↔ B.leviForm = 0 := B.leviForm_eq_zero_iff.symm

/-- The **`(1, 1)`-part** `(2⁻¹ : ℝ) • (B + complexRotate B)` of a real bilinear form `B`. -/
@[expose]
noncomputable def oneOnePart (B : _root_.LinearMap.BilinForm ℝ V) :
    _root_.LinearMap.BilinForm ℝ V :=
  (2⁻¹ : ℝ) • (B + complexRotate B)

/-- Definitional expansion of `PaperLib.LinearMap.BilinForm.oneOnePart`. -/
theorem oneOnePart_def (B : _root_.LinearMap.BilinForm ℝ V) :
    oneOnePart B = (2⁻¹ : ℝ) • (B + complexRotate B) := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.oneOnePart`. -/
@[simp, grind =]
theorem oneOnePart_apply (B : _root_.LinearMap.BilinForm ℝ V) (v w : V) :
    oneOnePart B v w = (B v w + B (I • v) (I • w)) / 2 := by
  rw [oneOnePart_def]
  simp only [_root_.LinearMap.smul_apply, _root_.LinearMap.BilinForm.add_apply,
    complexRotate_apply, smul_eq_mul]
  ring

/-- The `(1, 1)`-part of the zero bilinear form is zero. -/
@[simp]
theorem oneOnePart_zero : oneOnePart (0 : _root_.LinearMap.BilinForm ℝ V) = 0 := by ext; simp

/-- `PaperLib.LinearMap.BilinForm.oneOnePart` is additive. -/
@[simp]
theorem oneOnePart_add (B₁ B₂ : _root_.LinearMap.BilinForm ℝ V) :
    oneOnePart (B₁ + B₂) = oneOnePart B₁ + oneOnePart B₂ := by
  ext v w; simp only [_root_.LinearMap.BilinForm.add_apply, oneOnePart_apply]; ring

/-- `PaperLib.LinearMap.BilinForm.oneOnePart` commutes with real scalar multiplication. -/
@[simp]
theorem oneOnePart_smul (r : ℝ) (B : _root_.LinearMap.BilinForm ℝ V) :
    oneOnePart (r • B) = r • oneOnePart B := by
  ext v w; simp only [_root_.LinearMap.smul_apply, oneOnePart_apply, smul_eq_mul]; ring

/-- The `(1, 1)`-part projection bundled as an `ℝ`-linear endomorphism of `BilinForm ℝ V`. -/
@[expose]
noncomputable def oneOnePartLinearMap :
    _root_.LinearMap.BilinForm ℝ V →ₗ[ℝ] _root_.LinearMap.BilinForm ℝ V where
  toFun := oneOnePart
  map_add' := oneOnePart_add
  map_smul' := oneOnePart_smul

/-- The underlying function of `oneOnePartLinearMap` is `oneOnePart`. -/
theorem oneOnePartLinearMap_def : ⇑(oneOnePartLinearMap (V := V)) = oneOnePart := rfl

/-- Evaluation formula for `PaperLib.LinearMap.BilinForm.oneOnePartLinearMap`. -/
@[simp, grind =]
theorem oneOnePartLinearMap_apply (B : _root_.LinearMap.BilinForm ℝ V) :
    oneOnePartLinearMap B = oneOnePart B := rfl

/-- The **`(2, 0) + (0, 2)`-part** `(2⁻¹ : ℝ) • (B - complexRotate B)` of `B`. -/
@[expose]
noncomputable def antiInvariantPart (B : _root_.LinearMap.BilinForm ℝ V) :
    _root_.LinearMap.BilinForm ℝ V :=
  (2⁻¹ : ℝ) • (B - complexRotate B)

/-- Definitional expansion of `PaperLib.LinearMap.BilinForm.antiInvariantPart`. -/
theorem antiInvariantPart_def (B : _root_.LinearMap.BilinForm ℝ V) :
    antiInvariantPart B = (2⁻¹ : ℝ) • (B - complexRotate B) := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.antiInvariantPart`. -/
@[simp, grind =]
theorem antiInvariantPart_apply (B : _root_.LinearMap.BilinForm ℝ V) (v w : V) :
    antiInvariantPart B v w = (B v w - B (I • v) (I • w)) / 2 := by
  rw [antiInvariantPart_def]
  simp only [_root_.LinearMap.smul_apply, _root_.LinearMap.BilinForm.sub_apply,
    complexRotate_apply, smul_eq_mul]
  ring

/-- The `(2, 0) + (0, 2)`-part of the zero bilinear form is zero. -/
@[simp]
theorem antiInvariantPart_zero :
    antiInvariantPart (0 : _root_.LinearMap.BilinForm ℝ V) = 0 := by ext; simp

/-- `PaperLib.LinearMap.BilinForm.antiInvariantPart` is additive. -/
@[simp]
theorem antiInvariantPart_add (B₁ B₂ : _root_.LinearMap.BilinForm ℝ V) :
    antiInvariantPart (B₁ + B₂) = antiInvariantPart B₁ + antiInvariantPart B₂ := by
  ext v w; simp only [_root_.LinearMap.BilinForm.add_apply, antiInvariantPart_apply]; ring

/-- `PaperLib.LinearMap.BilinForm.antiInvariantPart` commutes with real scalar multiplication. -/
@[simp]
theorem antiInvariantPart_smul (r : ℝ) (B : _root_.LinearMap.BilinForm ℝ V) :
    antiInvariantPart (r • B) = r • antiInvariantPart B := by
  ext v w; simp only [_root_.LinearMap.smul_apply, antiInvariantPart_apply, smul_eq_mul]; ring

/-- The `(2, 0) + (0, 2)`-part projection as an `ℝ`-linear endomorphism of `BilinForm ℝ V`. -/
@[expose]
noncomputable def antiInvariantPartLinearMap :
    _root_.LinearMap.BilinForm ℝ V →ₗ[ℝ] _root_.LinearMap.BilinForm ℝ V where
  toFun := antiInvariantPart
  map_add' := antiInvariantPart_add
  map_smul' := antiInvariantPart_smul

/-- The underlying function of `antiInvariantPartLinearMap` is `antiInvariantPart`. -/
theorem antiInvariantPartLinearMap_def :
    ⇑(antiInvariantPartLinearMap (V := V)) = antiInvariantPart := rfl

/-- Evaluation formula for `PaperLib.LinearMap.BilinForm.antiInvariantPartLinearMap`. -/
@[simp, grind =]
theorem antiInvariantPartLinearMap_apply (B : _root_.LinearMap.BilinForm ℝ V) :
    antiInvariantPartLinearMap B = antiInvariantPart B := rfl

/-- Every real bilinear form decomposes as `oneOnePart B + antiInvariantPart B = B`. -/
@[simp]
theorem oneOnePart_add_antiInvariantPart (B : _root_.LinearMap.BilinForm ℝ V) :
    oneOnePart B + antiInvariantPart B = B := by
  ext v w
  simp only [_root_.LinearMap.BilinForm.add_apply, oneOnePart_apply, antiInvariantPart_apply]
  ring

/-- For any real bilinear form `B`, `oneOnePart B` is `I`-invariant. -/
theorem isComplexInvariant_oneOnePart (B : _root_.LinearMap.BilinForm ℝ V) :
    IsComplexInvariant (oneOnePart B) := fun v w ↦ by
  simp only [oneOnePart_apply, apply_I_smul_I_smul]; ring

/-- For any real bilinear form `B`, `antiInvariantPart B` is `I`-anti-invariant. -/
theorem isComplexAntiInvariant_antiInvariantPart (B : _root_.LinearMap.BilinForm ℝ V) :
    IsComplexAntiInvariant (antiInvariantPart B) := fun v w ↦ by
  simp only [antiInvariantPart_apply, apply_I_smul_I_smul]; ring

namespace IsComplexInvariant

/-- An `I`-invariant real bilinear form equals its `(1, 1)`-part. -/
theorem oneOnePart_eq {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) : oneOnePart B = B := by
  ext v w; simp only [oneOnePart_apply, hB v w]; ring

/-- An `I`-invariant real bilinear form has vanishing `(2, 0) + (0, 2)`-part. -/
theorem antiInvariantPart_eq_zero {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) : antiInvariantPart B = 0 := by
  ext v w
  simp only [antiInvariantPart_apply, hB v w, sub_self, zero_div,
    _root_.LinearMap.BilinForm.zero_apply]

end IsComplexInvariant

namespace IsComplexAntiInvariant

/-- An `I`-anti-invariant real bilinear form has vanishing `(1, 1)`-part. -/
theorem oneOnePart_eq_zero {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) : oneOnePart B = 0 := by
  ext v w
  simp only [oneOnePart_apply, hB v w, add_neg_cancel, zero_div,
    _root_.LinearMap.BilinForm.zero_apply]

/-- An `I`-anti-invariant real bilinear form equals its `(2, 0) + (0, 2)`-part. -/
theorem antiInvariantPart_eq {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) : antiInvariantPart B = B := by
  ext v w; simp only [antiInvariantPart_apply, hB v w]; ring

end IsComplexAntiInvariant

/-- Uniqueness of the bidegree splitting: an `I`-invariant form `B₁` and an `I`-anti-invariant form
`B₂` sum to `B` if and only if `B₁ = oneOnePart B` and `B₂ = antiInvariantPart B`. -/
theorem eq_oneOnePart_and_eq_antiInvariantPart_iff {B B₁ B₂ : _root_.LinearMap.BilinForm ℝ V}
    (h₁ : IsComplexInvariant B₁) (h₂ : IsComplexAntiInvariant B₂) :
    B₁ = oneOnePart B ∧ B₂ = antiInvariantPart B ↔ B₁ + B₂ = B := by
  refine ⟨fun ⟨hB₁, hB₂⟩ ↦ by rw [hB₁, hB₂, oneOnePart_add_antiInvariantPart], fun h ↦ ?_⟩
  rw [← h, oneOnePart_add, antiInvariantPart_add, h₁.oneOnePart_eq, h₂.oneOnePart_eq_zero,
    h₁.antiInvariantPart_eq_zero, h₂.antiInvariantPart_eq, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- `oneOneSubmodule V` and `antiInvariantSubmodule V` are complementary in `BilinForm ℝ V`. -/
theorem isCompl_oneOneSubmodule_antiInvariantSubmodule :
    IsCompl (oneOneSubmodule V) (antiInvariantSubmodule V) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [eq_bot_iff]; rintro B ⟨h₁, h₂⟩; rw [Submodule.mem_bot]; ext v w
    have h₁' := mem_oneOneSubmodule_iff.mp h₁ v w
    have h₂' := mem_antiInvariantSubmodule_iff.mp h₂ v w
    simp only [_root_.LinearMap.BilinForm.zero_apply]; linarith
  · rw [eq_top_iff]; intro B _; rw [← oneOnePart_add_antiInvariantPart B]
    exact Submodule.add_mem_sup (mem_oneOneSubmodule_iff.mpr (isComplexInvariant_oneOnePart B))
      (mem_antiInvariantSubmodule_iff.mpr (isComplexAntiInvariant_antiInvariantPart B))

/-- Bundled `ℝ`-linear bidegree splitting isomorphism
`LinearMap.BilinForm ℝ V ≃ₗ[ℝ] oneOneSubmodule V × antiInvariantSubmodule V`. -/
@[expose]
noncomputable def bidegreeSplitEquiv :
    _root_.LinearMap.BilinForm ℝ V ≃ₗ[ℝ] oneOneSubmodule V × antiInvariantSubmodule V where
  toFun B := (⟨oneOnePart B, mem_oneOneSubmodule_iff.mpr (isComplexInvariant_oneOnePart B)⟩,
    ⟨antiInvariantPart B,
      mem_antiInvariantSubmodule_iff.mpr (isComplexAntiInvariant_antiInvariantPart B)⟩)
  invFun p := (p.1 : _root_.LinearMap.BilinForm ℝ V) + (p.2 : _root_.LinearMap.BilinForm ℝ V)
  map_add' B₁ B₂ := Prod.ext (Subtype.ext (oneOnePart_add B₁ B₂))
    (Subtype.ext (antiInvariantPart_add B₁ B₂))
  map_smul' r B := Prod.ext (Subtype.ext (oneOnePart_smul r B))
    (Subtype.ext (antiInvariantPart_smul r B))
  left_inv B := oneOnePart_add_antiInvariantPart B
  right_inv p := Prod.ext
    (Subtype.ext (by
      dsimp only; rw [oneOnePart_add, (mem_oneOneSubmodule_iff.mp p.1.2).oneOnePart_eq,
        (mem_antiInvariantSubmodule_iff.mp p.2.2).oneOnePart_eq_zero, add_zero]))
    (Subtype.ext (by
      dsimp only; rw [antiInvariantPart_add,
        (mem_oneOneSubmodule_iff.mp p.1.2).antiInvariantPart_eq_zero,
        (mem_antiInvariantSubmodule_iff.mp p.2.2).antiInvariantPart_eq, zero_add]))

/-- Definitional expansion of `PaperLib.LinearMap.BilinForm.bidegreeSplitEquiv`. -/
theorem bidegreeSplitEquiv_def (B : _root_.LinearMap.BilinForm ℝ V) :
    bidegreeSplitEquiv B =
      (⟨oneOnePart B, mem_oneOneSubmodule_iff.mpr (isComplexInvariant_oneOnePart B)⟩,
        ⟨antiInvariantPart B,
          mem_antiInvariantSubmodule_iff.mpr (isComplexAntiInvariant_antiInvariantPart B)⟩) := rfl

/-- The first component of `bidegreeSplitEquiv B` is `oneOnePart B`. -/
@[simp, grind =]
theorem bidegreeSplitEquiv_apply_fst (B : _root_.LinearMap.BilinForm ℝ V) :
    ((bidegreeSplitEquiv B).1 : _root_.LinearMap.BilinForm ℝ V) = oneOnePart B := rfl

/-- The second component of `bidegreeSplitEquiv B` is `antiInvariantPart B`. -/
@[simp, grind =]
theorem bidegreeSplitEquiv_apply_snd (B : _root_.LinearMap.BilinForm ℝ V) :
    ((bidegreeSplitEquiv B).2 : _root_.LinearMap.BilinForm ℝ V) = antiInvariantPart B := rfl

/-- The inverse of `bidegreeSplitEquiv` adds the `(1, 1)`- and `(2, 0) + (0, 2)`-components. -/
@[simp, grind =]
theorem bidegreeSplitEquiv_symm_apply (p : oneOneSubmodule V × antiInvariantSubmodule V) :
    bidegreeSplitEquiv.symm p =
      (p.1 : _root_.LinearMap.BilinForm ℝ V) + (p.2 : _root_.LinearMap.BilinForm ℝ V) := rfl

namespace IsSymm

/-- `complexRotate` preserves symmetry of real bilinear forms. -/
theorem complexRotate {B : _root_.LinearMap.BilinForm ℝ V} (hB : B.IsSymm) :
    (BilinForm.complexRotate B).IsSymm := ⟨fun v w ↦ hB.eq (I • v) (I • w)⟩

/-- Taking the `(1, 1)`-part preserves symmetry of real bilinear forms. -/
theorem oneOnePart {B : _root_.LinearMap.BilinForm ℝ V} (hB : B.IsSymm) :
    (BilinForm.oneOnePart B).IsSymm :=
  oneOnePart_def B ▸ (hB.add (IsSymm.complexRotate hB)).smul (2⁻¹ : ℝ)

/-- Taking the `(2, 0) + (0, 2)`-part preserves symmetry of real bilinear forms. -/
theorem antiInvariantPart {B : _root_.LinearMap.BilinForm ℝ V} (hB : B.IsSymm) :
    (BilinForm.antiInvariantPart B).IsSymm :=
  antiInvariantPart_def B ▸ (hB.sub (IsSymm.complexRotate hB)).smul (2⁻¹ : ℝ)

end IsSymm

/-- `complexRotate B` is symmetric if and only if `B` is symmetric. -/
@[simp]
theorem isSymm_complexRotate_iff {B : _root_.LinearMap.BilinForm ℝ V} :
    (complexRotate B).IsSymm ↔ B.IsSymm :=
  ⟨fun h ↦ complexRotate_complexRotate B ▸ IsSymm.complexRotate h, IsSymm.complexRotate⟩

namespace IsAlt

/-- `complexRotate` preserves alternation of real bilinear forms. -/
theorem complexRotate {B : _root_.LinearMap.BilinForm ℝ V} (hB : B.IsAlt) :
    (BilinForm.complexRotate B).IsAlt := fun v ↦ hB (I • v)

/-- Taking the `(1, 1)`-part preserves alternation of real bilinear forms. -/
theorem oneOnePart {B : _root_.LinearMap.BilinForm ℝ V} (hB : B.IsAlt) :
    (BilinForm.oneOnePart B).IsAlt :=
  oneOnePart_def B ▸ (hB.add (IsAlt.complexRotate hB)).smul (2⁻¹ : ℝ)

/-- Taking the `(2, 0) + (0, 2)`-part preserves alternation of real bilinear forms. -/
theorem antiInvariantPart {B : _root_.LinearMap.BilinForm ℝ V} (hB : B.IsAlt) :
    (BilinForm.antiInvariantPart B).IsAlt :=
  antiInvariantPart_def B ▸ (hB.sub (IsAlt.complexRotate hB)).smul (2⁻¹ : ℝ)

end IsAlt

/-- `complexRotate B` is alternating if and only if `B` is alternating. -/
@[simp]
theorem isAlt_complexRotate_iff {B : _root_.LinearMap.BilinForm ℝ V} :
    (complexRotate B).IsAlt ↔ B.IsAlt :=
  ⟨fun h ↦ complexRotate_complexRotate B ▸ IsAlt.complexRotate h, IsAlt.complexRotate⟩

/-- Rotating a real bilinear form by `I` in both arguments leaves its Levi form unchanged. -/
@[simp]
theorem leviForm_complexRotate (B : _root_.LinearMap.BilinForm ℝ V) :
    (complexRotate B).leviForm = B.leviForm := by
  ext v w; apply Complex.ext
  · rw [re_leviForm_apply, re_leviForm_apply]
    simp only [complexRotate_apply, apply_I_smul_I_smul]; ring
  · rw [im_leviForm_apply, im_leviForm_apply]; simp only [complexRotate_apply]
    have h₁ : B (I • (I • v)) (I • w) = -B v (I • w) := by
      simp only [smul_smul, I_mul_I, neg_one_smul, map_neg, _root_.LinearMap.neg_apply]
    have h₂ : B (I • v) (I • (I • w)) = -B (I • v) w := by
      simp only [smul_smul, I_mul_I, neg_one_smul, map_neg]
    rw [h₁, h₂]; ring

/-- The Levi form kills the `(2, 0) + (0, 2)`-part of every real bilinear form. -/
@[simp]
theorem leviForm_antiInvariantPart (B : _root_.LinearMap.BilinForm ℝ V) :
    (antiInvariantPart B).leviForm = 0 :=
  isComplexAntiInvariant_iff_leviForm_eq_zero.mp (isComplexAntiInvariant_antiInvariantPart B)

/-- The Levi form of `oneOnePart B` coincides with the Levi form of `B`. -/
@[simp]
theorem leviForm_oneOnePart (B : _root_.LinearMap.BilinForm ℝ V) :
    (oneOnePart B).leviForm = B.leviForm := by
  conv_rhs => rw [← oneOnePart_add_antiInvariantPart B]
  rw [leviForm_add, leviForm_antiInvariantPart, add_zero]

end BidegreeSplitting

end LinearMap.BilinForm

namespace LinearMap

private lemma sesq_apply_I_smul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) : S (I • v) (I • w) = S v w := by
  rw [map_smulₛₗ₂, map_smul, conj_I, smul_eq_mul, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I,
    neg_neg, one_mul]

section SesquilinearCorrespondence

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

/-- The **real part** `(v, w) ↦ (S v w).re` of a complex sesquilinear form `S`, bundled as an
`ℝ`-linear map `(V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) →ₗ[ℝ] LinearMap.BilinForm ℝ V`. -/
@[expose]
def sesqRealPart : (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) →ₗ[ℝ] _root_.LinearMap.BilinForm ℝ V where
  toFun S := _root_.LinearMap.mk₂ ℝ (fun v w ↦ (S v w).re)
    (fun v₁ v₂ w ↦ by simp only [map_add, _root_.LinearMap.add_apply, add_re])
    (fun r v w ↦ by
      rw [← algebraMap_smul ℂ r v, map_smulₛₗ₂, coe_algebraMap, conj_ofReal, smul_eq_mul,
        re_ofReal_mul, smul_eq_mul])
    (fun v w₁ w₂ ↦ by simp only [map_add, add_re])
    (fun r v w ↦ by
      rw [← algebraMap_smul ℂ r w, map_smul, coe_algebraMap, smul_eq_mul, re_ofReal_mul,
        smul_eq_mul])
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Pointwise evaluation formula for `PaperLib.LinearMap.sesqRealPart`. -/
@[simp, grind =]
theorem sesqRealPart_apply (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    sesqRealPart S v w = (S v w).re := rfl

/-- The **imaginary part** `(v, w) ↦ (S v w).im` of a complex sesquilinear form `S`, bundled as an
`ℝ`-linear map `(V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) →ₗ[ℝ] LinearMap.BilinForm ℝ V`. -/
@[expose]
def sesqImagPart : (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) →ₗ[ℝ] _root_.LinearMap.BilinForm ℝ V where
  toFun S := _root_.LinearMap.mk₂ ℝ (fun v w ↦ (S v w).im)
    (fun v₁ v₂ w ↦ by simp only [map_add, _root_.LinearMap.add_apply, add_im])
    (fun r v w ↦ by
      rw [← algebraMap_smul ℂ r v, map_smulₛₗ₂, coe_algebraMap, conj_ofReal, smul_eq_mul,
        im_ofReal_mul, smul_eq_mul])
    (fun v w₁ w₂ ↦ by simp only [map_add, add_im])
    (fun r v w ↦ by
      rw [← algebraMap_smul ℂ r w, map_smul, coe_algebraMap, smul_eq_mul, im_ofReal_mul,
        smul_eq_mul])
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Pointwise evaluation formula for `PaperLib.LinearMap.sesqImagPart`. -/
@[simp, grind =]
theorem sesqImagPart_apply (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    sesqImagPart S v w = (S v w).im := rfl

/-- The real part of any complex sesquilinear form is `I`-invariant (of type `(1, 1)`). -/
theorem isComplexInvariant_sesqRealPart (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    BilinForm.IsComplexInvariant (sesqRealPart S) :=
  fun v w ↦ by simp only [sesqRealPart_apply, sesq_apply_I_smul_I_smul]

/-- The imaginary part of any complex sesquilinear form is `I`-invariant (of type `(1, 1)`). -/
theorem isComplexInvariant_sesqImagPart (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    BilinForm.IsComplexInvariant (sesqImagPart S) :=
  fun v w ↦ by simp only [sesqImagPart_apply, sesq_apply_I_smul_I_smul]

/-- `sesqImagPart S v w = sesqRealPart S (I • v) w` for any sesquilinear form `S`. -/
theorem sesqImagPart_apply_eq_sesqRealPart_I_smul_left (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    sesqImagPart S v w = sesqRealPart S (I • v) w := by
  simp only [sesqImagPart_apply, sesqRealPart_apply, map_smulₛₗ₂, conj_I, smul_eq_mul, neg_mul,
    neg_re, I_mul_re, neg_neg]

/-- `sesqImagPart S v w = -sesqRealPart S v (I • w)` for any sesquilinear form `S`. -/
theorem sesqImagPart_apply_eq_neg_sesqRealPart_I_smul_right (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    sesqImagPart S v w = -sesqRealPart S v (I • w) := by
  simp only [sesqImagPart_apply, sesqRealPart_apply, map_smul, smul_eq_mul, I_mul_re, neg_neg]

/-- Reconstructing a sesquilinear form `S` from its real part `sesqRealPart S`. -/
theorem sesqRealPart_add_I_mul_sesqRealPart (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    (sesqRealPart S v w : ℂ) + I * (sesqRealPart S (I • v) w : ℂ) = S v w := by
  rw [← sesqImagPart_apply_eq_sesqRealPart_I_smul_left, sesqRealPart_apply, sesqImagPart_apply,
    mul_comm I, re_add_im]

/-- The Levi form of `(2 : ℝ) • sesqRealPart S` recovers `S`. -/
theorem leviForm_two_smul_sesqRealPart (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    ((2 : ℝ) • sesqRealPart S).leviForm = S := by
  ext v w; apply Complex.ext
  · rw [re_leviForm_apply]
    simp only [_root_.LinearMap.smul_apply, smul_eq_mul, isComplexInvariant_sesqRealPart S v w,
      sesqRealPart_apply]; ring
  · rw [im_leviForm_apply]
    simp only [_root_.LinearMap.smul_apply, smul_eq_mul,
      (isComplexInvariant_sesqRealPart S).apply_I_smul_right v w,
      ← sesqImagPart_apply_eq_sesqRealPart_I_smul_left, sesqImagPart_apply]; ring

namespace BilinForm

/-- Twice the real part of the Levi form of any `B` equals its `(1, 1)`-part `oneOnePart B`. -/
@[simp]
theorem two_smul_sesqRealPart_leviForm (B : _root_.LinearMap.BilinForm ℝ V) :
    (2 : ℝ) • sesqRealPart B.leviForm = oneOnePart B := by
  ext v w
  simp only [_root_.LinearMap.smul_apply, smul_eq_mul, sesqRealPart_apply, re_leviForm_apply,
    BilinForm.oneOnePart_apply]; ring

namespace IsComplexInvariant

/-- For an `I`-invariant real bilinear form `B`, `(2 : ℝ) • sesqRealPart B.leviForm = B`. -/
theorem two_smul_sesqRealPart_leviForm {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) : (2 : ℝ) • sesqRealPart B.leviForm = B := by
  rw [BilinForm.two_smul_sesqRealPart_leviForm, hB.oneOnePart_eq]

end IsComplexInvariant

end BilinForm

/-- Bundled `ℝ`-linear isomorphism `(V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) ≃ₗ[ℝ] BilinForm.oneOneSubmodule V`
sending `S` to `(2 : ℝ) • sesqRealPart S`, with inverse given by the Levi form `B ↦ B.leviForm`. -/
@[expose]
noncomputable def sesqEquivOneOneSubmodule :
    (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) ≃ₗ[ℝ] BilinForm.oneOneSubmodule V where
  toFun S := ⟨(2 : ℝ) • sesqRealPart S, (BilinForm.oneOneSubmodule V).smul_mem 2
    (BilinForm.mem_oneOneSubmodule_iff.mpr (isComplexInvariant_sesqRealPart S))⟩
  invFun B := (B : _root_.LinearMap.BilinForm ℝ V).leviForm
  map_add' S₁ S₂ := Subtype.ext (by
    change (2 : ℝ) • sesqRealPart (S₁ + S₂) =
      (2 : ℝ) • sesqRealPart S₁ + (2 : ℝ) • sesqRealPart S₂
    rw [map_add, smul_add])
  map_smul' r S := Subtype.ext (by
    change (2 : ℝ) • sesqRealPart (r • S) = r • (2 : ℝ) • sesqRealPart S
    rw [map_smul, smul_comm])
  left_inv S := leviForm_two_smul_sesqRealPart S
  right_inv B := Subtype.ext
    (BilinForm.mem_oneOneSubmodule_iff.mp B.2).two_smul_sesqRealPart_leviForm

/-- Forward action of `PaperLib.LinearMap.sesqEquivOneOneSubmodule` as a real bilinear form. -/
@[simp, grind =]
theorem coe_sesqEquivOneOneSubmodule_apply (S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    (sesqEquivOneOneSubmodule S : _root_.LinearMap.BilinForm ℝ V) = (2 : ℝ) • sesqRealPart S := rfl

/-- Inverse action of `PaperLib.LinearMap.sesqEquivOneOneSubmodule`, recovering the Levi form. -/
@[simp, grind =]
theorem sesqEquivOneOneSubmodule_symm_apply (B : BilinForm.oneOneSubmodule V) :
    sesqEquivOneOneSubmodule.symm B = (B : _root_.LinearMap.BilinForm ℝ V).leviForm := rfl

/-- If `sesqRealPart S` is symmetric, then `sesqImagPart S` is automatically alternating. -/
theorem isAlt_sesqImagPart_of_isSymm_sesqRealPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : (sesqRealPart S).IsSymm) : (sesqImagPart S).IsAlt := fun v ↦ by
  have h₁ := sesqImagPart_apply_eq_sesqRealPart_I_smul_left S v v
  have h₂ := sesqImagPart_apply_eq_neg_sesqRealPart_I_smul_right S v v
  have h₃ := hS.eq (I • v) v; linarith

/-- A complex sesquilinear form `S` is Hermitian (`IsSymm`) iff `sesqRealPart S` is symmetric. -/
theorem isSymm_iff_isSymm_sesqRealPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    S.IsSymm ↔ (sesqRealPart S).IsSymm := by
  refine ⟨fun hS ↦ ⟨fun v w ↦ ?_⟩, fun hR ↦ ?_⟩
  · simpa only [conj_re, sesqRealPart_apply] using congrArg Complex.re (hS.eq v w)
  · have hI := isAlt_sesqImagPart_of_isSymm_sesqRealPart hR
    refine ⟨fun v w ↦ Complex.ext ?_ ?_⟩
    · simpa only [conj_re, sesqRealPart_apply] using hR.eq v w
    · simpa only [conj_im, sesqImagPart_apply] using hI.neg_eq v w

/-- `S` is Hermitian (`IsSymm`) iff `sesqRealPart S` is symmetric and `sesqImagPart S` is
alternating. -/
theorem isSymm_iff_isSymm_sesqRealPart_and_isAlt_sesqImagPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    S.IsSymm ↔ (sesqRealPart S).IsSymm ∧ (sesqImagPart S).IsAlt :=
  ⟨fun h ↦ ⟨isSymm_iff_isSymm_sesqRealPart.mp h,
    isAlt_sesqImagPart_of_isSymm_sesqRealPart (isSymm_iff_isSymm_sesqRealPart.mp h)⟩,
    fun h ↦ isSymm_iff_isSymm_sesqRealPart.mpr h.1⟩

/-- `S` is Hermitian if and only if `(2 : ℝ) • sesqRealPart S` is symmetric. -/
theorem isSymm_iff_isSymm_two_smul_sesqRealPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    S.IsSymm ↔ ((2 : ℝ) • sesqRealPart S).IsSymm := by
  rw [isSymm_iff_isSymm_sesqRealPart]
  refine ⟨fun h ↦ h.smul (2 : ℝ), fun h ↦ ⟨fun v w ↦ ?_⟩⟩
  have hvw := h.eq v w; simp only [_root_.LinearMap.smul_apply, smul_eq_mul] at hvw; linarith

/-- If `sesqRealPart S` is alternating, then `sesqImagPart S` is symmetric. -/
theorem isSymm_sesqImagPart_of_isAlt_sesqRealPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : (sesqRealPart S).IsAlt) : (sesqImagPart S).IsSymm :=
  ⟨fun v w ↦ by
    rw [sesqImagPart_apply_eq_sesqRealPart_I_smul_left, ← hS.neg_eq w (I • v),
      ← sesqImagPart_apply_eq_neg_sesqRealPart_I_smul_right]⟩

/-- `S` is skew-Hermitian (`IsSkewHermitian`) iff `sesqRealPart S` is alternating. -/
theorem isSkewHermitian_iff_isAlt_sesqRealPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    S.IsSkewHermitian ↔ (sesqRealPart S).IsAlt := by
  rw [_root_.LinearMap.isSkewHermitian_iff]
  refine ⟨fun hS v ↦ ?_, fun hR v w ↦ ?_⟩
  · have h := congrArg Complex.re (hS v v)
    simp only [star_def, conj_re, neg_re] at h; rw [sesqRealPart_apply]; linarith
  · have hI := isSymm_sesqImagPart_of_isAlt_sesqRealPart hR; apply Complex.ext
    · have h := hR.neg_eq v w; simp only [sesqRealPart_apply] at h
      simp only [star_def, conj_re, neg_re]; linarith
    · have h := hI.eq v w; simp only [sesqImagPart_apply] at h
      simp only [star_def, conj_im, neg_im, h]

namespace IsSkewHermitian

/-- Every skew-Hermitian complex sesquilinear form has symmetric imaginary part. -/
theorem isSymm_sesqImagPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : S.IsSkewHermitian) : (sesqImagPart S).IsSymm :=
  isSymm_sesqImagPart_of_isAlt_sesqRealPart (isSkewHermitian_iff_isAlt_sesqRealPart.mp hS)

end IsSkewHermitian

/-- `S` is skew-Hermitian if and only if `(2 : ℝ) • sesqRealPart S` is alternating. -/
theorem isSkewHermitian_iff_isAlt_two_smul_sesqRealPart {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    S.IsSkewHermitian ↔ ((2 : ℝ) • sesqRealPart S).IsAlt := by
  rw [isSkewHermitian_iff_isAlt_sesqRealPart]
  refine ⟨fun h ↦ h.smul (2 : ℝ), fun h v ↦ ?_⟩
  have hv : ((2 : ℝ) • sesqRealPart S) v v = 0 := h v
  simp only [_root_.LinearMap.smul_apply, smul_eq_mul] at hv; linarith

namespace BilinForm.IsComplexInvariant

/-- An `I`-invariant real bilinear form `B` has Hermitian Levi form iff `B` is symmetric. -/
theorem isSymm_leviForm_iff {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) : B.leviForm.IsSymm ↔ B.IsSymm := by
  rw [isSymm_iff_isSymm_two_smul_sesqRealPart, hB.two_smul_sesqRealPart_leviForm]

/-- An `I`-invariant real bilinear form `B` has skew-Hermitian Levi form iff `B` is alternating. -/
theorem isSkewHermitian_leviForm_iff {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexInvariant B) : B.leviForm.IsSkewHermitian ↔ B.IsAlt := by
  rw [isSkewHermitian_iff_isAlt_two_smul_sesqRealPart, hB.two_smul_sesqRealPart_leviForm]

end BilinForm.IsComplexInvariant

end SesquilinearCorrespondence

namespace BilinForm

section ComplexBilinearCorrespondence

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

/-- The **real part** `(v, w) ↦ (Φ v w).re` of a complex bilinear form `Φ`, bundled as an
`ℝ`-linear map `LinearMap.BilinForm ℂ V →ₗ[ℝ] LinearMap.BilinForm ℝ V`. -/
@[expose]
def complexRealPart : _root_.LinearMap.BilinForm ℂ V →ₗ[ℝ] _root_.LinearMap.BilinForm ℝ V where
  toFun Φ := _root_.LinearMap.mk₂ ℝ (fun v w ↦ (Φ v w).re)
    (fun v₁ v₂ w ↦ by simp only [map_add, _root_.LinearMap.add_apply, add_re])
    (fun r v w ↦ by
      rw [← algebraMap_smul ℂ r v, map_smul₂, coe_algebraMap, smul_eq_mul, re_ofReal_mul,
        smul_eq_mul])
    (fun v w₁ w₂ ↦ by simp only [map_add, add_re])
    (fun r v w ↦ by
      rw [← algebraMap_smul ℂ r w, map_smul, coe_algebraMap, smul_eq_mul, re_ofReal_mul,
        smul_eq_mul])
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.complexRealPart`. -/
@[simp, grind =]
theorem complexRealPart_apply (Φ : _root_.LinearMap.BilinForm ℂ V) (v w : V) :
    complexRealPart Φ v w = (Φ v w).re := rfl

/-- The real part of every complex bilinear form is `I`-anti-invariant. -/
theorem isComplexAntiInvariant_complexRealPart (Φ : _root_.LinearMap.BilinForm ℂ V) :
    IsComplexAntiInvariant (complexRealPart Φ) := fun v w ↦ by
  simp only [complexRealPart_apply, map_smul, _root_.LinearMap.smul_apply, smul_eq_mul,
    ← mul_assoc, I_mul_I, neg_one_mul, neg_re]

namespace IsComplexAntiInvariant

/-- The **complex-bilinear lift** `(v, w) ↦ (B v w : ℂ) - I * (B v (I • w) : ℂ)` of an
`I`-anti-invariant real bilinear form `B`. -/
@[expose]
def toComplexBilinForm {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) : _root_.LinearMap.BilinForm ℂ V :=
  _root_.LinearMap.mk₂ ℂ (fun v w ↦ (B v w : ℂ) - I * (B v (I • w) : ℂ))
    (fun v₁ v₂ w ↦ by simp only [map_add, _root_.LinearMap.add_apply, ofReal_add]; ring)
    (fun c v w ↦ by
      rw [← Complex.re_smul_add_im_smul c v]
      simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
        hB.apply_I_smul_left v w, hB v w, smul_eq_mul]
      apply Complex.ext <;> simp; ring)
    (fun v w₁ w₂ ↦ by simp only [smul_add, map_add, ofReal_add]; ring)
    (fun c v w ↦ by
      rw [← Complex.re_smul_add_im_smul c w]
      simp only [smul_add, smul_comm I, smul_smul, I_mul_I, neg_one_smul, map_add, map_smul,
        map_neg, smul_eq_mul]
      apply Complex.ext <;> simp; ring)

/-- Pointwise evaluation formula for `IsComplexAntiInvariant.toComplexBilinForm`. -/
@[simp, grind =]
theorem toComplexBilinForm_apply {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) (v w : V) :
    hB.toComplexBilinForm v w = (B v w : ℂ) - I * (B v (I • w) : ℂ) := rfl

end IsComplexAntiInvariant

/-- Projected complex-bilinear lift of `antiInvariantPart B` for any `B : BilinForm ℝ V`. -/
@[expose]
noncomputable def toComplexBilinForm (B : _root_.LinearMap.BilinForm ℝ V) :
    _root_.LinearMap.BilinForm ℂ V :=
  (isComplexAntiInvariant_antiInvariantPart B).toComplexBilinForm

/-- Definitional expansion of `PaperLib.LinearMap.BilinForm.toComplexBilinForm`. -/
theorem toComplexBilinForm_def (B : _root_.LinearMap.BilinForm ℝ V) :
    toComplexBilinForm B = (isComplexAntiInvariant_antiInvariantPart B).toComplexBilinForm := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.toComplexBilinForm`. -/
@[simp, grind =]
theorem toComplexBilinForm_apply (B : _root_.LinearMap.BilinForm ℝ V) (v w : V) :
    toComplexBilinForm B v w =
      (antiInvariantPart B v w : ℂ) - I * (antiInvariantPart B v (I • w) : ℂ) := rfl

namespace IsComplexAntiInvariant

/-- On an `I`-anti-invariant real bilinear form `B`, `hB.toComplexBilinForm` agrees with
`toComplexBilinForm B`. -/
theorem toComplexBilinForm_eq {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) : hB.toComplexBilinForm = BilinForm.toComplexBilinForm B := by
  ext v w
  simp only [IsComplexAntiInvariant.toComplexBilinForm_apply, BilinForm.toComplexBilinForm_apply,
    hB.antiInvariantPart_eq]

end IsComplexAntiInvariant

/-- Taking the real part of the complex-bilinear lift of an `I`-anti-invariant form recovers it. -/
@[simp]
theorem complexRealPart_toComplexBilinForm {B : _root_.LinearMap.BilinForm ℝ V}
    (hB : IsComplexAntiInvariant B) : complexRealPart hB.toComplexBilinForm = B := by
  ext v w; simp [IsComplexAntiInvariant.toComplexBilinForm_apply]

/-- Lifting the real part of a complex bilinear form recovers the original form. -/
@[simp]
theorem toComplexBilinForm_complexRealPart (Φ : _root_.LinearMap.BilinForm ℂ V) :
    (isComplexAntiInvariant_complexRealPart Φ).toComplexBilinForm = Φ := by
  ext v w; rw [IsComplexAntiInvariant.toComplexBilinForm_apply]
  simp only [complexRealPart_apply, map_smul, smul_eq_mul, I_mul_re, ofReal_neg, mul_neg,
    sub_neg_eq_add]
  rw [mul_comm I, re_add_im]

/-- Bundled `ℝ`-linear isomorphism `LinearMap.BilinForm ℂ V ≃ₗ[ℝ] antiInvariantSubmodule V`
sending `Φ` to `complexRealPart Φ`, with inverse `IsComplexAntiInvariant.toComplexBilinForm`. -/
@[expose]
def complexBilinEquivAntiInvariantSubmodule :
    _root_.LinearMap.BilinForm ℂ V ≃ₗ[ℝ] antiInvariantSubmodule V where
  toFun Φ := ⟨complexRealPart Φ,
    mem_antiInvariantSubmodule_iff.mpr (isComplexAntiInvariant_complexRealPart Φ)⟩
  invFun B := (mem_antiInvariantSubmodule_iff.mp B.2).toComplexBilinForm
  map_add' Φ₁ Φ₂ := Subtype.ext (complexRealPart.map_add Φ₁ Φ₂)
  map_smul' r Φ := Subtype.ext (complexRealPart.map_smul r Φ)
  left_inv Φ := toComplexBilinForm_complexRealPart Φ
  right_inv B := Subtype.ext (complexRealPart_toComplexBilinForm
    (mem_antiInvariantSubmodule_iff.mp B.2))

/-- Forward action of `complexBilinEquivAntiInvariantSubmodule` as a real bilinear form. -/
@[simp, grind =]
theorem coe_complexBilinEquivAntiInvariantSubmodule_apply (Φ : _root_.LinearMap.BilinForm ℂ V) :
    (complexBilinEquivAntiInvariantSubmodule Φ : _root_.LinearMap.BilinForm ℝ V) =
      complexRealPart Φ := rfl

/-- Inverse action of `complexBilinEquivAntiInvariantSubmodule`. -/
@[simp, grind =]
theorem complexBilinEquivAntiInvariantSubmodule_symm_apply (B : antiInvariantSubmodule V) :
    complexBilinEquivAntiInvariantSubmodule.symm B =
      (mem_antiInvariantSubmodule_iff.mp B.2).toComplexBilinForm := rfl

/-- `Φ` is symmetric over `ℂ` if and only if `complexRealPart Φ` is symmetric over `ℝ`. -/
@[simp]
theorem isSymm_complexRealPart_iff {Φ : _root_.LinearMap.BilinForm ℂ V} :
    (complexRealPart Φ).IsSymm ↔ Φ.IsSymm := by
  refine ⟨fun hR ↦ ?_, fun hΦ ↦ ⟨fun v w ↦ congrArg Complex.re (hΦ.eq v w)⟩⟩
  rw [← toComplexBilinForm_complexRealPart Φ]; refine ⟨fun v w ↦ ?_⟩
  simp only [IsComplexAntiInvariant.toComplexBilinForm_apply]
  rw [hR.eq v w, ← (isComplexAntiInvariant_complexRealPart Φ).apply_I_smul_left v w,
    hR.eq (I • v) w]

/-- `Φ` is alternating over `ℂ` if and only if `complexRealPart Φ` is alternating over `ℝ`. -/
@[simp]
theorem isAlt_complexRealPart_iff {Φ : _root_.LinearMap.BilinForm ℂ V} :
    (complexRealPart Φ).IsAlt ↔ Φ.IsAlt := by
  refine ⟨fun hR v ↦ ?_, fun hΦ v ↦ ?_⟩
  · rw [← toComplexBilinForm_complexRealPart Φ, IsComplexAntiInvariant.toComplexBilinForm_apply]
    have h₁ : complexRealPart Φ v v = 0 := hR v
    have h₂ : complexRealPart Φ v (I • v) = 0 := by
      have hneg := hR.neg_eq v (I • v)
      have hcomm := (isComplexAntiInvariant_complexRealPart Φ).apply_I_smul_left v v; linarith
    simp [h₁, h₂]
  · simpa only [complexRealPart_apply, zero_re] using congrArg Complex.re (hΦ v)

/-- **Full bidegree decomposition isomorphism**: every real bilinear form `B` on `V` corresponds
`ℝ`-linearly and bijectively to `(B.leviForm, toComplexBilinForm B)` in
`(V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) × LinearMap.BilinForm ℂ V`, with inverse
`(S, Φ) ↦ (2 : ℝ) • sesqRealPart S + complexRealPart Φ`. -/
@[expose]
noncomputable def realBilinEquivSesqProdComplexBilin :
    _root_.LinearMap.BilinForm ℝ V ≃ₗ[ℝ]
      (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) × _root_.LinearMap.BilinForm ℂ V where
  toFun B := (B.leviForm, toComplexBilinForm B)
  invFun p := (2 : ℝ) • sesqRealPart p.1 + complexRealPart p.2
  map_add' B₁ B₂ := Prod.ext (leviForm_add B₁ B₂) (by
    ext v w
    simp only [toComplexBilinForm_apply, antiInvariantPart_add,
      _root_.LinearMap.BilinForm.add_apply, Prod.snd_add, ofReal_add]
    ring)
  map_smul' r B := Prod.ext (by
    ext v w; simp only [leviForm_smul, _root_.LinearMap.smul_apply, Prod.smul_fst,
      RingHom.id_apply, Complex.coe_smul]) (by
    ext v w; simp only [toComplexBilinForm_apply, antiInvariantPart_smul,
      _root_.LinearMap.smul_apply, Prod.smul_snd, smul_eq_mul, ofReal_mul, RingHom.id_apply,
      Complex.real_smul]; ring)
  left_inv B := by
    dsimp only; rw [two_smul_sesqRealPart_leviForm, toComplexBilinForm_def,
      complexRealPart_toComplexBilinForm, oneOnePart_add_antiInvariantPart]
  right_inv p := by
    rcases p with ⟨S, Φ⟩; dsimp only; refine Prod.ext ?_ ?_
    · rw [leviForm_add, leviForm_two_smul_sesqRealPart,
        isComplexAntiInvariant_iff_leviForm_eq_zero.mp (isComplexAntiInvariant_complexRealPart Φ),
        add_zero]
    · have hS : IsComplexInvariant ((2 : ℝ) • sesqRealPart S) :=
        mem_oneOneSubmodule_iff.mp ((oneOneSubmodule V).smul_mem 2
          (mem_oneOneSubmodule_iff.mpr (isComplexInvariant_sesqRealPart S)))
      have hanti :
          antiInvariantPart ((2 : ℝ) • sesqRealPart S + complexRealPart Φ) = complexRealPart Φ := by
        rw [antiInvariantPart_add, hS.antiInvariantPart_eq_zero,
          (isComplexAntiInvariant_complexRealPart Φ).antiInvariantPart_eq, zero_add]
      ext v w
      rw [toComplexBilinForm_apply, hanti, ← IsComplexAntiInvariant.toComplexBilinForm_apply
        (isComplexAntiInvariant_complexRealPart Φ), toComplexBilinForm_complexRealPart]

/-- Forward action of `realBilinEquivSesqProdComplexBilin`. -/
@[simp, grind =]
theorem realBilinEquivSesqProdComplexBilin_apply (B : _root_.LinearMap.BilinForm ℝ V) :
    realBilinEquivSesqProdComplexBilin B = (B.leviForm, toComplexBilinForm B) := rfl

/-- Inverse action of `realBilinEquivSesqProdComplexBilin`. -/
@[simp, grind =]
theorem realBilinEquivSesqProdComplexBilin_symm_apply
    (p : (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) × _root_.LinearMap.BilinForm ℂ V) :
    realBilinEquivSesqProdComplexBilin.symm p =
      (2 : ℝ) • sesqRealPart p.1 + complexRealPart p.2 := rfl

/-- Under the full bidegree decomposition, `B` is symmetric iff `B.leviForm` is Hermitian and
`toComplexBilinForm B` is symmetric. -/
theorem isSymm_iff_leviForm_and_toComplexBilinForm {B : _root_.LinearMap.BilinForm ℝ V} :
    B.IsSymm ↔ B.leviForm.IsSymm ∧ (toComplexBilinForm B).IsSymm := by
  rw [← leviForm_oneOnePart B, (isComplexInvariant_oneOnePart B).isSymm_leviForm_iff,
    toComplexBilinForm_def, ← isSymm_complexRealPart_iff, complexRealPart_toComplexBilinForm]
  exact ⟨fun h ↦ ⟨IsSymm.oneOnePart h, IsSymm.antiInvariantPart h⟩,
    fun ⟨h₁, h₂⟩ ↦ oneOnePart_add_antiInvariantPart B ▸ h₁.add h₂⟩

/-- Under the full bidegree decomposition, `B` is alternating iff `B.leviForm` is skew-Hermitian
and `toComplexBilinForm B` is alternating. -/
theorem isAlt_iff_leviForm_and_toComplexBilinForm {B : _root_.LinearMap.BilinForm ℝ V} :
    B.IsAlt ↔ B.leviForm.IsSkewHermitian ∧ (toComplexBilinForm B).IsAlt := by
  rw [← leviForm_oneOnePart B, (isComplexInvariant_oneOnePart B).isSkewHermitian_leviForm_iff,
    toComplexBilinForm_def, ← isAlt_complexRealPart_iff, complexRealPart_toComplexBilinForm]
  exact ⟨fun h ↦ ⟨IsAlt.oneOnePart h, IsAlt.antiInvariantPart h⟩,
    fun ⟨h₁, h₂⟩ ↦ oneOnePart_add_antiInvariantPart B ▸ h₁.add h₂⟩

end ComplexBilinearCorrespondence

section Witnesses

private def stdSesqFormComplex : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ :=
  _root_.LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun z w ↦ conj z * w)
    (fun z₁ z₂ w ↦ by rw [map_add, add_mul])
    (fun c z w ↦ by simp only [smul_eq_mul, map_mul, mul_assoc])
    (fun z w₁ w₂ ↦ mul_add (conj z) w₁ w₂)
    (fun c z w ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring)

private lemma stdSesqFormComplex_isSymm : stdSesqFormComplex.IsSymm := ⟨fun z w ↦ by
  change conj (conj z * w) = conj w * z; rw [map_mul, conj_conj, mul_comm]⟩

private lemma sesqRealPart_stdSesqFormComplex_one_one :
    sesqRealPart stdSesqFormComplex 1 1 = 1 := by change (conj (1 : ℂ) * 1).re = 1; simp

private lemma complexRealPart_mul_one_one :
    complexRealPart (_root_.LinearMap.mul ℂ ℂ) 1 1 = 1 := by simp

/-- On `ℂ`, `(z, w) ↦ (conj z * w).re` is a nonzero symmetric `I`-invariant real bilinear form that
is not `I`-anti-invariant. -/
theorem exists_isComplexInvariant_not_isComplexAntiInvariant :
    ∃ B : _root_.LinearMap.BilinForm ℝ ℂ,
      B ≠ 0 ∧ B.IsSymm ∧ IsComplexInvariant B ∧ ¬ IsComplexAntiInvariant B := by
  refine ⟨sesqRealPart stdSesqFormComplex, fun h0 ↦ ?_,
    isSymm_iff_isSymm_sesqRealPart.mp stdSesqFormComplex_isSymm,
    isComplexInvariant_sesqRealPart stdSesqFormComplex, fun hanti ↦ ?_⟩
  · have h := _root_.LinearMap.congr_fun₂ h0 1 1
    rw [sesqRealPart_stdSesqFormComplex_one_one, _root_.LinearMap.BilinForm.zero_apply] at h
    norm_num at h
  · have h₁ := isComplexInvariant_sesqRealPart stdSesqFormComplex 1 1
    have h₂ := hanti 1 1; linarith [sesqRealPart_stdSesqFormComplex_one_one]

/-- On `ℂ`, `(z, w) ↦ (I * (conj z * w)).re` is a nonzero alternating `I`-invariant real bilinear
form whose Levi form is skew-Hermitian. -/
theorem exists_isAlt_isComplexInvariant_ne_zero :
    ∃ B : _root_.LinearMap.BilinForm ℝ ℂ,
      B ≠ 0 ∧ B.IsAlt ∧ IsComplexInvariant B ∧ B.leviForm.IsSkewHermitian := by
  let S : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ := I • stdSesqFormComplex
  have hS : S.IsSkewHermitian :=
    stdSesqFormComplex_isSymm.isSkewHermitian_smul (by simp [skewAdjoint.mem_iff])
  have hinv := isComplexInvariant_sesqRealPart S
  have halt := isSkewHermitian_iff_isAlt_sesqRealPart.mp hS
  refine ⟨sesqRealPart S, fun h0 ↦ ?_, halt, hinv, hinv.isSkewHermitian_leviForm_iff.mpr halt⟩
  have h := _root_.LinearMap.congr_fun₂ h0 1 I
  have hBI : sesqRealPart S 1 I = -1 := by change (I * (conj (1 : ℂ) * I)).re = -1; simp
  rw [hBI, _root_.LinearMap.BilinForm.zero_apply] at h; norm_num at h

/-- On `ℂ`, `(z, w) ↦ (z * w).re` is a nonzero symmetric `I`-anti-invariant real bilinear form that
is not `I`-invariant. -/
theorem exists_isComplexAntiInvariant_not_isComplexInvariant :
    ∃ B : _root_.LinearMap.BilinForm ℝ ℂ,
      B ≠ 0 ∧ B.IsSymm ∧ IsComplexAntiInvariant B ∧ ¬ IsComplexInvariant B := by
  refine ⟨complexRealPart (_root_.LinearMap.mul ℂ ℂ), fun h0 ↦ ?_,
    isSymm_complexRealPart_iff.mpr ⟨fun z w ↦ mul_comm z w⟩,
    isComplexAntiInvariant_complexRealPart (_root_.LinearMap.mul ℂ ℂ), fun hinv ↦ ?_⟩
  · have h := _root_.LinearMap.congr_fun₂ h0 1 1
    rw [complexRealPart_mul_one_one, _root_.LinearMap.BilinForm.zero_apply] at h; norm_num at h
  · have h₁ := isComplexAntiInvariant_complexRealPart (_root_.LinearMap.mul ℂ ℂ) 1 1
    have h₂ := hinv 1 1; linarith [complexRealPart_mul_one_one]

/-- On `ℂ`, the sum of `(z, w) ↦ (conj z * w).re` and `(z, w) ↦ (z * w).re` is neither
`I`-invariant nor `I`-anti-invariant. -/
theorem exists_not_isComplexInvariant_and_not_isComplexAntiInvariant :
    ∃ B : _root_.LinearMap.BilinForm ℝ ℂ, ¬ IsComplexInvariant B ∧ ¬ IsComplexAntiInvariant B := by
  let B₁ := sesqRealPart stdSesqFormComplex
  let B₂ := complexRealPart (_root_.LinearMap.mul ℂ ℂ)
  have h₃ : B₁ 1 1 = 1 := sesqRealPart_stdSesqFormComplex_one_one
  have h₄ : B₂ 1 1 = 1 := complexRealPart_mul_one_one
  have h₁ : B₁ (I • (1 : ℂ)) (I • (1 : ℂ)) = 1 :=
    (isComplexInvariant_sesqRealPart stdSesqFormComplex 1 1).trans h₃
  have h₂ : B₂ (I • (1 : ℂ)) (I • (1 : ℂ)) = -1 :=
    (isComplexAntiInvariant_complexRealPart (_root_.LinearMap.mul ℂ ℂ) 1 1).trans (by rw [h₄])
  refine ⟨B₁ + B₂, fun hinv ↦ ?_, fun hanti ↦ ?_⟩
  · have h := hinv 1 1
    simp only [_root_.LinearMap.BilinForm.add_apply, h₁, h₂, h₃, h₄] at h; linarith
  · have h := hanti 1 1
    simp only [_root_.LinearMap.BilinForm.add_apply, h₁, h₂, h₃, h₄] at h; linarith

end Witnesses

end BilinForm

end LinearMap

end PaperLib
