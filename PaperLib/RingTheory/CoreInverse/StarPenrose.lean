module

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarProjection

/-!
# Penrose `{1,3}`-, `{1,4}`-, and Moore–Penrose Inverses and Star Projections

This module develops `{1,3}`-inverses, `{1,4}`-inverses, and Moore–Penrose inverses across
multiplicative `Star` carriers, involutive `StarMul` semigroups, `StarMul` monoids (together with
the positive Drazin index `posDrazinIndex`), and unital `StarRing`s:

1. **Predicates and chosen witnesses**: `StarRing.IsOneThreeInverse`,
   `StarRing.IsOneThreeInvertible`, `StarRing.oneThreeInverse`, `StarRing.IsOneFourInverse`,
   `StarRing.IsOneFourInvertible`, `StarRing.oneFourInverse`, `StarRing.IsMoorePenroseInverse`,
   `StarRing.IsMoorePenroseInvertible`, and `StarRing.moorePenroseInverse`.
2. **Semigroup star projections, involution duality, and Penrose uniqueness**: projection
   invariance (`a * y₁ = a * y₂` and `y₁ * a = y₂ * a`), `{1,3}`–`{1,4}` involution duality,
   Kaplansky–Rickart self-adjoint cancellation criteria, uniqueness of the Moore–Penrose inverse,
   and the `{1,4}`–`{1,3}` product formula `y * a * x`.
3. **Positive Drazin index**: `posDrazinIndex` (`i(a) = max (drazinIndex a) 1` on Drazin-invertible
   elements), involution invariance `posDrazinIndex_star`, and group-invertibility characterization
   at `posDrazinIndex a = 1`.
4. **Hartwig–Chen star-projection characterizations in `StarRing`s**: uniqueness of star projections
   generating equal principal one-sided ideals (`eq_of_isStarProjection_of_span_right_eq`,
   `eq_of_isStarProjection_of_span_left_eq`) and characterization of `{1,3}`- and
   `{1,4}`-invertibility via unique star projections.

## Main declarations

- `StarRing.IsOneThreeInverse`, `StarRing.IsOneThreeInvertible`, `StarRing.oneThreeInverse`,
  `StarRing.IsOneFourInverse`, `StarRing.IsOneFourInvertible`, `StarRing.oneFourInverse`,
  `StarRing.IsMoorePenroseInverse`, `StarRing.IsMoorePenroseInvertible`,
  `StarRing.moorePenroseInverse`.
- `StarRing.IsOneThreeInverse.isStarProjection_mul`, `StarRing.IsOneThreeInverse.mul_eq_mul`,
  `StarRing.IsOneFourInverse.isStarProjection_mul`, `StarRing.IsOneFourInverse.mul_eq_mul`,
  `StarRing.isOneFourInverse_iff_isOneThreeInverse_star`, `StarRing.isOneThreeInverse_star_iff`,
  `StarRing.IsMoorePenroseInverse.unique`,
  `StarRing.isMoorePenroseInverse_mul_of_oneFour_of_oneThree`,
  `StarRing.isMoorePenroseInvertible_iff_oneThree_and_oneFour`,
  `StarRing.isOneThreeInverse_star_of_eq_mul_star_self`,
  `StarRing.isOneFourInverse_star_of_eq_self_mul_star_mul`.
- `posDrazinIndex`, `IsDrazinInvertible.posDrazinIndex_eq_max_drazinIndex_one`,
  `posDrazinIndex_star`, `isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one`.
- `StarRing.eq_of_isStarProjection_of_span_right_eq`,
  `StarRing.eq_of_isStarProjection_of_span_left_eq`,
  `StarRing.isOneThreeInvertible_iff_existsUnique_isStarProjection_span_eq`,
  `StarRing.isOneFourInvertible_iff_existsUnique_isStarProjection_span_eq`.
-/

@[expose] public section

namespace StarRing

section MulStar

variable {R : Type*} [Mul R] [Star R]

/-- An element `y` is a `{1,3}`-inverse of `a` if `a * y * a = a` and `star (a * y) = a * y`. -/
def IsOneThreeInverse (a y : R) : Prop :=
  IsInnerInverse a y ∧ IsSelfAdjoint (a * y)

/-- Definitional equality for `StarRing.IsOneThreeInverse`. -/
theorem isOneThreeInverse_def (a y : R) :
    IsOneThreeInverse a y = (IsInnerInverse a y ∧ IsSelfAdjoint (a * y)) := rfl

@[simp, grind =]
theorem isOneThreeInverse_iff {a y : R} :
    IsOneThreeInverse a y ↔ a * y * a = a ∧ star (a * y) = a * y := by
  rw [IsOneThreeInverse, isInnerInverse_iff, isSelfAdjoint_iff]

/-- Every `{1,3}`-inverse of `a` is an inner inverse of `a`. -/
theorem IsOneThreeInverse.isInnerInverse {a y : R} (h : IsOneThreeInverse a y) :
    IsInnerInverse a y := h.1

/-- For any `{1,3}`-inverse `y` of `a`, `a * y` is self-adjoint. -/
theorem IsOneThreeInverse.isSelfAdjoint_mul {a y : R} (h : IsOneThreeInverse a y) :
    IsSelfAdjoint (a * y) := h.2

/-- An element `a` is `{1,3}`-invertible if it admits a `{1,3}`-inverse. -/
def IsOneThreeInvertible (a : R) : Prop :=
  ∃ y : R, IsOneThreeInverse a y

/-- Definitional equality for `StarRing.IsOneThreeInvertible`. -/
theorem isOneThreeInvertible_def (a : R) :
    IsOneThreeInvertible a = ∃ y : R, IsOneThreeInverse a y := rfl

@[simp, grind =]
theorem isOneThreeInvertible_iff {a : R} :
    IsOneThreeInvertible a ↔ ∃ y : R, IsOneThreeInverse a y := Iff.rfl

/-- Any `{1,3}`-inverse witnesses `{1,3}`-invertibility. -/
theorem IsOneThreeInverse.isOneThreeInvertible {a y : R} (h : IsOneThreeInverse a y) :
    IsOneThreeInvertible a := ⟨y, h⟩

/-- Every `{1,3}`-invertible element is von Neumann regular. -/
theorem IsOneThreeInvertible.isVonNeumannRegularElem {a : R} (h : IsOneThreeInvertible a) :
    IsVonNeumannRegularElem a :=
  let ⟨y, hy⟩ := h; ⟨y, hy.isInnerInverse⟩

/-- An element `y` is a `{1,4}`-inverse of `a` if `a * y * a = a` and `star (y * a) = y * a`. -/
def IsOneFourInverse (a y : R) : Prop :=
  IsInnerInverse a y ∧ IsSelfAdjoint (y * a)

/-- Definitional equality for `StarRing.IsOneFourInverse`. -/
theorem isOneFourInverse_def (a y : R) :
    IsOneFourInverse a y = (IsInnerInverse a y ∧ IsSelfAdjoint (y * a)) := rfl

@[simp, grind =]
theorem isOneFourInverse_iff {a y : R} :
    IsOneFourInverse a y ↔ a * y * a = a ∧ star (y * a) = y * a := by
  rw [IsOneFourInverse, isInnerInverse_iff, isSelfAdjoint_iff]

/-- Every `{1,4}`-inverse of `a` is an inner inverse of `a`. -/
theorem IsOneFourInverse.isInnerInverse {a y : R} (h : IsOneFourInverse a y) :
    IsInnerInverse a y := h.1

/-- For any `{1,4}`-inverse `y` of `a`, `y * a` is self-adjoint. -/
theorem IsOneFourInverse.isSelfAdjoint_mul {a y : R} (h : IsOneFourInverse a y) :
    IsSelfAdjoint (y * a) := h.2

/-- An element `a` is `{1,4}`-invertible if it admits a `{1,4}`-inverse. -/
def IsOneFourInvertible (a : R) : Prop :=
  ∃ y : R, IsOneFourInverse a y

/-- Definitional equality for `StarRing.IsOneFourInvertible`. -/
theorem isOneFourInvertible_def (a : R) :
    IsOneFourInvertible a = ∃ y : R, IsOneFourInverse a y := rfl

@[simp, grind =]
theorem isOneFourInvertible_iff {a : R} :
    IsOneFourInvertible a ↔ ∃ y : R, IsOneFourInverse a y := Iff.rfl

/-- Any `{1,4}`-inverse witnesses `{1,4}`-invertibility. -/
theorem IsOneFourInverse.isOneFourInvertible {a y : R} (h : IsOneFourInverse a y) :
    IsOneFourInvertible a := ⟨y, h⟩

/-- Every `{1,4}`-invertible element is von Neumann regular. -/
theorem IsOneFourInvertible.isVonNeumannRegularElem {a : R} (h : IsOneFourInvertible a) :
    IsVonNeumannRegularElem a :=
  let ⟨y, hy⟩ := h; ⟨y, hy.isInnerInverse⟩

/-- An element `y` is a Moore–Penrose inverse of `a` if `a * y * a = a`, `y * a * y = y`,
`star (a * y) = a * y`, and `star (y * a) = y * a`. -/
def IsMoorePenroseInverse (a y : R) : Prop :=
  IsInnerInverse a y ∧ IsInnerInverse y a ∧ IsSelfAdjoint (a * y) ∧ IsSelfAdjoint (y * a)

/-- Definitional equality for `StarRing.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_def (a y : R) :
    IsMoorePenroseInverse a y =
      (IsInnerInverse a y ∧ IsInnerInverse y a ∧
        IsSelfAdjoint (a * y) ∧ IsSelfAdjoint (y * a)) := rfl

@[simp, grind =]
theorem isMoorePenroseInverse_iff {a y : R} :
    IsMoorePenroseInverse a y ↔
      a * y * a = a ∧ y * a * y = y ∧ star (a * y) = a * y ∧ star (y * a) = y * a := by
  simp only [IsMoorePenroseInverse, isInnerInverse_iff, isSelfAdjoint_iff]

/-- Every Moore–Penrose inverse of `a` is a `{1,3}`-inverse of `a`. -/
theorem IsMoorePenroseInverse.isOneThreeInverse {a y : R} (h : IsMoorePenroseInverse a y) :
    IsOneThreeInverse a y := ⟨h.1, h.2.2.1⟩

/-- Every Moore–Penrose inverse of `a` is a `{1,4}`-inverse of `a`. -/
theorem IsMoorePenroseInverse.isOneFourInverse {a y : R} (h : IsMoorePenroseInverse a y) :
    IsOneFourInverse a y := ⟨h.1, h.2.2.2⟩

/-- An element `a` is Moore–Penrose invertible if it admits a Moore–Penrose inverse. -/
def IsMoorePenroseInvertible (a : R) : Prop :=
  ∃ y : R, IsMoorePenroseInverse a y

/-- Definitional equality for `StarRing.IsMoorePenroseInvertible`. -/
theorem isMoorePenroseInvertible_def (a : R) :
    IsMoorePenroseInvertible a = ∃ y : R, IsMoorePenroseInverse a y := rfl

@[simp, grind =]
theorem isMoorePenroseInvertible_iff {a : R} :
    IsMoorePenroseInvertible a ↔ ∃ y : R, IsMoorePenroseInverse a y := Iff.rfl

/-- Any Moore–Penrose inverse witnesses Moore–Penrose invertibility. -/
theorem IsMoorePenroseInverse.isMoorePenroseInvertible {a y : R}
    (h : IsMoorePenroseInverse a y) : IsMoorePenroseInvertible a := ⟨y, h⟩

end MulStar

section ChosenWitnesses

variable {R : Type*} [Mul R] [Star R] [Zero R]

/-- Chosen `{1,3}`-inverse of `a`, returning `0` when `a` is not `{1,3}`-invertible. -/
noncomputable def oneThreeInverse (a : R) : R := by
  classical exact if h : IsOneThreeInvertible a then h.choose else 0

/-- Definitional expansion of `StarRing.oneThreeInverse`. -/
theorem oneThreeInverse_def (a : R) :
    oneThreeInverse a =
      @dite _ (IsOneThreeInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `a` is `{1,3}`-invertible, `oneThreeInverse a` is a `{1,3}`-inverse of `a`. -/
theorem IsOneThreeInvertible.isOneThreeInverse_oneThreeInverse {a : R}
    (h : IsOneThreeInvertible a) : IsOneThreeInverse a (oneThreeInverse a) := by
  rw [oneThreeInverse_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- When `a` is not `{1,3}`-invertible, `oneThreeInverse a = 0`. -/
theorem oneThreeInverse_eq_zero_of_not_isOneThreeInvertible {a : R}
    (h : ¬ IsOneThreeInvertible a) : oneThreeInverse a = 0 := by
  rw [oneThreeInverse_def]; simp only [h, ↓reduceDIte]

/-- Chosen `{1,4}`-inverse of `a`, returning `0` when `a` is not `{1,4}`-invertible. -/
noncomputable def oneFourInverse (a : R) : R := by
  classical exact if h : IsOneFourInvertible a then h.choose else 0

/-- Definitional expansion of `StarRing.oneFourInverse`. -/
theorem oneFourInverse_def (a : R) :
    oneFourInverse a =
      @dite _ (IsOneFourInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `a` is `{1,4}`-invertible, `oneFourInverse a` is a `{1,4}`-inverse of `a`. -/
theorem IsOneFourInvertible.isOneFourInverse_oneFourInverse {a : R}
    (h : IsOneFourInvertible a) : IsOneFourInverse a (oneFourInverse a) := by
  rw [oneFourInverse_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- When `a` is not `{1,4}`-invertible, `oneFourInverse a = 0`. -/
theorem oneFourInverse_eq_zero_of_not_isOneFourInvertible {a : R}
    (h : ¬ IsOneFourInvertible a) : oneFourInverse a = 0 := by
  rw [oneFourInverse_def]; simp only [h, ↓reduceDIte]

/-- The Moore–Penrose inverse `a†` of `a`, returning `0` when `a` is not Moore–Penrose
invertible. -/
noncomputable def moorePenroseInverse (a : R) : R := by
  classical exact if h : IsMoorePenroseInvertible a then h.choose else 0

/-- Definitional expansion of `StarRing.moorePenroseInverse`. -/
theorem moorePenroseInverse_def (a : R) :
    moorePenroseInverse a =
      @dite _ (IsMoorePenroseInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `a` is Moore–Penrose invertible, `moorePenroseInverse a` is a Moore–Penrose inverse of
`a`. -/
theorem IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse {a : R}
    (h : IsMoorePenroseInvertible a) : IsMoorePenroseInverse a (moorePenroseInverse a) := by
  rw [moorePenroseInverse_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- When `a` is not Moore–Penrose invertible, `moorePenroseInverse a = 0`. -/
theorem moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible {a : R}
    (h : ¬ IsMoorePenroseInvertible a) : moorePenroseInverse a = 0 := by
  rw [moorePenroseInverse_def]; simp only [h, ↓reduceDIte]

end ChosenWitnesses

section SemigroupStar

variable {R : Type*} [Semigroup R] [StarMul R]

/-- For any `{1,3}`-inverse `y` of `a`, `a * y` is a star projection. -/
theorem IsOneThreeInverse.isStarProjection_mul {a y : R} (h : IsOneThreeInverse a y) :
    IsStarProjection (a * y) :=
  ⟨h.isInnerInverse.isIdempotentElem_mul_right, h.isSelfAdjoint_mul⟩

/-- For any `{1,4}`-inverse `y` of `a`, `y * a` is a star projection. -/
theorem IsOneFourInverse.isStarProjection_mul {a y : R} (h : IsOneFourInverse a y) :
    IsStarProjection (y * a) :=
  ⟨h.isInnerInverse.isIdempotentElem_mul_left, h.isSelfAdjoint_mul⟩

/-- For any two `{1,3}`-inverses `y₁, y₂` of `a` in a `StarMul` semigroup, `a * y₁ = a * y₂`. -/
theorem IsOneThreeInverse.mul_eq_mul {a y₁ y₂ : R}
    (hy₁ : IsOneThreeInverse a y₁) (hy₂ : IsOneThreeInverse a y₂) :
    a * y₁ = a * y₂ := by
  rw [isOneThreeInverse_iff] at hy₁ hy₂
  calc a * y₁ = star (a * y₁) := hy₁.2.symm
    _ = star ((a * y₂ * a) * y₁) := by rw [hy₂.1]
    _ = star ((a * y₂) * (a * y₁)) := by simp only [mul_assoc]
    _ = star (a * y₁) * star (a * y₂) := star_mul _ _
    _ = (a * y₁ * a) * y₂ := by rw [hy₁.2, hy₂.2]; simp only [mul_assoc]
    _ = a * y₂ := by rw [hy₁.1]

/-- For any two `{1,4}`-inverses `y₁, y₂` of `a` in a `StarMul` semigroup, `y₁ * a = y₂ * a`. -/
theorem IsOneFourInverse.mul_eq_mul {a y₁ y₂ : R}
    (hy₁ : IsOneFourInverse a y₁) (hy₂ : IsOneFourInverse a y₂) :
    y₁ * a = y₂ * a := by
  rw [isOneFourInverse_iff] at hy₁ hy₂
  calc y₁ * a = y₁ * (a * y₂ * a) := by rw [hy₂.1]
    _ = (y₁ * a) * (y₂ * a) := by simp only [mul_assoc]
    _ = star (y₁ * a) * star (y₂ * a) := by rw [hy₁.2, hy₂.2]
    _ = star (y₂ * (a * y₁ * a)) := by simp only [star_mul, mul_assoc]
    _ = star (y₂ * a) := by rw [hy₁.1]
    _ = y₂ * a := hy₂.2

/-- Star duality between `{1,4}`-inverses and `{1,3}`-inverses. -/
theorem isOneFourInverse_iff_isOneThreeInverse_star {a y : R} :
    IsOneFourInverse a y ↔ IsOneThreeInverse (star a) (star y) := by
  rw [isOneFourInverse_iff, isOneThreeInverse_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · calc star a * star y * star a = star (a * y * a) := by simp only [star_mul, mul_assoc]
      _ = star a := by rw [h1]
  · rw [← star_mul y a, star_star, h2]
  · have hst := congrArg star h1
    simpa only [star_mul, star_star, mul_assoc] using hst
  · have hst := congrArg star h2
    simpa only [star_mul, star_star] using hst

/-- Dual form of `{1,3}`–`{1,4}` involution duality: `IsOneThreeInverse (star a) x` iff
`IsOneFourInverse a (star x)`. -/
theorem isOneThreeInverse_star_iff {a x : R} :
    IsOneThreeInverse (star a) x ↔ IsOneFourInverse a (star x) := by
  rw [isOneFourInverse_iff_isOneThreeInverse_star, star_star]

/-- Star duality between `{1,4}`-invertibility and `{1,3}`-invertibility of `star a`. -/
theorem isOneFourInvertible_iff_isOneThreeInvertible_star {a : R} :
    IsOneFourInvertible a ↔ IsOneThreeInvertible (star a) :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨star y, isOneFourInverse_iff_isOneThreeInverse_star.mp hy⟩,
    fun ⟨z, hz⟩ ↦
      ⟨star z, isOneFourInverse_iff_isOneThreeInverse_star.mpr
        (by simpa only [star_star] using hz)⟩⟩

/-- Uniqueness of the Moore–Penrose inverse in any semigroup with involutive anti-multiplicative
`star`. -/
theorem IsMoorePenroseInverse.unique {a x y : R} (hx : IsMoorePenroseInverse a x)
    (hy : IsMoorePenroseInverse a y) : x = y := by
  have hax : a * x = a * y := hx.isOneThreeInverse.mul_eq_mul hy.isOneThreeInverse
  have hxa : x * a = y * a := hx.isOneFourInverse.mul_eq_mul hy.isOneFourInverse
  rw [isMoorePenroseInverse_iff] at hx hy
  calc x = x * a * x := hx.2.1.symm
    _ = y * a * x := by rw [hxa]
    _ = y * (a * x) := mul_assoc y a x
    _ = y * (a * y) := by rw [hax]
    _ = y * a * y := (mul_assoc y a y).symm
    _ = y := hy.2.1

/-- A `{1,3}`- and `{1,4}`-invertible element `a` is Moore–Penrose invertible, with explicit
Moore–Penrose inverse `y * a * x` for any `{1,3}`-inverse `x` and `{1,4}`-inverse `y` of `a`. -/
theorem isMoorePenroseInverse_mul_of_oneFour_of_oneThree {a x y : R}
    (hx : IsOneThreeInverse a x) (hy : IsOneFourInverse a y) :
    IsMoorePenroseInverse a (y * a * x) := by
  rw [isOneThreeInverse_iff] at hx
  rw [isOneFourInverse_iff] at hy
  rw [isMoorePenroseInverse_iff]
  have h1 : a * (y * a * x) = a * x := by
    calc a * (y * a * x) = (a * y * a) * x := by simp only [mul_assoc]
      _ = a * x := by rw [hy.1]
  have h2 : (y * a * x) * a = y * a := by
    calc (y * a * x) * a = y * (a * x * a) := by simp only [mul_assoc]
      _ = y * a := by rw [hx.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hx.1]
  · calc (y * a * x) * a * (y * a * x) = (y * a) * (y * a * x) := by rw [h2]
      _ = y * (a * (y * a * x)) := mul_assoc y a _
      _ = y * (a * x) := by rw [h1]
      _ = y * a * x := (mul_assoc y a x).symm
  · rw [h1, hx.2]
  · rw [h2, hy.2]

/-- An element `a` is Moore–Penrose invertible if and only if it is both `{1,3}`-invertible and
`{1,4}`-invertible. -/
theorem isMoorePenroseInvertible_iff_oneThree_and_oneFour {a : R} :
    IsMoorePenroseInvertible a ↔ IsOneThreeInvertible a ∧ IsOneFourInvertible a :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, hy.isOneThreeInverse⟩, ⟨y, hy.isOneFourInverse⟩⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
      ⟨y * a * x, isMoorePenroseInverse_mul_of_oneFour_of_oneThree hx hy⟩⟩

/-- Kaplansky–Rickart right self-adjoint cancellation lemma: if `b = w * star b * b` in a
`StarMul` semigroup, then `star w` is a `{1,3}`-inverse of `b`. -/
theorem isOneThreeInverse_star_of_eq_mul_star_self {b w : R}
    (h : b = w * star b * b) : IsOneThreeInverse b (star w) := by
  have hbw : b * star w = star (b * star w) * (b * star w) := by
    calc b * star w = (w * star b * b) * star w := by conv_lhs => rw [h]
      _ = (w * star b) * (b * star w) := by simp only [mul_assoc]
      _ = star (b * star w) * (b * star w) := by rw [star_mul, star_star]
  have hsa : star (b * star w) = b * star w := by
    calc star (b * star w) = star (star (b * star w) * (b * star w)) := by conv_lhs => rw [hbw]
      _ = star (b * star w) * (b * star w) := by rw [star_mul, star_star]
      _ = b * star w := hbw.symm
  refine isOneThreeInverse_iff.mpr ⟨?_, hsa⟩
  have hwb : b * star w = w * star b := by
    calc b * star w = star (b * star w) := hsa.symm
      _ = w * star b := by rw [star_mul, star_star]
  rw [hwb]
  exact h.symm

/-- Dual left self-adjoint cancellation lemma: if `b = b * star b * w` in a `StarMul` semigroup,
then `star w` is a `{1,4}`-inverse of `b`. -/
theorem isOneFourInverse_star_of_eq_self_mul_star_mul {b w : R}
    (h : b = b * star b * w) : IsOneFourInverse b (star w) := by
  rw [← isOneThreeInverse_star_iff, ← star_star w]
  refine isOneThreeInverse_star_of_eq_mul_star_self (b := star b) (w := star w) ?_
  have h' := congrArg star h
  simpa only [star_mul, star_star, mul_assoc] using h'

end SemigroupStar

section SemigroupZeroStar

variable {R : Type*} [Semigroup R] [Zero R] [StarMul R]

/-- Every Moore–Penrose inverse of `a` equals `moorePenroseInverse a`. -/
theorem IsMoorePenroseInverse.eq_moorePenroseInverse {a y : R}
    (hy : IsMoorePenroseInverse a y) : y = moorePenroseInverse a :=
  hy.unique hy.isMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse

end SemigroupZeroStar

section StarRingProjections

open Ring

variable {R : Type*} [Ring R] [StarRing R]

/-- Two star projections generating the same principal right ideal are equal. -/
theorem eq_of_isStarProjection_of_span_right_eq {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hspan : Submodule.span Rᵐᵒᵖ ({p} : Set R) = Submodule.span Rᵐᵒᵖ ({q} : Set R)) :
    p = q := by
  obtain ⟨u, hpu⟩ := span_singleton_right_le_iff.mp hspan.le
  obtain ⟨v, hqv⟩ := span_singleton_right_le_iff.mp hspan.ge
  have hqp : q * p = p := by
    calc q * p = q * (q * u) := by rw [← hpu]
      _ = (q * q) * u := (mul_assoc q q u).symm
      _ = q * u := by rw [hq.isIdempotentElem.eq]
      _ = p := hpu.symm
  have hpq : p * q = q := by
    calc p * q = p * (p * v) := by rw [← hqv]
      _ = (p * p) * v := (mul_assoc p p v).symm
      _ = p * v := by rw [hp.isIdempotentElem.eq]
      _ = q := hqv.symm
  have hpq' : p * q = p := by
    have hst := congrArg star hqp
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at hst
  exact hpq'.symm.trans hpq

/-- Two star projections generating the same principal left ideal are equal. -/
theorem eq_of_isStarProjection_of_span_left_eq {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hspan : Submodule.span R ({p} : Set R) = Submodule.span R ({q} : Set R)) :
    p = q := by
  obtain ⟨u, hpu⟩ := span_singleton_left_le_iff.mp hspan.le
  obtain ⟨v, hqv⟩ := span_singleton_left_le_iff.mp hspan.ge
  have hpq : p * q = p := by
    calc p * q = (u * q) * q := by rw [← hpu]
      _ = u * (q * q) := mul_assoc u q q
      _ = u * q := by rw [hq.isIdempotentElem.eq]
      _ = p := hpu.symm
  have hqp : q * p = q := by
    calc q * p = (v * p) * p := by rw [← hqv]
      _ = v * (p * p) := mul_assoc v p p
      _ = v * p := by rw [hp.isIdempotentElem.eq]
      _ = q := hqv.symm
  have hqp' : q * p = p := by
    have hst := congrArg star hpq
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at hst
  exact hqp'.symm.trans hqp

/-- Hartwig–Chen star-projection criterion for `{1,3}`-invertibility: `a` is `{1,3}`-invertible if
and only if there exists a unique star projection `p` with `a R = p R`. -/
theorem isOneThreeInvertible_iff_existsUnique_isStarProjection_span_eq {a : R} :
    IsOneThreeInvertible a ↔
      ∃! p : R, IsStarProjection p ∧
        Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({p} : Set R) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨a * y,
    ⟨hy.isStarProjection_mul, hy.isInnerInverse.span_right_eq_span_mul_right⟩,
    fun q ⟨hq, hq_span⟩ ↦ eq_of_isStarProjection_of_span_right_eq hq hy.isStarProjection_mul
      (hq_span.symm.trans hy.isInnerInverse.span_right_eq_span_mul_right)⟩,
    fun ⟨p, ⟨hp, hspan⟩, _⟩ ↦ ?_⟩
  obtain ⟨y, hpy⟩ := span_singleton_right_le_iff.mp hspan.ge
  obtain ⟨z, haz⟩ := span_singleton_right_le_iff.mp hspan.le
  refine ⟨y, isOneThreeInverse_iff.mpr ⟨?_, ?_⟩⟩
  · calc a * y * a = p * (p * z) := by rw [← hpy, haz]
      _ = (p * p) * z := (mul_assoc p p z).symm
      _ = p * z := by rw [hp.isIdempotentElem.eq]
      _ = a := haz.symm
  · rw [← hpy, hp.isSelfAdjoint.star_eq]

/-- Dual star-projection criterion for `{1,4}`-invertibility: `a` is `{1,4}`-invertible if and only
if there exists a unique star projection `p` with `R a = R p`. -/
theorem isOneFourInvertible_iff_existsUnique_isStarProjection_span_eq {a : R} :
    IsOneFourInvertible a ↔
      ∃! p : R, IsStarProjection p ∧
        Submodule.span R ({a} : Set R) = Submodule.span R ({p} : Set R) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y * a,
    ⟨hy.isStarProjection_mul, hy.isInnerInverse.span_left_eq_span_mul_left⟩,
    fun q ⟨hq, hq_span⟩ ↦ eq_of_isStarProjection_of_span_left_eq hq hy.isStarProjection_mul
      (hq_span.symm.trans hy.isInnerInverse.span_left_eq_span_mul_left)⟩,
    fun ⟨p, ⟨hp, hspan⟩, _⟩ ↦ ?_⟩
  obtain ⟨y, hpy⟩ := span_singleton_left_le_iff.mp hspan.ge
  obtain ⟨z, haz⟩ := span_singleton_left_le_iff.mp hspan.le
  refine ⟨y, isOneFourInverse_iff.mpr ⟨?_, ?_⟩⟩
  · calc a * y * a = (z * p) * p := by rw [mul_assoc, ← hpy, haz]
      _ = z * (p * p) := mul_assoc z p p
      _ = z * p := by rw [hp.isIdempotentElem.eq]
      _ = a := haz.symm
  · rw [← hpy, hp.isSelfAdjoint.star_eq]

end StarRingProjections

section Witnesses

/-- Positive `[Nontrivial]` witness on `ℤ`: `1` is `{1,3}`-, `{1,4}`-, and Moore–Penrose invertible
with inverse `1`. -/
theorem isMoorePenroseInverse_int_one :
    IsMoorePenroseInverse (1 : ℤ) 1 ∧ IsOneThreeInvertible (1 : ℤ) ∧
      IsOneFourInvertible (1 : ℤ) ∧ IsMoorePenroseInvertible (1 : ℤ) := by
  have hmp : IsMoorePenroseInverse (1 : ℤ) 1 := by simp [isMoorePenroseInverse_iff]
  exact ⟨hmp, hmp.isOneThreeInverse.isOneThreeInvertible,
    hmp.isOneFourInverse.isOneFourInvertible, hmp.isMoorePenroseInvertible⟩

/-- Negative `[Nontrivial]` witness on `ℤ`: `2` is not `{1,3}`-, `{1,4}`-, or Moore–Penrose
invertible in `ℤ`. -/
theorem not_isOneThreeInvertible_int_two :
    ¬ IsOneThreeInvertible (2 : ℤ) ∧ ¬ IsOneFourInvertible (2 : ℤ) ∧
      ¬ IsMoorePenroseInvertible (2 : ℤ) := by
  have h13 : ¬ IsOneThreeInvertible (2 : ℤ) := by
    rintro ⟨y, hy⟩
    rw [isOneThreeInverse_iff] at hy
    omega
  have h14 : ¬ IsOneFourInvertible (2 : ℤ) := by
    rintro ⟨y, hy⟩
    rw [isOneFourInverse_iff] at hy
    omega
  exact ⟨h13, h14, fun ⟨y, hy⟩ ↦ h13 hy.isOneThreeInverse.isOneThreeInvertible⟩

end Witnesses

end StarRing

section PosDrazinIndex

variable {R : Type*} [Monoid R]

/-- The positive Drazin index `i(a)` of `a : R`: the smallest positive integer `k ≥ 1` such that
`a` admits a Drazin inverse of index `k`, and `0` if `a` is not Drazin invertible. -/
noncomputable def posDrazinIndex (a : R) : ℕ := by
  classical exact
    if h : ∃ k : ℕ, 1 ≤ k ∧ ∃ x : R, IsDrazinInverseOf a x k then Nat.find h else 0

/-- Definitional unfolding of `posDrazinIndex`. -/
theorem posDrazinIndex_def (a : R) :
    posDrazinIndex a = (by classical exact
      if h : ∃ k : ℕ, 1 ≤ k ∧ ∃ x : R, IsDrazinInverseOf a x k then Nat.find h else 0) := rfl

/-- If `a` is Drazin invertible, then `1 ≤ posDrazinIndex a` and `a` admits a Drazin inverse of
index `posDrazinIndex a`. -/
theorem IsDrazinInvertible.one_le_and_exists_posDrazinIndex {a : R} (ha : IsDrazinInvertible a) :
    1 ≤ posDrazinIndex a ∧ ∃ x : R, IsDrazinInverseOf a x (posDrazinIndex a) := by
  classical
  obtain ⟨x, k, hxk⟩ := ha
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ y : R, IsDrazinInverseOf a y m :=
    ⟨max k 1, le_max_right k 1, x, hxk.mono (le_max_left k 1)⟩
  simp only [posDrazinIndex_def, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Positive lower bound `1 ≤ posDrazinIndex a` for any Drazin invertible element `a`. -/
theorem IsDrazinInvertible.one_le_posDrazinIndex {a : R} (ha : IsDrazinInvertible a) :
    1 ≤ posDrazinIndex a :=
  ha.one_le_and_exists_posDrazinIndex.1

/-- Minimality of `posDrazinIndex a` among positive Drazin indices `k ≥ 1`. -/
theorem IsDrazinInverseOf.posDrazinIndex_le {a x : R} {k : ℕ}
    (hk : 1 ≤ k) (h : IsDrazinInverseOf a x k) : posDrazinIndex a ≤ k := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ y : R, IsDrazinInverseOf a y m := ⟨k, hk, x, h⟩
  simp only [posDrazinIndex_def, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨hk, x, h⟩

/-- Exact relationship `posDrazinIndex a = max (drazinIndex a) 1` for every Drazin invertible
element `a`. -/
theorem IsDrazinInvertible.posDrazinIndex_eq_max_drazinIndex_one {a : R}
    (ha : IsDrazinInvertible a) : posDrazinIndex a = max (drazinIndex a) 1 := by
  obtain ⟨h1, _, hx⟩ := ha.one_le_and_exists_posDrazinIndex
  refine le_antisymm ?_ (max_le hx.drazinIndex_le h1)
  obtain ⟨_, hy⟩ := ha.exists_isDrazinInverseOf_drazinIndex
  exact (hy.mono (le_max_left (drazinIndex a) 1)).posDrazinIndex_le (le_max_right _ _)

/-- An element `a` is group invertible if and only if it is Drazin invertible with positive Drazin
index `posDrazinIndex a = 1`. -/
theorem isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one {a : R} :
    IsGroupInvertible a ↔ IsDrazinInvertible a ∧ posDrazinIndex a = 1 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, 1, hx⟩, le_antisymm (hx.posDrazinIndex_le le_rfl)
    (IsDrazinInvertible.one_le_posDrazinIndex ⟨x, 1, hx⟩)⟩, ?_⟩
  rintro ⟨ha, h1⟩
  obtain ⟨_, x, hx⟩ := ha.one_le_and_exists_posDrazinIndex
  exact ⟨x, h1 ▸ hx⟩

end PosDrazinIndex

section PosDrazinIndexZeroAndStar

/-- `drazinInverse a` is a Drazin inverse of `a` of index `posDrazinIndex a`. -/
theorem IsDrazinInvertible.isDrazinInverseOf_posDrazinIndex {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsDrazinInvertible a) : IsDrazinInverseOf a (drazinInverse a) (posDrazinIndex a) := by
  obtain ⟨_, y, hy⟩ := ha.one_le_and_exists_posDrazinIndex
  rwa [hy.eq_drazinInverse] at hy

/-- Involution invariance of `posDrazinIndex`: `posDrazinIndex (star a) = posDrazinIndex a`. -/
theorem posDrazinIndex_star {R : Type*} [Monoid R] [StarMul R] (a : R) :
    posDrazinIndex (star a) = posDrazinIndex a := by
  have hiff : ∀ (b x : R) (k : ℕ),
      IsDrazinInverseOf b x k → IsDrazinInverseOf (star b) (star x) k := by
    rintro b x k ⟨hc, hx, hp⟩
    have hc' : Commute (star b) (star x) := by
      change star b * star x = star x * star b
      rw [← star_mul x b, ← star_mul b x, hc.eq]
    refine ⟨hc', ?_, ?_⟩
    · simpa only [star_mul, mul_assoc] using congrArg star hx
    · have h := congrArg star hp
      rw [star_mul, star_mul, star_pow] at h
      calc (star b) ^ k * star x * star b
          = (star x * (star b) ^ k) * star b := by rw [(hc'.pow_left k).eq]
        _ = star x * ((star b) ^ k * star b) := mul_assoc _ _ _
        _ = star x * (star b * (star b) ^ k) := by rw [← pow_succ, pow_succ']
        _ = (star x * star b) * (star b) ^ k := (mul_assoc _ _ _).symm
        _ = star b * (star x * (star b) ^ k) := by rw [hc'.symm.eq, mul_assoc]
        _ = (star b) ^ k := h
  by_cases ha : IsDrazinInvertible a
  · obtain ⟨h1, x, hx⟩ := ha.one_le_and_exists_posDrazinIndex
    have hsa : IsDrazinInvertible (star a) := ⟨star x, posDrazinIndex a, hiff a x _ hx⟩
    obtain ⟨h2, y, hy⟩ := hsa.one_le_and_exists_posDrazinIndex
    refine le_antisymm ((hiff a x _ hx).posDrazinIndex_le h1) ?_
    have hy' : IsDrazinInverseOf a (star y) (posDrazinIndex (star a)) := by
      simpa only [star_star] using hiff (star a) y _ hy
    exact hy'.posDrazinIndex_le h2
  · have hsa : ¬ IsDrazinInvertible (star a) := fun ⟨y, k, hy⟩ ↦
      ha ⟨star y, k, by simpa only [star_star] using hiff (star a) y k hy⟩
    have hnex1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : R, IsDrazinInverseOf (star a) x k :=
      fun ⟨k, _, x, hx⟩ ↦ hsa ⟨x, k, hx⟩
    have hnex2 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : R, IsDrazinInverseOf a x k :=
      fun ⟨k, _, x, hx⟩ ↦ ha ⟨x, k, hx⟩
    simp only [posDrazinIndex_def, hnex1, hnex2, ↓reduceDIte]

end PosDrazinIndexZeroAndStar
