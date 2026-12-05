module

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.GeneralizedInverse.WeightedInverse

/-!
# Annihilator and Hybrid Weighted $(b, c)$-Inverses, Drazin Specialization, and Separation

This module develops Drazin's annihilator, right hybrid, and left hybrid $(v, w)$-weighted
$(b, c)$-inverses, their subsumption and uniqueness theory, Drazin's monoid specialization theorem
identifying $(1, 1)$-weighted $(a^k, a^k)$-inverses with algebraic Drazin inverses of index $k$,
existence criteria and explicit formulas ($y = b t$ and $y = s c$) for hybrid $(v, w)$-weighted
$(b, c)$-inverses, and concrete witnesses separating all four tiers on
$\mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}$.

## Main declarations

* `IsAnnihilatorBCInverse`, `HasAnnihilatorBCInverse`, `annihilatorBCInverse`,
  `IsRightHybridBCInverse`, `HasRightHybridBCInverse`, `rightHybridBCInverse`,
  `IsLeftHybridBCInverse`, `HasLeftHybridBCInverse`, `leftHybridBCInverse`: annihilator and hybrid
  $(v, w)$-weighted $(b, c)$-inverses and chosen witnesses.
* `IsWeightedBCInverse.isRightHybridBCInverse`, `IsWeightedBCInverse.isLeftHybridBCInverse`,
  `IsAnnihilatorBCInverse.unique`, `RingEquiv.map_annihilatorBCInverse`,
  `RingEquiv.map_rightHybridBCInverse`, `RingEquiv.map_leftHybridBCInverse`: diamond subsumption,
  uniqueness, witness coincidence, and ring-isomorphism commutation.
* `isWeightedBCInverse_one_one_pow_iff_isDrazinInverseOf`, `hasWeightedBCInverse_one_one_pow_iff`,
  `hasWeightedBCInverse_one_one_self_iff_isGroupInvertible`: Drazin and group-inverse monoid
  specializations.
* `isRightHybridBCInverse_mul_of_rightAnnihilator_le_of_eq_mul`,
  `hasRightHybridBCInverse_iff_rightAnnihilator_le_and_mem_span`,
  `isLeftHybridBCInverse_mul_of_leftAnnihilator_le_of_eq_mul`,
  `hasLeftHybridBCInverse_iff_leftAnnihilator_le_and_mem_span`: hybrid existence and formulas.
* `exists_nontrivial_isWeightedBCInverse_nonunit`, `isRightHybridBCInverse_int_one_two`,
  `isLeftHybridBCInverse_int_two_one`, `isAnnihilatorBCInverse_int_two_two`,
  `not_hasAnnihilatorBCInverse_int_zero_two_two`: non-degeneracy and four-tier separation witnesses.
-/

@[expose] public section

section SemiringDefsAndHierarchy

variable {R : Type*} [Semiring R]

/-- An element $y \in R$ is an *annihilator $(v, w)$-weighted $(b, c)$-inverse* of $a \in R$ if
$y v a w y = y$, $\mathrm{lann}_R(y v) = \mathrm{lann}_R(b)$, and
$\mathrm{rann}_R(c) = \mathrm{rann}_R(w y)$. -/
def IsAnnihilatorBCInverse (a v w b c y : R) : Prop :=
  y * v * a * w * y = y ∧ Ring.elemLeftAnnihilator (y * v) = Ring.elemLeftAnnihilator b ∧
    Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator (w * y)

/-- Definitional unfolding of `IsAnnihilatorBCInverse`. -/
@[grind =] lemma isAnnihilatorBCInverse_iff {a v w b c y : R} :
    IsAnnihilatorBCInverse a v w b c y ↔
      y * v * a * w * y = y ∧ Ring.elemLeftAnnihilator (y * v) = Ring.elemLeftAnnihilator b ∧
        Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator (w * y) := Iff.rfl

/-- Weighted outer-inverse absorption $y v a w y = y$ for `IsAnnihilatorBCInverse`. -/
lemma IsAnnihilatorBCInverse.mul_self {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : y * v * a * w * y = y := h.1

/-- Left-annihilator equality $\mathrm{lann}_R(y v) = \mathrm{lann}_R(b)$. -/
lemma IsAnnihilatorBCInverse.leftAnnihilator_eq {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) :
    Ring.elemLeftAnnihilator (y * v) = Ring.elemLeftAnnihilator b := h.2.1

/-- Right-annihilator equality $\mathrm{rann}_R(c) = \mathrm{rann}_R(w y)$. -/
lemma IsAnnihilatorBCInverse.rightAnnihilator_eq {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) :
    Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator (w * y) := h.2.2

/-- Existence predicate for an annihilator $(v, w)$-weighted $(b, c)$-inverse of $a \in R$. -/
def HasAnnihilatorBCInverse (a v w b c : R) : Prop := ∃ y : R, IsAnnihilatorBCInverse a v w b c y

/-- Definitional unfolding of `HasAnnihilatorBCInverse`. -/
@[grind =] lemma hasAnnihilatorBCInverse_iff {a v w b c : R} :
    HasAnnihilatorBCInverse a v w b c ↔ ∃ y : R, IsAnnihilatorBCInverse a v w b c y := Iff.rfl

/-- Any witness for `IsAnnihilatorBCInverse` establishes `HasAnnihilatorBCInverse`. -/
lemma IsAnnihilatorBCInverse.hasAnnihilatorBCInverse {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : HasAnnihilatorBCInverse a v w b c := ⟨y, h⟩

/-- Chosen *annihilator $(v, w)$-weighted $(b, c)$-inverse* $a_{b, c}^{\mathrm{ann}, v, w}$,
defaulting to $0$. -/
noncomputable def annihilatorBCInverse (a v w b c : R) : R := by
  classical exact if h : HasAnnihilatorBCInverse a v w b c then Classical.choose h else 0

/-- Definitional unfolding of `annihilatorBCInverse`. -/
lemma annihilatorBCInverse_def (a v w b c : R) :
    annihilatorBCInverse a v w b c = (by classical
      exact if h : HasAnnihilatorBCInverse a v w b c then Classical.choose h else 0) := rfl

/-- Specification of `annihilatorBCInverse` when `HasAnnihilatorBCInverse` holds. -/
lemma HasAnnihilatorBCInverse.isAnnihilatorBCInverse_annihilatorBCInverse {a v w b c : R}
    (h : HasAnnihilatorBCInverse a v w b c) :
    IsAnnihilatorBCInverse a v w b c (annihilatorBCInverse a v w b c) := by
  simp only [annihilatorBCInverse, h, ↓reduceDIte]; exact Classical.choose_spec h

/-- Default value $0$ of `annihilatorBCInverse` when `HasAnnihilatorBCInverse` fails. -/
lemma annihilatorBCInverse_eq_zero_of_not_hasAnnihilatorBCInverse {a v w b c : R}
    (h : ¬ HasAnnihilatorBCInverse a v w b c) : annihilatorBCInverse a v w b c = 0 := by
  simp only [annihilatorBCInverse, h, ↓reduceDIte]

/-- An element $y \in R$ is a *right hybrid $(v, w)$-weighted $(b, c)$-inverse* of $a \in R$ if
$y v a w y = y$, $y v R = b R$, and $\mathrm{rann}_R(c) = \mathrm{rann}_R(w y)$. -/
def IsRightHybridBCInverse (a v w b c y : R) : Prop :=
  y * v * a * w * y = y ∧
    Submodule.span Rᵐᵒᵖ ({y * v} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧
    Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator (w * y)

/-- Definitional unfolding of `IsRightHybridBCInverse`. -/
@[grind =] lemma isRightHybridBCInverse_iff {a v w b c y : R} :
    IsRightHybridBCInverse a v w b c y ↔
      y * v * a * w * y = y ∧
        Submodule.span Rᵐᵒᵖ ({y * v} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧
        Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator (w * y) := Iff.rfl

/-- Weighted outer-inverse absorption $y v a w y = y$ for `IsRightHybridBCInverse`. -/
lemma IsRightHybridBCInverse.mul_self {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) : y * v * a * w * y = y := h.1

/-- Principal right-ideal equality $y v R = b R$ for `IsRightHybridBCInverse`. -/
lemma IsRightHybridBCInverse.span_right_eq {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) :
    Submodule.span Rᵐᵒᵖ ({y * v} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) := h.2.1

/-- Right-annihilator equality $\mathrm{rann}_R(c) = \mathrm{rann}_R(w y)$. -/
lemma IsRightHybridBCInverse.rightAnnihilator_eq {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) :
    Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator (w * y) := h.2.2

/-- Existence predicate for a right hybrid $(v, w)$-weighted $(b, c)$-inverse of $a \in R$. -/
def HasRightHybridBCInverse (a v w b c : R) : Prop := ∃ y : R, IsRightHybridBCInverse a v w b c y

/-- Definitional unfolding of `HasRightHybridBCInverse`. -/
@[grind =] lemma hasRightHybridBCInverse_iff {a v w b c : R} :
    HasRightHybridBCInverse a v w b c ↔ ∃ y : R, IsRightHybridBCInverse a v w b c y := Iff.rfl

/-- Any witness for `IsRightHybridBCInverse` establishes `HasRightHybridBCInverse`. -/
lemma IsRightHybridBCInverse.hasRightHybridBCInverse {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) : HasRightHybridBCInverse a v w b c := ⟨y, h⟩

/-- Chosen *right hybrid $(v, w)$-weighted $(b, c)$-inverse* $a_{b, c}^{\mathrm{rh}, v, w}$,
defaulting to $0$. -/
noncomputable def rightHybridBCInverse (a v w b c : R) : R := by
  classical exact if h : HasRightHybridBCInverse a v w b c then Classical.choose h else 0

/-- Definitional unfolding of `rightHybridBCInverse`. -/
lemma rightHybridBCInverse_def (a v w b c : R) :
    rightHybridBCInverse a v w b c = (by classical
      exact if h : HasRightHybridBCInverse a v w b c then Classical.choose h else 0) := rfl

/-- Specification of `rightHybridBCInverse` when `HasRightHybridBCInverse` holds. -/
lemma HasRightHybridBCInverse.isRightHybridBCInverse_rightHybridBCInverse {a v w b c : R}
    (h : HasRightHybridBCInverse a v w b c) :
    IsRightHybridBCInverse a v w b c (rightHybridBCInverse a v w b c) := by
  simp only [rightHybridBCInverse, h, ↓reduceDIte]; exact Classical.choose_spec h

/-- Default value $0$ of `rightHybridBCInverse` when `HasRightHybridBCInverse` fails. -/
lemma rightHybridBCInverse_eq_zero_of_not_hasRightHybridBCInverse {a v w b c : R}
    (h : ¬ HasRightHybridBCInverse a v w b c) : rightHybridBCInverse a v w b c = 0 := by
  simp only [rightHybridBCInverse, h, ↓reduceDIte]

/-- An element $y \in R$ is a *left hybrid $(v, w)$-weighted $(b, c)$-inverse* of $a \in R$ if
$y v a w y = y$, $\mathrm{lann}_R(b) = \mathrm{lann}_R(y v)$, and $R w y = R c$. -/
def IsLeftHybridBCInverse (a v w b c y : R) : Prop :=
  y * v * a * w * y = y ∧ Ring.elemLeftAnnihilator b = Ring.elemLeftAnnihilator (y * v) ∧
    Submodule.span R ({w * y} : Set R) = Submodule.span R ({c} : Set R)

/-- Definitional unfolding of `IsLeftHybridBCInverse`. -/
@[grind =] lemma isLeftHybridBCInverse_iff {a v w b c y : R} :
    IsLeftHybridBCInverse a v w b c y ↔
      y * v * a * w * y = y ∧ Ring.elemLeftAnnihilator b = Ring.elemLeftAnnihilator (y * v) ∧
        Submodule.span R ({w * y} : Set R) = Submodule.span R ({c} : Set R) := Iff.rfl

/-- Weighted outer-inverse absorption $y v a w y = y$ for `IsLeftHybridBCInverse`. -/
lemma IsLeftHybridBCInverse.mul_self {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) : y * v * a * w * y = y := h.1

/-- Left-annihilator equality $\mathrm{lann}_R(b) = \mathrm{lann}_R(y v)$. -/
lemma IsLeftHybridBCInverse.leftAnnihilator_eq {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) :
    Ring.elemLeftAnnihilator b = Ring.elemLeftAnnihilator (y * v) := h.2.1

/-- Principal left-ideal equality $R w y = R c$ for `IsLeftHybridBCInverse`. -/
lemma IsLeftHybridBCInverse.span_left_eq {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) :
    Submodule.span R ({w * y} : Set R) = Submodule.span R ({c} : Set R) := h.2.2

/-- Existence predicate for a left hybrid $(v, w)$-weighted $(b, c)$-inverse of $a \in R$. -/
def HasLeftHybridBCInverse (a v w b c : R) : Prop := ∃ y : R, IsLeftHybridBCInverse a v w b c y

/-- Definitional unfolding of `HasLeftHybridBCInverse`. -/
@[grind =] lemma hasLeftHybridBCInverse_iff {a v w b c : R} :
    HasLeftHybridBCInverse a v w b c ↔ ∃ y : R, IsLeftHybridBCInverse a v w b c y := Iff.rfl

/-- Any witness for `IsLeftHybridBCInverse` establishes `HasLeftHybridBCInverse`. -/
lemma IsLeftHybridBCInverse.hasLeftHybridBCInverse {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) : HasLeftHybridBCInverse a v w b c := ⟨y, h⟩

/-- Chosen *left hybrid $(v, w)$-weighted $(b, c)$-inverse* $a_{b, c}^{\mathrm{lh}, v, w}$,
defaulting to $0$. -/
noncomputable def leftHybridBCInverse (a v w b c : R) : R := by
  classical exact if h : HasLeftHybridBCInverse a v w b c then Classical.choose h else 0

/-- Definitional unfolding of `leftHybridBCInverse`. -/
lemma leftHybridBCInverse_def (a v w b c : R) :
    leftHybridBCInverse a v w b c = (by classical
      exact if h : HasLeftHybridBCInverse a v w b c then Classical.choose h else 0) := rfl

/-- Specification of `leftHybridBCInverse` when `HasLeftHybridBCInverse` holds. -/
lemma HasLeftHybridBCInverse.isLeftHybridBCInverse_leftHybridBCInverse {a v w b c : R}
    (h : HasLeftHybridBCInverse a v w b c) :
    IsLeftHybridBCInverse a v w b c (leftHybridBCInverse a v w b c) := by
  simp only [leftHybridBCInverse, h, ↓reduceDIte]; exact Classical.choose_spec h

/-- Default value $0$ of `leftHybridBCInverse` when `HasLeftHybridBCInverse` fails. -/
lemma leftHybridBCInverse_eq_zero_of_not_hasLeftHybridBCInverse {a v w b c : R}
    (h : ¬ HasLeftHybridBCInverse a v w b c) : leftHybridBCInverse a v w b c = 0 := by
  simp only [leftHybridBCInverse, h, ↓reduceDIte]

/-- Specialization of `IsAnnihilatorBCInverse` at unit weights $v = w = 1$ in a semiring $R$. -/
lemma isAnnihilatorBCInverse_one_one_iff {a b c y : R} :
    IsAnnihilatorBCInverse a 1 1 b c y ↔
      y * a * y = y ∧ Ring.elemLeftAnnihilator y = Ring.elemLeftAnnihilator b ∧
        Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator y := by
  simp only [isAnnihilatorBCInverse_iff, mul_one, one_mul]

/-- Specialization of `IsRightHybridBCInverse` at unit weights $v = w = 1$ in a semiring $R$. -/
lemma isRightHybridBCInverse_one_one_iff {a b c y : R} :
    IsRightHybridBCInverse a 1 1 b c y ↔
      y * a * y = y ∧ Submodule.span Rᵐᵒᵖ ({y} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧
        Ring.elemRightAnnihilator c = Ring.elemRightAnnihilator y := by
  simp only [isRightHybridBCInverse_iff, mul_one, one_mul]

/-- Specialization of `IsLeftHybridBCInverse` at unit weights $v = w = 1$ in a semiring $R$. -/
lemma isLeftHybridBCInverse_one_one_iff {a b c y : R} :
    IsLeftHybridBCInverse a 1 1 b c y ↔
      y * a * y = y ∧ Ring.elemLeftAnnihilator b = Ring.elemLeftAnnihilator y ∧
        Submodule.span R ({y} : Set R) = Submodule.span R ({c} : Set R) := by
  simp only [isLeftHybridBCInverse_iff, mul_one, one_mul]

/-- In any semiring $R$, $0$ is an annihilator $(v, w)$-weighted $(0, 0)$-inverse of $a$. -/
lemma isAnnihilatorBCInverse_zero_zero (a v w : R) : IsAnnihilatorBCInverse a v w 0 0 0 := by
  simp only [isAnnihilatorBCInverse_iff, zero_mul, mul_zero, and_self]

/-- In any semiring $R$, $0$ is a right hybrid $(v, w)$-weighted $(0, 0)$-inverse of $a$. -/
lemma isRightHybridBCInverse_zero_zero (a v w : R) : IsRightHybridBCInverse a v w 0 0 0 := by
  simp only [isRightHybridBCInverse_iff, zero_mul, mul_zero, and_self]

/-- In any semiring $R$, $0$ is a left hybrid $(v, w)$-weighted $(0, 0)$-inverse of $a$. -/
lemma isLeftHybridBCInverse_zero_zero (a v w : R) : IsLeftHybridBCInverse a v w 0 0 0 := by
  simp only [isLeftHybridBCInverse_iff, zero_mul, mul_zero, and_self]

/-- Every $(v, w)$-weighted $(b, c)$-inverse over a semiring is right hybrid. -/
theorem IsWeightedBCInverse.isRightHybridBCInverse {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : IsRightHybridBCInverse a v w b c y := by
  rcases isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h with ⟨hy, hspanR, hspanL⟩
  exact ⟨hy, hspanR, rightAnnihilator_eq_of_span_left_eq hspanL.symm⟩

/-- Every $(v, w)$-weighted $(b, c)$-inverse over a semiring is left hybrid. -/
theorem IsWeightedBCInverse.isLeftHybridBCInverse {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : IsLeftHybridBCInverse a v w b c y := by
  rcases isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h with ⟨hy, hspanR, hspanL⟩
  exact ⟨hy, leftAnnihilator_eq_of_span_right_eq hspanR.symm, hspanL⟩

/-- Every right hybrid $(v, w)$-weighted $(b, c)$-inverse over a semiring is an annihilator one. -/
theorem IsRightHybridBCInverse.isAnnihilatorBCInverse {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) : IsAnnihilatorBCInverse a v w b c y :=
  ⟨h.mul_self, leftAnnihilator_eq_of_span_right_eq h.span_right_eq, h.rightAnnihilator_eq⟩

/-- Every left hybrid $(v, w)$-weighted $(b, c)$-inverse over a semiring is an annihilator one. -/
theorem IsLeftHybridBCInverse.isAnnihilatorBCInverse {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) : IsAnnihilatorBCInverse a v w b c y :=
  ⟨h.mul_self, h.leftAnnihilator_eq.symm, rightAnnihilator_eq_of_span_left_eq h.span_left_eq.symm⟩

/-- Every $(v, w)$-weighted $(b, c)$-inverse over a semiring is an annihilator one. -/
theorem IsWeightedBCInverse.isAnnihilatorBCInverse {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) : IsAnnihilatorBCInverse a v w b c y :=
  h.isRightHybridBCInverse.isAnnihilatorBCInverse

/-- `HasWeightedBCInverse` implies `HasRightHybridBCInverse`. -/
lemma HasWeightedBCInverse.hasRightHybridBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) : HasRightHybridBCInverse a v w b c :=
  let ⟨y, hy⟩ := h; ⟨y, hy.isRightHybridBCInverse⟩

/-- `HasWeightedBCInverse` implies `HasLeftHybridBCInverse`. -/
lemma HasWeightedBCInverse.hasLeftHybridBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) : HasLeftHybridBCInverse a v w b c :=
  let ⟨y, hy⟩ := h; ⟨y, hy.isLeftHybridBCInverse⟩

/-- `HasRightHybridBCInverse` implies `HasAnnihilatorBCInverse`. -/
lemma HasRightHybridBCInverse.hasAnnihilatorBCInverse {a v w b c : R}
    (h : HasRightHybridBCInverse a v w b c) : HasAnnihilatorBCInverse a v w b c :=
  let ⟨y, hy⟩ := h; ⟨y, hy.isAnnihilatorBCInverse⟩

/-- `HasLeftHybridBCInverse` implies `HasAnnihilatorBCInverse`. -/
lemma HasLeftHybridBCInverse.hasAnnihilatorBCInverse {a v w b c : R}
    (h : HasLeftHybridBCInverse a v w b c) : HasAnnihilatorBCInverse a v w b c :=
  let ⟨y, hy⟩ := h; ⟨y, hy.isAnnihilatorBCInverse⟩

/-- `HasWeightedBCInverse` implies `HasAnnihilatorBCInverse`. -/
lemma HasWeightedBCInverse.hasAnnihilatorBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) : HasAnnihilatorBCInverse a v w b c :=
  h.hasRightHybridBCInverse.hasAnnihilatorBCInverse

private lemma span_singleton_left_le_map_iff {S : Type*} [Semiring S] (e : R ≃+* S) {x z : R} :
    Submodule.span S ({e x} : Set S) ≤ Submodule.span S ({e z} : Set S) ↔
      Submodule.span R ({x} : Set R) ≤ Submodule.span R ({z} : Set R) := by
  rw [span_singleton_left_le_iff, span_singleton_left_le_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨e r, by simpa only [map_mul] using congrArg e hr⟩⟩
  obtain ⟨r, rfl⟩ := e.surjective s; exact ⟨r, e.injective (by simpa only [map_mul] using hs)⟩

private lemma span_singleton_right_le_map_iff {S : Type*} [Semiring S] (e : R ≃+* S) {x z : R} :
    Submodule.span Sᵐᵒᵖ ({e x} : Set S) ≤ Submodule.span Sᵐᵒᵖ ({e z} : Set S) ↔
      Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) := by
  rw [span_singleton_right_le_iff, span_singleton_right_le_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨e r, by simpa only [map_mul] using congrArg e hr⟩⟩
  obtain ⟨r, rfl⟩ := e.surjective s; exact ⟨r, e.injective (by simpa only [map_mul] using hs)⟩

private lemma span_singleton_left_eq_map_iff {S : Type*} [Semiring S] (e : R ≃+* S) {x z : R} :
    Submodule.span S ({e x} : Set S) = Submodule.span S ({e z} : Set S) ↔
      Submodule.span R ({x} : Set R) = Submodule.span R ({z} : Set R) := by
  simp only [le_antisymm_iff, span_singleton_left_le_map_iff]

private lemma span_singleton_right_eq_map_iff {S : Type*} [Semiring S] (e : R ≃+* S) {x z : R} :
    Submodule.span Sᵐᵒᵖ ({e x} : Set S) = Submodule.span Sᵐᵒᵖ ({e z} : Set S) ↔
      Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({z} : Set R) := by
  simp only [le_antisymm_iff, span_singleton_right_le_map_iff]

/-- Ring isomorphisms between semirings preserve and reflect `IsAnnihilatorBCInverse`. -/
theorem RingEquiv.isAnnihilatorBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {a v w b c y : R} :
    IsAnnihilatorBCInverse (e a) (e v) (e w) (e b) (e c) (e y) ↔
      IsAnnihilatorBCInverse a v w b c y := by
  simp only [_root_.isAnnihilatorBCInverse_iff, ← map_mul, e.injective.eq_iff,
    e.leftAnnihilator_eq_iff, e.rightAnnihilator_eq_iff]

/-- Ring isomorphisms between semirings preserve and reflect `HasAnnihilatorBCInverse`. -/
theorem RingEquiv.hasAnnihilatorBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {a v w b c : R} :
    HasAnnihilatorBCInverse (e a) (e v) (e w) (e b) (e c) ↔ HasAnnihilatorBCInverse a v w b c := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨e y, e.isAnnihilatorBCInverse_iff.mpr hy⟩⟩
  obtain ⟨y, rfl⟩ := e.surjective z; exact ⟨y, e.isAnnihilatorBCInverse_iff.mp hz⟩

/-- Ring isomorphisms between semirings preserve and reflect `IsRightHybridBCInverse`. -/
theorem RingEquiv.isRightHybridBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {a v w b c y : R} :
    IsRightHybridBCInverse (e a) (e v) (e w) (e b) (e c) (e y) ↔
      IsRightHybridBCInverse a v w b c y := by
  simp only [_root_.isRightHybridBCInverse_iff, ← map_mul, e.injective.eq_iff,
    span_singleton_right_eq_map_iff, e.rightAnnihilator_eq_iff]

/-- Ring isomorphisms between semirings preserve and reflect `HasRightHybridBCInverse`. -/
theorem RingEquiv.hasRightHybridBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {a v w b c : R} :
    HasRightHybridBCInverse (e a) (e v) (e w) (e b) (e c) ↔ HasRightHybridBCInverse a v w b c := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨e y, e.isRightHybridBCInverse_iff.mpr hy⟩⟩
  obtain ⟨y, rfl⟩ := e.surjective z; exact ⟨y, e.isRightHybridBCInverse_iff.mp hz⟩

/-- Ring isomorphisms between semirings preserve and reflect `IsLeftHybridBCInverse`. -/
theorem RingEquiv.isLeftHybridBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {a v w b c y : R} :
    IsLeftHybridBCInverse (e a) (e v) (e w) (e b) (e c) (e y) ↔
      IsLeftHybridBCInverse a v w b c y := by
  simp only [_root_.isLeftHybridBCInverse_iff, ← map_mul, e.injective.eq_iff,
    e.leftAnnihilator_eq_iff, span_singleton_left_eq_map_iff]

/-- Ring isomorphisms between semirings preserve and reflect `HasLeftHybridBCInverse`. -/
theorem RingEquiv.hasLeftHybridBCInverse_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {a v w b c : R} :
    HasLeftHybridBCInverse (e a) (e v) (e w) (e b) (e c) ↔ HasLeftHybridBCInverse a v w b c := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨e y, e.isLeftHybridBCInverse_iff.mpr hy⟩⟩
  obtain ⟨y, rfl⟩ := e.surjective z; exact ⟨y, e.isLeftHybridBCInverse_iff.mp hz⟩

end SemiringDefsAndHierarchy

section RingUniquenessAndExistence

variable {R : Type*} [Ring R]

/-- Left defect membership $y v a w - 1 \in \mathrm{lann}_R(b)$ for `IsAnnihilatorBCInverse`. -/
theorem IsAnnihilatorBCInverse.mul_sub_one_mem_leftAnnihilator {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : y * v * a * w - 1 ∈ Ring.elemLeftAnnihilator b := by
  rw [← h.leftAnnihilator_eq, Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, sub_eq_zero,
    ← mul_assoc, h.mul_self]

/-- Right defect membership $v a w y - 1 \in \mathrm{rann}_R(c)$ for `IsAnnihilatorBCInverse`. -/
theorem IsAnnihilatorBCInverse.sub_one_mem_rightAnnihilator {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : v * a * w * y - 1 ∈ Ring.elemRightAnnihilator c := by
  rw [h.rightAnnihilator_eq, Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, sub_eq_zero]
  calc (w * y) * (v * a * w * y) = w * (y * v * a * w * y) := by simp only [mul_assoc]
    _ = w * y := by rw [h.mul_self]

/-- Right absorption $y v a w b = b$ for `IsAnnihilatorBCInverse` in an associative ring $R$. -/
theorem IsAnnihilatorBCInverse.mul_right_eq {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : y * v * a * w * b = b := by
  have hmem := Ring.mem_leftAnnihilator_iff.mp h.mul_sub_one_mem_leftAnnihilator
  rwa [sub_mul, one_mul, sub_eq_zero] at hmem

/-- Left absorption $c v a w y = c$ for `IsAnnihilatorBCInverse` in an associative ring $R$. -/
theorem IsAnnihilatorBCInverse.mul_left_eq {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : c * v * a * w * y = c := by
  have hmem := Ring.mem_rightAnnihilator_iff.mp h.sub_one_mem_rightAnnihilator
  rw [mul_sub, mul_one, sub_eq_zero] at hmem; simpa only [mul_assoc] using hmem

/-- Right absorption $y v a w b = b$ for `IsRightHybridBCInverse` in an associative ring $R$. -/
lemma IsRightHybridBCInverse.mul_right_eq {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) : y * v * a * w * b = b :=
  h.isAnnihilatorBCInverse.mul_right_eq

/-- Left absorption $c v a w y = c$ for `IsRightHybridBCInverse` in an associative ring $R$. -/
lemma IsRightHybridBCInverse.mul_left_eq {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) : c * v * a * w * y = c :=
  h.isAnnihilatorBCInverse.mul_left_eq

/-- Right absorption $y v a w b = b$ for `IsLeftHybridBCInverse` in an associative ring $R$. -/
lemma IsLeftHybridBCInverse.mul_right_eq {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) : y * v * a * w * b = b :=
  h.isAnnihilatorBCInverse.mul_right_eq

/-- Left absorption $c v a w y = c$ for `IsLeftHybridBCInverse` in an associative ring $R$. -/
lemma IsLeftHybridBCInverse.mul_left_eq {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) : c * v * a * w * y = c :=
  h.isAnnihilatorBCInverse.mul_left_eq

/-- Uniqueness of annihilator $(v, w)$-weighted $(b, c)$-inverses in an associative ring $R$. -/
theorem IsAnnihilatorBCInverse.unique {a v w b c y₁ y₂ : R}
    (h₁ : IsAnnihilatorBCInverse a v w b c y₁) (h₂ : IsAnnihilatorBCInverse a v w b c y₂) :
    y₁ = y₂ := by
  have h12v : (y₁ * v * a * w) * (y₂ * v) = y₂ * v := by
    have hm := h₁.mul_sub_one_mem_leftAnnihilator
    rwa [← h₂.leftAnnihilator_eq, Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, sub_eq_zero] at hm
  have hw12 : (w * y₁) * (v * a * w * y₂) = w * y₁ := by
    have hm := h₂.sub_one_mem_rightAnnihilator
    rwa [h₁.rightAnnihilator_eq, Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, sub_eq_zero] at hm
  have hy₂ : y₁ * v * a * w * y₂ = y₂ := by
    calc y₁ * v * a * w * y₂ = ((y₁ * v * a * w) * (y₂ * v)) * a * w * y₂ := by
          conv_lhs => rw [← h₂.mul_self]
          simp only [mul_assoc]
      _ = y₂ := by rw [h12v, h₂.mul_self]
  have hy₁ : y₁ * v * a * w * y₂ = y₁ := by
    calc y₁ * v * a * w * y₂ = y₁ * v * a * ((w * y₁) * (v * a * w * y₂)) := by
          conv_lhs => rw [← h₁.mul_self]
          simp only [mul_assoc]
      _ = y₁ * v * a * w * y₁ := by rw [hw12]; simp only [mul_assoc]
      _ = y₁ := h₁.mul_self
  exact hy₁.symm.trans hy₂

/-- Unique existence of the annihilator $(v, w)$-weighted $(b, c)$-inverse in a ring $R$. -/
lemma HasAnnihilatorBCInverse.existsUnique {a v w b c : R}
    (h : HasAnnihilatorBCInverse a v w b c) : ∃! y : R, IsAnnihilatorBCInverse a v w b c y :=
  let ⟨y, hy⟩ := h; ⟨y, hy, fun _ hy' ↦ hy'.unique hy⟩

/-- Any annihilator $(v, w)$-weighted $(b, c)$-inverse equals `annihilatorBCInverse a v w b c`. -/
lemma IsAnnihilatorBCInverse.eq_annihilatorBCInverse {a v w b c y : R}
    (h : IsAnnihilatorBCInverse a v w b c y) : y = annihilatorBCInverse a v w b c :=
  h.unique h.hasAnnihilatorBCInverse.isAnnihilatorBCInverse_annihilatorBCInverse

/-- Uniqueness of right hybrid $(v, w)$-weighted $(b, c)$-inverses in an associative ring $R$. -/
theorem IsRightHybridBCInverse.unique {a v w b c y₁ y₂ : R}
    (h₁ : IsRightHybridBCInverse a v w b c y₁) (h₂ : IsRightHybridBCInverse a v w b c y₂) :
    y₁ = y₂ := h₁.isAnnihilatorBCInverse.unique h₂.isAnnihilatorBCInverse

/-- Unique existence of the right hybrid $(v, w)$-weighted $(b, c)$-inverse in a ring $R$. -/
lemma HasRightHybridBCInverse.existsUnique {a v w b c : R}
    (h : HasRightHybridBCInverse a v w b c) : ∃! y : R, IsRightHybridBCInverse a v w b c y :=
  let ⟨y, hy⟩ := h; ⟨y, hy, fun _ hy' ↦ hy'.unique hy⟩

/-- Any right hybrid $(v, w)$-weighted $(b, c)$-inverse equals `rightHybridBCInverse a v w b c`. -/
lemma IsRightHybridBCInverse.eq_rightHybridBCInverse {a v w b c y : R}
    (h : IsRightHybridBCInverse a v w b c y) : y = rightHybridBCInverse a v w b c :=
  h.unique h.hasRightHybridBCInverse.isRightHybridBCInverse_rightHybridBCInverse

/-- Uniqueness of left hybrid $(v, w)$-weighted $(b, c)$-inverses in an associative ring $R$. -/
theorem IsLeftHybridBCInverse.unique {a v w b c y₁ y₂ : R}
    (h₁ : IsLeftHybridBCInverse a v w b c y₁) (h₂ : IsLeftHybridBCInverse a v w b c y₂) :
    y₁ = y₂ := h₁.isAnnihilatorBCInverse.unique h₂.isAnnihilatorBCInverse

/-- Unique existence of the left hybrid $(v, w)$-weighted $(b, c)$-inverse in a ring $R$. -/
lemma HasLeftHybridBCInverse.existsUnique {a v w b c : R}
    (h : HasLeftHybridBCInverse a v w b c) : ∃! y : R, IsLeftHybridBCInverse a v w b c y :=
  let ⟨y, hy⟩ := h; ⟨y, hy, fun _ hy' ↦ hy'.unique hy⟩

/-- Any left hybrid $(v, w)$-weighted $(b, c)$-inverse equals `leftHybridBCInverse a v w b c`. -/
lemma IsLeftHybridBCInverse.eq_leftHybridBCInverse {a v w b c y : R}
    (h : IsLeftHybridBCInverse a v w b c y) : y = leftHybridBCInverse a v w b c :=
  h.unique h.hasLeftHybridBCInverse.isLeftHybridBCInverse_leftHybridBCInverse

/-- In an associative ring $R$, `annihilatorBCInverse a v w 0 0 = 0`. -/
@[simp, grind =] lemma annihilatorBCInverse_zero_zero (a v w : R) :
    annihilatorBCInverse a v w 0 0 = 0 :=
  (isAnnihilatorBCInverse_zero_zero a v w).eq_annihilatorBCInverse.symm

/-- In an associative ring $R$, `rightHybridBCInverse a v w 0 0 = 0`. -/
@[simp, grind =] lemma rightHybridBCInverse_zero_zero (a v w : R) :
    rightHybridBCInverse a v w 0 0 = 0 :=
  (isRightHybridBCInverse_zero_zero a v w).eq_rightHybridBCInverse.symm

/-- In an associative ring $R$, `leftHybridBCInverse a v w 0 0 = 0`. -/
@[simp, grind =] lemma leftHybridBCInverse_zero_zero (a v w : R) :
    leftHybridBCInverse a v w 0 0 = 0 :=
  (isLeftHybridBCInverse_zero_zero a v w).eq_leftHybridBCInverse.symm

/-- When `HasRightHybridBCInverse` holds, `rightHybridBCInverse` equals `annihilatorBCInverse`. -/
theorem HasRightHybridBCInverse.rightHybridBCInverse_eq_annihilatorBCInverse {a v w b c : R}
    (h : HasRightHybridBCInverse a v w b c) :
    rightHybridBCInverse a v w b c = annihilatorBCInverse a v w b c :=
  h.isRightHybridBCInverse_rightHybridBCInverse.isAnnihilatorBCInverse.eq_annihilatorBCInverse

/-- When `HasLeftHybridBCInverse` holds, `leftHybridBCInverse` equals `annihilatorBCInverse`. -/
theorem HasLeftHybridBCInverse.leftHybridBCInverse_eq_annihilatorBCInverse {a v w b c : R}
    (h : HasLeftHybridBCInverse a v w b c) :
    leftHybridBCInverse a v w b c = annihilatorBCInverse a v w b c :=
  h.isLeftHybridBCInverse_leftHybridBCInverse.isAnnihilatorBCInverse.eq_annihilatorBCInverse

/-- When both hybrid $(v, w)$-weighted $(b, c)$-inverses exist in a ring $R$, they coincide. -/
theorem rightHybridBCInverse_eq_leftHybridBCInverse {a v w b c : R}
    (hr : HasRightHybridBCInverse a v w b c) (hl : HasLeftHybridBCInverse a v w b c) :
    rightHybridBCInverse a v w b c = leftHybridBCInverse a v w b c :=
  hr.rightHybridBCInverse_eq_annihilatorBCInverse.trans
    hl.leftHybridBCInverse_eq_annihilatorBCInverse.symm

/-- When `HasWeightedBCInverse` holds, `weightedBCInverse` equals `rightHybridBCInverse`. -/
theorem HasWeightedBCInverse.weightedBCInverse_eq_rightHybridBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) :
    weightedBCInverse a v w b c = rightHybridBCInverse a v w b c :=
  h.isWeightedBCInverse_weightedBCInverse.isRightHybridBCInverse.eq_rightHybridBCInverse

/-- When `HasWeightedBCInverse` holds, `weightedBCInverse` equals `leftHybridBCInverse`. -/
theorem HasWeightedBCInverse.weightedBCInverse_eq_leftHybridBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) :
    weightedBCInverse a v w b c = leftHybridBCInverse a v w b c :=
  h.isWeightedBCInverse_weightedBCInverse.isLeftHybridBCInverse.eq_leftHybridBCInverse

/-- When `HasWeightedBCInverse` holds, `weightedBCInverse` equals `annihilatorBCInverse`. -/
theorem HasWeightedBCInverse.weightedBCInverse_eq_annihilatorBCInverse {a v w b c : R}
    (h : HasWeightedBCInverse a v w b c) :
    weightedBCInverse a v w b c = annihilatorBCInverse a v w b c :=
  h.isWeightedBCInverse_weightedBCInverse.isAnnihilatorBCInverse.eq_annihilatorBCInverse

/-- Every ring isomorphism commutes unconditionally with `annihilatorBCInverse`. -/
@[simp, grind =] theorem RingEquiv.map_annihilatorBCInverse {S : Type*} [Ring S] (e : R ≃+* S)
    (a v w b c : R) :
    e (annihilatorBCInverse a v w b c) = annihilatorBCInverse (e a) (e v) (e w) (e b) (e c) := by
  by_cases h : HasAnnihilatorBCInverse a v w b c
  · exact (e.isAnnihilatorBCInverse_iff.mpr
      h.isAnnihilatorBCInverse_annihilatorBCInverse).eq_annihilatorBCInverse
  · rw [annihilatorBCInverse_eq_zero_of_not_hasAnnihilatorBCInverse h, map_zero,
      annihilatorBCInverse_eq_zero_of_not_hasAnnihilatorBCInverse
        (mt e.hasAnnihilatorBCInverse_iff.mp h)]

/-- Every ring isomorphism commutes unconditionally with `rightHybridBCInverse`. -/
@[simp, grind =] theorem RingEquiv.map_rightHybridBCInverse {S : Type*} [Ring S] (e : R ≃+* S)
    (a v w b c : R) :
    e (rightHybridBCInverse a v w b c) = rightHybridBCInverse (e a) (e v) (e w) (e b) (e c) := by
  by_cases h : HasRightHybridBCInverse a v w b c
  · exact (e.isRightHybridBCInverse_iff.mpr
      h.isRightHybridBCInverse_rightHybridBCInverse).eq_rightHybridBCInverse
  · rw [rightHybridBCInverse_eq_zero_of_not_hasRightHybridBCInverse h, map_zero,
      rightHybridBCInverse_eq_zero_of_not_hasRightHybridBCInverse
        (mt e.hasRightHybridBCInverse_iff.mp h)]

/-- Every ring isomorphism commutes unconditionally with `leftHybridBCInverse`. -/
@[simp, grind =] theorem RingEquiv.map_leftHybridBCInverse {S : Type*} [Ring S] (e : R ≃+* S)
    (a v w b c : R) :
    e (leftHybridBCInverse a v w b c) = leftHybridBCInverse (e a) (e v) (e w) (e b) (e c) := by
  by_cases h : HasLeftHybridBCInverse a v w b c
  · exact (e.isLeftHybridBCInverse_iff.mpr
      h.isLeftHybridBCInverse_leftHybridBCInverse).eq_leftHybridBCInverse
  · rw [leftHybridBCInverse_eq_zero_of_not_hasLeftHybridBCInverse h, map_zero,
      leftHybridBCInverse_eq_zero_of_not_hasLeftHybridBCInverse
        (mt e.hasLeftHybridBCInverse_iff.mp h)]

/-- Explicit right hybrid $(v, w)$-weighted $(b, c)$-inverse formula $y = b t$ in a ring $R$. -/
theorem isRightHybridBCInverse_mul_of_rightAnnihilator_le_of_eq_mul {a v w b c t : R}
    (hann : Ring.elemRightAnnihilator (c * v * a * w * b) ≤ Ring.elemRightAnnihilator b)
    (hc : c = c * v * a * w * b * t) : IsRightHybridBCInverse a v w b c (b * t) := by
  have hdef : 1 - t * v * a * w * b ∈ Ring.elemRightAnnihilator (c * v * a * w * b) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, sub_eq_zero]
    conv_lhs => rw [hc]
    simp only [mul_assoc]
  have hb : (b * t) * v * a * w * b = b := by
    have hmem := Ring.mem_rightAnnihilator_iff.mp (hann hdef)
    rw [mul_sub, mul_one, sub_eq_zero] at hmem; simpa only [mul_assoc] using hmem.symm
  refine ⟨by simpa only [mul_assoc] using congrArg (· * t) hb,
    le_antisymm (span_singleton_right_le_iff.mpr ⟨t * v, mul_assoc b t v⟩)
      (span_singleton_right_le_iff.mpr ⟨a * w * b, by simpa only [mul_assoc] using hb.symm⟩),
    le_antisymm ?_ ?_⟩
  · intro r hr; rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
    have htr : t * r ∈ Ring.elemRightAnnihilator (c * v * a * w * b) := by
      rw [Ring.mem_rightAnnihilator_iff, ← mul_assoc, ← hc, hr]
    have hbtr : b * (t * r) = 0 := Ring.mem_rightAnnihilator_iff.mp (hann htr)
    calc (w * (b * t)) * r = w * (b * (t * r)) := by simp only [mul_assoc]
      _ = 0 := by rw [hbtr, mul_zero]
  · intro r hr; rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
    calc c * r = (c * v * a * w * b * t) * r := congrArg (· * r) hc
      _ = (c * v * a) * ((w * (b * t)) * r) := by simp only [mul_assoc]
      _ = 0 := by rw [hr, mul_zero]

/-- Explicit evaluation `rightHybridBCInverse a v w b c = b * t` in a ring $R$. -/
theorem rightHybridBCInverse_eq_mul_of_rightAnnihilator_le_of_eq_mul {a v w b c t : R}
    (hann : Ring.elemRightAnnihilator (c * v * a * w * b) ≤ Ring.elemRightAnnihilator b)
    (hc : c = c * v * a * w * b * t) : rightHybridBCInverse a v w b c = b * t :=
  (isRightHybridBCInverse_mul_of_rightAnnihilator_le_of_eq_mul hann hc).eq_rightHybridBCInverse.symm

/-- Elementwise existence criterion for the right hybrid $(v, w)$-weighted $(b, c)$-inverse. -/
theorem hasRightHybridBCInverse_iff_rightAnnihilator_le_and_exists_eq_mul {a v w b c : R} :
    HasRightHybridBCInverse a v w b c ↔
      Ring.elemRightAnnihilator (c * v * a * w * b) ≤ Ring.elemRightAnnihilator b ∧
        ∃ t : R, c = c * v * a * w * b * t := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨?_, ?_⟩, fun ⟨hann, t, hc⟩ ↦
    ⟨b * t, isRightHybridBCInverse_mul_of_rightAnnihilator_le_of_eq_mul hann hc⟩⟩
  · intro r hr; rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
    have hcr : v * a * w * b * r ∈ Ring.elemRightAnnihilator c := by
      rw [Ring.mem_rightAnnihilator_iff]; simpa only [mul_assoc] using hr
    have hwyr : (w * y) * (v * a * w * b * r) = 0 := by
      rwa [hy.rightAnnihilator_eq, Ring.mem_rightAnnihilator_iff] at hcr
    calc b * r = (y * v * a) * ((w * y) * (v * a * w * b * r)) := by
          conv_lhs => rw [← hy.mul_right_eq, ← hy.mul_self]
          simp only [mul_assoc]
      _ = 0 := by rw [hwyr, mul_zero]
  · obtain ⟨r₁, hr₁⟩ := span_singleton_right_le_iff.mp hy.span_right_eq.le
    refine ⟨r₁ * a * w * y, ?_⟩
    calc c = c * v * a * w * ((y * v) * a * w * y) := by
          conv_lhs => rw [← hy.mul_left_eq, ← hy.mul_self]
      _ = c * v * a * w * b * (r₁ * a * w * y) := by rw [hr₁]; simp only [mul_assoc]

/-- Principal-ideal existence criterion for `HasRightHybridBCInverse` in a ring $R$. -/
theorem hasRightHybridBCInverse_iff_rightAnnihilator_le_and_mem_span {a v w b c : R} :
    HasRightHybridBCInverse a v w b c ↔
      Ring.elemRightAnnihilator (c * v * a * w * b) ≤ Ring.elemRightAnnihilator b ∧
        c ∈ Submodule.span Rᵐᵒᵖ ({c * v * a * w * b} : Set R) := by
  rw [hasRightHybridBCInverse_iff_rightAnnihilator_le_and_exists_eq_mul,
    mem_span_singleton_right_iff]
  exact and_congr_right' ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩

/-- Explicit left hybrid $(v, w)$-weighted $(b, c)$-inverse formula $y = s c$ in a ring $R$. -/
theorem isLeftHybridBCInverse_mul_of_leftAnnihilator_le_of_eq_mul {a v w b c s : R}
    (hann : Ring.elemLeftAnnihilator (c * v * a * w * b) ≤ Ring.elemLeftAnnihilator c)
    (hb : b = s * c * v * a * w * b) : IsLeftHybridBCInverse a v w b c (s * c) := by
  have hdef : 1 - c * v * a * w * s ∈ Ring.elemLeftAnnihilator (c * v * a * w * b) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, sub_eq_zero]
    conv_lhs => rw [hb]
    simp only [mul_assoc]
  have hc : c * v * a * w * (s * c) = c := by
    have hmem := Ring.mem_leftAnnihilator_iff.mp (hann hdef)
    rw [sub_mul, one_mul, sub_eq_zero] at hmem; simpa only [mul_assoc] using hmem.symm
  refine ⟨by simpa only [mul_assoc] using congrArg (s * ·) hc, le_antisymm ?_ ?_,
    le_antisymm (span_singleton_left_le_iff.mpr ⟨w * s, (mul_assoc w s c).symm⟩)
      (span_singleton_left_le_iff.mpr ⟨c * v * a, by simpa only [mul_assoc] using hc.symm⟩)⟩
  · intro r hr; rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
    have hrs : r * s ∈ Ring.elemLeftAnnihilator (c * v * a * w * b) := by
      rw [Ring.mem_leftAnnihilator_iff]
      calc (r * s) * (c * v * a * w * b) = r * (s * c * v * a * w * b) := by simp only [mul_assoc]
        _ = 0 := by rw [← hb, hr]
    have hrsc : (r * s) * c = 0 := Ring.mem_leftAnnihilator_iff.mp (hann hrs)
    calc r * ((s * c) * v) = ((r * s) * c) * v := by simp only [mul_assoc]
      _ = 0 := by rw [hrsc, zero_mul]
  · intro r hr; rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
    calc r * b = r * (s * c * v * a * w * b) := congrArg (r * ·) hb
      _ = (r * ((s * c) * v)) * (a * w * b) := by simp only [mul_assoc]
      _ = 0 := by rw [hr, zero_mul]

/-- Explicit evaluation `leftHybridBCInverse a v w b c = s * c` in a ring $R$. -/
theorem leftHybridBCInverse_eq_mul_of_leftAnnihilator_le_of_eq_mul {a v w b c s : R}
    (hann : Ring.elemLeftAnnihilator (c * v * a * w * b) ≤ Ring.elemLeftAnnihilator c)
    (hb : b = s * c * v * a * w * b) : leftHybridBCInverse a v w b c = s * c :=
  (isLeftHybridBCInverse_mul_of_leftAnnihilator_le_of_eq_mul hann hb).eq_leftHybridBCInverse.symm

/-- Elementwise existence criterion for the left hybrid $(v, w)$-weighted $(b, c)$-inverse. -/
theorem hasLeftHybridBCInverse_iff_leftAnnihilator_le_and_exists_eq_mul {a v w b c : R} :
    HasLeftHybridBCInverse a v w b c ↔
      Ring.elemLeftAnnihilator (c * v * a * w * b) ≤ Ring.elemLeftAnnihilator c ∧
        ∃ s : R, b = s * c * v * a * w * b := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨?_, ?_⟩, fun ⟨hann, s, hb⟩ ↦
    ⟨s * c, isLeftHybridBCInverse_mul_of_leftAnnihilator_le_of_eq_mul hann hb⟩⟩
  · intro r hr; rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
    have hrc : r * c * v * a * w ∈ Ring.elemLeftAnnihilator b := by
      rw [Ring.mem_leftAnnihilator_iff]; simpa only [mul_assoc] using hr
    have hryv : (r * c * v * a * w) * (y * v) = 0 := by
      rwa [hy.leftAnnihilator_eq, Ring.mem_leftAnnihilator_iff] at hrc
    calc r * c = ((r * c * v * a * w) * (y * v)) * (a * w * y) := by
          conv_lhs => rw [← hy.mul_left_eq, ← hy.mul_self]
          simp only [mul_assoc]
      _ = 0 := by rw [hryv, zero_mul]
  · obtain ⟨l₁, hl₁⟩ := span_singleton_left_le_iff.mp hy.span_left_eq.le
    refine ⟨y * v * a * l₁, ?_⟩
    calc b = y * v * a * (w * y) * v * a * w * b := by
          conv_lhs => rw [← hy.mul_right_eq, ← hy.mul_self]
          simp only [mul_assoc]
      _ = (y * v * a * l₁) * c * v * a * w * b := by rw [hl₁]; simp only [mul_assoc]

/-- Principal-ideal existence criterion for `HasLeftHybridBCInverse` in a ring $R$. -/
theorem hasLeftHybridBCInverse_iff_leftAnnihilator_le_and_mem_span {a v w b c : R} :
    HasLeftHybridBCInverse a v w b c ↔
      Ring.elemLeftAnnihilator (c * v * a * w * b) ≤ Ring.elemLeftAnnihilator c ∧
        b ∈ Submodule.span R ({c * v * a * w * b} : Set R) := by
  rw [hasLeftHybridBCInverse_iff_leftAnnihilator_le_and_exists_eq_mul, mem_span_singleton_left_iff]
  exact and_congr_right' ⟨fun ⟨s, hs⟩ ↦ ⟨s, by simpa only [mul_assoc] using hs.symm⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, by simpa only [mul_assoc] using hs.symm⟩⟩

end RingUniquenessAndExistence

section DrazinMonoidSpecialization

variable {M : Type*} [Monoid M]

/-- **Drazin's Monoid Specialization Theorem**: in any monoid $M$, $x$ is the $(1, 1)$-weighted
$(a^k, a^k)$-inverse of $a$ if and only if $x$ is a Drazin inverse of $a$ of index $k$. -/
theorem isWeightedBCInverse_one_one_pow_iff_isDrazinInverseOf {a x : M} {k : ℕ} :
    IsWeightedBCInverse a 1 1 (a ^ k) (a ^ k) x ↔ IsDrazinInverseOf a x k := by
  constructor
  · intro h
    rcases isWeightedBCInverse_one_one_iff.mp h with ⟨⟨s, hs⟩, ⟨t, ht⟩, hright, hleft⟩
    have hxax : x * a * x = x := by simpa only [mul_one] using h.mul_self
    have hak : a * a ^ k = a ^ k * a := by rw [← pow_succ' a k, pow_succ a k]
    have hax : a * x = x * a ^ 2 * x := by
      calc a * x = a * (a ^ k * s * x) := congrArg (a * ·) hs
        _ = (a * a ^ k) * s * x := by simp only [mul_assoc]
        _ = (x * a * a ^ k) * a * s * x := by rw [hak, hright]
        _ = x * a * (a ^ k * a) * s * x := by simp only [mul_assoc]
        _ = x * (a * a) * (a ^ k * s * x) := by rw [← hak]; simp only [mul_assoc]
        _ = x * a ^ 2 * x := by rw [← sq, ← hs]
    have hxa : x * a = x * a ^ 2 * x := by
      calc x * a = (x * t * a ^ k) * a := congrArg (· * a) ht
        _ = x * t * (a ^ k * a) := by simp only [mul_assoc]
        _ = x * t * a * a ^ k := by rw [← hak]; simp only [mul_assoc]
        _ = x * t * a * (a ^ k * a * x) := by rw [hleft]
        _ = x * t * (a * a ^ k) * a * x := by simp only [mul_assoc]
        _ = (x * t * a ^ k) * (a * a) * x := by rw [hak]; simp only [mul_assoc]
        _ = x * a ^ 2 * x := by rw [← ht, ← sq]
    have hc : Commute a x := hax.trans hxa.symm
    refine isDrazinInverseOf_iff.mpr ⟨hc, hxax, ?_⟩
    calc a ^ k * x * a = a ^ k * (x * a) := mul_assoc (a ^ k) x a
      _ = a ^ k := by rw [← hc.eq, ← mul_assoc, hleft]
  · intro h; rw [isWeightedBCInverse_one_one_iff]
    refine ⟨⟨x ^ k, ?_⟩, ⟨x ^ k, ?_⟩, ?_, ?_⟩
    · calc x = a ^ k * x ^ (k + 1) :=
            eq_pow_mul_pow_succ_of_commute_of_mul_self h.commute h.mul_self k
        _ = a ^ k * x ^ k * x := by rw [pow_succ x k, ← mul_assoc]
    · calc x = x ^ (k + 1) * a ^ k :=
            eq_pow_succ_mul_pow_of_commute_of_mul_self h.commute h.mul_self k
        _ = x * x ^ k * a ^ k := by rw [pow_succ' x k]
    · rw [mul_assoc, ← pow_succ' a k]; exact h.mul_pow_succ_eq_pow le_rfl
    · rw [← pow_succ a k]; exact h.pow_succ_mul_eq_pow le_rfl

/-- `HasWeightedBCInverse a 1 1 (a ^ k) (a ^ k)` iff $a$ admits an index-$k$ Drazin inverse. -/
theorem hasWeightedBCInverse_one_one_pow_iff {a : M} {k : ℕ} :
    HasWeightedBCInverse a 1 1 (a ^ k) (a ^ k) ↔ ∃ x : M, IsDrazinInverseOf a x k := by
  simp only [hasWeightedBCInverse_iff, isWeightedBCInverse_one_one_pow_iff_isDrazinInverseOf]

/-- Group-inverse specialization at $k = 1$: `IsWeightedBCInverse a 1 1 a a x` iff
`IsDrazinInverseOf a x 1`. -/
theorem isWeightedBCInverse_one_one_self_iff {a x : M} :
    IsWeightedBCInverse a 1 1 a a x ↔ IsDrazinInverseOf a x 1 := by
  simpa only [pow_one] using
    (isWeightedBCInverse_one_one_pow_iff_isDrazinInverseOf (a := a) (x := x) (k := 1))

/-- `HasWeightedBCInverse a 1 1 a a` iff $a$ is group invertible. -/
theorem hasWeightedBCInverse_one_one_self_iff_isGroupInvertible {a : M} :
    HasWeightedBCInverse a 1 1 a a ↔ IsGroupInvertible a := by
  simp only [hasWeightedBCInverse_iff, isGroupInvertible_iff, isWeightedBCInverse_one_one_self_iff]

end DrazinMonoidSpecialization

section DrazinMonoidZeroSpecialization

variable {M : Type*} [Monoid M] [Zero M]

/-- Under `IsDrazinInverseOf a x k`, `weightedBCInverse a 1 1 (a ^ k) (a ^ k) = drazinInverse a`. -/
theorem IsDrazinInverseOf.weightedBCInverse_one_one_pow_eq_drazinInverse {a x : M} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : weightedBCInverse a 1 1 (a ^ k) (a ^ k) = drazinInverse a := by
  rw [← h.eq_drazinInverse]
  exact (isWeightedBCInverse_one_one_pow_iff_isDrazinInverseOf.mpr h).eq_weightedBCInverse.symm

/-- Under `HasWeightedBCInverse a 1 1 (a ^ k) (a ^ k)`, the chosen inverse is `drazinInverse a`. -/
theorem HasWeightedBCInverse.weightedBCInverse_one_one_pow_eq_drazinInverse {a : M} {k : ℕ}
    (h : HasWeightedBCInverse a 1 1 (a ^ k) (a ^ k)) :
    weightedBCInverse a 1 1 (a ^ k) (a ^ k) = drazinInverse a :=
  let ⟨_, hx⟩ := hasWeightedBCInverse_one_one_pow_iff.mp h
  hx.weightedBCInverse_one_one_pow_eq_drazinInverse

/-- When `IsGroupInvertible a` holds, `weightedBCInverse a 1 1 a a = drazinInverse a`. -/
theorem IsGroupInvertible.weightedBCInverse_one_one_self_eq_drazinInverse {a : M}
    (h : IsGroupInvertible a) : weightedBCInverse a 1 1 a a = drazinInverse a := by
  rcases isGroupInvertible_iff.mp h with ⟨x, hx⟩
  simpa only [pow_one] using hx.weightedBCInverse_one_one_pow_eq_drazinInverse

end DrazinMonoidZeroSpecialization

section SeparationWitnesses

/-- Non-unit positive witness for `IsRightHybridBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma isRightHybridBCInverse_int_prod :
    IsRightHybridBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) (1, 0) :=
  isWeightedBCInverse_int_prod.isRightHybridBCInverse

/-- Non-unit positive witness for `IsLeftHybridBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma isLeftHybridBCInverse_int_prod :
    IsLeftHybridBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) (1, 0) :=
  isWeightedBCInverse_int_prod.isLeftHybridBCInverse

/-- Non-unit positive witness for `IsAnnihilatorBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma isAnnihilatorBCInverse_int_prod :
    IsAnnihilatorBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) (1, 0) :=
  isWeightedBCInverse_int_prod.isAnnihilatorBCInverse

/-- Existence witness for `HasRightHybridBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma hasRightHybridBCInverse_int_prod :
    HasRightHybridBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) :=
  isRightHybridBCInverse_int_prod.hasRightHybridBCInverse

/-- Existence witness for `HasLeftHybridBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma hasLeftHybridBCInverse_int_prod :
    HasLeftHybridBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) :=
  isLeftHybridBCInverse_int_prod.hasLeftHybridBCInverse

/-- Existence witness for `HasAnnihilatorBCInverse` in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma hasAnnihilatorBCInverse_int_prod :
    HasAnnihilatorBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) :=
  isAnnihilatorBCInverse_int_prod.hasAnnihilatorBCInverse

/-- Evaluation of `rightHybridBCInverse` on the $\mathbb{Z} \times \mathbb{Z}$ witness. -/
lemma rightHybridBCInverse_int_prod :
    rightHybridBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) = (1, 0) :=
  isRightHybridBCInverse_int_prod.eq_rightHybridBCInverse.symm

/-- Evaluation of `leftHybridBCInverse` on the $\mathbb{Z} \times \mathbb{Z}$ witness. -/
lemma leftHybridBCInverse_int_prod :
    leftHybridBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) = (1, 0) :=
  isLeftHybridBCInverse_int_prod.eq_leftHybridBCInverse.symm

/-- Evaluation of `annihilatorBCInverse` on the $\mathbb{Z} \times \mathbb{Z}$ witness. -/
lemma annihilatorBCInverse_int_prod :
    annihilatorBCInverse ((1, 2) : ℤ × ℤ) (1, 3) (1, 5) (1, 0) (1, 0) = (1, 0) :=
  isAnnihilatorBCInverse_int_prod.eq_annihilatorBCInverse.symm

/-- Packaged `[Nontrivial]` non-unit witness satisfying all four weighted $(b, c)$-inverse
predicates simultaneously. -/
theorem exists_nontrivial_isWeightedBCInverse_nonunit :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a v w b c y : R),
      a ≠ 0 ∧ y ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsUnit y ∧
        IsWeightedBCInverse a v w b c y ∧ IsRightHybridBCInverse a v w b c y ∧
        IsLeftHybridBCInverse a v w b c y ∧ IsAnnihilatorBCInverse a v w b c y := by
  refine ⟨ℤ × ℤ, inferInstance, inferInstance, (1, 2), (1, 3), (1, 5), (1, 0), (1, 0), (1, 0),
    by simp, by simp, ?_, ?_, isWeightedBCInverse_int_prod, isRightHybridBCInverse_int_prod,
    isLeftHybridBCInverse_int_prod, isAnnihilatorBCInverse_int_prod⟩
  · intro h; rcases Int.isUnit_iff.mp (Prod.isUnit_iff.mp h).2 with h2 | h2 <;> omega
  · exact fun h ↦ not_isUnit_zero (Prod.isUnit_iff.mp h).2

private lemma int_leftAnnihilator_eq_bot {n : ℤ} (hn : n ≠ 0) : Ring.elemLeftAnnihilator n = ⊥ := by
  ext r; simp only [Ring.mem_leftAnnihilator_iff, Submodule.mem_bot, mul_eq_zero, hn, or_false]

private lemma int_rightAnnihilator_eq_bot {n : ℤ} (hn : n ≠ 0) :
    Ring.elemRightAnnihilator n = ⊥ := by
  ext r; simp only [Ring.mem_rightAnnihilator_iff, Submodule.mem_bot, mul_eq_zero, hn, false_or]

/-- In $\mathbb{Z}$, $1$ is the right hybrid $(1, 1)$-weighted $(1, 2)$-inverse of $1$. -/
lemma isRightHybridBCInverse_int_one_two : IsRightHybridBCInverse (1 : ℤ) 1 1 1 2 1 := by
  rw [isRightHybridBCInverse_one_one_iff, int_rightAnnihilator_eq_bot (by omega),
    int_rightAnnihilator_eq_bot (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-- In $\mathbb{Z}$, $1$ admits a right hybrid $(1, 1)$-weighted $(1, 2)$-inverse. -/
lemma hasRightHybridBCInverse_int_one_two : HasRightHybridBCInverse (1 : ℤ) 1 1 1 2 :=
  isRightHybridBCInverse_int_one_two.hasRightHybridBCInverse

/-- Separation in $\mathbb{Z}$: $1$ admits no left hybrid $(1, 1)$-weighted $(1, 2)$-inverse. -/
lemma not_hasLeftHybridBCInverse_int_one_two : ¬ HasLeftHybridBCInverse (1 : ℤ) 1 1 1 2 := by
  rw [hasLeftHybridBCInverse_iff_leftAnnihilator_le_and_exists_eq_mul]; rintro ⟨_, s, hs⟩; omega

/-- In $\mathbb{Z}$, $1$ is the left hybrid $(1, 1)$-weighted $(2, 1)$-inverse of $1$. -/
lemma isLeftHybridBCInverse_int_two_one : IsLeftHybridBCInverse (1 : ℤ) 1 1 2 1 1 := by
  rw [isLeftHybridBCInverse_one_one_iff, int_leftAnnihilator_eq_bot (by omega),
    int_leftAnnihilator_eq_bot (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-- In $\mathbb{Z}$, $1$ admits a left hybrid $(1, 1)$-weighted $(2, 1)$-inverse. -/
lemma hasLeftHybridBCInverse_int_two_one : HasLeftHybridBCInverse (1 : ℤ) 1 1 2 1 :=
  isLeftHybridBCInverse_int_two_one.hasLeftHybridBCInverse

/-- Separation in $\mathbb{Z}$: $1$ admits no right hybrid $(1, 1)$-weighted $(2, 1)$-inverse. -/
lemma not_hasRightHybridBCInverse_int_two_one : ¬ HasRightHybridBCInverse (1 : ℤ) 1 1 2 1 := by
  rw [hasRightHybridBCInverse_iff_rightAnnihilator_le_and_exists_eq_mul]; rintro ⟨_, t, ht⟩; omega

/-- Non-existence in $\mathbb{Z}$: $1$ admits no $(1, 1)$-weighted $(2, 1)$-inverse. -/
lemma not_hasWeightedBCInverse_int_two_one : ¬ HasWeightedBCInverse (1 : ℤ) 1 1 2 1 :=
  fun h ↦ not_hasRightHybridBCInverse_int_two_one h.hasRightHybridBCInverse

/-- In $\mathbb{Z}$, $1$ is the annihilator $(1, 1)$-weighted $(2, 2)$-inverse of $1$. -/
lemma isAnnihilatorBCInverse_int_two_two : IsAnnihilatorBCInverse (1 : ℤ) 1 1 2 2 1 := by
  rw [isAnnihilatorBCInverse_one_one_iff, int_leftAnnihilator_eq_bot (by omega),
    int_leftAnnihilator_eq_bot (by omega), int_rightAnnihilator_eq_bot (by omega),
    int_rightAnnihilator_eq_bot (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-- In $\mathbb{Z}$, $1$ admits an annihilator $(1, 1)$-weighted $(2, 2)$-inverse. -/
lemma hasAnnihilatorBCInverse_int_two_two : HasAnnihilatorBCInverse (1 : ℤ) 1 1 2 2 :=
  isAnnihilatorBCInverse_int_two_two.hasAnnihilatorBCInverse

/-- Separation in $\mathbb{Z}$: $1$ admits no right hybrid $(1, 1)$-weighted $(2, 2)$-inverse. -/
lemma not_hasRightHybridBCInverse_int_two_two : ¬ HasRightHybridBCInverse (1 : ℤ) 1 1 2 2 := by
  rw [hasRightHybridBCInverse_iff_rightAnnihilator_le_and_exists_eq_mul]; rintro ⟨_, t, ht⟩; omega

/-- Separation in $\mathbb{Z}$: $1$ admits no left hybrid $(1, 1)$-weighted $(2, 2)$-inverse. -/
lemma not_hasLeftHybridBCInverse_int_two_two : ¬ HasLeftHybridBCInverse (1 : ℤ) 1 1 2 2 := by
  rw [hasLeftHybridBCInverse_iff_leftAnnihilator_le_and_exists_eq_mul]; rintro ⟨_, s, hs⟩; omega

/-- Non-tautology in $\mathbb{Z}$: no $y$ is an annihilator $(1, 1)$-weighted $(2, 2)$-inverse of
$0$. -/
lemma not_isAnnihilatorBCInverse_int_zero_two_two (y : ℤ) :
    ¬ IsAnnihilatorBCInverse (0 : ℤ) 1 1 2 2 y := by
  intro h; have hb := h.mul_right_eq; simp only [mul_one, mul_zero, zero_mul] at hb; omega

/-- Non-existence in $\mathbb{Z}$: $0$ admits no annihilator $(1, 1)$-weighted $(2, 2)$-inverse. -/
lemma not_hasAnnihilatorBCInverse_int_zero_two_two :
    ¬ HasAnnihilatorBCInverse (0 : ℤ) 1 1 2 2 :=
  fun ⟨y, hy⟩ ↦ not_isAnnihilatorBCInverse_int_zero_two_two y hy

end SeparationWitnesses
