module

public import PaperLib.ModelTheory.Stability.Pregeometry

/-!
# Abstract Ternary Independence, Weight, and Regular Types

Kim–Pillay and Adler axiomatic calculus of ternary independence relations
`Ind : Set U → Set U → Set U → Prop` (`Ind A B C` denoting $A \mathrel{\downarrow}_C B$, "`A` is
independent from `B` over `C`"): weak orthogonality, finite pre-weight and exact weight over a base,
regular and base-regular loci, the pregeometry induced by forking closure on a regular locus, the
Weight One theorem for base-regular realizations, set-theoretic models separating `IsNormal`, and
infinite-carrier witnesses on `ℕ`.

## Main declarations

- `FirstOrder.Independence.IsBaseReflexive`, `FirstOrder.Independence.IsRightMonotone`,
  `FirstOrder.Independence.IsBaseMonotone`, `FirstOrder.Independence.IsRightTransitive`,
  `FirstOrder.Independence.IsSymmetric`, `FirstOrder.Independence.HasFiniteCharacter`,
  `FirstOrder.Independence.IsAbstractIndependence`, `FirstOrder.Independence.IsNormal`.
- `FirstOrder.Independence.IsAbstractIndependence.isNormal_iff_forall_union_base`,
  `FirstOrder.Independence.IsAbstractIndependence.right_trans_of_isNormal`,
  `FirstOrder.Independence.disjointIndependence`, `FirstOrder.Independence.unnormalIndependence`.
- `FirstOrder.Independence.AreWeaklyOrthogonal`, `FirstOrder.Independence.HasPreWeightGe`,
  `FirstOrder.Independence.HasWeightLe`, `FirstOrder.Independence.HasWeight`,
  `FirstOrder.Independence.IsNonAlgebraicLocus`, `FirstOrder.Independence.forkingClosure`,
  `FirstOrder.Independence.IsRegularLocus`, `FirstOrder.Independence.IsBaseRegularLocus`.
- `FirstOrder.Independence.HasWeight.eq_of_hasWeight`,
  `FirstOrder.Independence.hasWeight_disjointIndependence_card`,
  `FirstOrder.Independence.IsRegularLocus.forkingClosureOperator`,
  `FirstOrder.Independence.IsRegularLocus.isPregeometry_forkingClosureOperator`,
  `FirstOrder.Independence.IsRegularLocus.forkingMatroid`,
  `FirstOrder.Independence.IsRegularLocus.toClosureOperator_forkingMatroid`,
  `FirstOrder.Independence.IsBaseRegularLocus.isRegularLocus`,
  `FirstOrder.Independence.IsBaseRegularLocus.hasWeight_one_singleton`.
-/

@[expose] public section

open Set

namespace FirstOrder.Independence

/-! ### 1. Kim–Pillay Ternary Independence Axioms and Normality -/

section Axioms

variable {U : Type*}

/-- Base reflexivity for `Ind A B C` ($A \mathrel{\downarrow}_C B$): `Ind A C C` and `Ind ∅ A C`. -/
def IsBaseReflexive (Ind : Set U → Set U → Set U → Prop) : Prop :=
  (∀ A C : Set U, Ind A C C) ∧ ∀ A C : Set U, Ind ∅ A C

/-- Right monotonicity for `Ind A B C` ($A \mathrel{\downarrow}_C B$): `B' ⊆ B` preserves `Ind`. -/
def IsRightMonotone (Ind : Set U → Set U → Set U → Prop) : Prop :=
  ∀ ⦃A B B' C : Set U⦄, Ind A B C → B' ⊆ B → Ind A B' C

/-- Base monotonicity for `Ind A B C` ($A \mathrel{\downarrow}_C B$) along `C ⊆ D ⊆ B ∪ C`. -/
def IsBaseMonotone (Ind : Set U → Set U → Set U → Prop) : Prop :=
  ∀ ⦃A B C D : Set U⦄, Ind A B C → C ⊆ D → D ⊆ B ∪ C → Ind A B D

/-- Restricted right transitivity for `Ind A B C` ($A \mathrel{\downarrow}_C B$) on `C ⊆ D ⊆ B`. -/
def IsRightTransitive (Ind : Set U → Set U → Set U → Prop) : Prop :=
  ∀ ⦃A B C D : Set U⦄, C ⊆ D → D ⊆ B → Ind A D C → Ind A B D → Ind A B C

/-- Symmetry for `Ind A B C` ($A \mathrel{\downarrow}_C B$): `Ind A B C → Ind B A C`. -/
def IsSymmetric (Ind : Set U → Set U → Set U → Prop) : Prop :=
  ∀ ⦃A B C : Set U⦄, Ind A B C → Ind B A C

/-- Two-sided finite character for `Ind A B C` ($A \mathrel{\downarrow}_C B$) on finite subsets. -/
def HasFiniteCharacter (Ind : Set U → Set U → Set U → Prop) : Prop :=
  ∀ ⦃A B C : Set U⦄, (∀ A₀ ⊆ A, A₀.Finite → ∀ B₀ ⊆ B, B₀.Finite → Ind A₀ B₀ C) → Ind A B C

/-- Kim–Pillay abstract independence axioms for `Ind A B C` ($A \mathrel{\downarrow}_C B$). -/
def IsAbstractIndependence (Ind : Set U → Set U → Set U → Prop) : Prop :=
  IsBaseReflexive Ind ∧ IsRightMonotone Ind ∧ IsBaseMonotone Ind ∧
    IsRightTransitive Ind ∧ IsSymmetric Ind ∧ HasFiniteCharacter Ind

/-- Adler's normality axiom for `Ind A B C` ($A \mathrel{\downarrow}_C B$): `Ind A (B ∪ C) C`. -/
def IsNormal (Ind : Set U → Set U → Set U → Prop) : Prop :=
  ∀ ⦃A B C : Set U⦄, Ind A B C → Ind A (B ∪ C) C

/-- Definitional equality for `IsBaseReflexive Ind`. -/
theorem isBaseReflexive_def (Ind : Set U → Set U → Set U → Prop) :
    IsBaseReflexive Ind = ((∀ A C, Ind A C C) ∧ ∀ A C, Ind ∅ A C) := rfl

/-- Definitional equality for `IsRightMonotone Ind`. -/
theorem isRightMonotone_def (Ind : Set U → Set U → Set U → Prop) :
    IsRightMonotone Ind = (∀ ⦃A B B' C : Set U⦄, Ind A B C → B' ⊆ B → Ind A B' C) := rfl

/-- Definitional equality for `IsBaseMonotone Ind`. -/
theorem isBaseMonotone_def (Ind : Set U → Set U → Set U → Prop) :
    IsBaseMonotone Ind = (∀ ⦃A B C D : Set U⦄, Ind A B C → C ⊆ D → D ⊆ B ∪ C → Ind A B D) := rfl

/-- Definitional equality for `IsRightTransitive Ind`. -/
theorem isRightTransitive_def (Ind : Set U → Set U → Set U → Prop) :
    IsRightTransitive Ind = (∀ ⦃A B C D⦄, C ⊆ D → D ⊆ B → Ind A D C → Ind A B D → Ind A B C) := rfl

/-- Definitional equality for `IsSymmetric Ind`. -/
theorem isSymmetric_def (Ind : Set U → Set U → Set U → Prop) :
    IsSymmetric Ind = (∀ ⦃A B C : Set U⦄, Ind A B C → Ind B A C) := rfl

/-- Definitional equality for `HasFiniteCharacter Ind`. -/
theorem hasFiniteCharacter_def (Ind : Set U → Set U → Set U → Prop) : HasFiniteCharacter Ind =
    (∀ ⦃A B C⦄, (∀ A₀ ⊆ A, A₀.Finite → ∀ B₀ ⊆ B, B₀.Finite → Ind A₀ B₀ C) → Ind A B C) := rfl

/-- Definitional equality for `IsAbstractIndependence Ind`. -/
theorem isAbstractIndependence_def (Ind : Set U → Set U → Set U → Prop) :
    IsAbstractIndependence Ind =
      (IsBaseReflexive Ind ∧ IsRightMonotone Ind ∧ IsBaseMonotone Ind ∧
        IsRightTransitive Ind ∧ IsSymmetric Ind ∧ HasFiniteCharacter Ind) := rfl

/-- Definitional equality for `IsNormal Ind`. -/
theorem isNormal_def (Ind : Set U → Set U → Set U → Prop) :
    IsNormal Ind = (∀ ⦃A B C : Set U⦄, Ind A B C → Ind A (B ∪ C) C) := rfl

variable {Ind : Set U → Set U → Set U → Prop}

/-- Equivalence unfolding `IsBaseReflexive Ind` into right base reflexivity and empty left. -/
@[grind =] theorem isBaseReflexive_iff :
    IsBaseReflexive Ind ↔ (∀ A C, Ind A C C) ∧ ∀ A C, Ind ∅ A C := Iff.rfl

/-- Equivalence unfolding `IsRightMonotone Ind` into monotonicity in the second argument. -/
@[grind =] theorem isRightMonotone_iff :
    IsRightMonotone Ind ↔ ∀ ⦃A B B' C⦄, Ind A B C → B' ⊆ B → Ind A B' C := Iff.rfl

/-- Equivalence unfolding `IsBaseMonotone Ind` into base enlargement along `C ⊆ D ⊆ B ∪ C`. -/
@[grind =] theorem isBaseMonotone_iff :
    IsBaseMonotone Ind ↔ ∀ ⦃A B C D⦄, Ind A B C → C ⊆ D → D ⊆ B ∪ C → Ind A B D := Iff.rfl

/-- Equivalence unfolding `IsRightTransitive Ind` into restricted right transitivity. -/
@[grind =] theorem isRightTransitive_iff : IsRightTransitive Ind ↔
    ∀ ⦃A B C D⦄, C ⊆ D → D ⊆ B → Ind A D C → Ind A B D → Ind A B C := Iff.rfl

/-- Equivalence unfolding `IsSymmetric Ind` into symmetry between the first two arguments. -/
@[grind =] theorem isSymmetric_iff : IsSymmetric Ind ↔ ∀ ⦃A B C⦄, Ind A B C → Ind B A C :=
  Iff.rfl

/-- Equivalence unfolding `HasFiniteCharacter Ind` into two-sided finite character. -/
@[grind =] theorem hasFiniteCharacter_iff : HasFiniteCharacter Ind ↔
    ∀ ⦃A B C⦄, (∀ A₀ ⊆ A, A₀.Finite → ∀ B₀ ⊆ B, B₀.Finite → Ind A₀ B₀ C) → Ind A B C := Iff.rfl

/-- Equivalence unfolding `IsAbstractIndependence Ind` into the six Kim–Pillay axioms. -/
@[grind =] theorem isAbstractIndependence_iff :
    IsAbstractIndependence Ind ↔
      IsBaseReflexive Ind ∧ IsRightMonotone Ind ∧ IsBaseMonotone Ind ∧
        IsRightTransitive Ind ∧ IsSymmetric Ind ∧ HasFiniteCharacter Ind := Iff.rfl

/-- Equivalence unfolding `IsNormal Ind` into right base-union absorption. -/
@[grind =] theorem isNormal_iff : IsNormal Ind ↔ ∀ ⦃A B C⦄, Ind A B C → Ind A (B ∪ C) C :=
  Iff.rfl

/-- Symmetry equivalence `Ind A B C ↔ Ind B A C` under `IsSymmetric Ind`. -/
theorem IsSymmetric.comm (h : IsSymmetric Ind) {A B C : Set U} : Ind A B C ↔ Ind B A C :=
  ⟨fun hab ↦ h hab, fun hba ↦ h hba⟩

/-- Extracts `IsBaseReflexive Ind` from `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.isBaseReflexive (h : IsAbstractIndependence Ind) :
    IsBaseReflexive Ind := h.1

/-- Extracts `IsRightMonotone Ind` from `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.isRightMonotone (h : IsAbstractIndependence Ind) :
    IsRightMonotone Ind := h.2.1

/-- Extracts `IsBaseMonotone Ind` from `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.isBaseMonotone (h : IsAbstractIndependence Ind) :
    IsBaseMonotone Ind := h.2.2.1

/-- Extracts `IsRightTransitive Ind` from `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.isRightTransitive (h : IsAbstractIndependence Ind) :
    IsRightTransitive Ind := h.2.2.2.1

/-- Extracts `IsSymmetric Ind` from `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.isSymmetric (h : IsAbstractIndependence Ind) :
    IsSymmetric Ind := h.2.2.2.2.1

/-- Extracts `HasFiniteCharacter Ind` from `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.hasFiniteCharacter (h : IsAbstractIndependence Ind) :
    HasFiniteCharacter Ind := h.2.2.2.2.2

/-- Right base reflexivity `Ind A C C` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.base_refl_right (h : IsAbstractIndependence Ind) (A C : Set U) :
    Ind A C C := h.1.1 A C

/-- Empty-set independence `Ind ∅ A C` on the left under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.empty_left (h : IsAbstractIndependence Ind) (A C : Set U) :
    Ind ∅ A C := h.1.2 A C

/-- Left base reflexivity `Ind C A C` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.base_refl_left (h : IsAbstractIndependence Ind) (A C : Set U) :
    Ind C A C := h.isSymmetric (h.base_refl_right A C)

/-- Empty-set independence `Ind A ∅ C` on the right under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.empty_right (h : IsAbstractIndependence Ind) (A C : Set U) :
    Ind A ∅ C := h.isSymmetric (h.empty_left A C)

/-- Right monotonicity `Ind A B C → B' ⊆ B → Ind A B' C` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.right_mono (h : IsAbstractIndependence Ind) {A B B' C : Set U}
    (hab : Ind A B C) (hB : B' ⊆ B) : Ind A B' C := h.2.1 hab hB

/-- Base monotonicity along `C ⊆ D ⊆ B ∪ C` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.base_mono (h : IsAbstractIndependence Ind) {A B C D : Set U}
    (hab : Ind A B C) (hCD : C ⊆ D) (hDBC : D ⊆ B ∪ C) : Ind A B D := h.2.2.1 hab hCD hDBC

/-- Restricted right transitivity along `C ⊆ D ⊆ B` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.right_trans (h : IsAbstractIndependence Ind) {A B C D : Set U}
    (hCD : C ⊆ D) (hDB : D ⊆ B) (hADC : Ind A D C) (hABD : Ind A B D) : Ind A B C :=
  h.2.2.2.1 hCD hDB hADC hABD

/-- Symmetry `Ind A B C → Ind B A C` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.symm (h : IsAbstractIndependence Ind) {A B C : Set U}
    (hab : Ind A B C) : Ind B A C := h.2.2.2.2.1 hab

/-- Symmetry equivalence `Ind A B C ↔ Ind B A C` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.comm (h : IsAbstractIndependence Ind) {A B C : Set U} :
    Ind A B C ↔ Ind B A C := h.isSymmetric.comm

/-- Two-sided finite character `Ind A B C` from finite subsets under `IsAbstractIndependence`. -/
theorem IsAbstractIndependence.of_finite (h : IsAbstractIndependence Ind) {A B C : Set U}
    (hfin : ∀ A₀ ⊆ A, A₀.Finite → ∀ B₀ ⊆ B, B₀.Finite → Ind A₀ B₀ C) : Ind A B C :=
  h.2.2.2.2.2 hfin

end Axioms

/-! ### 2. Derived Independence Calculus and Set-Theoretic Independence Models -/

section DerivedCalculus

variable {U : Type*} {Ind : Set U → Set U → Set U → Prop}

/-- Left monotonicity derived from `IsRightMonotone` and `IsSymmetric`. -/
theorem IsRightMonotone.left_mono_of_isSymmetric (hmono : IsRightMonotone Ind)
    (hsym : IsSymmetric Ind) {A A' B C : Set U} (hab : Ind A B C) (hA : A' ⊆ A) : Ind A' B C :=
  hsym (hmono (hsym hab) hA)

/-- Derived left monotonicity under `IsAbstractIndependence`: `Ind A B C → A' ⊆ A → Ind A' B C`. -/
theorem IsAbstractIndependence.left_mono (h : IsAbstractIndependence Ind) {A A' B C : Set U}
    (hab : Ind A B C) (hA : A' ⊆ A) : Ind A' B C :=
  h.isRightMonotone.left_mono_of_isSymmetric h.isSymmetric hab hA

/-- Two-sided monotonicity under `IsAbstractIndependence`. -/
theorem IsAbstractIndependence.mono (h : IsAbstractIndependence Ind) {A A' B B' C : Set U}
    (hab : Ind A B C) (hA : A' ⊆ A) (hB : B' ⊆ B) : Ind A' B' C :=
  h.right_mono (h.left_mono hab hA) hB

/-- Two-sided finite-character equivalence under `IsAbstractIndependence`. -/
theorem IsAbstractIndependence.ind_iff_forall_finite (h : IsAbstractIndependence Ind)
    {A B C : Set U} : Ind A B C ↔ ∀ A₀ ⊆ A, A₀.Finite → ∀ B₀ ⊆ B, B₀.Finite → Ind A₀ B₀ C :=
  ⟨fun hab _ hA _ _ hB _ ↦ h.mono hab hA hB, fun hfin ↦ h.of_finite hfin⟩

/-- Right base-subset independence under `IsAbstractIndependence`: `B ⊆ C → Ind A B C`. -/
theorem IsAbstractIndependence.of_subset_base_right (h : IsAbstractIndependence Ind) {A B C : Set U}
    (hBC : B ⊆ C) : Ind A B C := h.right_mono (h.base_refl_right A C) hBC

/-- Left base-subset independence under `IsAbstractIndependence`: `A ⊆ C → Ind A B C`. -/
theorem IsAbstractIndependence.of_subset_base_left (h : IsAbstractIndependence Ind) {A B C : Set U}
    (hAC : A ⊆ C) : Ind A B C := h.left_mono (h.base_refl_left B C) hAC

/-- Symmetric left base monotonicity along `C ⊆ D ⊆ A ∪ C` under `IsAbstractIndependence`. -/
theorem IsAbstractIndependence.base_mono_left (h : IsAbstractIndependence Ind) {A B C D : Set U}
    (hab : Ind A B C) (hCD : C ⊆ D) (hDAC : D ⊆ A ∪ C) : Ind A B D :=
  h.symm (h.base_mono (h.symm hab) hCD hDAC)

/-- Restricted left transitivity derived from `IsRightTransitive` and `IsSymmetric`. -/
theorem IsRightTransitive.left_trans_of_isSymmetric (htrans : IsRightTransitive Ind)
    (hsym : IsSymmetric Ind) {A B C D : Set U} (hCD : C ⊆ D) (hDA : D ⊆ A)
    (hDBC : Ind D B C) (hABD : Ind A B D) : Ind A B C :=
  hsym (htrans hCD hDA (hsym hDBC) (hsym hABD))

/-- Restricted left transitivity along `C ⊆ D ⊆ A` under `IsAbstractIndependence`. -/
theorem IsAbstractIndependence.left_trans (h : IsAbstractIndependence Ind) {A B C D : Set U}
    (hCD : C ⊆ D) (hDA : D ⊆ A) (hDBC : Ind D B C) (hABD : Ind A B D) : Ind A B C :=
  h.isRightTransitive.left_trans_of_isSymmetric h.isSymmetric hCD hDA hDBC hABD

/-- Backward direction of two-sided base-union absorption under `IsAbstractIndependence`. -/
theorem IsAbstractIndependence.of_union_base (h : IsAbstractIndependence Ind) {A B C : Set U}
    (hab : Ind (A ∪ C) (B ∪ C) C) : Ind A B C :=
  h.mono hab subset_union_left subset_union_left

/-- Left base-union absorption `Ind A B C → Ind (A ∪ C) B C` under `IsNormal Ind`. -/
theorem IsAbstractIndependence.union_base_left (h : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {A B C : Set U} (hab : Ind A B C) : Ind (A ∪ C) B C :=
  h.symm (hnorm (h.symm hab))

/-- Forward direction of two-sided base-union absorption under `IsNormal`. -/
theorem IsAbstractIndependence.union_base (h : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    {A B C : Set U} (hab : Ind A B C) : Ind (A ∪ C) (B ∪ C) C :=
  hnorm (h.union_base_left hnorm hab)

/-- Two-sided base-union equivalence under `IsAbstractIndependence` and `IsNormal`. -/
theorem IsAbstractIndependence.ind_iff_union_base (h : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {A B C : Set U} : Ind A B C ↔ Ind (A ∪ C) (B ∪ C) C :=
  ⟨h.union_base hnorm, h.of_union_base⟩

/-- Normality is equivalent to `∀ A B C, Ind A B C ↔ Ind (A ∪ C) (B ∪ C) C`. -/
theorem IsAbstractIndependence.isNormal_iff_forall_union_base (h : IsAbstractIndependence Ind) :
    IsNormal Ind ↔ ∀ A B C : Set U, Ind A B C ↔ Ind (A ∪ C) (B ∪ C) C :=
  ⟨fun hnorm _ _ _ ↦ h.ind_iff_union_base hnorm,
    fun hiff _ _ _ hab ↦ h.left_mono ((hiff _ _ _).mp hab) subset_union_left⟩

/-- Unrestricted right transitivity with union under `IsNormal`. -/
theorem IsAbstractIndependence.right_trans_union_of_isNormal (h : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {A B C D : Set U} (hCD : C ⊆ D) (hADC : Ind A D C) (hABD : Ind A B D) :
    Ind A (B ∪ D) C :=
  h.right_trans hCD subset_union_right hADC (hnorm hABD)

/-- Unrestricted right transitivity (`C ⊆ D → Ind A D C → Ind A B D → Ind A B C`). -/
theorem IsAbstractIndependence.right_trans_of_isNormal (h : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {A B C D : Set U} (hCD : C ⊆ D) (hADC : Ind A D C) (hABD : Ind A B D) :
    Ind A B C :=
  h.right_mono (h.right_trans_union_of_isNormal hnorm hCD hADC hABD) subset_union_left

/-- Unrestricted left transitivity with union under `IsNormal`. -/
theorem IsAbstractIndependence.left_trans_union_of_isNormal (h : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {A B C D : Set U} (hCD : C ⊆ D) (hDBC : Ind D B C) (hABD : Ind A B D) :
    Ind (A ∪ D) B C :=
  h.symm (h.right_trans_union_of_isNormal hnorm hCD (h.symm hDBC) (h.symm hABD))

/-- Unrestricted left transitivity (`C ⊆ D → Ind D B C → Ind A B D → Ind A B C`). -/
theorem IsAbstractIndependence.left_trans_of_isNormal (h : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {A B C D : Set U} (hCD : C ⊆ D) (hDBC : Ind D B C) (hABD : Ind A B D) :
    Ind A B C :=
  h.left_mono (h.left_trans_union_of_isNormal hnorm hCD hDBC hABD) subset_union_left

end DerivedCalculus

section SetModels

variable {U : Type*}

/-- Disjoint-intersection independence $A \mathrel{\downarrow}^{\mathrm{d}}_C B$ (`A ∩ B ⊆ C`). -/
def disjointIndependence (A B C : Set U) : Prop := A ∩ B ⊆ C

/-- Definitional equality for `disjointIndependence A B C`. -/
theorem disjointIndependence_def (A B C : Set U) : disjointIndependence A B C = (A ∩ B ⊆ C) := rfl

/-- Equivalence characterizing `disjointIndependence A B C` as `A ∩ B ⊆ C`. -/
@[simp, grind =] theorem disjointIndependence_iff {A B C : Set U} :
    disjointIndependence A B C ↔ A ∩ B ⊆ C := Iff.rfl

/-- Characterization of `disjointIndependence A B C` as `Disjoint (A \ C) (B \ C)`. -/
theorem disjointIndependence_iff_disjoint_sdiff {A B C : Set U} :
    disjointIndependence A B C ↔ Disjoint (A \ C) (B \ C) := by
  rw [disjointIndependence_iff, disjoint_left]
  exact ⟨fun h x hxA ⟨hxB, hxC⟩ ↦ hxC (h ⟨hxA.1, hxB⟩),
    fun h x ⟨hxA, hxB⟩ ↦ by_contra fun hxC ↦ h ⟨hxA, hxC⟩ ⟨hxB, hxC⟩⟩

/-- On every carrier `U`, `disjointIndependence` is an abstract independence relation. -/
theorem isAbstractIndependence_disjointIndependence :
    IsAbstractIndependence (disjointIndependence (U := U)) := by
  refine ⟨⟨fun _ _ ↦ inter_subset_right, fun _ C ↦ inter_subset_left.trans (empty_subset C)⟩,
    fun A _ _ _ hab hB ↦ (inter_subset_inter_right A hB).trans hab,
    fun _ _ _ _ hab hCD _ ↦ hab.trans hCD, fun _ _ _ _ _ _ hADC hABD _ hx ↦ hADC ⟨hx.1, hABD hx⟩,
    fun _ _ _ hab ↦ (inter_comm _ _).subset.trans hab, fun _ _ _ hfin x ⟨hxA, hxB⟩ ↦ ?_⟩
  simpa only [disjointIndependence_iff, inter_self, singleton_subset_iff] using
    hfin {x} (singleton_subset_iff.mpr hxA) (finite_singleton x)
      {x} (singleton_subset_iff.mpr hxB) (finite_singleton x)

/-- On every carrier `U`, `disjointIndependence` satisfies `IsNormal`. -/
theorem isNormal_disjointIndependence : IsNormal (disjointIndependence (U := U)) := by
  rintro _ _ _ hab _ ⟨hxA, hxB | hxC⟩; exacts [hab ⟨hxA, hxB⟩, hxC]

/-- Two-sided base-union absorption for `disjointIndependence`. -/
theorem disjointIndependence_iff_union_base {A B C : Set U} :
    disjointIndependence A B C ↔ disjointIndependence (A ∪ C) (B ∪ C) C := by
  simp only [disjointIndependence_iff]; grind

/-- On any nontrivial carrier `U`, `disjointIndependence` holds on distinct nonempty sets. -/
theorem exists_disjointIndependence_ne (U : Type*) [Nontrivial U] :
    ∃ A B C : Set U, A ≠ B ∧ disjointIndependence A B C :=
  let ⟨x, y, hxy⟩ := exists_pair_ne U
  ⟨{x}, {y}, ∅, fun h ↦ hxy (singleton_eq_singleton_iff.mp h), by simp [hxy]⟩

/-- On any nontrivial carrier `U`, `disjointIndependence` is non-tautological. -/
theorem exists_not_disjointIndependence (U : Type*) [Nontrivial U] :
    ∃ A B C : Set U, ¬ disjointIndependence A B C :=
  let ⟨x, y, hxy⟩ := exists_pair_ne U
  ⟨{x}, {x}, {y}, by simpa [disjointIndependence_iff] using hxy⟩

/-- Unnormal disjunctive independence (`A ⊆ C ∨ B ⊆ C ∨ A ∩ B = ∅`). -/
def unnormalIndependence (A B C : Set U) : Prop := A ⊆ C ∨ B ⊆ C ∨ A ∩ B = ∅

/-- Definitional equality for `unnormalIndependence A B C`. -/
theorem unnormalIndependence_def (A B C : Set U) :
    unnormalIndependence A B C = (A ⊆ C ∨ B ⊆ C ∨ A ∩ B = ∅) := rfl

/-- Equivalence characterizing `unnormalIndependence A B C` as `A ⊆ C ∨ B ⊆ C ∨ A ∩ B = ∅`. -/
@[simp, grind =] theorem unnormalIndependence_iff {A B C : Set U} :
    unnormalIndependence A B C ↔ A ⊆ C ∨ B ⊆ C ∨ A ∩ B = ∅ := Iff.rfl

/-- Characterization of `unnormalIndependence` using `Disjoint A B`. -/
theorem unnormalIndependence_iff_disjoint {A B C : Set U} :
    unnormalIndependence A B C ↔ A ⊆ C ∨ B ⊆ C ∨ Disjoint A B := by
  rw [unnormalIndependence_iff, disjoint_iff_inter_eq_empty]

/-- On every carrier `U`, `unnormalIndependence` satisfies `IsAbstractIndependence`. -/
theorem isAbstractIndependence_unnormalIndependence :
    IsAbstractIndependence (unnormalIndependence (U := U)) := by
  refine ⟨⟨fun _ _ ↦ Or.inr (Or.inl Subset.rfl), fun _ C ↦ Or.inl (empty_subset C)⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro _ _ _ _ h hB; rw [unnormalIndependence_iff_disjoint] at h ⊢
    exact h.imp id (Or.imp (fun hBC ↦ hB.trans hBC) fun hdisj ↦ hdisj.mono_right hB)
  · intro _ _ _ _ h hCD _
    exact h.imp (fun hAC ↦ hAC.trans hCD) (Or.imp_left fun hBC ↦ hBC.trans hCD)
  · intro _ _ _ _ _ _ h1 h2; rw [unnormalIndependence_iff_disjoint] at h1 h2 ⊢
    rcases h1 with hAC | hDC | hdisjAD <;> rcases h2 with hAD | hBD | hdisjAB
    exacts [Or.inl hAC, Or.inl hAC, Or.inl hAC, Or.inl (hAD.trans hDC),
      Or.inr (Or.inl (hBD.trans hDC)), Or.inr (Or.inr hdisjAB),
      Or.inl fun x hx ↦ (disjoint_left.mp hdisjAD hx (hAD hx)).elim,
      Or.inr (Or.inr (hdisjAD.mono_right hBD)), Or.inr (Or.inr hdisjAB)]
  · rintro _ _ _ (hAC | hBC | hdisj)
    exacts [Or.inr (Or.inl hAC), Or.inl hBC, Or.inr (Or.inr (inter_comm _ _ ▸ hdisj))]
  · intro A B C hfin
    by_contra hnot
    rw [unnormalIndependence_iff_disjoint, not_or, not_or, not_subset, not_subset,
      not_disjoint_iff] at hnot
    rcases hnot with ⟨⟨a, haA, haC⟩, ⟨b, hbB, hbC⟩, ⟨x, hxA, hxB⟩⟩
    have hA₀ : ({a, x} : Set U) ⊆ A := insert_subset haA (singleton_subset_iff.mpr hxA)
    have hB₀ : ({b, x} : Set U) ⊆ B := insert_subset hbB (singleton_subset_iff.mpr hxB)
    rcases unnormalIndependence_iff_disjoint.mp (hfin {a, x} hA₀ ((finite_singleton x).insert a)
      {b, x} hB₀ ((finite_singleton x).insert b)) with hAC | hBC | hdisj
    · exact haC (hAC (mem_insert a {x}))
    · exact hbC (hBC (mem_insert b {x}))
    · exact disjoint_left.mp hdisj (mem_insert_of_mem a (mem_singleton x))
        (mem_insert_of_mem b (mem_singleton x))

private lemma unnormalIndependence_fin3_zero_one_two :
    unnormalIndependence ({0} : Set (Fin 3)) {1} {2} :=
  unnormalIndependence_iff_disjoint.mpr (Or.inr (Or.inr (disjoint_singleton.mpr (by decide))))

private lemma not_unnormalIndependence_fin3_union :
    ¬ unnormalIndependence (({0} : Set (Fin 3)) ∪ {2}) ({1} ∪ {2}) {2} := by
  rw [unnormalIndependence_iff_disjoint, not_or, not_or, not_subset, not_subset, not_disjoint_iff]
  exact ⟨⟨0, Or.inl (mem_singleton 0), by decide⟩, ⟨1, Or.inl (mem_singleton 1), by decide⟩,
    ⟨2, Or.inr (mem_singleton 2), Or.inr (mem_singleton 2)⟩⟩

/-- On `Fin 3`, `unnormalIndependence` fails `IsNormal`. -/
theorem not_isNormal_unnormalIndependence_fin3 : ¬ IsNormal (unnormalIndependence (U := Fin 3)) :=
  fun hnorm ↦ not_unnormalIndependence_fin3_union
    (isAbstractIndependence_unnormalIndependence.union_base hnorm
      unnormalIndependence_fin3_zero_one_two)

/-- `IsAbstractIndependence` alone does not imply two-sided base-union absorption on `Fin 3`. -/
theorem exists_not_ind_iff_union_base_unnormalIndependence :
    ∃ (Ind : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) → Prop) (A B C : Set (Fin 3)),
      IsAbstractIndependence Ind ∧ Ind A B C ∧ ¬ Ind (A ∪ C) (B ∪ C) C :=
  ⟨unnormalIndependence, {0}, {1}, {2}, isAbstractIndependence_unnormalIndependence,
    unnormalIndependence_fin3_zero_one_two, not_unnormalIndependence_fin3_union⟩

/-- Positive and negative `[Nontrivial U]` witnesses for `IsAbstractIndependence` and `IsNormal`. -/
theorem exists_isAbstractIndependence_and_not (U : Type*) [Nontrivial U] :
    (∃ Ind : Set U → Set U → Set U → Prop, IsAbstractIndependence Ind ∧ IsNormal Ind) ∧
      ∃ Ind : Set U → Set U → Set U → Prop, ¬ IsAbstractIndependence Ind ∧ ¬ IsNormal Ind :=
  let ⟨x, _, _⟩ := exists_pair_ne U
  ⟨⟨disjointIndependence, isAbstractIndependence_disjointIndependence,
    isNormal_disjointIndependence⟩, ⟨fun _ B _ ↦ B = ∅,
    fun h ↦ singleton_ne_empty x (h.base_refl_right ∅ {x}),
    fun hnorm ↦ singleton_ne_empty x (by simpa only [empty_union] using @hnorm ∅ ∅ {x} rfl)⟩⟩

end SetModels

/-! ### 3. Weak Orthogonality, Pre-Weight, Finite Weight, and Regular Loci -/

section WeightAndRegularDefs

variable {U : Type*}

/-- Weak orthogonality $p \perp^w_B q$ (`Ind {a} {b} B` for `a ∈ p`, `b ∈ q`, with `Ind X Y C`
denoting $X \mathrel{\downarrow}_C Y$). -/
def AreWeaklyOrthogonal (Ind : Set U → Set U → Set U → Prop) (B p q : Set U) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, Ind {a} {b} B

/-- Pre-weight `≥ n` of `A` over `B` (`Ind X Y C` denoting $X \mathrel{\downarrow}_C Y$). -/
def HasPreWeightGe (Ind : Set U → Set U → Set U → Prop) (B A : Set U) (n : ℕ) : Prop :=
  ∃ D : Fin n → Set U, (∀ i : Fin n, Ind (D i) (⋃ j ≠ i, D j) B) ∧ ∀ i : Fin n, ¬ Ind A (D i) B

/-- Weight `≤ n` of `A` over `B`: negation of `HasPreWeightGe Ind B A (n + 1)`. -/
def HasWeightLe (Ind : Set U → Set U → Set U → Prop) (B A : Set U) (n : ℕ) : Prop :=
  ¬ HasPreWeightGe Ind B A (n + 1)

/-- Exact finite weight `n` of `A` over `B`: `HasPreWeightGe` and `HasWeightLe`. -/
def HasWeight (Ind : Set U → Set U → Set U → Prop) (B A : Set U) (n : ℕ) : Prop :=
  HasPreWeightGe Ind B A n ∧ HasWeightLe Ind B A n

/-- Non-algebraic locus `p` over `B` (`p.Nonempty` and `¬ Ind {x} {x} B` for `x ∈ p`). -/
def IsNonAlgebraicLocus (Ind : Set U → Set U → Set U → Prop) (B p : Set U) : Prop :=
  p.Nonempty ∧ ∀ x ∈ p, ¬ Ind {x} {x} B

/-- Forking closure `{x ∈ p | ¬ Ind {x} C B}` of `C` inside `p` over `B`. -/
def forkingClosure (Ind : Set U → Set U → Set U → Prop) (B p C : Set U) : Set U :=
  {x ∈ p | ¬ Ind {x} C B}

/-- Regular locus `p` over `B`: non-algebraic and orthogonal to forking realizations in `p`. -/
def IsRegularLocus (Ind : Set U → Set U → Set U → Prop) (B p : Set U) : Prop :=
  IsNonAlgebraicLocus Ind B p ∧
    ∀ C : Set U, ∀ a ∈ p, ∀ b ∈ p, ¬ Ind {a} C B → Ind {b} C B → Ind {b} {a} (B ∪ C)

/-- Base-regular locus `p` over `B`: non-algebraic and base-orthogonal to forking realizations. -/
def IsBaseRegularLocus (Ind : Set U → Set U → Set U → Prop) (B p : Set U) : Prop :=
  IsNonAlgebraicLocus Ind B p ∧
    ∀ C D : Set U, ∀ a ∈ p, ¬ Ind {a} C B → Ind D C B → Ind D {a} (B ∪ C)

/-- Definitional equality for `AreWeaklyOrthogonal Ind B p q`. -/
theorem areWeaklyOrthogonal_def (Ind : Set U → Set U → Set U → Prop) (B p q : Set U) :
    AreWeaklyOrthogonal Ind B p q = (∀ a ∈ p, ∀ b ∈ q, Ind {a} {b} B) := rfl

/-- Definitional equality for `HasPreWeightGe Ind B A n`. -/
theorem hasPreWeightGe_def (Ind : Set U → Set U → Set U → Prop) (B A : Set U) (n : ℕ) :
    HasPreWeightGe Ind B A n =
      (∃ D : Fin n → Set U, (∀ i, Ind (D i) (⋃ j ≠ i, D j) B) ∧ ∀ i, ¬ Ind A (D i) B) := rfl

/-- Definitional equality for `HasWeightLe Ind B A n`. -/
theorem hasWeightLe_def (Ind : Set U → Set U → Set U → Prop) (B A : Set U) (n : ℕ) :
    HasWeightLe Ind B A n = ¬ HasPreWeightGe Ind B A (n + 1) := rfl

/-- Definitional equality for `HasWeight Ind B A n`. -/
theorem hasWeight_def (Ind : Set U → Set U → Set U → Prop) (B A : Set U) (n : ℕ) :
    HasWeight Ind B A n = (HasPreWeightGe Ind B A n ∧ HasWeightLe Ind B A n) := rfl

/-- Definitional equality for `IsNonAlgebraicLocus Ind B p`. -/
theorem isNonAlgebraicLocus_def (Ind : Set U → Set U → Set U → Prop) (B p : Set U) :
    IsNonAlgebraicLocus Ind B p = (p.Nonempty ∧ ∀ x ∈ p, ¬ Ind {x} {x} B) := rfl

/-- Definitional equality for `forkingClosure Ind B p C`. -/
theorem forkingClosure_def (Ind : Set U → Set U → Set U → Prop) (B p C : Set U) :
    forkingClosure Ind B p C = {x ∈ p | ¬ Ind {x} C B} := rfl

/-- Definitional equality for `IsRegularLocus Ind B p`. -/
theorem isRegularLocus_def (Ind : Set U → Set U → Set U → Prop) (B p : Set U) :
    IsRegularLocus Ind B p = (IsNonAlgebraicLocus Ind B p ∧
      ∀ C, ∀ a ∈ p, ∀ b ∈ p, ¬ Ind {a} C B → Ind {b} C B → Ind {b} {a} (B ∪ C)) := rfl

/-- Definitional equality for `IsBaseRegularLocus Ind B p`. -/
theorem isBaseRegularLocus_def (Ind : Set U → Set U → Set U → Prop) (B p : Set U) :
    IsBaseRegularLocus Ind B p = (IsNonAlgebraicLocus Ind B p ∧
      ∀ C D, ∀ a ∈ p, ¬ Ind {a} C B → Ind D C B → Ind D {a} (B ∪ C)) := rfl

/-- The empty locus is vacuously weakly orthogonal on the left to every locus `q`. -/
theorem areWeaklyOrthogonal_empty_left (Ind : Set U → Set U → Set U → Prop) (B q : Set U) :
    AreWeaklyOrthogonal Ind B ∅ q := by rintro _ ⟨⟩

/-- Every locus `p` is vacuously weakly orthogonal on the right to the empty locus. -/
theorem areWeaklyOrthogonal_empty_right (Ind : Set U → Set U → Set U → Prop) (B p : Set U) :
    AreWeaklyOrthogonal Ind B p ∅ := by rintro _ _ _ ⟨⟩

/-- Every subset `A : Set U` has pre-weight at least `0` over `B`. -/
theorem hasPreWeightGe_zero (Ind : Set U → Set U → Set U → Prop) (B A : Set U) :
    HasPreWeightGe Ind B A 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- The empty set is never a non-algebraic locus over `B`. -/
theorem not_isNonAlgebraicLocus_empty (Ind : Set U → Set U → Set U → Prop) (B : Set U) :
    ¬ IsNonAlgebraicLocus Ind B ∅ := fun h ↦ not_nonempty_empty h.1

/-- The forking closure `forkingClosure Ind B p C` is always a subset of `p`. -/
theorem forkingClosure_subset (Ind : Set U → Set U → Set U → Prop) (B p C : Set U) :
    forkingClosure Ind B p C ⊆ p := fun _ hx ↦ hx.1

/-- The forking closure inside the empty locus is empty. -/
theorem forkingClosure_empty (Ind : Set U → Set U → Set U → Prop) (B C : Set U) :
    forkingClosure Ind B ∅ C = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.1

/-- The empty set is never a regular locus over `B`. -/
theorem not_isRegularLocus_empty (Ind : Set U → Set U → Set U → Prop) (B : Set U) :
    ¬ IsRegularLocus Ind B ∅ := fun h ↦ not_nonempty_empty h.1.1

/-- The empty set is never a base-regular locus over `B`. -/
theorem not_isBaseRegularLocus_empty (Ind : Set U → Set U → Set U → Prop) (B : Set U) :
    ¬ IsBaseRegularLocus Ind B ∅ := fun h ↦ not_nonempty_empty h.1.1

variable {Ind : Set U → Set U → Set U → Prop}

/-- Equivalence unfolding `AreWeaklyOrthogonal Ind B p q` into pointwise singleton independence. -/
@[grind =] theorem areWeaklyOrthogonal_iff {B p q : Set U} :
    AreWeaklyOrthogonal Ind B p q ↔ ∀ a ∈ p, ∀ b ∈ q, Ind {a} {b} B := Iff.rfl

/-- Equivalence unfolding `HasPreWeightGe Ind B A n` into an `n`-indexed witness family. -/
@[grind =] theorem hasPreWeightGe_iff {B A : Set U} {n : ℕ} :
    HasPreWeightGe Ind B A n ↔
      ∃ D : Fin n → Set U, (∀ i, Ind (D i) (⋃ j ≠ i, D j) B) ∧ ∀ i, ¬ Ind A (D i) B := Iff.rfl

/-- Equivalence unfolding `HasWeightLe Ind B A n` as `¬ HasPreWeightGe Ind B A (n + 1)`. -/
@[simp, grind =] theorem hasWeightLe_iff {B A : Set U} {n : ℕ} :
    HasWeightLe Ind B A n ↔ ¬ HasPreWeightGe Ind B A (n + 1) := Iff.rfl

/-- Equivalence unfolding `HasWeight Ind B A n` into lower and upper weight bounds. -/
@[simp, grind =] theorem hasWeight_iff {B A : Set U} {n : ℕ} :
    HasWeight Ind B A n ↔ HasPreWeightGe Ind B A n ∧ HasWeightLe Ind B A n := Iff.rfl

/-- Equivalence unfolding `IsNonAlgebraicLocus Ind B p` into nonemptiness and self-forking. -/
@[grind =] theorem isNonAlgebraicLocus_iff {B p : Set U} :
    IsNonAlgebraicLocus Ind B p ↔ p.Nonempty ∧ ∀ x ∈ p, ¬ Ind {x} {x} B := Iff.rfl

/-- Membership criterion for `forkingClosure Ind B p C`: `x ∈ p ∧ ¬ Ind {x} C B`. -/
@[simp, grind =] theorem mem_forkingClosure_iff {B p C : Set U} {x : U} :
    x ∈ forkingClosure Ind B p C ↔ x ∈ p ∧ ¬ Ind {x} C B := Iff.rfl

/-- Equivalence unfolding `IsRegularLocus Ind B p` into non-algebraicity and regularity. -/
@[grind =] theorem isRegularLocus_iff {B p : Set U} :
    IsRegularLocus Ind B p ↔ IsNonAlgebraicLocus Ind B p ∧
      ∀ C, ∀ a ∈ p, ∀ b ∈ p, ¬ Ind {a} C B → Ind {b} C B → Ind {b} {a} (B ∪ C) := Iff.rfl

/-- Equivalence unfolding `IsBaseRegularLocus Ind B p` into its defining conditions. -/
@[grind =] theorem isBaseRegularLocus_iff {B p : Set U} :
    IsBaseRegularLocus Ind B p ↔ IsNonAlgebraicLocus Ind B p ∧
      ∀ C D, ∀ a ∈ p, ¬ Ind {a} C B → Ind D C B → Ind D {a} (B ∪ C) := Iff.rfl

/-- Two-sided subset monotonicity of weak orthogonality. -/
theorem AreWeaklyOrthogonal.mono {B p p' q q' : Set U} (h : AreWeaklyOrthogonal Ind B p q)
    (hp : p' ⊆ p) (hq : q' ⊆ q) : AreWeaklyOrthogonal Ind B p' q' :=
  fun a ha b hb ↦ h a (hp ha) b (hq hb)

/-- Left union law for weak orthogonality: `(p₁ ∪ p₂) ⊥^w_B q` iff `p₁ ⊥^w_B q` and `p₂ ⊥^w_B q`. -/
theorem areWeaklyOrthogonal_union_left_iff {B p₁ p₂ q : Set U} :
    AreWeaklyOrthogonal Ind B (p₁ ∪ p₂) q ↔
      AreWeaklyOrthogonal Ind B p₁ q ∧ AreWeaklyOrthogonal Ind B p₂ q :=
  ⟨fun h ↦ ⟨h.mono subset_union_left Subset.rfl, h.mono subset_union_right Subset.rfl⟩,
    fun ⟨h₁, h₂⟩ a ha b hb ↦ ha.elim (fun ha₁ ↦ h₁ a ha₁ b hb) fun ha₂ ↦ h₂ a ha₂ b hb⟩

/-- Right union law: `p ⊥^w_B (q₁ ∪ q₂)` iff `p ⊥^w_B q₁` and `p ⊥^w_B q₂`. -/
theorem areWeaklyOrthogonal_union_right_iff {B p q₁ q₂ : Set U} :
    AreWeaklyOrthogonal Ind B p (q₁ ∪ q₂) ↔
      AreWeaklyOrthogonal Ind B p q₁ ∧ AreWeaklyOrthogonal Ind B p q₂ :=
  ⟨fun h ↦ ⟨h.mono Subset.rfl subset_union_left, h.mono Subset.rfl subset_union_right⟩,
    fun ⟨h₁, h₂⟩ a ha b hb ↦ hb.elim (fun hb₁ ↦ h₁ a ha b hb₁) fun hb₂ ↦ h₂ a ha b hb₂⟩

/-- Singleton specialization of weak orthogonality: `{a} ⊥^w_B {b}` iff `Ind {a} {b} B`. -/
theorem areWeaklyOrthogonal_singleton_iff {B : Set U} {a b : U} :
    AreWeaklyOrthogonal Ind B {a} {b} ↔ Ind {a} {b} B := by
  simp only [areWeaklyOrthogonal_iff, mem_singleton_iff, forall_eq]

/-- Symmetry of weak orthogonality under `IsSymmetric Ind`. -/
theorem AreWeaklyOrthogonal.symm {B p q : Set U} (hsym : IsSymmetric Ind)
    (h : AreWeaklyOrthogonal Ind B p q) : AreWeaklyOrthogonal Ind B q p :=
  fun b hb a ha ↦ hsym (h a ha b hb)

/-- Symmetry equivalence of weak orthogonality under `IsSymmetric Ind`. -/
theorem areWeaklyOrthogonal_comm {B p q : Set U} (hsym : IsSymmetric Ind) :
    AreWeaklyOrthogonal Ind B p q ↔ AreWeaklyOrthogonal Ind B q p :=
  ⟨fun h ↦ h.symm hsym, fun h ↦ h.symm hsym⟩

/-- Left base containment implies weak orthogonality under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.areWeaklyOrthogonal_of_subset_base_left {B p q : Set U}
    (hInd : IsAbstractIndependence Ind) (hp : p ⊆ B) : AreWeaklyOrthogonal Ind B p q :=
  fun _ ha _ _ ↦ hInd.of_subset_base_left (singleton_subset_iff.mpr (hp ha))

/-- Right base containment implies weak orthogonality under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.areWeaklyOrthogonal_of_subset_base_right {B p q : Set U}
    (hInd : IsAbstractIndependence Ind) (hq : q ⊆ B) : AreWeaklyOrthogonal Ind B p q :=
  fun _ _ _ hb ↦ hInd.of_subset_base_right (singleton_subset_iff.mpr (hq hb))

/-- Extracts the pre-weight lower bound `HasPreWeightGe Ind B A n` from `HasWeight Ind B A n`. -/
theorem HasWeight.hasPreWeightGe {B A : Set U} {n : ℕ} (h : HasWeight Ind B A n) :
    HasPreWeightGe Ind B A n := h.1

/-- Extracts the weight upper bound `HasWeightLe Ind B A n` from `HasWeight Ind B A n`. -/
theorem HasWeight.hasWeightLe {B A : Set U} {n : ℕ} (h : HasWeight Ind B A n) :
    HasWeightLe Ind B A n := h.2

/-- Single-set characterization of pre-weight at least `1` over `B`. -/
theorem hasPreWeightGe_one_iff {B A : Set U} :
    HasPreWeightGe Ind B A 1 ↔ ∃ D₀ : Set U, Ind D₀ ∅ B ∧ ¬ Ind A D₀ B :=
  ⟨fun ⟨D, hD, hd⟩ ↦ ⟨D 0, by simpa [Fin.eq_zero] using hD 0, hd 0⟩,
    fun ⟨D₀, hD₀, hd₀⟩ ↦ ⟨fun _ ↦ D₀, fun _ ↦ by simpa [Fin.eq_zero] using hD₀, fun _ ↦ hd₀⟩⟩

/-- Characterization of weight at most `0` over `B`. -/
theorem hasWeightLe_zero_iff {B A : Set U} :
    HasWeightLe Ind B A 0 ↔ ∀ D₀ : Set U, Ind D₀ ∅ B → Ind A D₀ B := by
  rw [hasWeightLe_iff, Nat.zero_add, hasPreWeightGe_one_iff]; push Not; rfl

/-- Exact weight `0` over `B` is equivalent to weight at most `0` over `B`. -/
theorem hasWeight_zero_iff {B A : Set U} : HasWeight Ind B A 0 ↔ HasWeightLe Ind B A 0 :=
  ⟨HasWeight.hasWeightLe, fun h ↦ ⟨hasPreWeightGe_zero Ind B A, h⟩⟩

/-- Characterization of exact weight `1` over `B`. -/
theorem hasWeight_one_iff {B A : Set U} : HasWeight Ind B A 1 ↔
    (∃ D₀ : Set U, Ind D₀ ∅ B ∧ ¬ Ind A D₀ B) ∧ ¬ HasPreWeightGe Ind B A 2 := by
  rw [hasWeight_iff, hasPreWeightGe_one_iff, hasWeightLe_iff]

/-- Under `IsAbstractIndependence Ind`, any subset `A ⊆ B` has weight at most `0` over `B`. -/
theorem IsAbstractIndependence.hasWeightLe_zero_of_subset_base {B A : Set U}
    (hInd : IsAbstractIndependence Ind) (hAB : A ⊆ B) : HasWeightLe Ind B A 0 :=
  hasWeightLe_zero_iff.mpr fun _ _ ↦ hInd.of_subset_base_left hAB

/-- Under `IsAbstractIndependence Ind`, any subset `A ⊆ B` has exact weight `0` over `B`. -/
theorem IsAbstractIndependence.hasWeight_zero_of_subset_base {B A : Set U}
    (hInd : IsAbstractIndependence Ind) (hAB : A ⊆ B) : HasWeight Ind B A 0 :=
  hasWeight_zero_iff.mpr (hInd.hasWeightLe_zero_of_subset_base hAB)

/-- Under `IsAbstractIndependence Ind`, if `¬ Ind {x} {x} B`, then `{x}` has pre-weight `≥ 1`. -/
theorem hasPreWeightGe_one_singleton_of_not_ind {B : Set U} {x : U}
    (hInd : IsAbstractIndependence Ind) (hx : ¬ Ind {x} {x} B) : HasPreWeightGe Ind B {x} 1 :=
  hasPreWeightGe_one_iff.mpr ⟨{x}, hInd.empty_right {x} B, hx⟩

/-- Extracts `p.Nonempty` from `IsNonAlgebraicLocus Ind B p`. -/
theorem IsNonAlgebraicLocus.nonempty {B p : Set U} (hp : IsNonAlgebraicLocus Ind B p) :
    p.Nonempty := hp.1

/-- Every realization `x ∈ p` of a non-algebraic locus over `B` satisfies `¬ Ind {x} {x} B`. -/
theorem IsNonAlgebraicLocus.not_ind_singleton_self {B p : Set U}
    (hp : IsNonAlgebraicLocus Ind B p) {x : U} (hx : x ∈ p) : ¬ Ind {x} {x} B := hp.2 x hx

/-- Under `IsAbstractIndependence Ind`, any non-algebraic locus over `B` is disjoint from `B`. -/
theorem IsNonAlgebraicLocus.disjoint_base (hind : IsAbstractIndependence Ind) {B p : Set U}
    (hp : IsNonAlgebraicLocus Ind B p) : Disjoint p B :=
  disjoint_left.mpr fun _ hxp hxB ↦
    hp.not_ind_singleton_self hxp (hind.of_subset_base_right (singleton_subset_iff.mpr hxB))

/-- Under `IsAbstractIndependence Ind`, elements of a non-algebraic locus over `B` avoid `B`. -/
theorem IsNonAlgebraicLocus.notMem_base (hind : IsAbstractIndependence Ind) {B p : Set U}
    (hp : IsNonAlgebraicLocus Ind B p) {x : U} (hx : x ∈ p) : x ∉ B :=
  disjoint_left.mp (hp.disjoint_base hind) hx

/-- For `x ∈ p`, `x ∉ forkingClosure Ind B p C` is equivalent to `Ind {x} C B`. -/
theorem notMem_forkingClosure_iff {B p C : Set U} {x : U} (hx : x ∈ p) :
    x ∉ forkingClosure Ind B p C ↔ Ind {x} C B := by simp [hx]

/-- Weak orthogonality `p ⊥^w_B q` holds iff `forkingClosure Ind B p {b} = ∅` for all `b ∈ q`. -/
theorem areWeaklyOrthogonal_iff_forkingClosure_singleton_eq_empty {B p q : Set U} :
    AreWeaklyOrthogonal Ind B p q ↔ ∀ b ∈ q, forkingClosure Ind B p {b} = ∅ := by
  simp only [areWeaklyOrthogonal_iff, eq_empty_iff_forall_notMem, mem_forkingClosure_iff, not_and,
    Classical.not_not]; exact forall₂_comm

/-- Extracts `IsNonAlgebraicLocus Ind B p` from `IsRegularLocus Ind B p`. -/
theorem IsRegularLocus.isNonAlgebraicLocus {B p : Set U} (hp : IsRegularLocus Ind B p) :
    IsNonAlgebraicLocus Ind B p := hp.1

/-- Regularity implication: `¬ Ind {a} C B` and `Ind {b} C B` yield `Ind {b} {a} (B ∪ C)`. -/
theorem IsRegularLocus.ind_of_not_ind {B p C : Set U} (hp : IsRegularLocus Ind B p) {a b : U}
    (ha : a ∈ p) (hb : b ∈ p) (hna : ¬ Ind {a} C B) (hbc : Ind {b} C B) : Ind {b} {a} (B ∪ C) :=
  hp.2 C a ha b hb hna hbc

/-- Extracts `IsNonAlgebraicLocus Ind B p` from `IsBaseRegularLocus Ind B p`. -/
theorem IsBaseRegularLocus.isNonAlgebraicLocus {B p : Set U} (hp : IsBaseRegularLocus Ind B p) :
    IsNonAlgebraicLocus Ind B p := hp.1

/-- Base-regularity implication: `¬ Ind {a} C B` and `Ind D C B` yield `Ind D {a} (B ∪ C)`. -/
theorem IsBaseRegularLocus.ind_of_not_ind {B p C D : Set U} (hp : IsBaseRegularLocus Ind B p)
    {a : U} (ha : a ∈ p) (hna : ¬ Ind {a} C B) (hDC : Ind D C B) : Ind D {a} (B ∪ C) :=
  hp.2 C D a ha hna hDC

end WeightAndRegularDefs

/-! ### 4. Uniqueness of Weight, Regular-Type Pregeometries, and Weight One -/

section WeightUniquenessAndPregeometries

variable {U : Type*} {Ind : Set U → Set U → Set U → Prop}

/-- Downward index monotonicity of `HasPreWeightGe` under `IsRightMonotone Ind`. -/
theorem HasPreWeightGe.mono {B A : Set U} {m n : ℕ} (hmono : IsRightMonotone Ind) (hle : m ≤ n)
    : HasPreWeightGe Ind B A n → HasPreWeightGe Ind B A m := fun ⟨D, hD, hdep⟩ ↦
  ⟨fun i ↦ D (Fin.castLE hle i), fun i ↦ hmono (hD (Fin.castLE hle i)) (iUnion₂_subset fun j hj _
    hz ↦ mem_iUnion₂.mpr ⟨Fin.castLE hle j, fun heq ↦ hj ((Fin.castLEEmb hle).injective heq), hz⟩),
    fun i ↦ hdep (Fin.castLE hle i)⟩

/-- Upward index monotonicity of `HasWeightLe` under `IsRightMonotone Ind`. -/
theorem HasWeightLe.mono {B A : Set U} {m n : ℕ} (hmono : IsRightMonotone Ind) (hle : m ≤ n)
    (h : HasWeightLe Ind B A m) : HasWeightLe Ind B A n :=
  fun hn ↦ h (hn.mono hmono (Nat.add_le_add_right hle 1))

/-- Under `IsRightMonotone Ind`, weight `≤ m` excludes pre-weight `≥ n` whenever `m < n`. -/
theorem HasWeightLe.not_hasPreWeightGe_of_lt {B A : Set U} {m n : ℕ} (hmono : IsRightMonotone Ind)
    (h : HasWeightLe Ind B A m) (hlt : m < n) : ¬ HasPreWeightGe Ind B A n :=
  fun hn ↦ h (hn.mono hmono hlt)

/-- Subset monotonicity of `HasPreWeightGe` under `IsAbstractIndependence Ind`. -/
theorem HasPreWeightGe.mono_set {B A₁ A₂ : Set U} {n : ℕ} (hInd : IsAbstractIndependence Ind)
    (hA : A₁ ⊆ A₂) : HasPreWeightGe Ind B A₁ n → HasPreWeightGe Ind B A₂ n :=
  fun ⟨D, hD, hdep⟩ ↦ ⟨D, hD, fun i h₂ ↦ hdep i (hInd.left_mono h₂ hA)⟩

/-- Subset antitonicity of `HasWeightLe` under `IsAbstractIndependence Ind`. -/
theorem HasWeightLe.anti_set {B A₁ A₂ : Set U} {n : ℕ} (hInd : IsAbstractIndependence Ind)
    (hA : A₁ ⊆ A₂) (h : HasWeightLe Ind B A₂ n) : HasWeightLe Ind B A₁ n :=
  fun h₁ ↦ h (h₁.mono_set hInd hA)

/-- Every subset with `HasWeightLe Ind B A n` admits an exact weight `m ≤ n` over `B`. -/
theorem HasWeightLe.exists_hasWeight {B A : Set U} {n : ℕ} (h : HasWeightLe Ind B A n) :
    ∃ m ≤ n, HasWeight Ind B A m := by
  induction n with
  | zero => exact ⟨0, le_rfl, hasPreWeightGe_zero Ind B A, h⟩
  | succ n ih =>
    by_cases hs : HasPreWeightGe Ind B A (n + 1)
    exacts [⟨n + 1, le_rfl, hs, h⟩, let ⟨m, hm, hwt⟩ := ih hs; ⟨m, Nat.le_succ_of_le hm, hwt⟩]

/-- Under `IsRightMonotone Ind`, exact weight `n` dominates any pre-weight lower bound `m`. -/
theorem HasWeight.le_of_hasPreWeightGe {B A : Set U} {m n : ℕ} (hmono : IsRightMonotone Ind)
    (hn : HasWeight Ind B A n) (hm : HasPreWeightGe Ind B A m) : m ≤ n := by
  by_contra! hlt; exact hn.hasWeightLe.not_hasPreWeightGe_of_lt hmono hlt hm

/-- Under `IsRightMonotone Ind`, exact weight `n` is bounded above by any weight bound `m`. -/
theorem HasWeight.le_of_hasWeightLe {B A : Set U} {m n : ℕ} (hmono : IsRightMonotone Ind)
    (hn : HasWeight Ind B A n) (hm : HasWeightLe Ind B A m) : n ≤ m := by
  by_contra! hlt; exact hm.not_hasPreWeightGe_of_lt hmono hlt hn.hasPreWeightGe

/-- Uniqueness of exact finite weight under `IsRightMonotone Ind`. -/
theorem HasWeight.eq_of_hasWeight {B A : Set U} {m n : ℕ} (hmono : IsRightMonotone Ind)
    (hm : HasWeight Ind B A m) (hn : HasWeight Ind B A n) : m = n :=
  le_antisymm (hn.le_of_hasPreWeightGe hmono hm.hasPreWeightGe)
    (hm.le_of_hasPreWeightGe hmono hn.hasPreWeightGe)

/-- Uniqueness of exact finite weight under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.eq_of_hasWeight {B A : Set U} {m n : ℕ}
    (hInd : IsAbstractIndependence Ind) (hm : HasWeight Ind B A m) (hn : HasWeight Ind B A n) :
    m = n := hm.eq_of_hasWeight hInd.isRightMonotone hn

/-- Extensiveness of `forkingClosure` on subsets `S ⊆ p` of a non-algebraic locus. -/
theorem IsNonAlgebraicLocus.subset_forkingClosure (hmono : IsRightMonotone Ind) {B p S : Set U}
    (hp : IsNonAlgebraicLocus Ind B p) (hSp : S ⊆ p) : S ⊆ forkingClosure Ind B p S :=
  fun _ hxS ↦ ⟨hSp hxS, fun hxInd ↦
    hp.not_ind_singleton_self (hSp hxS) (hmono hxInd (singleton_subset_iff.mpr hxS))⟩

/-- Monotonicity of `forkingClosure` under `IsRightMonotone Ind`. -/
theorem forkingClosure_mono (hmono : IsRightMonotone Ind) {B p C₁ C₂ : Set U} (hC : C₁ ⊆ C₂) :
    forkingClosure Ind B p C₁ ⊆ forkingClosure Ind B p C₂ :=
  fun _ hx ↦ ⟨hx.1, fun h₂ ↦ hx.2 (hmono h₂ hC)⟩

/-- Finite character of `forkingClosure` under `IsAbstractIndependence Ind`. -/
theorem IsAbstractIndependence.forkingClosure_finitary (hind : IsAbstractIndependence Ind)
    {B p C : Set U} {x : U} (hx : x ∈ forkingClosure Ind B p C) :
    ∃ C₀ ⊆ C, C₀.Finite ∧ x ∈ forkingClosure Ind B p C₀ := by
  by_contra! hcontra
  exact hx.2 (hind.of_finite fun X₀ hX₀ _ C₀ hC₀ hC₀fin ↦
    hind.left_mono (by_contra fun hnot ↦ hcontra C₀ hC₀ hC₀fin ⟨hx.1, hnot⟩) hX₀)

/-- Under `IsAbstractIndependence Ind`, every `x ∈ p` in a regular locus has pre-weight `≥ 1`. -/
theorem IsRegularLocus.hasPreWeightGe_one_singleton (hind : IsAbstractIndependence Ind)
    {B p : Set U} (hp : IsRegularLocus Ind B p) {x : U} (hx : x ∈ p) : HasPreWeightGe Ind B {x} 1 :=
  hasPreWeightGe_one_singleton_of_not_ind hind (hp.isNonAlgebraicLocus.not_ind_singleton_self hx)

private lemma ind_union_of_finite_subset_forkingClosure (hind : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {B p C S : Set U} (hp : IsRegularLocus Ind B p) {x : U} (hx : x ∈ p)
    (hxC : Ind {x} C B) (hSfin : S.Finite) (hS : S ⊆ forkingClosure Ind B p C) :
    Ind {x} (C ∪ S) B := by
  revert hS
  refine Set.Finite.induction_on S hSfin (fun _ ↦ by simpa only [union_empty] using hxC) ?_
  intro a S _ _ ih hsub
  have ha : a ∈ forkingClosure Ind B p C := hsub (mem_insert a S)
  have hxCS : Ind {x} (C ∪ S) B := ih fun z hz ↦ hsub (mem_insert_of_mem a hz)
  have haCS : ¬ Ind {a} (C ∪ S) B := fun h ↦ ha.2 (hind.right_mono h subset_union_left)
  have hstep : Ind {x} {a} (B ∪ (C ∪ S)) := hp.ind_of_not_ind ha.1 hx haCS hxCS
  have hxB : Ind {x} (B ∪ (C ∪ S)) B :=
    hind.right_mono (hnorm hxCS) (by grind)
  exact hind.right_mono (hind.right_trans_union_of_isNormal hnorm subset_union_left hxB hstep)
    (by grind)

/-- Closure absorption for `forkingClosure` on a regular locus under `IsNormal`. -/
theorem IsRegularLocus.forkingClosure_union_self_le (hind : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {B p C : Set U} (hp : IsRegularLocus Ind B p) :
    forkingClosure Ind B p (C ∪ forkingClosure Ind B p C) ⊆ forkingClosure Ind B p C := by
  refine fun x hx ↦ ⟨hx.1, fun hxC ↦ hx.2 (hind.of_finite fun X₀ hX₀ _ D₀ hD₀ hD₀fin ↦ ?_)⟩
  have hxD : Ind {x} (C ∪ (D₀ ∩ forkingClosure Ind B p C)) B :=
    ind_union_of_finite_subset_forkingClosure hind hnorm hp hx.1 hxC
      (hD₀fin.subset inter_subset_left) inter_subset_right
  exact hind.mono hxD hX₀ fun z hz ↦ (hD₀ hz).elim Or.inl fun hzcl ↦ Or.inr ⟨hz, hzcl⟩

/-- Idempotence of `forkingClosure` on subsets `S ⊆ p` of a regular locus under `IsNormal`. -/
theorem IsRegularLocus.forkingClosure_idem (hind : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {B p S : Set U} (hp : IsRegularLocus Ind B p) (hSp : S ⊆ p) :
    forkingClosure Ind B p (forkingClosure Ind B p S) = forkingClosure Ind B p S :=
  Subset.antisymm ((forkingClosure_mono hind.isRightMonotone subset_union_right).trans
    (hp.forkingClosure_union_self_le hind hnorm)) (forkingClosure_mono hind.isRightMonotone
    (hp.isNonAlgebraicLocus.subset_forkingClosure hind.isRightMonotone hSp))

/-- Steinitz exchange for `forkingClosure` under `IsAbstractIndependence` and `IsNormal`. -/
theorem IsAbstractIndependence.forkingClosure_exchange (hind : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {B p C : Set U} {x y : U} (hy : y ∈ p)
    (hx_in : x ∈ forkingClosure Ind B p (C ∪ {y})) (hx_out : x ∉ forkingClosure Ind B p C) :
    y ∈ forkingClosure Ind B p (C ∪ {x}) := by
  refine ⟨hy, fun hyCx ↦ hx_in.2 ?_⟩
  have hxC : Ind {x} C B := (notMem_forkingClosure_iff hx_in.1).mp hx_out
  have hyBCx : Ind {y} (B ∪ C ∪ {x}) B := hind.right_mono (hnorm hyCx) (by grind)
  have hy_over_BC : Ind {y} (B ∪ C ∪ {x}) (B ∪ C) :=
    hind.base_mono hyBCx subset_union_left (by grind)
  have hx_over_BC : Ind {x} {y} (B ∪ C) := hind.symm (hind.right_mono hy_over_BC subset_union_right)
  have hxBC : Ind {x} (B ∪ C) B := hind.right_mono (hnorm hxC) (by grind)
  exact hind.right_mono
    (hind.right_trans_union_of_isNormal hnorm subset_union_left hxBC hx_over_BC) (by grind)

/-- Forking closure operator `S ↦ {x : p | ¬ Ind {(x : U)} (Subtype.val '' S) B}` induced directly
on a regular locus `p` by a normal abstract independence relation `Ind` over `B`. Unlike
`Matroid.toClosureOperator` (which extracts a closure operator from an ambient `Matroid`), this
constructs the pregeometry directly from `forkingClosure` and agrees with
`Matroid.toClosureOperator` applied to the induced finitary matroid `hp.forkingMatroid hind hnorm`
(see `IsRegularLocus.toClosureOperator_forkingMatroid`). -/
def IsRegularLocus.forkingClosureOperator {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) : ClosureOperator (Set p) :=
  ClosureOperator.mk'
    (fun S : Set p ↦ {x : p | ¬ Ind {(x : U)} (Subtype.val '' S) B})
    (fun _ _ hS _ hx h₂ ↦ hx (hind.right_mono h₂ (image_mono hS)))
    (fun S x hxS hxInd ↦ hp.isNonAlgebraicLocus.not_ind_singleton_self x.2
      (hind.right_mono hxInd (singleton_subset_iff.mpr (mem_image_of_mem Subtype.val hxS))))
    (fun S x hx ↦ by
      have hsub : Subtype.val '' {z : p | ¬ Ind {(z : U)} (Subtype.val '' S) B} ⊆
          Subtype.val '' S ∪ forkingClosure Ind B p (Subtype.val '' S) := by
        rintro _ ⟨z, hz, rfl⟩; exact Or.inr ⟨z.2, hz⟩
      exact (hp.forkingClosure_union_self_le hind hnorm
        ⟨x.2, fun h₂ ↦ hx (hind.right_mono h₂ hsub)⟩).2)

/-- Evaluation formula for `hp.forkingClosureOperator hind hnorm S`. -/
theorem IsRegularLocus.forkingClosureOperator_apply {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) (S : Set p) :
    hp.forkingClosureOperator hind hnorm S = {x : p | ¬ Ind {(x : U)} (Subtype.val '' S) B} := rfl

/-- Membership criterion for `hp.forkingClosureOperator hind hnorm S`. -/
@[simp, grind =] theorem IsRegularLocus.mem_forkingClosureOperator_iff {B p : Set U}
    {hp : IsRegularLocus Ind B p} {hind : IsAbstractIndependence Ind} {hnorm : IsNormal Ind}
    {S : Set p} {x : p} :
    x ∈ hp.forkingClosureOperator hind hnorm S ↔ ¬ Ind {(x : U)} (Subtype.val '' S) B := Iff.rfl

/-- Expresses `hp.forkingClosureOperator hind hnorm S` as the preimage of `forkingClosure` on
`p`. -/
theorem IsRegularLocus.forkingClosureOperator_eq_preimage_forkingClosure {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    (S : Set p) : hp.forkingClosureOperator hind hnorm S = Subtype.val ⁻¹'
      forkingClosure Ind B p (Subtype.val '' S) := by ext x; simp [x.2]

/-- The induced forking closure operator `hp.forkingClosureOperator hind hnorm` has finite
character. -/
theorem IsRegularLocus.isFinitary_forkingClosureOperator {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    (hp.forkingClosureOperator hind hnorm).IsFinitary := by
  rw [ClosureOperator.isFinitary_iff]
  intro S x hx
  obtain ⟨D₀, hD₀sub, hD₀fin, hxD₀⟩ :=
    hind.forkingClosure_finitary ⟨x.2, hp.mem_forkingClosureOperator_iff.mp hx⟩
  refine ⟨(Subtype.val : p → U) ⁻¹' D₀, ?_, hD₀fin.preimage Subtype.coe_injective.injOn, ?_⟩
  · intro z hz; obtain ⟨w, hwS, hweq⟩ := hD₀sub hz; rwa [Subtype.coe_inj.mp hweq] at hwS
  · have hEq : Subtype.val '' ((Subtype.val : p → U) ⁻¹' D₀) = D₀ := by
      ext u; refine ⟨fun ⟨z, hz, hzu⟩ ↦ hzu ▸ hz, fun hu ↦ ?_⟩
      obtain ⟨z, _, rfl⟩ := hD₀sub hu; exact ⟨z, hu, rfl⟩
    rw [hp.mem_forkingClosureOperator_iff, hEq]; exact hxD₀.2

/-- The induced forking closure operator `hp.forkingClosureOperator hind hnorm` satisfies Steinitz
exchange. -/
theorem IsRegularLocus.hasSteinitzExchange_forkingClosureOperator {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    (hp.forkingClosureOperator hind hnorm).HasSteinitzExchange := by
  rw [ClosureOperator.hasSteinitzExchange_iff]
  rintro S x y ⟨hxy, hxS⟩
  have h_in : (x : U) ∈ forkingClosure Ind B p (Subtype.val '' S ∪ {(y : U)}) :=
    ⟨x.2, by simpa only [mem_forkingClosureOperator_iff, image_union, image_singleton] using hxy⟩
  have h_out : (x : U) ∉ forkingClosure Ind B p (Subtype.val '' S) :=
    fun h ↦ hxS (hp.mem_forkingClosureOperator_iff.mpr h.2)
  simpa only [mem_forkingClosureOperator_iff, image_union, image_singleton] using
    (hind.forkingClosure_exchange hnorm y.2 h_in h_out).2

/-- **Regular-Locus Pregeometry Theorem**: `hp.forkingClosureOperator hind hnorm` is a
pregeometry. -/
theorem IsRegularLocus.isPregeometry_forkingClosureOperator {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    (hp.forkingClosureOperator hind hnorm).IsPregeometry :=
  ClosureOperator.isPregeometry_iff.mpr ⟨hp.isFinitary_forkingClosureOperator hind hnorm,
    hp.hasSteinitzExchange_forkingClosureOperator hind hnorm⟩

/-- Characterization of `(hp.forkingClosureOperator hind hnorm).IsIndependentOver` via `Ind`. -/
theorem IsRegularLocus.isIndependentOver_forkingClosureOperator_iff {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    {A₀ I : Set p} : (hp.forkingClosureOperator hind hnorm).IsIndependentOver A₀ I ↔
      ∀ x ∈ I, Ind {(x : U)} (Subtype.val '' (A₀ ∪ (I \ {x}))) B := by
  simp only [ClosureOperator.isIndependentOver_iff, mem_forkingClosureOperator_iff,
    Classical.not_not]

/-- Characterization of `(hp.forkingClosureOperator hind hnorm).IsBasisOver` via `Ind`. -/
theorem IsRegularLocus.isBasisOver_forkingClosureOperator_iff {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    {A₀ X I : Set p} : (hp.forkingClosureOperator hind hnorm).IsBasisOver A₀ X I ↔
      I ⊆ X ∧ (∀ x ∈ I, Ind {(x : U)} (Subtype.val '' (A₀ ∪ (I \ {x}))) B) ∧
        ∀ x ∈ X, ¬ Ind {(x : U)} (Subtype.val '' (A₀ ∪ I)) B := by
  simp only [ClosureOperator.isBasisOver_iff, ClosureOperator.isIndependentOver_iff, subset_def,
    mem_forkingClosureOperator_iff, Classical.not_not]

/-- Equicardinality of finite relative bases (`Finset p`) on a regular locus. -/
theorem IsRegularLocus.card_eq_card_of_isBasisOver {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) {A₀ X : Set p} {I₁ I₂ : Finset p}
    (h₁ : (hp.forkingClosureOperator hind hnorm).IsBasisOver A₀ X (I₁ : Set p))
    (h₂ : (hp.forkingClosureOperator hind hnorm).IsBasisOver A₀ X (I₂ : Set p)) :
    I₁.card = I₂.card :=
  (hp.hasSteinitzExchange_forkingClosureOperator hind hnorm).card_eq_card_of_isBasisOver h₁ h₂

/-- Finitary matroid on `Set.univ : Set p` induced by the regular-locus pregeometry
`hp.forkingClosureOperator hind hnorm` via `ClosureOperator.IsPregeometry.matroid`. -/
noncomputable def IsRegularLocus.forkingMatroid {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) : Matroid p :=
  (hp.isPregeometry_forkingClosureOperator hind hnorm).matroid

/-- Definitional characterization of `hp.forkingMatroid hind hnorm`. -/
theorem IsRegularLocus.forkingMatroid_def {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    hp.forkingMatroid hind hnorm = (hp.isPregeometry_forkingClosureOperator hind hnorm).matroid :=
  rfl
namespace IsRegularLocus
/-- The matroid `hp.forkingMatroid hind hnorm` induced by a regular locus is finitary. -/
instance instFinitaryForkingMatroid {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    (hp.forkingMatroid hind hnorm).Finitary :=
  (hp.isPregeometry_forkingClosureOperator hind hnorm).instFinitaryMatroid
end IsRegularLocus
/-- The ground set of `hp.forkingMatroid hind hnorm` is `Set.univ`. -/
@[simp] theorem IsRegularLocus.forkingMatroid_ground {B p : Set U} (hp : IsRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    (hp.forkingMatroid hind hnorm).E = univ := rfl

/-- Independence in `hp.forkingMatroid hind hnorm` coincides with pregeometry independence over `∅`
for `hp.forkingClosureOperator hind hnorm`. -/
@[simp, grind =] theorem IsRegularLocus.forkingMatroid_indep_iff {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    {I : Set p} : (hp.forkingMatroid hind hnorm).Indep I ↔
      (hp.forkingClosureOperator hind hnorm).IsIndependentOver ∅ I :=
  (hp.isPregeometry_forkingClosureOperator hind hnorm).matroid_indep_iff

/-- Bases in `hp.forkingMatroid hind hnorm` coincide with pregeometry bases over `∅` for
`hp.forkingClosureOperator hind hnorm`. -/
@[simp, grind =] theorem IsRegularLocus.forkingMatroid_isBasis_iff {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    {X I : Set p} : (hp.forkingMatroid hind hnorm).IsBasis I X ↔
      (hp.forkingClosureOperator hind hnorm).IsBasisOver ∅ X I :=
  (hp.isPregeometry_forkingClosureOperator hind hnorm).matroid_isBasis_iff

/-- Matroid closure in `hp.forkingMatroid hind hnorm` agrees with
`hp.forkingClosureOperator hind hnorm`. -/
@[simp] theorem IsRegularLocus.forkingMatroid_closure_eq {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    (X : Set p) : (hp.forkingMatroid hind hnorm).closure X =
      hp.forkingClosureOperator hind hnorm X :=
  (hp.isPregeometry_forkingClosureOperator hind hnorm).matroid_closure_eq X

/-- Bridge to `Matroid.toClosureOperator` in `PaperLib.ModelTheory.Stability.Pregeometry`:
extracting the closure operator of `hp.forkingMatroid hind hnorm` via `Matroid.toClosureOperator`
recovers `hp.forkingClosureOperator hind hnorm`. -/
@[simp] theorem IsRegularLocus.toClosureOperator_forkingMatroid {B p : Set U}
    (hp : IsRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    (hp.forkingMatroid hind hnorm).toClosureOperator (hp.forkingMatroid_ground hind hnorm) =
      hp.forkingClosureOperator hind hnorm :=
  (hp.isPregeometry_forkingClosureOperator hind hnorm).toClosureOperator_matroid

/-- Every base-regular locus over `B` is a regular locus over `B`. -/
theorem IsBaseRegularLocus.isRegularLocus {B p : Set U} (hp : IsBaseRegularLocus Ind B p) :
    IsRegularLocus Ind B p :=
  ⟨hp.1, fun C a ha b _ hna hbc ↦ hp.2 C {b} a ha hna hbc⟩

/-- Every realization `x ∈ p` of a base-regular locus over `B` has weight at most `1` over `B`. -/
theorem IsBaseRegularLocus.hasWeightLe_one_singleton {B p : Set U}
    (hp : IsBaseRegularLocus Ind B p) (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind)
    {x : U} (hx : x ∈ p) : HasWeightLe Ind B {x} 1 := by
  rw [hasWeightLe_iff, hasPreWeightGe_iff]
  rintro ⟨D, hDind, hDdep⟩
  have h10 : Ind (D 1) (D 0) B :=
    hind.right_mono (hDind 1) fun z hz ↦ mem_iUnion₂.mpr ⟨0, by decide, hz⟩
  have hstep : Ind (D 1) {x} (B ∪ D 0) := hp.ind_of_not_ind hx (hDdep 0) h10
  have h10B : Ind (D 1) (B ∪ D 0) B := hind.right_mono (hnorm h10) (by grind)
  have htrans := hind.right_trans_union_of_isNormal hnorm subset_union_left h10B hstep
  exact hDdep 1 (hind.symm (hind.right_mono htrans subset_union_left))

/-- **Weight One Theorem**: every `x ∈ p` of a base-regular locus has exact weight `1` over `B`. -/
theorem IsBaseRegularLocus.hasWeight_one_singleton {B p : Set U} (hp : IsBaseRegularLocus Ind B p)
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) {x : U} (hx : x ∈ p) :
    HasWeight Ind B {x} 1 :=
  ⟨hp.isRegularLocus.hasPreWeightGe_one_singleton hind hx,
    hp.hasWeightLe_one_singleton hind hnorm hx⟩

/-- No realization `x` of pre-weight `≥ 2` over `B` belongs to a base-regular locus over `B`. -/
theorem not_isBaseRegularLocus_of_hasPreWeightGe_two (hind : IsAbstractIndependence Ind)
    (hnorm : IsNormal Ind) {B p : Set U} {x : U} (hx : x ∈ p) (hwt : HasPreWeightGe Ind B {x} 2) :
    ¬ IsBaseRegularLocus Ind B p :=
  fun hp ↦ hp.hasWeightLe_one_singleton hind hnorm hx hwt

end WeightUniquenessAndPregeometries

/-! ### 5. Exact Disjoint-Intersection Evaluations and Non-Vacuity Witnesses -/

section DisjointEvaluationsAndWitnesses

variable {U : Type*}

/-- Under `disjointIndependence`, `AreWeaklyOrthogonal disjointIndependence B p q ↔ p ∩ q ⊆ B`. -/
theorem areWeaklyOrthogonal_disjointIndependence_iff {B p q : Set U} :
    AreWeaklyOrthogonal disjointIndependence B p q ↔ p ∩ q ⊆ B :=
  ⟨fun h x ⟨hxp, hxq⟩ ↦ (h x hxp x hxq) ⟨rfl, rfl⟩,
    fun hsub _ ha _ hb _ ⟨rfl, rfl⟩ ↦ hsub ⟨ha, hb⟩⟩

/-- Pre-weight lower bound `hfin.toFinset.card` under `disjointIndependence`. -/
theorem hasPreWeightGe_disjointIndependence_card {B A : Set U} (hfin : (A \ B).Finite) :
    HasPreWeightGe disjointIndependence B A hfin.toFinset.card := by
  let e : Fin hfin.toFinset.card ≃ ↥hfin.toFinset := (Finset.equivFin hfin.toFinset).symm
  refine ⟨fun i ↦ {(e i).1}, fun i x ⟨hx₁, hx₂⟩ ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_singleton_iff] at hx₁; subst hx₁
    simp only [mem_iUnion, mem_singleton_iff] at hx₂
    obtain ⟨j, hj, heq⟩ := hx₂
    exact (hj (e.injective (Subtype.ext heq.symm))).elim
  · have hmem : (e i).1 ∈ A \ B := hfin.mem_toFinset.mp (e i).2
    exact fun hsub ↦ hmem.2 (hsub ⟨hmem.1, rfl⟩)

/-- Weight upper bound `hfin.toFinset.card` under `disjointIndependence`. -/
theorem hasWeightLe_disjointIndependence_card {B A : Set U} (hfin : (A \ B).Finite) :
    HasWeightLe disjointIndependence B A hfin.toFinset.card := by
  rintro ⟨D, hD_ind, hD_dep⟩
  have hex : ∀ i : Fin (hfin.toFinset.card + 1), ∃ x : ↥hfin.toFinset, x.1 ∈ D i := fun i ↦ by
    obtain ⟨x, ⟨hxA, hxD⟩, hxB⟩ := not_subset.mp (hD_dep i)
    exact ⟨⟨x, hfin.mem_toFinset.mpr ⟨hxA, hxB⟩⟩, hxD⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hxB : (f i).1 ∈ B := (hD_ind i) ⟨hf i, mem_iUnion₂.mpr ⟨j, Ne.symm hne, hij ▸ hf j⟩⟩
    exact (hfin.mem_toFinset.mp (f i).2).2 hxB
  have hle : Fintype.card (Fin (hfin.toFinset.card + 1)) ≤ Fintype.card ↥hfin.toFinset :=
    Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hle
  exact Nat.not_succ_le_self hfin.toFinset.card hle

/-- Exact finite weight `hfin.toFinset.card` under `disjointIndependence`. -/
theorem hasWeight_disjointIndependence_card {B A : Set U} (hfin : (A \ B).Finite) :
    HasWeight disjointIndependence B A hfin.toFinset.card :=
  ⟨hasPreWeightGe_disjointIndependence_card hfin, hasWeightLe_disjointIndependence_card hfin⟩

/-- Under `disjointIndependence`, `p` is non-algebraic over `B` iff `p.Nonempty ∧ Disjoint p B`. -/
theorem isNonAlgebraicLocus_disjointIndependence_iff {B p : Set U} :
    IsNonAlgebraicLocus disjointIndependence B p ↔ p.Nonempty ∧ Disjoint p B := by
  simp only [isNonAlgebraicLocus_iff, disjointIndependence_iff, inter_self, singleton_subset_iff,
    disjoint_left]

/-- Under `disjointIndependence`, `forkingClosure disjointIndependence B p C = p ∩ (C \ B)`. -/
theorem forkingClosure_disjointIndependence (B p C : Set U) :
    forkingClosure disjointIndependence B p C = p ∩ (C \ B) := by
  ext x; simp only [mem_forkingClosure_iff, disjointIndependence_iff, mem_inter_iff, mem_sdiff]
  grind

/-- Under `disjointIndependence`, `p` is base-regular over `B` iff `p.Nonempty ∧ Disjoint p B`. -/
theorem isBaseRegularLocus_disjointIndependence_iff {B p : Set U} :
    IsBaseRegularLocus disjointIndependence B p ↔ p.Nonempty ∧ Disjoint p B := by
  rw [isBaseRegularLocus_iff, isNonAlgebraicLocus_disjointIndependence_iff]
  refine and_iff_left fun C D a _ hna _ ↦ ?_
  rw [disjointIndependence_iff] at hna ⊢; grind

/-- Under `disjointIndependence`, `p` is regular over `B` iff `p.Nonempty ∧ Disjoint p B`. -/
theorem isRegularLocus_disjointIndependence_iff {B p : Set U} :
    IsRegularLocus disjointIndependence B p ↔ p.Nonempty ∧ Disjoint p B :=
  ⟨fun hp ↦ isNonAlgebraicLocus_disjointIndependence_iff.mp hp.isNonAlgebraicLocus,
    fun h ↦ (isBaseRegularLocus_disjointIndependence_iff.mpr h).isRegularLocus⟩

/-- Positive `[Nontrivial U]` witness for `IsBaseRegularLocus` under `disjointIndependence`. -/
theorem exists_isBaseRegularLocus_disjointIndependence (U : Type*) [Nontrivial U] :
    ∃ B p : Set U, B.Nonempty ∧ IsBaseRegularLocus disjointIndependence B p := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne U
  exact ⟨{x}, {y}, singleton_nonempty x, isBaseRegularLocus_disjointIndependence_iff.mpr
    ⟨singleton_nonempty y, disjoint_singleton.mpr hxy.symm⟩⟩

/-- Positive `[Nontrivial U]` witness for `IsRegularLocus` under `disjointIndependence`. -/
theorem exists_isRegularLocus_disjointIndependence (U : Type*) [Nontrivial U] :
    ∃ B p : Set U, B.Nonempty ∧ IsRegularLocus disjointIndependence B p :=
  let ⟨B, p, hB, hp⟩ := exists_isBaseRegularLocus_disjointIndependence U
  ⟨B, p, hB, hp.isRegularLocus⟩

/-- Negative `[Nontrivial U]` witness for `IsRegularLocus` and `IsBaseRegularLocus`. -/
theorem exists_not_isRegularLocus_disjointIndependence (U : Type*) [Nontrivial U] :
    ∃ B p : Set U, p.Nonempty ∧ ¬ IsRegularLocus disjointIndependence B p ∧
      ¬ IsBaseRegularLocus disjointIndependence B p := by
  obtain ⟨x, _, _⟩ := exists_pair_ne U
  have hnot : ¬ IsRegularLocus disjointIndependence ({x} : Set U) {x} := fun h ↦
    disjoint_singleton.mp (isRegularLocus_disjointIndependence_iff.mp h).2 rfl
  exact ⟨{x}, {x}, singleton_nonempty x, hnot, fun hp ↦ hnot hp.isRegularLocus⟩

/-- Positive and negative `[Nontrivial U]` witnesses for `AreWeaklyOrthogonal` on nonempty loci. -/
theorem exists_areWeaklyOrthogonal_and_not (U : Type*) [Nontrivial U] :
    (∃ B p q : Set U, p.Nonempty ∧ q.Nonempty ∧ AreWeaklyOrthogonal disjointIndependence B p q) ∧
      ∃ B p q : Set U, ¬ AreWeaklyOrthogonal disjointIndependence B p q := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne U
  exact ⟨⟨∅, {x}, {y}, singleton_nonempty x, singleton_nonempty y,
      by simp [areWeaklyOrthogonal_singleton_iff, hxy.symm]⟩,
    ⟨{y}, {x}, {x}, by simp [areWeaklyOrthogonal_singleton_iff, hxy]⟩⟩

/-- The positive natural numbers `{n : ℕ | 1 ≤ n}` form an infinite subset of `ℕ`. -/
theorem infinite_setOf_one_le_nat : ({n : ℕ | 1 ≤ n} : Set ℕ).Infinite :=
  infinite_of_injective_forall_mem (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ Nat.succ_pos n

/-- On `ℕ` over base `B = {0}`, `{n : ℕ | 1 ≤ n}` is base-regular under `disjointIndependence`. -/
theorem isBaseRegularLocus_disjointIndependence_one_le_nat :
    IsBaseRegularLocus disjointIndependence ({0} : Set ℕ) {n : ℕ | 1 ≤ n} :=
  isBaseRegularLocus_disjointIndependence_iff.mpr
    ⟨⟨1, (le_rfl : 1 ≤ 1)⟩, disjoint_singleton_right.mpr (by simp)⟩

/-- On `ℕ` over base `B = {0}`, `{n : ℕ | 1 ≤ n}` is regular under `disjointIndependence`. -/
theorem isRegularLocus_disjointIndependence_one_le_nat :
    IsRegularLocus disjointIndependence ({0} : Set ℕ) {n : ℕ | 1 ≤ n} :=
  isBaseRegularLocus_disjointIndependence_one_le_nat.isRegularLocus

/-- Every `m ≥ 1` in `ℕ` has exact weight `1` for `{m}` over `{0}` under `disjointIndependence`. -/
theorem hasWeight_one_disjointIndependence_of_one_le_nat {m : ℕ} (hm : 1 ≤ m) :
    HasWeight disjointIndependence ({0} : Set ℕ) {m} 1 :=
  isBaseRegularLocus_disjointIndependence_one_le_nat.hasWeight_one_singleton
    isAbstractIndependence_disjointIndependence isNormal_disjointIndependence hm

/-- On `ℕ`, `{k | 1 ≤ k ∧ k ≤ n}` has exact weight `n` over `{0}` under `disjointIndependence`. -/
theorem hasWeight_disjointIndependence_Icc_nat (n : ℕ) :
    HasWeight disjointIndependence ({0} : Set ℕ) {k : ℕ | 1 ≤ k ∧ k ≤ n} n := by
  let S : Finset ℕ := (Finset.range n).image (· + 1)
  have h_eq : {k : ℕ | 1 ≤ k ∧ k ≤ n} \ ({0} : Set ℕ) = (S : Set ℕ) := by
    ext x; simp only [S, mem_sdiff, mem_ofPred_eq, mem_singleton_iff, Finset.coe_image,
      Finset.coe_range, mem_image, mem_Iio]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  have hfin : ({k : ℕ | 1 ≤ k ∧ k ≤ n} \ ({0} : Set ℕ)).Finite := h_eq ▸ S.finite_toSet
  have htf : hfin.toFinset = S := by ext x; rw [hfin.mem_toFinset, h_eq, Finset.mem_coe]
  have hcard : hfin.toFinset.card = n := by
    rw [htf, Finset.card_image_of_injective _ fun _ _ h ↦ by omega, Finset.card_range]
  simpa only [hcard] using hasWeight_disjointIndependence_card hfin

/-- On `ℕ` over base `B = {0}`, `Set.univ` is not a regular locus under `disjointIndependence`. -/
theorem not_isRegularLocus_disjointIndependence_univ_nat :
    ¬ IsRegularLocus disjointIndependence ({0} : Set ℕ) univ := fun h ↦
  disjoint_left.mp (isRegularLocus_disjointIndependence_iff.mp h).2 (mem_univ 0) rfl

/-- On `ℕ` over base `B = {0}`, `Set.univ` is not base-regular under `disjointIndependence`. -/
theorem not_isBaseRegularLocus_disjointIndependence_univ_nat :
    ¬ IsBaseRegularLocus disjointIndependence ({0} : Set ℕ) univ :=
  fun hp ↦ not_isRegularLocus_disjointIndependence_univ_nat hp.isRegularLocus

end DisjointEvaluationsAndWitnesses

end FirstOrder.Independence
