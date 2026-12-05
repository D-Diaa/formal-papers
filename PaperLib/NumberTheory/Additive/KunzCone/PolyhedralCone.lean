/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Polyhedron.FaceLattice
public import PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants
public import PaperLib.NumberTheory.NumericalSemigroup.ExtremalFactorization

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polyhedral Faces of the Kunz Cone and Apéry Coordinate Vectors

This module develops the active-constraint and relative-interior characterization of faces of
homogeneous halfspace polyhedral cones, and specializes it to the Kunz cone `C_m ⊆ ℝ^{m-1}` and
the Apéry coordinate vectors `a(S)` of numerical semigroups of multiplicity `m ≥ 2`, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumericalSemigroup.polyhedralCone`, `PaperLib.NumericalSemigroup.activeConstraintSet`,
  `PaperLib.NumericalSemigroup.activeConstraintLocus`,
  `PaperLib.NumericalSemigroup.faceActiveConstraintSet`: homogeneous halfspace polyhedral cones,
  active constraint sets, and active-constraint loci.
- `PaperLib.NumericalSemigroup.KunzConstraintIndex`,
  `PaperLib.NumericalSemigroup.kunzFunctional`, `PaperLib.NumericalSemigroup.kunzCone`,
  `PaperLib.NumericalSemigroup.aperyVector`, `PaperLib.NumericalSemigroup.minGenResidues`: the Kunz
  cone `C_m`, Apéry coordinate vector `a(S)`, and minimal-generator residue set `R(S)`.

## Main results

- `PaperLib.NumericalSemigroup.isFace_activeConstraintLocus`,
  `PaperLib.NumericalSemigroup.eq_activeConstraintLocus_of_isFace`,
  `PaperLib.NumericalSemigroup.mem_intrinsicInterior_iff_activeConstraintSet_eq`,
  `PaperLib.NumericalSemigroup.exists_isFace_mem_intrinsicInterior_iff_activeConstraintSet_eq`:
  active-constraint characterization of faces and relative interiors of homogeneous cones.
- `PaperLib.NumericalSemigroup.aperyVector_mem_kunzCone`,
  `PaperLib.NumericalSemigroup.activeConstraintSet_aperyVector`,
  `PaperLib.NumericalSemigroup.minimalGenerators_eq_insert_image_minGenResidues`,
  `PaperLib.NumericalSemigroup.embeddingDimension_eq_one_add_card_minGenResidues`,
  `PaperLib.NumericalSemigroup.minGenResidues_eq_of_activeConstraintSet_eq`: Apéry membership in
  `C_m`, strict-inequality minimal generator characterization, and same-face equality of `e(S)`.

## References

- B. Braun, T. Gomes, E. Miller, C. O'Neill, and A. Sobieska, *Minimal free resolutions of
  numerical semigroup algebras via Apéry specialization*, Pacific J. Math. 334 (2025), no. 2,
  211–231, doi:10.2140/pjm.2025.334.211.

## Tags

numerical semigroup, Kunz cone, Apéry set, polyhedral cone, minimal generators
-/

public section

namespace PaperLib.NumericalSemigroup

open AddSubmonoid

/-! ### 1. Polyhedral cones, faces, and active constraints -/

section PolyhedralCones

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homogeneous polyhedral cone `{x ∈ E | ∀ α, 0 ≤ L α x}` cut out by a family
`L : A → (E →L[ℝ] ℝ)` of continuous linear functionals. -/
@[expose]
def polyhedralCone (L : A → (E →L[ℝ] ℝ)) : Set E :=
  {x | ∀ α : A, 0 ≤ L α x}

/-- Definitional unfolding of `polyhedralCone`. -/
theorem polyhedralCone_def (L : A → (E →L[ℝ] ℝ)) :
    polyhedralCone L = {x | ∀ α : A, 0 ≤ L α x} := rfl

/-- Membership criterion for `polyhedralCone`. -/
@[grind =]
theorem mem_polyhedralCone_iff {L : A → (E →L[ℝ] ℝ)} {x : E} :
    x ∈ polyhedralCone L ↔ ∀ α : A, 0 ≤ L α x := Iff.rfl

/-- The zero vector belongs to `polyhedralCone L`. -/
theorem zero_mem_polyhedralCone (L : A → (E →L[ℝ] ℝ)) : (0 : E) ∈ polyhedralCone L :=
  fun α ↦ by simp

/-- The active constraint set `Z_L(x) = {α ∈ A | L α x = 0}` at `x`. -/
@[expose]
def activeConstraintSet (L : A → (E →L[ℝ] ℝ)) (x : E) : Set A :=
  {α : A | L α x = 0}

/-- Membership criterion for `activeConstraintSet`. -/
@[simp, grind =]
theorem mem_activeConstraintSet_iff {L : A → (E →L[ℝ] ℝ)} {x : E} {α : A} :
    α ∈ activeConstraintSet L x ↔ L α x = 0 := Iff.rfl

/-- The active-constraint locus `F_J = {x ∈ polyhedralCone L | ∀ α ∈ J, L α x = 0}`. -/
@[expose]
def activeConstraintLocus (L : A → (E →L[ℝ] ℝ)) (J : Set A) : Set E :=
  {x ∈ polyhedralCone L | ∀ α ∈ J, L α x = 0}

/-- Membership criterion for `activeConstraintLocus`. -/
@[grind =]
theorem mem_activeConstraintLocus_iff {L : A → (E →L[ℝ] ℝ)} {J : Set A} {x : E} :
    x ∈ activeConstraintLocus L J ↔ x ∈ polyhedralCone L ∧ ∀ α ∈ J, L α x = 0 := Iff.rfl

/-- Subset inclusion characterization of `activeConstraintLocus`. -/
theorem activeConstraintLocus_eq_setOf_subset (L : A → (E →L[ℝ] ℝ)) (J : Set A) :
    activeConstraintLocus L J = {x ∈ polyhedralCone L | J ⊆ activeConstraintSet L x} :=
  rfl

/-- The active constraint set common to all points of `F`: `J(F) = ⋂ y ∈ F, Z_L(y)`. -/
@[expose]
def faceActiveConstraintSet (L : A → (E →L[ℝ] ℝ)) (F : Set E) : Set A :=
  ⋂ y ∈ F, activeConstraintSet L y

/-- Membership criterion for `faceActiveConstraintSet`. -/
theorem mem_faceActiveConstraintSet_iff {L : A → (E →L[ℝ] ℝ)} {F : Set E} {α : A} :
    α ∈ faceActiveConstraintSet L F ↔ ∀ y ∈ F, L α y = 0 := by
  simp only [faceActiveConstraintSet, Set.mem_iInter, mem_activeConstraintSet_iff]

private noncomputable def negAffineFamily (L : A → (E →L[ℝ] ℝ)) : A → (E →ᴬ[ℝ] ℝ) :=
  fun α ↦ -(L α).toContinuousAffineMap

private lemma negAffineFamily_apply (L : A → (E →L[ℝ] ℝ)) (α : A) (x : E) :
    negAffineFamily L α x = -L α x := rfl

private lemma polyhedralCone_eq_polyhedronActiveLocus_empty (L : A → (E →L[ℝ] ℝ)) :
    polyhedralCone L = {x : E | ∀ α : A, negAffineFamily L α x ≤ 0} := by
  ext x
  simp [mem_polyhedralCone_iff, negAffineFamily_apply]

private lemma activeConstraintLocus_eq_polyhedronActiveLocus (L : A → (E →L[ℝ] ℝ)) (J : Set A) :
    activeConstraintLocus L J = Convex.polyhedronActiveLocus (negAffineFamily L) J := by
  ext x
  simp [mem_activeConstraintLocus_iff, mem_polyhedralCone_iff, negAffineFamily_apply]

/-- For a finite index type `A`, `polyhedralCone L` is a convex polyhedron. -/
theorem isConvexPolyhedron_polyhedralCone [Finite A] (L : A → (E →L[ℝ] ℝ)) :
    TauCeti.IsConvexPolyhedron (polyhedralCone L) := by
  rw [← activeConstraintLocus_empty L, activeConstraintLocus_eq_polyhedronActiveLocus]
  exact Convex.isConvexPolyhedron_polyhedronActiveLocus (negAffineFamily L) ∅
where
  activeConstraintLocus_empty (L : A → (E →L[ℝ] ℝ)) :
      activeConstraintLocus L ∅ = polyhedralCone L := by
    ext x; simp [mem_activeConstraintLocus_iff]

/-- Every active-constraint locus `activeConstraintLocus L J` is a nonempty face of
`polyhedralCone L` whenever `A` is finite. -/
theorem isFace_activeConstraintLocus [Finite A] (L : A → (E →L[ℝ] ℝ)) (J : Set A) :
    Convex.IsFace (polyhedralCone L) (activeConstraintLocus L J) ∧
      (activeConstraintLocus L J).Nonempty := by
  refine ⟨?_, ⟨0, zero_mem_polyhedralCone L, fun α _ ↦ by simp⟩⟩
  rw [activeConstraintLocus_eq_polyhedronActiveLocus]
  exact Convex.isFace_polyhedronActiveLocus (negAffineFamily L)
    (polyhedralCone_eq_polyhedronActiveLocus_empty L) J

/-- Every nonempty face `F` of `polyhedralCone L` equals
`activeConstraintLocus L (faceActiveConstraintSet L F)`. -/
theorem eq_activeConstraintLocus_of_isFace [Finite A] {L : A → (E →L[ℝ] ℝ)} {F : Set E}
    (hF : Convex.IsFace (polyhedralCone L) F) (hFne : F.Nonempty) :
    F = activeConstraintLocus L (faceActiveConstraintSet L F) := by
  rw [activeConstraintLocus_eq_polyhedronActiveLocus]
  have hface := Convex.eq_polyhedronActiveLocus_of_isFace (negAffineFamily L)
    (polyhedralCone_eq_polyhedronActiveLocus_empty L) hF hFne
  convert hface using 2
  ext α
  simp [mem_faceActiveConstraintSet_iff, negAffineFamily_apply]

/-- For a nonempty face `F` of `polyhedralCone L` and `x ∈ F`, `x` lies in the relative interior
`intrinsicInterior ℝ F` if and only if `activeConstraintSet L x = faceActiveConstraintSet L F`. -/
theorem mem_intrinsicInterior_iff_activeConstraintSet_eq [Finite A] {L : A → (E →L[ℝ] ℝ)}
    {F : Set E} (hF : Convex.IsFace (polyhedralCone L) F) (hFne : F.Nonempty)
    {x : E} (hx : x ∈ F) :
    x ∈ intrinsicInterior ℝ F ↔ activeConstraintSet L x = faceActiveConstraintSet L F := by
  have hP := isConvexPolyhedron_polyhedralCone L
  have hxP : x ∈ polyhedralCone L := hF.subset hx
  have hmin_eq : Convex.minimalFace (polyhedralCone L) x =
      activeConstraintLocus L (activeConstraintSet L x) := by
    rw [activeConstraintLocus_eq_polyhedronActiveLocus]
    convert Convex.minimalFace_eq_polyhedronActiveLocus (negAffineFamily L)
      (polyhedralCone_eq_polyhedronActiveLocus_empty L) hxP using 2
    ext α
    simp [negAffineFamily_apply]
  rw [← TauCeti.IsConvexPolyhedron.eq_minimalFace_iff_mem_intrinsicInterior hP hF hxP]
  constructor
  · intro hFeq
    apply Set.Subset.antisymm
    · intro α hα
      rw [mem_activeConstraintSet_iff] at hα
      rw [mem_faceActiveConstraintSet_iff]
      intro y hy
      have hymin : y ∈ activeConstraintLocus L (activeConstraintSet L x) := by
        rwa [← hmin_eq, ← hFeq]
      exact hymin.2 α hα
    · intro α hα
      rw [mem_faceActiveConstraintSet_iff] at hα
      exact hα x hx
  · intro hZeq
    calc
      F = activeConstraintLocus L (faceActiveConstraintSet L F) :=
        eq_activeConstraintLocus_of_isFace hF hFne
      _ = activeConstraintLocus L (activeConstraintSet L x) := by rw [hZeq]
      _ = Convex.minimalFace (polyhedralCone L) x := hmin_eq.symm

/-- Two points `x₁, x₂ ∈ polyhedralCone L` lie in the relative interior of the same (necessarily
nonempty) face of `polyhedralCone L` if and only if
`activeConstraintSet L x₁ = activeConstraintSet L x₂`. -/
theorem exists_isFace_mem_intrinsicInterior_iff_activeConstraintSet_eq [Finite A]
    {L : A → (E →L[ℝ] ℝ)} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ polyhedralCone L) (hx₂ : x₂ ∈ polyhedralCone L) :
    (∃ F : Set E, Convex.IsFace (polyhedralCone L) F ∧
        x₁ ∈ intrinsicInterior ℝ F ∧ x₂ ∈ intrinsicInterior ℝ F) ↔
      activeConstraintSet L x₁ = activeConstraintSet L x₂ := by
  have hP := isConvexPolyhedron_polyhedralCone L
  constructor
  · rintro ⟨F, hF, hx₁F, hx₂F⟩
    have hFne : F.Nonempty := ⟨x₁, intrinsicInterior_subset hx₁F⟩
    have h1 := (mem_intrinsicInterior_iff_activeConstraintSet_eq hF hFne
      (intrinsicInterior_subset hx₁F)).mp hx₁F
    have h2 := (mem_intrinsicInterior_iff_activeConstraintSet_eq hF hFne
      (intrinsicInterior_subset hx₂F)).mp hx₂F
    exact h1.trans h2.symm
  · intro hZeq
    have hmin1 : Convex.minimalFace (polyhedralCone L) x₁ =
        activeConstraintLocus L (activeConstraintSet L x₁) := by
      rw [activeConstraintLocus_eq_polyhedronActiveLocus]
      convert Convex.minimalFace_eq_polyhedronActiveLocus (negAffineFamily L)
        (polyhedralCone_eq_polyhedronActiveLocus_empty L) hx₁ using 2
      ext α; simp [negAffineFamily_apply]
    have hmin2 : Convex.minimalFace (polyhedralCone L) x₂ =
        activeConstraintLocus L (activeConstraintSet L x₂) := by
      rw [activeConstraintLocus_eq_polyhedronActiveLocus]
      convert Convex.minimalFace_eq_polyhedronActiveLocus (negAffineFamily L)
        (polyhedralCone_eq_polyhedronActiveLocus_empty L) hx₂ using 2
      ext α; simp [negAffineFamily_apply]
    refine ⟨Convex.minimalFace (polyhedralCone L) x₁,
      TauCeti.IsConvexPolyhedron.isFace_minimalFace hP hx₁,
      TauCeti.IsConvexPolyhedron.mem_intrinsicInterior_minimalFace hP hx₁, ?_⟩
    rw [hmin1, hZeq, ← hmin2]
    exact TauCeti.IsConvexPolyhedron.mem_intrinsicInterior_minimalFace hP hx₂

end PolyhedralCones

/-! ### 2. The Kunz cone and Apéry coordinate vectors -/

section KunzConeDef

/-- Index set `Λ_m` of defining inequalities of the Kunz cone `C_m ⊆ ℝ^{m-1}`: coordinate
nonnegativity constraints `coord i` (`1 ≤ i + 1 < m`) and Kunz triangle constraints
`triangle i j hij` (`1 ≤ i + 1, j + 1 < m` with `(i + 1) + (j + 1) ≢ 0 [MOD m]`). -/
inductive KunzConstraintIndex (m : ℕ) : Type
  | coord (i : Fin (m - 1))
  | triangle (i j : Fin (m - 1)) (hij : (i.val + 1 + (j.val + 1)) % m ≠ 0)
  deriving DecidableEq

instance instFiniteKunzConstraintIndex (m : ℕ) : Finite (KunzConstraintIndex m) := by
  let enc : KunzConstraintIndex m → Fin (m - 1) ⊕ (Fin (m - 1) × Fin (m - 1)) := fun
    | .coord i => Sum.inl i
    | .triangle i j _ => Sum.inr (i, j)
  refine Finite.of_injective enc ?_
  intro a b hab
  cases a <;> cases b <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq] at hab
  · exact congrArg KunzConstraintIndex.coord hab
  · rcases hab with ⟨rfl, rfl⟩; rfl

/-- Auxiliary bound showing `(i + 1 + (j + 1)) % m - 1 < m - 1` whenever the sum is nonzero
modulo `m`. -/
theorem kunzSumResidue_sub_one_lt {m : ℕ} (i j : Fin (m - 1))
    (hij : (i.val + 1 + (j.val + 1)) % m ≠ 0) :
    (i.val + 1 + (j.val + 1)) % m - 1 < m - 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact i.elim0
  have hlt := Nat.mod_lt (i.val + 1 + (j.val + 1)) hm
  omega

/-- The defining family `L_m` of continuous linear functionals on `Fin (m - 1) → ℝ` cutting out
the Kunz cone `C_m`. -/
@[expose]
noncomputable def kunzFunctional (m : ℕ) :
    KunzConstraintIndex m → ((Fin (m - 1) → ℝ) →L[ℝ] ℝ)
  | .coord i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  | .triangle i j hij =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          ⟨(i.val + 1 + (j.val + 1)) % m - 1, kunzSumResidue_sub_one_lt i j hij⟩

/-- Evaluation of `kunzFunctional m` on coordinate constraints. -/
@[simp]
theorem kunzFunctional_coord (m : ℕ) (i : Fin (m - 1)) (x : Fin (m - 1) → ℝ) :
    kunzFunctional m (.coord i) x = x i := rfl

/-- Evaluation of `kunzFunctional m` on Kunz triangle constraints. -/
@[simp]
theorem kunzFunctional_triangle (m : ℕ) (i j : Fin (m - 1))
    (hij : (i.val + 1 + (j.val + 1)) % m ≠ 0) (x : Fin (m - 1) → ℝ) :
    kunzFunctional m (.triangle i j hij) x =
      x i + x j - x ⟨(i.val + 1 + (j.val + 1)) % m - 1, kunzSumResidue_sub_one_lt i j hij⟩ :=
  rfl

/-- The Kunz cone `C_m ⊆ ℝ^{m-1}` cut out by `x_i ≥ 0` and `x_i + x_j ≥ x_{(i+j) mod m}`. -/
@[expose]
noncomputable def kunzCone (m : ℕ) : Set (Fin (m - 1) → ℝ) :=
  polyhedralCone (kunzFunctional m)

/-- Definitional unfolding of `kunzCone`. -/
theorem kunzCone_def (m : ℕ) : kunzCone m = polyhedralCone (kunzFunctional m) := rfl

/-- Explicit inequality characterization of membership in the Kunz cone `kunzCone m`. -/
theorem mem_kunzCone_iff (m : ℕ) (x : Fin (m - 1) → ℝ) :
    x ∈ kunzCone m ↔
      (∀ i : Fin (m - 1), 0 ≤ x i) ∧
      (∀ (i j : Fin (m - 1)) (hij : (i.val + 1 + (j.val + 1)) % m ≠ 0),
        x ⟨(i.val + 1 + (j.val + 1)) % m - 1, kunzSumResidue_sub_one_lt i j hij⟩ ≤
          x i + x j) := by
  simp only [kunzCone, mem_polyhedralCone_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ h (.coord i), fun i j hij ↦ ?_⟩
    have htri := h (.triangle i j hij)
    rw [kunzFunctional_triangle] at htri
    linarith
  · rintro ⟨h1, h2⟩ α
    cases α with
    | coord i => exact h1 i
    | triangle i j hij =>
        rw [kunzFunctional_triangle]
        linarith [h2 i j hij]

/-- The Apéry coordinate vector `a(S) = (a_1(S), …, a_{m-1}(S)) ∈ ℝ^{m-1}` of a numerical
semigroup `S` with respect to `m`. -/
@[expose]
noncomputable def aperyVector (S : AddSubmonoid ℕ) (m : ℕ) : Fin (m - 1) → ℝ :=
  fun i ↦ (S.aperyMin m (i.val + 1) : ℝ)

/-- Definitional evaluation of `aperyVector S m` at coordinate `i`. -/
@[simp]
theorem aperyVector_apply (S : AddSubmonoid ℕ) (m : ℕ) (i : Fin (m - 1)) :
    aperyVector S m i = (S.aperyMin m (i.val + 1) : ℝ) := rfl

/-- The minimal-generator residue set `R(S) ⊆ {1, …, m - 1}` of `S` with respect to `m`:
those `r : Fin (m - 1)` such that `a_i(S) + a_j(S) > a_{r+1}(S)` for all `i, j` with
`(i + 1) + (j + 1) ≡ r + 1 [MOD m]`. -/
@[expose]
def minGenResidues (S : AddSubmonoid ℕ) (m : ℕ) : Set (Fin (m - 1)) :=
  {r : Fin (m - 1) | ∀ i j : Fin (m - 1),
    (i.val + 1 + (j.val + 1)) % m = r.val + 1 →
      S.aperyMin m (r.val + 1) < S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1)}

/-- Membership criterion for `minGenResidues`. -/
theorem mem_minGenResidues_iff (S : AddSubmonoid ℕ) (m : ℕ) (r : Fin (m - 1)) :
    r ∈ minGenResidues S m ↔
      ∀ i j : Fin (m - 1),
        (i.val + 1 + (j.val + 1)) % m = r.val + 1 →
          S.aperyMin m (r.val + 1) < S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1) :=
  Iff.rfl

end KunzConeDef

section AperyAndMinGen

variable {S : AddSubmonoid ℕ}

/-- For a numerical semigroup `S` of multiplicity `m ≥ 2` and any nonzero residue `r` (`1 ≤ r < m`),
the Apéry minimum satisfies `S.aperyMin m r > m > 0`. -/
theorem numericalMultiplicity_lt_aperyMin (hS : S.IsNumericalSemigroup)
    (hm : 2 ≤ S.numericalMultiplicity) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.numericalMultiplicity) :
    S.numericalMultiplicity < S.aperyMin S.numericalMultiplicity r := by
  set m := S.numericalMultiplicity
  have hm_pos : 0 < m := by omega
  have hmem : S.aperyMin m r ∈ S := S.aperyMin_mem hS hm_pos r
  have hmod : S.aperyMin m r % m = r := S.aperyMin_mod hS hrm
  have hne0 : S.aperyMin m r ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hmod; omega
  have hnem : S.aperyMin m r ≠ m := by intro hm'; rw [hm', Nat.mod_self] at hmod; omega
  have hle : m ≤ S.aperyMin m r := S.numericalMultiplicity_le hmem (Nat.pos_of_ne_zero hne0)
  exact lt_of_le_of_ne hle hnem.symm

/-- The Apéry coordinate vector `aperyVector S S.numericalMultiplicity` belongs to the Kunz cone
`kunzCone S.numericalMultiplicity`. -/
theorem aperyVector_mem_kunzCone (hS : S.IsNumericalSemigroup) :
    aperyVector S S.numericalMultiplicity ∈ kunzCone S.numericalMultiplicity := by
  set m := S.numericalMultiplicity
  have hm_pos : 0 < m := S.numericalMultiplicity_pos hS
  rw [mem_kunzCone_iff]
  refine ⟨fun i ↦ Nat.cast_nonneg _, fun i j hij ↦ ?_⟩
  rw [aperyVector_apply, aperyVector_apply, aperyVector_apply]
  have hlt_r : (i.val + 1 + (j.val + 1)) % m < m := Nat.mod_lt _ hm_pos
  have hr_eq : (⟨(i.val + 1 + (j.val + 1)) % m - 1,
      kunzSumResidue_sub_one_lt i j hij⟩ : Fin (m - 1)).val + 1 =
      (i.val + 1 + (j.val + 1)) % m := by
    dsimp; omega
  rw [hr_eq]
  norm_cast
  refine S.aperyMin_le_of_mem_of_modEq
    (S.add_mem (S.aperyMin_mem hS hm_pos _) (S.aperyMin_mem hS hm_pos _)) ?_
  have hmod1 := S.aperyMin_modEq hS hm_pos (i.val + 1)
  have hmod2 := S.aperyMin_modEq hS hm_pos (j.val + 1)
  exact (hmod1.add hmod2).trans (Nat.mod_modEq _ m).symm

/-- Active constraint set of `aperyVector S m` in `kunzCone m`: contains no coordinate index, and
consists of the triangle indices `triangle i j hij` where `a_i + a_j = a_{(i+j) mod m}`. -/
theorem activeConstraintSet_aperyVector (hS : S.IsNumericalSemigroup)
    (hm : 2 ≤ S.numericalMultiplicity) :
    activeConstraintSet (kunzFunctional S.numericalMultiplicity)
        (aperyVector S S.numericalMultiplicity) =
      {α : KunzConstraintIndex S.numericalMultiplicity |
        ∃ i j hij, α = .triangle i j hij ∧
          S.aperyMin S.numericalMultiplicity (i.val + 1) +
            S.aperyMin S.numericalMultiplicity (j.val + 1) =
            S.aperyMin S.numericalMultiplicity ((i.val + 1 + (j.val + 1)) %
              S.numericalMultiplicity)} := by
  set m := S.numericalMultiplicity
  ext α
  cases α with
  | coord i =>
      simp only [mem_activeConstraintSet_iff, kunzFunctional_coord, aperyVector_apply,
        Nat.cast_eq_zero, Set.mem_ofPred_eq, reduceCtorEq, false_and, exists_false, iff_false]
      have hgt : m < S.aperyMin m (i.val + 1) :=
        numericalMultiplicity_lt_aperyMin hS hm (Nat.succ_pos i.val) (by omega)
      change S.aperyMin m (i.val + 1) ≠ 0
      omega
  | triangle i j hij =>
      simp only [mem_activeConstraintSet_iff, kunzFunctional_triangle, aperyVector_apply,
        Set.mem_ofPred_eq, KunzConstraintIndex.triangle.injEq]
      have hr_eq : (⟨(i.val + 1 + (j.val + 1)) % m - 1,
          kunzSumResidue_sub_one_lt i j hij⟩ : Fin (m - 1)).val + 1 =
          (i.val + 1 + (j.val + 1)) % m := by
        dsimp; have := Nat.mod_lt (i.val + 1 + (j.val + 1)) (by omega : 0 < m); omega
      rw [hr_eq, sub_eq_zero]
      constructor
      · intro h
        refine ⟨i, j, hij, ⟨rfl, rfl⟩, ?_⟩
        exact_mod_cast h
      · rintro ⟨i', j', hij', ⟨hi, hj⟩, heq⟩
        subst hi; subst hj
        exact_mod_cast heq

/-- For a numerical semigroup `S` of multiplicity `m ≥ 2`, the minimal generating set is
`{m} ∪ {a_{r+1}(S) | r ∈ minGenResidues S m}` with `m ∉ {a_{r+1}(S) | r ∈ minGenResidues S m}`,
`minGenResidues S m` nonempty, and `e(S) = 1 + |minGenResidues S m| ≥ 2`. -/
theorem minimalGenerators_eq_insert_image_minGenResidues (hS : S.IsNumericalSemigroup)
    (hm : 2 ≤ S.numericalMultiplicity) :
    S.minimalGenerators =
      insert S.numericalMultiplicity
        ((fun r : Fin (S.numericalMultiplicity - 1) ↦
          S.aperyMin S.numericalMultiplicity (r.val + 1)) ''
            minGenResidues S S.numericalMultiplicity) ∧
      S.numericalMultiplicity ∉
        ((fun r : Fin (S.numericalMultiplicity - 1) ↦
          S.aperyMin S.numericalMultiplicity (r.val + 1)) ''
            minGenResidues S S.numericalMultiplicity) ∧
      (minGenResidues S S.numericalMultiplicity).Nonempty := by
  set m := S.numericalMultiplicity
  have hm_mem : m ∈ S := S.numericalMultiplicity_mem hS
  have hm_pos : 0 < m := S.numericalMultiplicity_pos hS
  have hm_min : m ∈ S.minimalGenerators := by
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨hm_mem, hm_pos, fun u hu v hv hu_pos hv_pos heq ↦ ?_⟩
    have hum := S.numericalMultiplicity_le hu hu_pos
    have hvm := S.numericalMultiplicity_le hv hv_pos
    omega
  have hmem_iff (r : Fin (m - 1)) :
      S.aperyMin m (r.val + 1) ∈ S.minimalGenerators ↔ r ∈ minGenResidues S m := by
    constructor
    · intro hmingen i j hij
      rw [mem_minimalGenerators_iff, isMinimalGenerator_iff] at hmingen
      have hmod_r : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod_sum : S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1) ≡
          r.val + 1 [MOD m] := by
        have hadd := (S.aperyMin_modEq hS hm_pos (i.val + 1)).add
          (S.aperyMin_modEq hS hm_pos (j.val + 1))
        exact hadd.trans (by rw [Nat.ModEq, hij, hmod_r])
      have hle : S.aperyMin m (r.val + 1) ≤ S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1) :=
        S.aperyMin_le_of_mem_of_modEq
          (S.add_mem (S.aperyMin_mem hS hm_pos _) (S.aperyMin_mem hS hm_pos _)) hmod_sum
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hi_pos : 0 < S.aperyMin m (i.val + 1) := by
        have hgt : m < S.aperyMin m (i.val + 1) :=
          numericalMultiplicity_lt_aperyMin hS hm (Nat.succ_pos i.val) (by omega)
        omega
      have hj_pos : 0 < S.aperyMin m (j.val + 1) := by
        have hgt : m < S.aperyMin m (j.val + 1) :=
          numericalMultiplicity_lt_aperyMin hS hm (Nat.succ_pos j.val) (by omega)
        omega
      exact hmingen.right.right _ (S.aperyMin_mem hS hm_pos _) _ (S.aperyMin_mem hS hm_pos _)
        hi_pos hj_pos heq
    · intro hr
      rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
      refine ⟨S.aperyMin_mem hS hm_pos _, ?_, fun u hu v hv hu_pos hv_pos heq ↦ ?_⟩
      · have hgt : m < S.aperyMin m (r.val + 1) :=
          numericalMultiplicity_lt_aperyMin hS hm (Nat.succ_pos r.val) (by omega)
        omega
      have hu_ap : u ∈ S.aperySet m := by
        rw [mem_aperySet_iff]
        refine ⟨hu, fun u' hu' hu'_eq ↦ ?_⟩
        have hap := S.aperyMin_mem_aperySet hS hm_mem hm_pos (r.val + 1)
        rw [mem_aperySet_iff] at hap
        exact hap.right (u' + v) (S.add_mem hu' hv) (by omega)
      have hv_ap : v ∈ S.aperySet m := by
        rw [mem_aperySet_iff]
        refine ⟨hv, fun v' hv' hv'_eq ↦ ?_⟩
        have hap := S.aperyMin_mem_aperySet hS hm_mem hm_pos (r.val + 1)
        rw [mem_aperySet_iff] at hap
        exact hap.right (u + v') (S.add_mem hu hv') (by omega)
      have hu0 : u % m ≠ 0 := by
        intro h0
        have heq0 := (S.eq_aperyMin_of_mem_aperySet hm_mem hu_ap).symm
        rw [h0, aperyMin_zero_right] at heq0
        omega
      have hv0 : v % m ≠ 0 := by
        intro h0
        have heq0 := (S.eq_aperyMin_of_mem_aperySet hm_mem hv_ap).symm
        rw [h0, aperyMin_zero_right] at heq0
        omega
      let i : Fin (m - 1) := ⟨u % m - 1, by have := Nat.mod_lt u hm_pos; omega⟩
      let j : Fin (m - 1) := ⟨v % m - 1, by have := Nat.mod_lt v hm_pos; omega⟩
      have hu_eq : S.aperyMin m (i.val + 1) = u := by
        have : i.val + 1 = u % m := by dsimp [i]; omega
        rw [this]; exact S.eq_aperyMin_of_mem_aperySet hm_mem hu_ap
      have hv_eq : S.aperyMin m (j.val + 1) = v := by
        have : j.val + 1 = v % m := by dsimp [j]; omega
        rw [this]; exact S.eq_aperyMin_of_mem_aperySet hm_mem hv_ap
      have hij : (i.val + 1 + (j.val + 1)) % m = r.val + 1 := by
        have hi_eq : i.val + 1 = u % m := by dsimp [i]; omega
        have hj_eq : j.val + 1 = v % m := by dsimp [j]; omega
        rw [hi_eq, hj_eq, Nat.add_mod_mod, Nat.mod_add_mod, ← heq]
        exact S.aperyMin_mod hS (by omega)
      have hlt := hr i j hij
      omega
  have hset_eq : S.minimalGenerators =
      insert m ((fun r : Fin (m - 1) ↦ S.aperyMin m (r.val + 1)) '' minGenResidues S m) := by
    ext g
    constructor
    · intro hg
      by_cases hgm : g = m
      · exact Or.inl hgm
      · right
        have hg_orig : g ∈ S.minimalGenerators := hg
        rw [mem_minimalGenerators_iff, isMinimalGenerator_iff] at hg
        have hg_ap : g ∈ S.aperySet m := by
          rw [mem_aperySet_iff]
          refine ⟨hg.left, fun s' hs' hs'_eq ↦ ?_⟩
          have hs'_pos : 0 < s' := by omega
          exact hg.right.right s' hs' m hm_mem hs'_pos hm_pos hs'_eq.symm
        have hg_mod0 : g % m ≠ 0 := by
          intro h0
          have := (S.eq_aperyMin_of_mem_aperySet hm_mem hg_ap).symm
          rw [h0, aperyMin_zero_right] at this
          exact hg.right.left.ne' this
        let r : Fin (m - 1) := ⟨g % m - 1, by have := Nat.mod_lt g hm_pos; omega⟩
        have hr_eq : r.val + 1 = g % m := by dsimp [r]; omega
        have hgar : S.aperyMin m (r.val + 1) = g := by
          rw [hr_eq]; exact S.eq_aperyMin_of_mem_aperySet hm_mem hg_ap
        refine ⟨r, (hmem_iff r).mp (hgar.symm ▸ hg_orig), hgar⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact hm_min
      · exact (hmem_iff r).mpr hr
  have hm_notMem :
      m ∉ ((fun r : Fin (m - 1) ↦ S.aperyMin m (r.val + 1)) '' minGenResidues S m) := by
    rintro ⟨r, _, heq⟩
    have hgt : m < S.aperyMin m (r.val + 1) :=
      numericalMultiplicity_lt_aperyMin hS hm (Nat.succ_pos r.val) (by omega)
    change S.aperyMin m (r.val + 1) = m at heq
    omega
  have hne : (minGenResidues S m).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.image_empty] at hset_eq
    have hclos : AddSubmonoid.closure ({m} : Set ℕ) = S := by
      rw [show ({m} : Set ℕ) = insert m ∅ by ext; simp, ← hset_eq, closure_minimalGenerators]
    have hmul_notMem : ∀ q : ℕ, 1 + q * m ∉ S := by
      intro q hq
      rw [← hclos, mem_closure_singleton] at hq
      rcases hq with ⟨k, hk⟩
      have hdiv : m ∣ 1 + q * m := ⟨k, by rw [← hk, mul_comm]; rfl⟩
      have hdiv1 : m ∣ 1 := (Nat.dvd_add_left (dvd_mul_left m q)).mp hdiv
      have := Nat.le_of_dvd one_pos hdiv1
      omega
    have hle : S.numericalConductor ≤ 1 + S.numericalConductor * m := by
      have : S.numericalConductor ≤ S.numericalConductor * m := Nat.le_mul_of_pos_right _ hm_pos
      omega
    exact hmul_notMem S.numericalConductor (mem_of_numericalConductor_le hS hle)
  exact ⟨hset_eq, hm_notMem, hne⟩

/-- Embedding dimension formula `e(S) = 1 + |R(S)| ≥ 2` in terms of `minGenResidues S m`. -/
theorem embeddingDimension_eq_one_add_card_minGenResidues (hS : S.IsNumericalSemigroup)
    (hm : 2 ≤ S.numericalMultiplicity) :
    S.embeddingDimension = 1 + (minGenResidues S S.numericalMultiplicity).ncard ∧
      2 ≤ S.embeddingDimension := by
  set m := S.numericalMultiplicity
  obtain ⟨hset_eq, hm_notMem, hne⟩ := minimalGenerators_eq_insert_image_minGenResidues hS hm
  have hinj : Set.InjOn (fun r : Fin (m - 1) ↦ S.aperyMin m (r.val + 1)) (minGenResidues S m) := by
    intro r₁ _ r₂ _ heq
    have hinjRange := S.injOn_aperyMin_range hS (by omega : 0 < m)
    have hr1 : r₁.val + 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hr2 : r₂.val + 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hval := hinjRange hr1 hr2 heq
    ext; omega
  have hfin : (minGenResidues S m).Finite := Set.toFinite _
  have himg_fin :
      ((fun r : Fin (m - 1) ↦ S.aperyMin m (r.val + 1)) '' minGenResidues S m).Finite :=
    hfin.image _
  have hcard : S.embeddingDimension = 1 + (minGenResidues S m).ncard := by
    rw [embeddingDimension_def, hset_eq, Set.ncard_insert_of_notMem hm_notMem himg_fin,
      hinj.ncard_image]
    omega
  have hpos_card : 0 < (minGenResidues S m).ncard := (Set.ncard_pos hfin).mpr hne
  exact ⟨hcard, by omega⟩

/-- Same-face equality of minimal-generator residue sets and embedding dimensions for two
numerical semigroups of multiplicity `m ≥ 2`. -/
theorem minGenResidues_eq_of_activeConstraintSet_eq {S₁ S₂ : AddSubmonoid ℕ}
    (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hm₁ : S₁.numericalMultiplicity = m) (hm₂ : S₂.numericalMultiplicity = m)
    (hZ : activeConstraintSet (kunzFunctional m) (aperyVector S₁ m) =
      activeConstraintSet (kunzFunctional m) (aperyVector S₂ m)) :
    minGenResidues S₁ m = minGenResidues S₂ m ∧
      S₁.embeddingDimension = S₂.embeddingDimension := by
  have hmem_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
      (hmS : S.numericalMultiplicity = m) (r i j : Fin (m - 1))
      (hij_eq : (i.val + 1 + (j.val + 1)) % m = r.val + 1) :
      S.aperyMin m (r.val + 1) < S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1) ↔
        KunzConstraintIndex.triangle i j (by rw [hij_eq]; exact Nat.succ_ne_zero _) ∉
          activeConstraintSet (kunzFunctional m) (aperyVector S m) := by
    have hij : (i.val + 1 + (j.val + 1)) % m ≠ 0 := by rw [hij_eq]; exact Nat.succ_ne_zero _
    have hmemC : aperyVector S m ∈ kunzCone m := by
      subst hmS; exact aperyVector_mem_kunzCone hS
    have hle : S.aperyMin m (r.val + 1) ≤ S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1) := by
      have htri := ((mem_kunzCone_iff m (aperyVector S m)).mp hmemC).right i j hij
      have hr_eq : (⟨(i.val + 1 + (j.val + 1)) % m - 1,
          kunzSumResidue_sub_one_lt i j hij⟩ : Fin (m - 1)) = r := by
        ext; dsimp; omega
      rw [hr_eq, aperyVector_apply, aperyVector_apply, aperyVector_apply] at htri
      exact_mod_cast htri
    rw [mem_activeConstraintSet_iff, kunzFunctional_triangle, aperyVector_apply,
      aperyVector_apply, aperyVector_apply]
    have hr_eq : (⟨(i.val + 1 + (j.val + 1)) % m - 1,
        kunzSumResidue_sub_one_lt i j hij⟩ : Fin (m - 1)) = r := by
      ext; dsimp; omega
    rw [hr_eq]
    constructor
    · intro hlt heq
      have heq' : (S.aperyMin m (i.val + 1) : ℝ) + (S.aperyMin m (j.val + 1) : ℝ) =
          (S.aperyMin m (r.val + 1) : ℝ) := sub_eq_zero.mp heq
      have : S.aperyMin m (i.val + 1) + S.aperyMin m (j.val + 1) = S.aperyMin m (r.val + 1) := by
        exact_mod_cast heq'
      omega
    · intro hne
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      exact sub_eq_zero.mpr (by exact_mod_cast heq.symm)
  have hR : minGenResidues S₁ m = minGenResidues S₂ m := by
    ext r
    simp only [mem_minGenResidues_iff]
    constructor
    · intro h i j hij
      exact (hmem_iff hS₂ hm₂ r i j hij).mpr
        (hZ ▸ (hmem_iff hS₁ hm₁ r i j hij).mp (h i j hij))
    · intro h i j hij
      exact (hmem_iff hS₁ hm₁ r i j hij).mpr
        (hZ.symm ▸ (hmem_iff hS₂ hm₂ r i j hij).mp (h i j hij))
  have he₁ := (embeddingDimension_eq_one_add_card_minGenResidues hS₁ (hm₁ ▸ hm)).left
  have he₂ := (embeddingDimension_eq_one_add_card_minGenResidues hS₂ (hm₂ ▸ hm)).left
  rw [hm₁] at he₁
  rw [hm₂] at he₂
  exact ⟨hR, by rw [he₁, he₂, hR]⟩

end AperyAndMinGen

end PaperLib.NumericalSemigroup
