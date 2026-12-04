module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import PaperLib.CategoryTheory.Exact.AlmostSplit.MinimalMorphism
public import TauCeti.CategoryTheory.Exact.Stable.Pretriangulated

import Mathlib.Algebra.Field.ULift
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.Category.FGModuleCat.Frobenius
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.CategoryTheory.AlmostSplit.Equivalence
import TauCeti.CategoryTheory.Triangulated.LiftingObstruction
import TauCeti.Examples.CategoryTheory.Exact.AlmostSplit
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Auslander–Reiten Triangles in Pretriangulated and Frobenius Categories

This module develops the theory of Auslander–Reiten (almost-split) triangles in pretriangulated
categories (`PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit`) and Happel's
functorial passage from almost-split conflations in a Frobenius exact category to Auslander–Reiten
triangles in its projective stable category
(`PaperLib.CategoryTheory.ExactStructure.IsFrobenius.stableConflationTriangle_isAlmostSplit`).

In a pretriangulated category $\mathcal{C}$, we first establish the dual lifting obstruction
characterizing factorizations out of $T.\mathrm{obj}_1$ along $T.\mathrm{mor}_1$ by the vanishing
of the shifted connecting composite, together with local-endomorphism rigidity (`IsRightMinimal`
and `IsLeftMinimal`) on distinguished triangles without balancedness hypotheses. Using the
triangulated five lemma and completion on rotated triangles, we prove Happel's one-sided criteria:
a distinguished triangle whose second morphism is a sink morphism (or whose first morphism is a
source morphism) is automatically an Auslander–Reiten triangle, and when the opposite end has a
local endomorphism ring, minimality holds automatically. Consequently, every sink or source
morphism completes unconditionally to an Auslander–Reiten triangle.

We further prove sharp uniqueness of Auslander–Reiten triangles up to isomorphism at either end,
invariance under triangle isomorphisms, integral shifts, and triangulated equivalences, the
characterization of irreducible morphisms into $T.\mathrm{obj}_3$ and out of $T.\mathrm{obj}_1$ as
summand components of $T.\mathrm{mor}_2$ and $T.\mathrm{mor}_1$, and the mesh-support equivalence.
Finally, for a Frobenius exact structure $E$, the quotient functor to `E.ProjectiveStableCategory`
carries every almost-split conflation to an Auslander–Reiten triangle, witnessed positively and
negatively over dual numbers $k[\varepsilon]$. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit`: Auslander–Reiten
  (almost-split) distinguished triangles in a pretriangulated category.

## Main results

- `PaperLib.CategoryTheory.Pretriangulated.Triangle.exists_mor₁_comp_eq_iff`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.isSplitMono_mor₁_iff`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.isRightMinimal_mor₂`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.isLeftMinimal_mor₁`: dual lifting
  obstructions, splitting equivalence, and local-endomorphism right/left minimality in
  distinguished triangles.
- `PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit.isSinkMorphism_mor₂`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit.isSourceMorphism_mor₁`:
  automatic non-vanishing, end locality/indecomposability, and sink/source morphisms.
- `PaperLib.CategoryTheory.Pretriangulated.Triangle.isAlmostSplit_of_isSinkMorphism`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.isAlmostSplit_of_isSourceMorphism`,
  `PaperLib.CategoryTheory.Pretriangulated.exists_isAlmostSplit_of_isSinkMorphism`,
  `PaperLib.CategoryTheory.Pretriangulated.exists_isAlmostSplit_of_isSourceMorphism`:
  Happel's one-sided criteria and unconditional completion of sink and source morphisms.
- `PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit.exists_iso_hom₃_eq`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit.exists_iso_hom₁_eq`,
  `PaperLib.CategoryTheory.Pretriangulated.Triangle.isAlmostSplit_shift_iff`,
  `PaperLib.CategoryTheory.Functor.isAlmostSplit_mapTriangle_iff`: sharp uniqueness at both
  ends, shift and equivalence invariance, and irreducible component characterizations.
- `PaperLib.CategoryTheory.ExactStructure.IsFrobenius.stableConflationTriangle_isAlmostSplit`:
  Happel's theorem sending almost-split conflations of a Frobenius exact structure to
  Auslander–Reiten triangles in its projective stable category, with `[Nontrivial]` witnesses
  over dual numbers $k[\varepsilon]$.

## References

- M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623608`.
- D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional Algebras*,
  LMS Lecture Note Ser. **119**, Cambridge University Press, 1988.
- D. Happel, *Auslander–Reiten Triangles in Derived Categories of Finite-Dimensional Algebras*,
  Proc. Amer. Math. Soc. **112** (1991), `doi:10.1090/s0002-9939-1991-1045137-6`.
- H. Krause, *Auslander–Reiten triangles and a theorem of Zimmermann*, Bull. London Math. Soc.
  **37** (2005), `doi:10.1112/s0024609304004011`.
- H. Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  `doi:10.1017/9781108979108`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive ZeroObject

universe v v₁ v₂ u u₁ u₂

namespace PaperLib.CategoryTheory.Pretriangulated
open _root_.CategoryTheory.Pretriangulated

namespace Triangle
open _root_.CategoryTheory.Pretriangulated.Triangle
/-! ### Dual lifting obstructions and local-endomorphism rigidity -/

section EndomorphismRigidity
variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]

/-- An endomorphism of a triangle with nonzero connecting morphism that fixes the third vertex is
invertible on the first vertex whenever the first vertex has a local endomorphism ring and the
degree-one shift functor is additive. -/
theorem isIso_hom₁_of_hom₃_eq_id [∀ n : ℤ, (_root_.CategoryTheory.shiftFunctor C n).Additive]
    {T : Triangle C} [IsLocalRing (End T.obj₁)] (hw : T.mor₃ ≠ 0) (φ : T ⟶ T)
    (hφ : φ.hom₃ = 𝟙 T.obj₃) : IsIso φ.hom₁ := by
  have hz : T.mor₃ ≫ (𝟙 T.obj₁ - φ.hom₁)⟦(1 : ℤ)⟧' = 0 := by
    rw [_root_.CategoryTheory.Functor.map_sub, comp_sub, _root_.CategoryTheory.Functor.map_id,
      Category.comp_id, φ.comm₃, hφ, Category.id_comp, sub_self]
  have hnot : ¬ IsIso (𝟙 T.obj₁ - φ.hom₁) := fun _ ↦ by
    have : IsIso ((𝟙 T.obj₁ - φ.hom₁)⟦(1 : ℤ)⟧') :=
      _root_.CategoryTheory.Functor.map_isIso (_root_.CategoryTheory.shiftFunctor C (1 : ℤ)) _
    exact hw ((IsIso.comp_right_eq_zero _ _).mp hz)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (R := End T.obj₁) (.of φ.hom₁) with h | h
  · exact (isUnit_iff_isIso _).mp h
  · exact absurd ((isUnit_iff_isIso _).mp h) hnot

/-- An endomorphism of a triangle with nonzero connecting morphism that fixes the first vertex is
invertible on the third vertex whenever the third vertex has a local endomorphism ring. -/
theorem isIso_hom₃_of_hom₁_eq_id {T : Triangle C} [IsLocalRing (End T.obj₃)]
    (hw : T.mor₃ ≠ 0) (φ : T ⟶ T) (hφ : φ.hom₁ = 𝟙 T.obj₁) : IsIso φ.hom₃ := by
  have hz : (𝟙 T.obj₃ - φ.hom₃) ≫ T.mor₃ = 0 := by
    rw [sub_comp, Category.id_comp, ← φ.comm₃, hφ, _root_.CategoryTheory.Functor.map_id,
      Category.comp_id, sub_self]
  have hnot : ¬ IsIso (𝟙 T.obj₃ - φ.hom₃) := fun _ ↦
    hw ((IsIso.comp_left_eq_zero _ _).mp hz)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (R := End T.obj₃) (.of φ.hom₃) with h | h
  · exact (isUnit_iff_isIso _).mp h
  · exact absurd ((isUnit_iff_isIso _).mp h) hnot
end EndomorphismRigidity

section Pretriangulated
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (_root_.CategoryTheory.shiftFunctor C n).Additive]
  [_root_.CategoryTheory.Pretriangulated C]

/-- Dual to `CategoryTheory.Pretriangulated.Triangle.exists_comp_mor₂_eq_iff`: a morphism out of
the first object of a distinguished triangle extends across the first morphism if and only if the
composite of the connecting morphism with its shift vanishes. -/
theorem exists_mor₁_comp_eq_iff {T : Triangle C} (hT : T ∈ distTriang C)
    {W : C} (u : T.obj₁ ⟶ W) :
    (∃ g : T.obj₂ ⟶ W, T.mor₁ ≫ g = u) ↔ T.mor₃ ≫ u⟦(1 : ℤ)⟧' = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [_root_.CategoryTheory.Functor.map_comp, ← Category.assoc,
      comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
  · have hcw : mk (𝟙 W) (0 : W ⟶ 0) 0 ∈ distTriang C := contractible_distinguished W
    obtain ⟨g, hg₁, -⟩ := complete_distinguished_triangle_morphism₂ T _ hT hcw u 0 (by simp [h])
    dsimp only [mk_obj₁, mk_obj₂, mk_mor₁] at g hg₁
    exact ⟨g, by rwa [Category.comp_id] at hg₁⟩

/-- Dual to `CategoryTheory.Pretriangulated.Triangle.isSplitEpi_mor₂_iff`: the first morphism of a
distinguished triangle is a split monomorphism if and only if its connecting morphism vanishes. -/
theorem isSplitMono_mor₁_iff {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitMono T.mor₁ ↔ T.mor₃ = 0 := by
  rw [T.mor₃_eq_zero_iff_mono₁ hT]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ isSplitMono_of_mono _⟩

/-- In a distinguished triangle, the first morphism is a split monomorphism if and only if the
second morphism is a split epimorphism. -/
theorem isSplitMono_mor₁_iff_isSplitEpi_mor₂ {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitMono T.mor₁ ↔ IsSplitEpi T.mor₂ := by
  rw [isSplitMono_mor₁_iff hT, T.isSplitEpi_mor₂_iff hT]

/-- An endomorphism of a distinguished triangle with nonzero connecting morphism that fixes the
third vertex is an isomorphism of triangles whenever the first vertex has a local endomorphism
ring. -/
theorem isIso_of_hom₃_eq_id {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₁)] (hw : T.mor₃ ≠ 0) (φ : T ⟶ T) (hφ : φ.hom₃ = 𝟙 T.obj₃) :
    IsIso φ := by
  have h₁ : IsIso φ.hom₁ := isIso_hom₁_of_hom₃_eq_id hw φ hφ
  have h₃ : IsIso φ.hom₃ := hφ ▸ inferInstanceAs (IsIso (𝟙 T.obj₃))
  have h₂ : IsIso φ.hom₂ := isIso₂_of_isIso₁₃ φ hT hT h₁ h₃
  exact isIso_of_isIsos φ h₁ h₂ h₃

/-- In a distinguished triangle with nonzero connecting morphism and local first-vertex
endomorphism ring, the second morphism is right minimal: every endomorphism of the middle object
fixing `T.mor₂` under postcomposition is an isomorphism. -/
theorem isIso_of_comp_mor₂_eq {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₁)] (hw : T.mor₃ ≠ 0) {u : T.obj₂ ⟶ T.obj₂}
    (hu : u ≫ T.mor₂ = T.mor₂) : IsIso u := by
  obtain ⟨a, ha₁, ha₂⟩ := complete_distinguished_triangle_morphism₁ T T hT hT u (𝟙 T.obj₃)
    (by rw [Category.comp_id, hu])
  let φ : T ⟶ T := homMk T T a u (𝟙 T.obj₃) ha₁ (by rw [Category.comp_id, hu])
    (by simpa only [Category.id_comp] using ha₂)
  have : IsIso φ := isIso_of_hom₃_eq_id hT hw φ rfl
  exact (inferInstance : IsIso φ.hom₂)

/-- In a distinguished triangle with nonzero connecting morphism and local first-vertex
endomorphism ring, the second morphism is right minimal. -/
theorem isRightMinimal_mor₂ {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₁)] (hw : T.mor₃ ≠ 0) : IsRightMinimal T.mor₂ :=
  isRightMinimal_iff.mpr fun _ hu ↦ isIso_of_comp_mor₂_eq hT hw hu

/-- An endomorphism of a distinguished triangle with nonzero connecting morphism that fixes the
first vertex is an isomorphism of triangles whenever the third vertex has a local endomorphism
ring. -/
theorem isIso_of_hom₁_eq_id {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₃)] (hw : T.mor₃ ≠ 0) (φ : T ⟶ T) (hφ : φ.hom₁ = 𝟙 T.obj₁) :
    IsIso φ := by
  have h₁ : IsIso φ.hom₁ := hφ ▸ inferInstanceAs (IsIso (𝟙 T.obj₁))
  have h₃ : IsIso φ.hom₃ := isIso_hom₃_of_hom₁_eq_id hw φ hφ
  have h₂ : IsIso φ.hom₂ := isIso₂_of_isIso₁₃ φ hT hT h₁ h₃
  exact isIso_of_isIsos φ h₁ h₂ h₃

/-- In a distinguished triangle with nonzero connecting morphism and local third-vertex
endomorphism ring, the first morphism is left minimal: every endomorphism of the middle object
fixing `T.mor₁` under precomposition is an isomorphism. -/
theorem isIso_of_mor₁_comp_eq {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₃)] (hw : T.mor₃ ≠ 0) {u : T.obj₂ ⟶ T.obj₂}
    (hu : T.mor₁ ≫ u = T.mor₁) : IsIso u := by
  let φ : T ⟶ T := completeDistinguishedTriangleMorphism T T hT hT (𝟙 T.obj₁) u
    (by rw [Category.id_comp, hu])
  have : IsIso φ := isIso_of_hom₁_eq_id hT hw φ rfl
  exact (inferInstance : IsIso φ.hom₂)

/-- In a distinguished triangle with nonzero connecting morphism and local third-vertex
endomorphism ring, the first morphism is left minimal. -/
theorem isLeftMinimal_mor₁ {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₃)] (hw : T.mor₃ ≠ 0) : IsLeftMinimal T.mor₁ :=
  isLeftMinimal_iff.mpr fun _ hu ↦ isIso_of_mor₁_comp_eq hT hw hu

/-! ### Auslander–Reiten triangles and basic structural properties -/

/-- An **Auslander–Reiten triangle** (or **almost-split triangle**) in a pretriangulated category
is a distinguished triangle `T` whose first morphism `T.mor₁` is left almost split and whose
second morphism `T.mor₂` is right almost split. -/
structure IsAlmostSplit (T : Triangle C) : Prop where
  /-- An Auslander–Reiten triangle is distinguished. -/
  distinguished : T ∈ distTriang C
  /-- Its first morphism is left almost split. -/
  isLeftAlmostSplit_mor₁ : TauCeti.IsLeftAlmostSplit T.mor₁
  /-- Its second morphism is right almost split. -/
  isRightAlmostSplit_mor₂ : TauCeti.IsRightAlmostSplit T.mor₂

/-- Definitional equality for
`PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit`. -/
lemma isAlmostSplit_def (T : Triangle C) :
    IsAlmostSplit T = (T ∈ distTriang C ∧ TauCeti.IsLeftAlmostSplit T.mor₁ ∧
      TauCeti.IsRightAlmostSplit T.mor₂) :=
  propext ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Introduction and elimination rule for
`PaperLib.CategoryTheory.Pretriangulated.Triangle.IsAlmostSplit`. -/
theorem isAlmostSplit_iff (T : Triangle C) :
    IsAlmostSplit T ↔ T ∈ distTriang C ∧ TauCeti.IsLeftAlmostSplit T.mor₁ ∧
      TauCeti.IsRightAlmostSplit T.mor₂ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsAlmostSplit
variable {T T' : Triangle C}

/-- The connecting morphism of an Auslander–Reiten triangle is nonzero. -/
theorem mor₃_ne_zero (hT : IsAlmostSplit T) : T.mor₃ ≠ 0 :=
  fun h ↦ hT.isRightAlmostSplit_mor₂.not_isSplitEpi ((T.isSplitEpi_mor₂_iff hT.distinguished).mpr h)

/-- The first object of an Auslander–Reiten triangle is nonzero. -/
theorem not_isZero_obj₁ (hT : IsAlmostSplit T) : ¬ IsZero T.obj₁ :=
  fun h ↦ hT.mor₃_ne_zero ((T.isZero₁_iff hT.distinguished).mp h).2

/-- The third object of an Auslander–Reiten triangle is nonzero. -/
theorem not_isZero_obj₃ (hT : IsAlmostSplit T) : ¬ IsZero T.obj₃ :=
  fun h ↦ hT.mor₃_ne_zero ((T.isZero₃_iff hT.distinguished).mp h).2

/-- The middle object of an Auslander–Reiten triangle is zero if and only if its connecting
morphism is an isomorphism (for instance in `k ⟶ 0 ⟶ k ⟶ k⟦1⟧` in the stable module category of
dual numbers `k[ε]`). -/
theorem isZero_obj₂_iff_isIso_mor₃ (hT : IsAlmostSplit T) :
    IsZero T.obj₂ ↔ IsIso T.mor₃ :=
  T.isZero₂_iff_isIso₃ hT.distinguished

/-- The first object of an Auslander–Reiten triangle has a local endomorphism ring. -/
theorem isLocalRing_end_obj₁ (hT : IsAlmostSplit T) : IsLocalRing (End T.obj₁) :=
  hT.isLeftAlmostSplit_mor₁.isLocalRing_end

/-- The third object of an Auslander–Reiten triangle has a local endomorphism ring. -/
theorem isLocalRing_end_obj₃ (hT : IsAlmostSplit T) : IsLocalRing (End T.obj₃) :=
  hT.isRightAlmostSplit_mor₂.isLocalRing_end

/-- The first object of an Auslander–Reiten triangle is indecomposable. -/
theorem indecomposable_obj₁ (hT : IsAlmostSplit T) : Indecomposable T.obj₁ :=
  hT.isLeftAlmostSplit_mor₁.indecomposable

/-- The third object of an Auslander–Reiten triangle is indecomposable. -/
theorem indecomposable_obj₃ (hT : IsAlmostSplit T) : Indecomposable T.obj₃ :=
  hT.isRightAlmostSplit_mor₂.indecomposable

/-- The second morphism of an Auslander–Reiten triangle is automatically right minimal, with no
external locality assumption. -/
theorem isIso_of_comp_mor₂_eq (hT : IsAlmostSplit T) {u : T.obj₂ ⟶ T.obj₂}
    (hu : u ≫ T.mor₂ = T.mor₂) : IsIso u := by
  have := hT.isLocalRing_end_obj₁
  exact Triangle.isIso_of_comp_mor₂_eq hT.distinguished hT.mor₃_ne_zero hu

/-- The first morphism of an Auslander–Reiten triangle is automatically left minimal, with no
external locality assumption. -/
theorem isIso_of_mor₁_comp_eq (hT : IsAlmostSplit T) {u : T.obj₂ ⟶ T.obj₂}
    (hu : T.mor₁ ≫ u = T.mor₁) : IsIso u := by
  have := hT.isLocalRing_end_obj₃
  exact Triangle.isIso_of_mor₁_comp_eq hT.distinguished hT.mor₃_ne_zero hu

/-- The second morphism of an Auslander–Reiten triangle is right minimal. -/
theorem isRightMinimal_mor₂ (hT : IsAlmostSplit T) : IsRightMinimal T.mor₂ :=
  have := hT.isLocalRing_end_obj₁
  Triangle.isRightMinimal_mor₂ hT.distinguished hT.mor₃_ne_zero

/-- The second morphism of an Auslander–Reiten triangle is a sink morphism. -/
theorem isSinkMorphism_mor₂ (hT : IsAlmostSplit T) : IsSinkMorphism T.mor₂ :=
  isSinkMorphism_iff.mpr ⟨hT.isRightMinimal_mor₂, hT.isRightAlmostSplit_mor₂⟩

/-- The first morphism of an Auslander–Reiten triangle is left minimal. -/
theorem isLeftMinimal_mor₁ (hT : IsAlmostSplit T) : IsLeftMinimal T.mor₁ :=
  have := hT.isLocalRing_end_obj₃
  Triangle.isLeftMinimal_mor₁ hT.distinguished hT.mor₃_ne_zero

/-- The first morphism of an Auslander–Reiten triangle is a source morphism. -/
theorem isSourceMorphism_mor₁ (hT : IsAlmostSplit T) : IsSourceMorphism T.mor₁ :=
  isSourceMorphism_iff.mpr ⟨hT.isLeftMinimal_mor₁, hT.isLeftAlmostSplit_mor₁⟩
end IsAlmostSplit

/-! ### Happel's one-sided criteria and completion of sink/source morphisms -/

/-- In a distinguished triangle whose second morphism is right almost split and right minimal, the
first morphism is left almost split, without any locality assumption on endomorphism rings. -/
theorem isLeftAlmostSplit_of_isRightAlmostSplit_of_minimal {T : Triangle C}
    (hT : T ∈ distTriang C) (hg : TauCeti.IsRightAlmostSplit T.mor₂)
    (hmin : ∀ u : T.obj₂ ⟶ T.obj₂, u ≫ T.mor₂ = T.mor₂ → IsIso u) :
    TauCeti.IsLeftAlmostSplit T.mor₁ := by
  refine TauCeti.isLeftAlmostSplit_iff.mpr ⟨fun hf ↦
    hg.not_isSplitEpi ((isSplitMono_mor₁_iff_isSplitEpi_mor₂ hT).mp hf), fun W v hv ↦ ?_⟩
  obtain ⟨Q, f', g', hT'⟩ := distinguished_cocone_triangle₂ (T.mor₃ ≫ v⟦(1 : ℤ)⟧')
  obtain ⟨α, hα₁, hα₂⟩ := complete_distinguished_triangle_morphism₂ T _ hT hT' v (𝟙 T.obj₃)
    (by simp)
  dsimp only [mk_obj₁, mk_obj₂, mk_obj₃, mk_mor₁, mk_mor₂, mk_mor₃] at α hα₁ hα₂
  by_cases hg' : IsSplitEpi g'
  · exact (exists_mor₁_comp_eq_iff hT v).mpr ((isSplitEpi_mor₂_iff hT').mp hg')
  · obtain ⟨t, ht⟩ := hg.factors Q g' hg'
    have hαt : (α ≫ t) ≫ T.mor₂ = T.mor₂ := by
      rw [Category.assoc, ht, ← hα₂, Category.comp_id]
    have hIso₂ : IsIso (α ≫ t) := hmin (α ≫ t) hαt
    obtain ⟨r, hr₁, hr₂⟩ := complete_distinguished_triangle_morphism₁ _ T hT' hT t (𝟙 T.obj₃)
      (by simp [ht])
    dsimp only [mk_obj₁, mk_obj₂, mk_obj₃, mk_mor₁, mk_mor₂, mk_mor₃] at r hr₁ hr₂
    let ψ : T ⟶ T := homMk T T (v ≫ r) (α ≫ t) (𝟙 T.obj₃)
      (by rw [← Category.assoc, hα₁, Category.assoc, hr₁, Category.assoc])
      (by rw [Category.comp_id, hαt])
      (by rw [_root_.CategoryTheory.Functor.map_comp, ← Category.assoc, hr₂])
    have : IsIso ψ.hom₁ := isIso₁_of_isIso₂₃ ψ hT hT hIso₂ (inferInstanceAs (IsIso (𝟙 T.obj₃)))
    have : IsIso (v ≫ r) := this
    exact (hv (IsSplitMono.mk' ⟨r ≫ inv (v ≫ r), by simp [← Category.assoc]⟩)).elim

/-- **Happel's right-handed criterion**: a distinguished triangle whose second morphism is right
almost split and right minimal is an Auslander–Reiten triangle. -/
theorem isAlmostSplit_of_isRightAlmostSplit_of_minimal {T : Triangle C}
    (hT : T ∈ distTriang C) (hg : TauCeti.IsRightAlmostSplit T.mor₂)
    (hmin : ∀ u : T.obj₂ ⟶ T.obj₂, u ≫ T.mor₂ = T.mor₂ → IsIso u) :
    IsAlmostSplit T :=
  ⟨hT, isLeftAlmostSplit_of_isRightAlmostSplit_of_minimal hT hg hmin, hg⟩

/-- **Happel's right-handed sink criterion**: a distinguished triangle whose second morphism is a
sink morphism is an Auslander–Reiten triangle. -/
theorem isAlmostSplit_of_isSinkMorphism {T : Triangle C} (hT : T ∈ distTriang C)
    (hg : IsSinkMorphism T.mor₂) : IsAlmostSplit T :=
  isAlmostSplit_of_isRightAlmostSplit_of_minimal hT hg.isRightAlmostSplit
    fun _ hu ↦ hg.isRightMinimal.isIso_of_comp_eq hu

/-- In a distinguished triangle whose first morphism is left almost split and left minimal, the
second morphism is right almost split, without any locality assumption on endomorphism rings. -/
theorem isRightAlmostSplit_of_isLeftAlmostSplit_of_minimal {T : Triangle C}
    (hT : T ∈ distTriang C) (hf : TauCeti.IsLeftAlmostSplit T.mor₁)
    (hmin : ∀ u : T.obj₂ ⟶ T.obj₂, T.mor₁ ≫ u = T.mor₁ → IsIso u) :
    TauCeti.IsRightAlmostSplit T.mor₂ := by
  refine TauCeti.isRightAlmostSplit_iff.mpr ⟨fun hg ↦
    hf.not_isSplitMono ((isSplitMono_mor₁_iff_isSplitEpi_mor₂ hT).mpr hg), fun W u hu ↦ ?_⟩
  obtain ⟨Q, f', g', hT'⟩ := distinguished_cocone_triangle₂ (u ≫ T.mor₃)
  obtain ⟨α, hα₁, hα₂⟩ := complete_distinguished_triangle_morphism₂ _ T hT' hT (𝟙 T.obj₁) u
    (by simp)
  dsimp only [mk_obj₁, mk_obj₂, mk_obj₃, mk_mor₁, mk_mor₂, mk_mor₃] at α hα₁ hα₂
  by_cases hf' : IsSplitMono f'
  · exact (T.exists_comp_mor₂_eq_iff hT u).mpr ((isSplitMono_mor₁_iff hT').mp hf')
  · obtain ⟨t, ht⟩ := hf.factors Q f' hf'
    have htα : T.mor₁ ≫ (t ≫ α) = T.mor₁ := by
      rw [← Category.assoc, ht, hα₁, Category.id_comp]
    have hIso₂ : IsIso (t ≫ α) := hmin (t ≫ α) htα
    obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism T _ hT hT' (𝟙 T.obj₁) t
      (by simp [ht])
    dsimp only [mk_obj₁, mk_obj₂, mk_obj₃, mk_mor₁, mk_mor₂, mk_mor₃] at c hc₁ hc₂
    let ψ : T ⟶ T := homMk T T (𝟙 T.obj₁) (t ≫ α) (c ≫ u)
      (by rw [Category.id_comp, htα])
      (by rw [← Category.assoc, hc₁, Category.assoc, hα₂, Category.assoc])
      (by rw [Category.assoc, ← hc₂])
    have : IsIso ψ.hom₃ := isIso₃_of_isIso₁₂ ψ hT hT (inferInstanceAs (IsIso (𝟙 T.obj₁))) hIso₂
    have : IsIso (c ≫ u) := this
    exact (hu (IsSplitEpi.mk' ⟨inv (c ≫ u) ≫ c, by simp [Category.assoc]⟩)).elim

/-- **Happel's left-handed criterion**: a distinguished triangle whose first morphism is left
almost split and left minimal is an Auslander–Reiten triangle. -/
theorem isAlmostSplit_of_isLeftAlmostSplit_of_minimal {T : Triangle C}
    (hT : T ∈ distTriang C) (hf : TauCeti.IsLeftAlmostSplit T.mor₁)
    (hmin : ∀ u : T.obj₂ ⟶ T.obj₂, T.mor₁ ≫ u = T.mor₁ → IsIso u) :
    IsAlmostSplit T :=
  ⟨hT, hf, isRightAlmostSplit_of_isLeftAlmostSplit_of_minimal hT hf hmin⟩

/-- **Happel's left-handed source criterion**: a distinguished triangle whose first morphism is a
source morphism is an Auslander–Reiten triangle. -/
theorem isAlmostSplit_of_isSourceMorphism {T : Triangle C} (hT : T ∈ distTriang C)
    (hf : IsSourceMorphism T.mor₁) : IsAlmostSplit T :=
  isAlmostSplit_of_isLeftAlmostSplit_of_minimal hT hf.isLeftAlmostSplit
    fun _ hu ↦ hf.isLeftMinimal.isIso_of_comp_eq hu

/-- A distinguished triangle whose first object has a local endomorphism ring is an
Auslander–Reiten triangle if and only if its second morphism is right almost split. -/
theorem isAlmostSplit_iff_isRightAlmostSplit {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₁)] :
    IsAlmostSplit T ↔ TauCeti.IsRightAlmostSplit T.mor₂ := by
  refine ⟨fun h ↦ h.isRightAlmostSplit_mor₂, fun hg ↦ ?_⟩
  have hw : T.mor₃ ≠ 0 := fun h ↦ hg.not_isSplitEpi ((T.isSplitEpi_mor₂_iff hT).mpr h)
  exact isAlmostSplit_of_isRightAlmostSplit_of_minimal hT hg
    (fun _ hu ↦ isIso_of_comp_mor₂_eq hT hw hu)

/-- The second morphism of a distinguished triangle is right almost split if and only if the
connecting morphism is nonzero and annihilates every morphism into the third object that is not a
split epimorphism. -/
theorem isRightAlmostSplit_mor₂_iff_mor₃ {T : Triangle C} (hT : T ∈ distTriang C) :
    TauCeti.IsRightAlmostSplit T.mor₂ ↔
      T.mor₃ ≠ 0 ∧ ∀ (W : C) (u : W ⟶ T.obj₃), ¬ IsSplitEpi u → u ≫ T.mor₃ = 0 := by
  simp only [TauCeti.isRightAlmostSplit_iff, T.isSplitEpi_mor₂_iff hT, ne_eq,
    T.exists_comp_mor₂_eq_iff hT]

/-- Connecting-morphism criterion for Auslander–Reiten triangles with local first-vertex
endomorphism ring. -/
theorem isAlmostSplit_iff_mor₃_of_isLocalRing_obj₁ {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₁)] :
    IsAlmostSplit T ↔
      T.mor₃ ≠ 0 ∧ ∀ (W : C) (u : W ⟶ T.obj₃), ¬ IsSplitEpi u → u ≫ T.mor₃ = 0 :=
  (isAlmostSplit_iff_isRightAlmostSplit hT).trans (isRightAlmostSplit_mor₂_iff_mor₃ hT)

/-- A distinguished triangle whose third object has a local endomorphism ring is an
Auslander–Reiten triangle if and only if its first morphism is left almost split. -/
theorem isAlmostSplit_iff_isLeftAlmostSplit {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₃)] :
    IsAlmostSplit T ↔ TauCeti.IsLeftAlmostSplit T.mor₁ := by
  refine ⟨fun h ↦ h.isLeftAlmostSplit_mor₁, fun hf ↦ ?_⟩
  have hw : T.mor₃ ≠ 0 := fun h ↦ hf.not_isSplitMono ((isSplitMono_mor₁_iff hT).mpr h)
  exact isAlmostSplit_of_isLeftAlmostSplit_of_minimal hT hf
    (fun _ hu ↦ isIso_of_mor₁_comp_eq hT hw hu)

/-- The first morphism of a distinguished triangle is left almost split if and only if the
connecting morphism is nonzero and is annihilated by the shift of every morphism out of the first
object that is not a split monomorphism. -/
theorem isLeftAlmostSplit_mor₁_iff_mor₃ {T : Triangle C} (hT : T ∈ distTriang C) :
    TauCeti.IsLeftAlmostSplit T.mor₁ ↔
      T.mor₃ ≠ 0 ∧ ∀ (W : C) (v : T.obj₁ ⟶ W), ¬ IsSplitMono v → T.mor₃ ≫ v⟦(1 : ℤ)⟧' = 0 := by
  simp only [TauCeti.isLeftAlmostSplit_iff, isSplitMono_mor₁_iff hT, ne_eq,
    exists_mor₁_comp_eq_iff hT]

/-- Connecting-morphism criterion for Auslander–Reiten triangles with local third-vertex
endomorphism ring. -/
theorem isAlmostSplit_iff_mor₃_of_isLocalRing_obj₃ {T : Triangle C} (hT : T ∈ distTriang C)
    [IsLocalRing (End T.obj₃)] :
    IsAlmostSplit T ↔
      T.mor₃ ≠ 0 ∧ ∀ (W : C) (v : T.obj₁ ⟶ W), ¬ IsSplitMono v → T.mor₃ ≫ v⟦(1 : ℤ)⟧' = 0 :=
  (isAlmostSplit_iff_isLeftAlmostSplit hT).trans (isLeftAlmostSplit_mor₁_iff_mor₃ hT)

/-! ### Uniqueness, invariance, and irreducible components -/

namespace IsAlmostSplit
variable {T T' : Triangle C}

/-- Any isomorphism between the third vertices of two Auslander–Reiten triangles extends to a
morphism of triangles. -/
theorem exists_hom_hom₃_eq (hT : IsAlmostSplit T) (hT' : IsAlmostSplit T')
    (e : T.obj₃ ≅ T'.obj₃) : ∃ φ : T ⟶ T', φ.hom₃ = e.hom := by
  have hnot : ¬ IsSplitEpi (T.mor₂ ≫ e.hom) :=
    (hT.isRightAlmostSplit_mor₂.comp_iso e.hom).not_isSplitEpi
  obtain ⟨b, hb⟩ := hT'.isRightAlmostSplit_mor₂.factors T.obj₂ (T.mor₂ ≫ e.hom) hnot
  obtain ⟨a, ha₁, ha₂⟩ := complete_distinguished_triangle_morphism₁ T T'
    hT.distinguished hT'.distinguished b e.hom hb.symm
  exact ⟨homMk T T' a b e.hom ha₁ hb.symm ha₂, rfl⟩

/-- **Sharp right-end uniqueness**: any morphism between Auslander–Reiten triangles whose third
component is an isomorphism is an isomorphism of triangles. -/
theorem isIso_of_isIso_hom₃ (hT : IsAlmostSplit T) (hT' : IsAlmostSplit T')
    (φ : T ⟶ T') [IsIso φ.hom₃] : IsIso φ := by
  have := hT.isLocalRing_end_obj₁
  obtain ⟨ψ, hψ⟩ := hT'.exists_hom_hom₃_eq hT (asIso φ.hom₃).symm
  have hcomp : IsIso (φ ≫ ψ).hom₁ :=
    Triangle.isIso_hom₁_of_hom₃_eq_id hT.mor₃_ne_zero (φ ≫ ψ) (by simp [hψ])
  rw [comp_hom₁] at hcomp
  have : IsSplitMono φ.hom₁ := TauCeti.isSplitMono_of_isSplitMono_comp φ.hom₁ ψ.hom₁
  have h₁ : IsIso φ.hom₁ := hT'.isLeftAlmostSplit_mor₁.isIso_of_isSplitMono_of_comm
    hT.isLeftAlmostSplit_mor₁.not_isSplitMono φ.hom₁ φ.hom₂ φ.comm₁
  have h₂ : IsIso φ.hom₂ := isIso₂_of_isIso₁₃ φ hT.distinguished hT'.distinguished h₁ inferInstance
  exact isIso_of_isIsos φ h₁ h₂ inferInstance

/-- **Uniqueness of the Auslander–Reiten triangle ending at a given object**: any isomorphism
between the third vertices of two Auslander–Reiten triangles lifts to an isomorphism of
triangles. -/
theorem exists_iso_hom₃_eq (hT : IsAlmostSplit T) (hT' : IsAlmostSplit T')
    (e : T.obj₃ ≅ T'.obj₃) : ∃ f : T ≅ T', f.hom.hom₃ = e.hom := by
  obtain ⟨φ, hφ⟩ := hT.exists_hom_hom₃_eq hT' e
  have : IsIso φ.hom₃ := hφ ▸ inferInstanceAs (IsIso e.hom)
  have := hT.isIso_of_isIso_hom₃ hT' φ
  exact ⟨asIso φ, hφ⟩

/-- Any isomorphism between the first vertices of two Auslander–Reiten triangles extends to a
morphism of triangles. -/
theorem exists_hom_hom₁_eq (hT : IsAlmostSplit T) (hT' : IsAlmostSplit T')
    (e : T.obj₁ ≅ T'.obj₁) : ∃ φ : T ⟶ T', φ.hom₁ = e.hom := by
  have hnot : ¬ IsSplitMono (e.hom ≫ T'.mor₁) :=
    (hT'.isLeftAlmostSplit_mor₁.iso_comp e.hom).not_isSplitMono
  obtain ⟨b, hb⟩ := hT.isLeftAlmostSplit_mor₁.factors T'.obj₂ (e.hom ≫ T'.mor₁) hnot
  exact ⟨completeDistinguishedTriangleMorphism T T' hT.distinguished hT'.distinguished
    e.hom b hb, rfl⟩

/-- **Sharp left-end uniqueness**: any morphism between Auslander–Reiten triangles whose first
component is an isomorphism is an isomorphism of triangles. -/
theorem isIso_of_isIso_hom₁ (hT : IsAlmostSplit T) (hT' : IsAlmostSplit T')
    (φ : T ⟶ T') [IsIso φ.hom₁] : IsIso φ := by
  have := hT'.isLocalRing_end_obj₃
  obtain ⟨ψ, hψ⟩ := hT'.exists_hom_hom₁_eq hT (asIso φ.hom₁).symm
  have hcomp : IsIso (ψ ≫ φ).hom₃ :=
    Triangle.isIso_hom₃_of_hom₁_eq_id hT'.mor₃_ne_zero (ψ ≫ φ) (by simp [hψ])
  rw [comp_hom₃] at hcomp
  have : IsSplitEpi φ.hom₃ := TauCeti.isSplitEpi_of_isSplitEpi_comp ψ.hom₃ φ.hom₃
  have h₃ : IsIso φ.hom₃ := hT.isRightAlmostSplit_mor₂.isIso_of_isSplitEpi_of_comm
    hT'.isRightAlmostSplit_mor₂.not_isSplitEpi φ.hom₂ φ.hom₃ φ.comm₂
  have h₂ : IsIso φ.hom₂ := isIso₂_of_isIso₁₃ φ hT.distinguished hT'.distinguished inferInstance h₃
  exact isIso_of_isIsos φ inferInstance h₂ h₃

/-- **Uniqueness of the Auslander–Reiten triangle starting at a given object**: any isomorphism
between the first vertices of two Auslander–Reiten triangles lifts to an isomorphism of
triangles. -/
theorem exists_iso_hom₁_eq (hT : IsAlmostSplit T) (hT' : IsAlmostSplit T')
    (e : T.obj₁ ≅ T'.obj₁) : ∃ f : T ≅ T', f.hom.hom₁ = e.hom := by
  obtain ⟨φ, hφ⟩ := hT.exists_hom_hom₁_eq hT' e
  have : IsIso φ.hom₁ := hφ ▸ inferInstanceAs (IsIso e.hom)
  have := hT.isIso_of_isIso_hom₁ hT' φ
  exact ⟨asIso φ, hφ⟩

/-- Being an Auslander–Reiten triangle is preserved under isomorphisms of triangles. -/
theorem of_iso (hT : IsAlmostSplit T) (e : T ≅ T') : IsAlmostSplit T' where
  distinguished := isomorphic_distinguished _ hT.distinguished _ e.symm
  isLeftAlmostSplit_mor₁ := by
    have h : inv e.hom.hom₁ ≫ T.mor₁ ≫ e.hom.hom₂ = T'.mor₁ := by
      rw [e.hom.comm₁, IsIso.inv_hom_id_assoc]
    exact h ▸ (hT.isLeftAlmostSplit_mor₁.comp_iso e.hom.hom₂).iso_comp (inv e.hom.hom₁)
  isRightAlmostSplit_mor₂ := by
    have h : inv e.hom.hom₂ ≫ T.mor₂ ≫ e.hom.hom₃ = T'.mor₂ := by
      rw [e.hom.comm₂, IsIso.inv_hom_id_assoc]
    exact h ▸ (hT.isRightAlmostSplit_mor₂.comp_iso e.hom.hom₃).iso_comp (inv e.hom.hom₂)

/-- Restricting the second morphism of an Auslander–Reiten triangle along a split monomorphism out
of a nonzero object produces an irreducible morphism. -/
theorem isIrreducibleMorphism_comp_mor₂ (hT : IsAlmostSplit T) {W : C}
    (hW : ¬ IsZero W) (i : W ⟶ T.obj₂) [IsSplitMono i] :
    TauCeti.IsIrreducibleMorphism (i ≫ T.mor₂) := by
  have := hT.isLocalRing_end_obj₃
  apply hT.isRightAlmostSplit_mor₂.isIrreducibleMorphism_comp_of_isSplitMono
    (fun _ hu ↦ hT.isIso_of_comp_mor₂_eq hu) i
  have hrad := TauCeti.comp_mem_jacobsonRadical_left i
    (TauCeti.mem_jacobsonRadical_iff_not_isSplitEpi.mpr hT.isRightAlmostSplit_mor₂.not_isSplitEpi)
  exact fun _ ↦ hW (TauCeti.isZero_of_isSplitMono_of_mem_jacobsonRadical hrad)

/-- Projecting the first morphism of an Auslander–Reiten triangle along a split epimorphism onto a
nonzero object produces an irreducible morphism. -/
theorem isIrreducibleMorphism_mor₁_comp (hT : IsAlmostSplit T) {W : C}
    (hW : ¬ IsZero W) (p : T.obj₂ ⟶ W) [IsSplitEpi p] :
    TauCeti.IsIrreducibleMorphism (T.mor₁ ≫ p) := by
  have := hT.isLocalRing_end_obj₁
  apply hT.isLeftAlmostSplit_mor₁.isIrreducibleMorphism_comp_of_isSplitEpi
    (fun _ hu ↦ hT.isIso_of_mor₁_comp_eq hu) p
  have hrad := TauCeti.comp_mem_jacobsonRadical_right
    (TauCeti.mem_jacobsonRadical_iff_not_isSplitMono.mpr
      hT.isLeftAlmostSplit_mor₁.not_isSplitMono) p
  exact fun _ ↦ hW (TauCeti.isZero_of_isSplitEpi_of_mem_jacobsonRadical hrad)

/-- A morphism from a nonzero object into the third vertex of an Auslander–Reiten triangle is
irreducible if and only if it restricts `T.mor₂` to a direct summand of the middle object. -/
theorem isIrreducibleMorphism_iff_exists_isSplitMono (hT : IsAlmostSplit T) {W : C}
    (hW : ¬ IsZero W) (g : W ⟶ T.obj₃) :
    TauCeti.IsIrreducibleMorphism g ↔ ∃ i : W ⟶ T.obj₂, IsSplitMono i ∧ i ≫ T.mor₂ = g :=
  ⟨hT.isRightAlmostSplit_mor₂.exists_isSplitMono_of_isIrreducibleMorphism,
    fun ⟨i, _, h⟩ ↦ h ▸ hT.isIrreducibleMorphism_comp_mor₂ hW i⟩

/-- A morphism from the first vertex of an Auslander–Reiten triangle into a nonzero object is
irreducible if and only if it projects `T.mor₁` onto a direct summand of the middle object. -/
theorem isIrreducibleMorphism_iff_exists_isSplitEpi (hT : IsAlmostSplit T) {W : C}
    (hW : ¬ IsZero W) (f : T.obj₁ ⟶ W) :
    TauCeti.IsIrreducibleMorphism f ↔ ∃ p : T.obj₂ ⟶ W, IsSplitEpi p ∧ T.mor₁ ≫ p = f :=
  ⟨hT.isLeftAlmostSplit_mor₁.exists_isSplitEpi_of_isIrreducibleMorphism,
    fun ⟨p, _, h⟩ ↦ h ▸ hT.isIrreducibleMorphism_mor₁_comp hW p⟩

/-- **Support of the Auslander–Reiten mesh relation in a pretriangulated category**: any object `W`
admits an irreducible morphism into `T.obj₃` if and only if it admits an irreducible morphism out
of `T.obj₁`. -/
theorem exists_isIrreducibleMorphism_into_iff_out_of (hT : IsAlmostSplit T) (W : C) :
    (∃ g : W ⟶ T.obj₃, TauCeti.IsIrreducibleMorphism g) ↔
      ∃ f : T.obj₁ ⟶ W, TauCeti.IsIrreducibleMorphism f := by
  by_cases hW : IsZero W
  · exact ⟨fun ⟨g, hg⟩ ↦ (hg.ne_zero (hW.eq_of_src g 0)).elim,
      fun ⟨f, hf⟩ ↦ (hf.ne_zero (hW.eq_of_tgt f 0)).elim⟩
  · refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
    · obtain ⟨i, _, -⟩ := hT.isRightAlmostSplit_mor₂.exists_isSplitMono_of_isIrreducibleMorphism hg
      exact ⟨T.mor₁ ≫ retraction i, hT.isIrreducibleMorphism_mor₁_comp hW (retraction i)⟩
    · obtain ⟨p, _, -⟩ := hT.isLeftAlmostSplit_mor₁.exists_isSplitEpi_of_isIrreducibleMorphism hf
      exact ⟨section_ p ≫ T.mor₂, hT.isIrreducibleMorphism_comp_mor₂ hW (section_ p)⟩
end IsAlmostSplit

/-- Being an Auslander–Reiten triangle is invariant under triangle isomorphism. -/
theorem isAlmostSplit_iff_of_iso {T T' : Triangle C} (e : T ≅ T') :
    IsAlmostSplit T ↔ IsAlmostSplit T' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private def negOnePowIso (X : C) (n : ℤ) : X ≅ X where
  hom := n.negOnePow • 𝟙 X
  inv := n.negOnePow • 𝟙 X
  hom_inv_id := by
    rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.id_comp, smul_smul,
      Int.units_mul_self, one_smul]
  inv_hom_id := by
    rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.id_comp, smul_smul,
      Int.units_mul_self, one_smul]

/-- Shifting a triangle by any integer preserves and reflects the Auslander–Reiten property. -/
theorem isAlmostSplit_shift_iff {T : Triangle C} (n : ℤ) :
    IsAlmostSplit ((_root_.CategoryTheory.Pretriangulated.Triangle.shiftFunctor C n).obj T) ↔
      IsAlmostSplit T := by
  have hshift :
      (_root_.CategoryTheory.Pretriangulated.Triangle.shiftFunctor C n).obj T =
        mk (n.negOnePow • T.mor₁⟦n⟧') (n.negOnePow • T.mor₂⟦n⟧')
          (n.negOnePow • T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁) :=
    shiftFunctor_obj C n T
  let e : mk (n.negOnePow • T.mor₁⟦n⟧') (n.negOnePow • T.mor₂⟦n⟧')
        (n.negOnePow • T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁) ≅
      mk (T.mor₁⟦n⟧') (T.mor₂⟦n⟧')
        (n.negOnePow • T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁) :=
    isoMk _ _ (Iso.refl _) (negOnePowIso (T.obj₂⟦n⟧) n) (Iso.refl _)
      (by dsimp [negOnePowIso]; rw [Category.id_comp, Linear.comp_units_smul, Category.comp_id,
        smul_smul, Int.units_mul_self, one_smul])
      (by dsimp [negOnePowIso]; rw [Category.comp_id, Linear.units_smul_comp, Category.id_comp])
      (by dsimp; rw [_root_.CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  have hdist :
      ((_root_.CategoryTheory.Pretriangulated.Triangle.shiftFunctor C n).obj T) ∈ distTriang C ↔
        T ∈ distTriang C :=
    T.shift_distinguished_iff n
  rw [hshift] at hdist ⊢
  rw [isAlmostSplit_iff_of_iso e]
  refine ⟨fun h ↦ ⟨hdist.mp (isomorphic_distinguished _ h.distinguished _ e), ?_, ?_⟩,
    fun h ↦ ⟨isomorphic_distinguished _ (hdist.mpr h.distinguished) _ e.symm, ?_, ?_⟩⟩
  · exact ((_root_.CategoryTheory.shiftFunctor C n).isLeftAlmostSplit_map_iff T.mor₁).mp
      h.isLeftAlmostSplit_mor₁
  · exact ((_root_.CategoryTheory.shiftFunctor C n).isRightAlmostSplit_map_iff T.mor₂).mp
      h.isRightAlmostSplit_mor₂
  · exact ((_root_.CategoryTheory.shiftFunctor C n).isLeftAlmostSplit_map_iff T.mor₁).mpr
      h.isLeftAlmostSplit_mor₁
  · exact ((_root_.CategoryTheory.shiftFunctor C n).isRightAlmostSplit_map_iff T.mor₂).mpr
      h.isRightAlmostSplit_mor₂

/-- Explicit `Triangle.mk` form of `isAlmostSplit_shift_iff`. -/
@[simp] theorem isAlmostSplit_mk_shift_iff {T : Triangle C} (n : ℤ) :
    IsAlmostSplit (mk (n.negOnePow • T.mor₁⟦n⟧') (n.negOnePow • T.mor₂⟦n⟧')
      (n.negOnePow • T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁)) ↔
      IsAlmostSplit T :=
  isAlmostSplit_shift_iff n
end Pretriangulated
end Triangle

section Pretriangulated
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (_root_.CategoryTheory.shiftFunctor C n).Additive]
  [_root_.CategoryTheory.Pretriangulated C]

/-- A contractible triangle `X ⟶ X ⟶ 0 ⟶ X⟦1⟧` is never an Auslander–Reiten triangle. -/
@[simp] theorem not_isAlmostSplit_contractible (X : C) :
    ¬ Triangle.IsAlmostSplit (contractibleTriangle X) :=
  fun h ↦ h.mor₃_ne_zero rfl

/-- **Unconditional completion of a sink morphism**: in a pretriangulated category, every right
minimal right almost-split morphism completes to an Auslander–Reiten triangle without any
non-projectivity hypothesis. -/
theorem exists_isAlmostSplit_of_isRightAlmostSplit_of_minimal {Y Z : C} {g : Y ⟶ Z}
    (hg : TauCeti.IsRightAlmostSplit g) (hmin : ∀ u : Y ⟶ Y, u ≫ g = g → IsIso u) :
    ∃ (X : C) (f : X ⟶ Y) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.IsAlmostSplit (_root_.CategoryTheory.Pretriangulated.Triangle.mk f g w) := by
  obtain ⟨X, f, w, hT⟩ := distinguished_cocone_triangle₁ g
  exact ⟨X, f, w, Triangle.isAlmostSplit_of_isRightAlmostSplit_of_minimal hT hg hmin⟩

/-- **Unconditional completion of a source morphism**: in a pretriangulated category, every left
minimal left almost-split morphism completes to an Auslander–Reiten triangle without any
non-injectivity hypothesis. -/
theorem exists_isAlmostSplit_of_isLeftAlmostSplit_of_minimal {X Y : C} {f : X ⟶ Y}
    (hf : TauCeti.IsLeftAlmostSplit f) (hmin : ∀ u : Y ⟶ Y, f ≫ u = f → IsIso u) :
    ∃ (Z : C) (g : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.IsAlmostSplit (_root_.CategoryTheory.Pretriangulated.Triangle.mk f g w) := by
  obtain ⟨Z, g, w, hT⟩ := distinguished_cocone_triangle f
  exact ⟨Z, g, w, Triangle.isAlmostSplit_of_isLeftAlmostSplit_of_minimal hT hf hmin⟩

/-- **Unconditional completion of a sink morphism**: in a pretriangulated category, every sink
morphism completes to an Auslander–Reiten triangle. -/
theorem exists_isAlmostSplit_of_isSinkMorphism {Y Z : C} {g : Y ⟶ Z} (hg : IsSinkMorphism g) :
    ∃ (X : C) (f : X ⟶ Y) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.IsAlmostSplit (_root_.CategoryTheory.Pretriangulated.Triangle.mk f g w) :=
  exists_isAlmostSplit_of_isRightAlmostSplit_of_minimal hg.isRightAlmostSplit
    fun _ hu ↦ hg.isRightMinimal.isIso_of_comp_eq hu

/-- **Unconditional completion of a source morphism**: in a pretriangulated category, every source
morphism completes to an Auslander–Reiten triangle. -/
theorem exists_isAlmostSplit_of_isSourceMorphism {X Y : C} {f : X ⟶ Y} (hf : IsSourceMorphism f) :
    ∃ (Z : C) (g : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.IsAlmostSplit (_root_.CategoryTheory.Pretriangulated.Triangle.mk f g w) :=
  exists_isAlmostSplit_of_isLeftAlmostSplit_of_minimal hf.isLeftAlmostSplit
    fun _ hu ↦ hf.isLeftMinimal.isIso_of_comp_eq hu
end Pretriangulated
end PaperLib.CategoryTheory.Pretriangulated

namespace PaperLib.CategoryTheory.Functor
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (_root_.CategoryTheory.shiftFunctor C n).Additive]
  [∀ n : ℤ, (_root_.CategoryTheory.shiftFunctor D n).Additive]
  [_root_.CategoryTheory.Pretriangulated C] [_root_.CategoryTheory.Pretriangulated D]

/-- A triangulated equivalence preserves and reflects Auslander–Reiten triangles. -/
theorem isAlmostSplit_mapTriangle_iff (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.IsEquivalence] (T : _root_.CategoryTheory.Pretriangulated.Triangle C) :
    Pretriangulated.Triangle.IsAlmostSplit (F.mapTriangle.obj T) ↔
      Pretriangulated.Triangle.IsAlmostSplit T := by
  have hmap : F.mapTriangle.obj T =
      _root_.CategoryTheory.Pretriangulated.Triangle.mk (F.map T.mor₁) (F.map T.mor₂)
        (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdist := (F.map_distinguished_iff T).mp h.distinguished
    rw [hmap] at h
    exact ⟨hdist, (F.isLeftAlmostSplit_map_iff T.mor₁).mp h.isLeftAlmostSplit_mor₁,
      (F.isRightAlmostSplit_map_iff T.mor₂).mp h.isRightAlmostSplit_mor₂⟩
  · have hdist := F.map_distinguished T h.distinguished
    rw [hmap] at hdist ⊢
    exact ⟨hdist, (F.isLeftAlmostSplit_map_iff T.mor₁).mpr h.isLeftAlmostSplit_mor₁,
      (F.isRightAlmostSplit_map_iff T.mor₂).mpr h.isRightAlmostSplit_mor₂⟩

/-- Explicit `Triangle.mk` form of `isAlmostSplit_mapTriangle_iff`. -/
@[simp] theorem isAlmostSplit_mk_map_iff (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.IsEquivalence] (T : _root_.CategoryTheory.Pretriangulated.Triangle C) :
    Pretriangulated.Triangle.IsAlmostSplit
      (_root_.CategoryTheory.Pretriangulated.Triangle.mk (F.map T.mor₁) (F.map T.mor₂)
        (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁)) ↔
      Pretriangulated.Triangle.IsAlmostSplit T :=
  isAlmostSplit_mapTriangle_iff F T
end PaperLib.CategoryTheory.Functor

/-! ### Happel's stable Auslander–Reiten triangle theorem -/

namespace PaperLib.CategoryTheory.ExactStructure
section StableDescent
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : TauCeti.ExactStructure C) {S : ShortComplex C}

/-- The third term of an almost-split conflation in an exact category is never relatively
projective. -/
theorem not_isProjective_X₃_of_isAlmostSplit (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    ¬ E.isProjective S.X₃ :=
  fun h₃ ↦ (TauCeti.isEmpty_splitting_of_isRightAlmostSplit ha.isRightAlmostSplit_g).false
    (E.splittingOfProjective hS h₃)

/-- The first term of an almost-split conflation in an exact category is never relatively
injective. -/
theorem not_isInjective_X₁_of_isAlmostSplit (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    ¬ E.isInjective S.X₁ :=
  fun h₁ ↦ (TauCeti.isEmpty_splitting_of_isLeftAlmostSplit ha.isLeftAlmostSplit_f).false
    (E.splittingOfInjective hS h₁)

/-- In any exact category, the quotient functor to the projective stable category carries the
deflation of an almost-split conflation to a right almost-split morphism. -/
theorem isRightAlmostSplit_projectiveStableFunctor_map_g (hS : E.Conflation S)
    (ha : S.IsAlmostSplit) :
    TauCeti.IsRightAlmostSplit (E.projectiveStableFunctor.map S.g) := by
  let q := E.projectiveStableFunctor
  refine TauCeti.isRightAlmostSplit_iff.mpr ⟨fun hs ↦ ?_, fun W u hu ↦ ?_⟩
  · obtain ⟨s, hs'⟩ := q.map_surjective (section_ (q.map S.g))
    have hz : q.map (𝟙 S.X₃ - s ≫ S.g) = 0 := by
      rw [_root_.CategoryTheory.Functor.map_sub, q.map_id, q.map_comp, hs', IsSplitEpi.id,
        sub_self]
    obtain ⟨P, hP, a, b, hab⟩ := (ObjectProperty.factorsThrough_iff _ _).mp
      ((E.projectiveStableFunctor_map_eq_zero_iff).mp hz)
    let b' := hP.factorThru (E.isDeflation_g hS) b
    have hb' : b' ≫ S.g = b := hP.factorThru_comp (E.isDeflation_g hS) b
    refine ha.isRightAlmostSplit_g.not_isSplitEpi (IsSplitEpi.mk' ⟨s + a ≫ b', ?_⟩)
    rw [Preadditive.add_comp, Category.assoc, hb', ← hab, add_sub_cancel]
  · obtain ⟨W₀⟩ := W
    change q.obj W₀ ⟶ q.obj S.X₃ at u
    obtain ⟨u₀, rfl⟩ := q.map_surjective u
    have hu₀ : ¬ IsSplitEpi u₀ := fun _ ↦ hu
      (IsSplitEpi.mk' ⟨q.map (section_ u₀), by rw [← q.map_comp, IsSplitEpi.id, q.map_id]⟩)
    obtain ⟨h, hh⟩ := ha.isRightAlmostSplit_g.factors W₀ u₀ hu₀
    exact ⟨q.map h, by rw [← q.map_comp, hh]⟩

/-- The image in the projective stable category of the third term of an almost-split conflation
has a local endomorphism ring. -/
theorem isLocalRing_end_projectiveStableFunctor_obj_X₃ (hS : E.Conflation S)
    (ha : S.IsAlmostSplit) :
    IsLocalRing (End (E.projectiveStableFunctor.obj S.X₃)) :=
  (isRightAlmostSplit_projectiveStableFunctor_map_g E hS ha).isLocalRing_end
end StableDescent

namespace IsFrobenius
section General
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : TauCeti.ExactStructure C} {S : ShortComplex C}

/-- In a Frobenius exact category, the third term of an almost-split conflation is not
projective-injective (equivalently, not relatively projective). -/
theorem not_isProjective_X₃_of_isAlmostSplit (hE : E.IsFrobenius) (hS : E.Conflation S)
    (ha : S.IsAlmostSplit) : ¬ E.projectiveInjective S.X₃ := by
  rw [hE.projectiveInjective_eq_isProjective]
  exact ExactStructure.not_isProjective_X₃_of_isAlmostSplit E hS ha

/-- In a Frobenius exact category, the first term of an almost-split conflation is not
projective-injective (equivalently, not relatively injective). -/
theorem not_isInjective_X₁_of_isAlmostSplit (hE : E.IsFrobenius) (hS : E.Conflation S)
    (ha : S.IsAlmostSplit) : ¬ E.projectiveInjective S.X₁ := by
  rw [hE.projectiveInjective_eq_isInjective]
  exact ExactStructure.not_isInjective_X₁_of_isAlmostSplit E hS ha

/-- In a Frobenius exact category, the quotient functor to the projective stable category carries
the inflation of an almost-split conflation to a left almost-split morphism. -/
theorem isLeftAlmostSplit_projectiveStableFunctor_map_f (hE : E.IsFrobenius)
    (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    TauCeti.IsLeftAlmostSplit (E.projectiveStableFunctor.map S.f) := by
  let q := E.projectiveStableFunctor
  refine TauCeti.isLeftAlmostSplit_iff.mpr ⟨fun hr ↦ ?_, fun W v hv ↦ ?_⟩
  · obtain ⟨r, hr'⟩ := q.map_surjective (retraction (q.map S.f))
    have hz : q.map (𝟙 S.X₁ - S.f ≫ r) = 0 := by
      rw [_root_.CategoryTheory.Functor.map_sub, q.map_id, q.map_comp, hr', IsSplitMono.id,
        sub_self]
    obtain ⟨P, hP, a, b, hab⟩ := (ObjectProperty.factorsThrough_iff _ _).mp
      ((E.projectiveStableFunctor_map_eq_zero_iff).mp hz)
    have hI : E.isInjective P := (hE.projective_iff_injective P).mp hP
    let a' := hI.factorThru (E.isInflation_f hS) a
    have ha' : S.f ≫ a' = a := hI.comp_factorThru (E.isInflation_f hS) a
    refine ha.isLeftAlmostSplit_f.not_isSplitMono (IsSplitMono.mk' ⟨r + a' ≫ b, ?_⟩)
    rw [Preadditive.comp_add, ← Category.assoc, ha', ← hab, add_sub_cancel]
  · obtain ⟨W₀⟩ := W
    change q.obj S.X₁ ⟶ q.obj W₀ at v
    obtain ⟨v₀, rfl⟩ := q.map_surjective v
    have hv₀ : ¬ IsSplitMono v₀ := fun _ ↦ hv
      (IsSplitMono.mk' ⟨q.map (retraction v₀), by rw [← q.map_comp, IsSplitMono.id, q.map_id]⟩)
    obtain ⟨h, hh⟩ := ha.isLeftAlmostSplit_f.factors W₀ v₀ hv₀
    exact ⟨q.map h, by rw [← q.map_comp, hh]⟩

/-- **Happel's stable Auslander–Reiten triangle theorem**: for any Frobenius exact structure `E`,
the standard triangle in `E.ProjectiveStableCategory` associated to an almost-split conflation `S`
is an Auslander–Reiten triangle. -/
theorem stableConflationTriangle_isAlmostSplit (hE : E.IsFrobenius)
    (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    let _ := hE.stableHasShift
    let _ : ∀ n : ℤ,
        (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
      hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    Pretriangulated.Triangle.IsAlmostSplit (hE.stableConflationTriangle S hS) := by
  let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
  let _ : ∀ n : ℤ,
      (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
    hE.stableShiftFunctor_additive
  have hdist : hE.stableConflationTriangle S hS ∈
      _root_.CategoryTheory.Pretriangulated.distinguishedTriangles
        (C := E.ProjectiveStableCategory) := by
    rw [hE.stablePretriangulated_distinguishedTriangles]
    exact hE.stableConflationTriangle_mem S hS
  rw [hE.stableConflationTriangle_eq_mk S hS] at hdist ⊢
  exact ⟨hdist, isLeftAlmostSplit_projectiveStableFunctor_map_f hE hS ha,
    ExactStructure.isRightAlmostSplit_projectiveStableFunctor_map_g E hS ha⟩

/-- In a Frobenius exact category, the stable image of the deflation of an almost-split conflation
is right almost split, deduced from `stableConflationTriangle_isAlmostSplit`. -/
theorem isRightAlmostSplit_projectiveStableFunctor_map_g (hE : E.IsFrobenius)
    (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    TauCeti.IsRightAlmostSplit (E.projectiveStableFunctor.map S.g) := by
  let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
  let _ : ∀ n : ℤ,
      (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
    hE.stableShiftFunctor_additive
  have htri := stableConflationTriangle_isAlmostSplit hE hS ha
  rw [hE.stableConflationTriangle_eq_mk S hS] at htri
  exact htri.isRightAlmostSplit_mor₂

/-- In a Frobenius exact category, the stable image of the first term of an almost-split
conflation has a local endomorphism ring. -/
theorem isLocalRing_end_projectiveStableFunctor_obj_X₁ (hE : E.IsFrobenius)
    (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    IsLocalRing (End (E.projectiveStableFunctor.obj S.X₁)) :=
  (isLeftAlmostSplit_projectiveStableFunctor_map_f hE hS ha).isLocalRing_end

/-- In a Frobenius exact category, the stable image of the third term of an almost-split
conflation has a local endomorphism ring. -/
theorem isLocalRing_end_projectiveStableFunctor_obj_X₃ (hE : E.IsFrobenius)
    (hS : E.Conflation S) (ha : S.IsAlmostSplit) :
    IsLocalRing (End (E.projectiveStableFunctor.obj S.X₃)) :=
  (isRightAlmostSplit_projectiveStableFunctor_map_g hE hS ha).isLocalRing_end
end General

/-! ### Non-vacuity and non-tautology witnesses over dual numbers -/

section Witnesses
private lemma abelian_dualNumber_isFrobenius (k : Type u) [Field k]
    [IsNoetherianRing (DualNumber k)] :
    (TauCeti.ExactStructure.abelian (FGModuleCat.{u} (DualNumber k))).IsFrobenius := by
  have hFrob : (TrivSqZeroExt.sndHom k k).IsFrobeniusFunctional :=
    LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ by
      apply TrivSqZeroExt.ext
      · simpa using ha DualNumber.eps
      · simpa using ha 1
  exact FGModuleCat.abelian_isFrobenius k hFrob.moduleInjective_self hFrob.moduleInjective_op_self

/-- Positive `[Nontrivial]` witness: in every universe `u`, there exists a Frobenius exact
category whose projective stable category admits an Auslander–Reiten triangle with nonzero ends
and zero middle object (realized by `FGModuleCat (DualNumber (ULift ℚ))`). -/
theorem exists_frobenius_stableTriangle_isAlmostSplit :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasBinaryBiproducts C) (E : TauCeti.ExactStructure C) (hE : E.IsFrobenius)
      (S : ShortComplex C) (hS : E.Conflation S),
      S.IsAlmostSplit ∧
      (let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
       let _ : ∀ n : ℤ,
           (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
         hE.stableShiftFunctor_additive
       Pretriangulated.Triangle.IsAlmostSplit (hE.stableConflationTriangle S hS) ∧
         IsZero (hE.stableConflationTriangle S hS).obj₂ ∧
         ¬ IsZero (hE.stableConflationTriangle S hS).obj₁) := by
  let k : Type u := ULift.{u} ℚ
  let _ : Module.Finite k (DualNumber k) := TauCeti.dualNumberModuleFinite k
  let _ : IsNoetherianRing (DualNumber k) := IsNoetherianRing.of_finite k (DualNumber k)
  let E := TauCeti.ExactStructure.abelian (FGModuleCat.{u} (DualNumber k))
  let hE : E.IsFrobenius := abelian_dualNumber_isFrobenius k
  let S := TauCeti.residueSequence (R := DualNumber k)
    DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps
  have ha : S.IsAlmostSplit := TauCeti.isAlmostSplit_dualNumber k
  have hS : E.Conflation S := (TauCeti.ExactStructure.abelian_conflation S).mpr ha.shortExact
  refine ⟨FGModuleCat.{u} (DualNumber k), inferInstance, inferInstance, inferInstance,
    inferInstance, E, hE, S, hS, ha, ?_⟩
  let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
  let _ : ∀ n : ℤ,
      (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
    hE.stableShiftFunctor_additive
  have htri : Pretriangulated.Triangle.IsAlmostSplit (hE.stableConflationTriangle S hS) :=
    stableConflationTriangle_isAlmostSplit hE hS ha
  have hproj : Projective (FGModuleCat.of (DualNumber k) (DualNumber k)) :=
    FGModuleCat.projective_of_free (DualNumber k) (FGModuleCat.of (DualNumber k) (DualNumber k))
  have hz₂ : IsZero ((hE.stableConflationTriangle S hS).obj₂) := by
    rwa [hE.stableConflationTriangle_obj₂ S hS,
      TauCeti.ExactStructure.isZero_projectiveStableFunctor_obj_iff,
      TauCeti.ExactStructure.abelian_isProjective_iff]
  exact ⟨htri, hz₂, htri.not_isZero_obj₁⟩

/-- Negative `[Nontrivial]` witness: in every universe `u`, there exists a Frobenius exact
category whose nontrivial projective stable category contains distinguished triangles on nonzero
objects that are not Auslander–Reiten triangles. -/
theorem exists_frobenius_stableTriangle_not_isAlmostSplit :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : Preadditive C) (_ : HasZeroObject C)
      (_ : HasBinaryBiproducts C) (E : TauCeti.ExactStructure C) (hE : E.IsFrobenius),
      let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
      let _ : ∀ n : ℤ,
          (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
        hE.stableShiftFunctor_additive
      ∃ T : _root_.CategoryTheory.Pretriangulated.Triangle E.ProjectiveStableCategory,
        T ∈ _root_.CategoryTheory.Pretriangulated.distinguishedTriangles ∧ ¬ IsZero T.obj₁ ∧
          ¬ Pretriangulated.Triangle.IsAlmostSplit T := by
  obtain ⟨C, _, _, _, _, E, hE, S, hS, _, h⟩ :=
    exists_frobenius_stableTriangle_isAlmostSplit.{u}
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, E, hE, ?_⟩
  let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
  let _ : ∀ n : ℤ,
      (_root_.CategoryTheory.shiftFunctor E.ProjectiveStableCategory n).Additive :=
    hE.stableShiftFunctor_additive
  exact ⟨_root_.CategoryTheory.Pretriangulated.contractibleTriangle
      (hE.stableConflationTriangle S hS).obj₁,
    _root_.CategoryTheory.Pretriangulated.contractible_distinguished _, h.2.2,
    Pretriangulated.not_isAlmostSplit_contractible _⟩
end Witnesses
end IsFrobenius
end PaperLib.CategoryTheory.ExactStructure
