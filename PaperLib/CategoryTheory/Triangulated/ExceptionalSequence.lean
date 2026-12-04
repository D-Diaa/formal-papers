module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Balmer
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic
public import PaperLib.CategoryTheory.Linear.Prod
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

import PaperLib.CategoryTheory.Linear.ScalarEndomorphism
import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
import PaperLib.RepresentationTheory.SiltingMutation.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exceptional Sequences, Mutation Exchange Triangles, and Euler-Lattice Braid Actions

In a `k`-linear category `C` with `ℤ`-shift over a division ring `k`, `E : C` is **$k$-exceptional**
(`IsExceptional`) if `Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1` (equivalently
`Module.rank k (E ⟶ E) = 1`) and `E ⟶ E⟦ℓ⟧ = 0` (`ℓ ≠ 0`). A family `E : Fin n → C` is an
**exceptional sequence** (`IsExceptionalSequence`) if each `E i` is `k`-exceptional and
`E i ⟶ (E j)⟦ℓ⟧ = 0` (`j < i`), and **full** (`IsFullExceptionalSequence`) in a pretriangulated
category `C` if `(ObjectProperty.ofObj E).thickClosure = ⊤`. We prove shift/equivalence invariance,
thick-envelope preservation along mutation exchange triangles in any pretriangulated category (plus
`triangEnvelope` bridges when `C` is triangulated), Euler reflection splittings, `TriangulatedK0`
compatibility, Artin's braid relation, and `[Nontrivial]` witnesses.

## Main declarations

* `CategoryTheory.IsExceptional`, `CategoryTheory.IsExceptionalPair`,
  `CategoryTheory.IsExceptionalSequence`, `CategoryTheory.IsFullExceptionalSequence`,
  `CategoryTheory.IsLeftMutationTriangle`, `CategoryTheory.IsRightMutationTriangle`,
  `CategoryTheory.IsLeftMutationTriangle.pair_thickClosure_eq`,
  `CategoryTheory.IsRightMutationTriangle.pair_thickClosure_eq`,
  `CategoryTheory.IsLeftMutationTriangle.pair_triangEnvelope_eq`,
  `CategoryTheory.IsRightMutationTriangle.pair_triangEnvelope_eq`,
  `CategoryTheory.IsExceptional.not_isZero`, `CategoryTheory.not_isExceptionalPair_self`,
  `CategoryTheory.isExceptionalSequence_shift_iff`,
  `CategoryTheory.isFullExceptionalSequence_shift_iff`,
  `CategoryTheory.isExceptionalSequence_functor_obj_iff`,
  `CategoryTheory.isFullExceptionalSequence_functor_obj_iff`
* `CategoryTheory.IsNumericallyExceptional`, `CategoryTheory.IsNumericallyExceptionalPair`,
  `CategoryTheory.IsNumericallyExceptionalSequence`, `CategoryTheory.leftReflection`,
  `CategoryTheory.rightReflection`, `CategoryTheory.eulerRightOrthogonal`,
  `CategoryTheory.eulerSplittingAddEquiv`, `CategoryTheory.pairBraidLeft`,
  `CategoryTheory.pairBraidRight`, `CategoryTheory.tripleBraid₁`, `CategoryTheory.tripleBraid₂`,
  `CategoryTheory.triangulatedK0_of_eq_leftReflection`,
  `CategoryTheory.IsNumericallyExceptionalSequence.tripleBraid_artin`
-/

@[expose] public section
namespace CategoryTheory
open Category Limits Preadditive ZeroObject Pretriangulated Triangulated
universe w v v' u u'

section ThickClosureHelpers
variable {C₁ : Type*} [Category* C₁] [HasZeroObject C₁] [HasShift C₁ ℤ] [Preadditive C₁]
  [∀ r : ℤ, (shiftFunctor C₁ r).Additive] [Pretriangulated C₁]

private lemma isoClosure_thickClosure_eq (P : ObjectProperty C₁) :
    P.isoClosure.thickClosure = P.thickClosure :=
  le_antisymm (ObjectProperty.thickClosure_le_iff.mpr
    ((ObjectProperty.isoClosure_le_iff _ _).mpr P.le_thickClosure))
    (ObjectProperty.thickClosure_mono P.le_isoClosure)

private lemma map_thickClosure_le {D₁ : Type*} [Category* D₁] [HasZeroObject D₁]
    [HasShift D₁ ℤ] [Preadditive D₁] [∀ r : ℤ, (shiftFunctor D₁ r).Additive] [Pretriangulated D₁]
    (P : ObjectProperty C₁) (F : C₁ ⥤ D₁) [F.CommShift ℤ] [F.IsTriangulated] :
    P.thickClosure.map F ≤ (P.map F).thickClosure := by
  have hle : P.thickClosure ≤ (P.map F).thickClosure.inverseImage F :=
    ObjectProperty.thickClosure_le_iff.mpr fun X hX ↦
      (P.map F).le_thickClosure _ (P.prop_map_obj F hX)
  rintro Z ⟨X, hX, ⟨e⟩⟩
  exact ((P.map F).thickClosure).prop_of_iso e (hle X hX)
end ThickClosureHelpers
/-! ### Exceptional objects, exceptional pairs, and exceptional sequences -/

section ExceptionalDefs
variable (k : Type w) [DivisionRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]

/-- An object `E : C` over a division ring `k` is **$k$-exceptional** if `(E ⟶ E)` is finite and
`1`-dimensional over `k` and `E ⟶ E⟦ℓ⟧ = 0` for all `ℓ ≠ 0`. -/
def IsExceptional (E : C) : Prop :=
  (Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
    ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0
/-- Definitional equation for `IsExceptional`. -/
theorem isExceptional_def (E : C) : IsExceptional k E =
    ((Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
      ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0) := rfl
/-- Equivalence unfolding `IsExceptional`. -/
@[grind =] theorem isExceptional_iff (E : C) : IsExceptional k E ↔
    (Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
      ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0 := Iff.rfl
/-- Unguarded `finrank = 1` characterization of `IsExceptional` over a division ring `k`. -/
theorem isExceptional_iff_finrank_eq_one (E : C) : IsExceptional k E ↔
    Module.finrank k (E ⟶ E) = 1 ∧ ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0 :=
  and_congr_left fun _ ↦ ⟨And.right, fun h ↦ ⟨Module.finite_of_finrank_eq_succ h, h⟩⟩
/-- Cardinal `Module.rank = 1` characterization of `CategoryTheory.IsExceptional` over `k`. -/
theorem isExceptional_iff_rank_eq_one (E : C) : IsExceptional k E ↔
    Module.rank k (E ⟶ E) = 1 ∧ ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0 := by
  rw [isExceptional_iff_finrank_eq_one, Module.rank_eq_one_iff_finrank_eq_one]
/-- `E` is `k`-exceptional iff `c ↦ c • 𝟙 E` is bijective and `E ⟶ E⟦ℓ⟧ = 0` for all `ℓ ≠ 0`. -/
theorem isExceptional_iff_bijective_toSpanSingleton_id (E : C) : IsExceptional k E ↔
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧
      ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0 := by
  rw [isExceptional_iff_finrank_eq_one, ← bijective_toSpanSingleton_id_iff_finrank_eq_one]
/-- `E` is `k`-exceptional iff `Nonempty ((E ⟶ E) ≃ₗ[k] k)` and `E ⟶ E⟦ℓ⟧ = 0` for all `ℓ ≠ 0`. -/
theorem isExceptional_iff_nonempty_end_linearEquiv (E : C) : IsExceptional k E ↔
    Nonempty ((E ⟶ E) ≃ₗ[k] k) ∧ ∀ ℓ : ℤ, ℓ ≠ 0 → ∀ f : E ⟶ E⟦ℓ⟧, f = 0 := by
  rw [isExceptional_iff_bijective_toSpanSingleton_id,
    bijective_toSpanSingleton_id_iff_nonempty_linearEquiv]
variable {k} in
/-- For a `k`-exceptional object `E`, scalar multiplication `c ↦ c • 𝟙 E` is bijective. -/
theorem IsExceptional.bijective_toSpanSingleton_id {E : C} (hE : IsExceptional k E) :
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  ((isExceptional_iff_bijective_toSpanSingleton_id k E).mp hE).1

/-- An ordered pair `(E, F)` in `C` is a **$k$-exceptional pair** if `E` and `F` are `k`-exceptional
and `F ⟶ E⟦ℓ⟧ = 0` for all `ℓ : ℤ`. -/
def IsExceptionalPair (E F : C) : Prop :=
  IsExceptional k E ∧ IsExceptional k F ∧ ∀ ℓ : ℤ, ∀ f : F ⟶ E⟦ℓ⟧, f = 0
/-- Definitional equation for `IsExceptionalPair`. -/
theorem isExceptionalPair_def (E F : C) : IsExceptionalPair k E F =
    (IsExceptional k E ∧ IsExceptional k F ∧ ∀ ℓ : ℤ, ∀ f : F ⟶ E⟦ℓ⟧, f = 0) := rfl
/-- Equivalence unfolding `IsExceptionalPair`. -/
@[grind =] theorem isExceptionalPair_iff (E F : C) : IsExceptionalPair k E F ↔
    IsExceptional k E ∧ IsExceptional k F ∧ ∀ ℓ : ℤ, ∀ f : F ⟶ E⟦ℓ⟧, f = 0 := Iff.rfl

/-- A finite sequence `E : Fin n → C` is a **$k$-exceptional sequence** if each `E i` is
`k`-exceptional and `E i ⟶ (E j)⟦ℓ⟧ = 0` for all `j < i` and `ℓ : ℤ`. -/
def IsExceptionalSequence {n : ℕ} (E : Fin n → C) : Prop :=
  (∀ i : Fin n, IsExceptional k (E i)) ∧ ∀ i j : Fin n, j < i → ∀ ℓ : ℤ, ∀ f : E i ⟶ (E j)⟦ℓ⟧, f = 0
/-- Definitional equation for `IsExceptionalSequence`. -/
theorem isExceptionalSequence_def {n : ℕ} (E : Fin n → C) : IsExceptionalSequence k E =
    ((∀ i : Fin n, IsExceptional k (E i)) ∧
      ∀ i j : Fin n, j < i → ∀ ℓ : ℤ, ∀ f : E i ⟶ (E j)⟦ℓ⟧, f = 0) := rfl
/-- Equivalence unfolding `IsExceptionalSequence`. -/
@[grind =] theorem isExceptionalSequence_iff {n : ℕ} (E : Fin n → C) :
    IsExceptionalSequence k E ↔ (∀ i : Fin n, IsExceptional k (E i)) ∧
      ∀ i j : Fin n, j < i → ∀ ℓ : ℤ, ∀ f : E i ⟶ (E j)⟦ℓ⟧, f = 0 := Iff.rfl
/-- A length-`1` sequence `E : Fin 1 → C` is `k`-exceptional iff `E 0` is `k`-exceptional. -/
theorem isExceptionalSequence_singleton_iff (E : Fin 1 → C) :
    IsExceptionalSequence k E ↔ IsExceptional k (E 0) := by simp [IsExceptionalSequence]
/-- A two-term sequence `![E, F]` is `k`-exceptional iff `(E, F)` is a `k`-exceptional pair. -/
@[simp, grind =] theorem isExceptionalSequence_pair_iff (E F : C) :
    IsExceptionalSequence k ![E, F] ↔ IsExceptionalPair k E F := by
  rw [isExceptionalSequence_iff, isExceptionalPair_iff]
  refine ⟨fun ⟨hd, ho⟩ ↦ ⟨hd 0, hd 1, ho 1 0 (by decide)⟩,
    fun ⟨hE, hF, hFE⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩⟩
  · interval_cases i <;> assumption
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 1 := by change j < i at hij; omega
    exact hFE
end ExceptionalDefs
section FullExceptionalSequence
variable (k : Type w) [DivisionRing k] {C : Type u} [Category.{v} C] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
/-- A finite sequence `E : Fin n → C` in a `k`-linear pretriangulated category `C` is **full** if
it is a `k`-exceptional sequence with `(ObjectProperty.ofObj E).thickClosure = ⊤`. -/
def IsFullExceptionalSequence {n : ℕ} (E : Fin n → C) : Prop :=
  IsExceptionalSequence k E ∧ (ObjectProperty.ofObj E).thickClosure = ⊤
/-- Definitional equation for `IsFullExceptionalSequence`. -/
theorem isFullExceptionalSequence_def {n : ℕ} (E : Fin n → C) : IsFullExceptionalSequence k E =
    (IsExceptionalSequence k E ∧ (ObjectProperty.ofObj E).thickClosure = ⊤) := rfl
/-- Equivalence unfolding `IsFullExceptionalSequence`. -/
@[simp, grind =] theorem isFullExceptionalSequence_iff {n : ℕ} (E : Fin n → C) :
    IsFullExceptionalSequence k E ↔
      IsExceptionalSequence k E ∧ (ObjectProperty.ofObj E).thickClosure = ⊤ := Iff.rfl
/-- In a triangulated category `C`, for `[NeZero n]`, `IsFullExceptionalSequence k E` iff
`(ObjectProperty.ofObj E).triangEnvelope = ⊤`. -/
theorem isFullExceptionalSequence_iff_triangEnvelope_of_neZero [IsTriangulated C]
    {n : ℕ} [NeZero n] (E : Fin n → C) :
    IsFullExceptionalSequence k E ↔
      IsExceptionalSequence k E ∧ (ObjectProperty.ofObj E).triangEnvelope = ⊤ := by
  have : (ObjectProperty.ofObj E).Nonempty := ⟨E 0, ObjectProperty.ofObj_apply E 0⟩
  rw [isFullExceptionalSequence_iff, ObjectProperty.thickClosure_eq_triangEnvelope]
/-- An empty sequence `E : Fin 0 → C` is full iff every object of `C` is zero. -/
theorem isFullExceptionalSequence_fin_zero_iff (E : Fin 0 → C) :
    IsFullExceptionalSequence k E ↔ ∀ X : C, IsZero X := by
  have hbot : ObjectProperty.ofObj E = ⊥ := by ext X; simp [ObjectProperty.ofObj_iff]
  rw [isFullExceptionalSequence_iff, hbot, ObjectProperty.thickClosure_bot]
  exact ⟨fun h X ↦ h.2.symm ▸ trivial,
    fun h ↦ ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, eq_top_iff.mpr fun X _ ↦ h X⟩⟩
end FullExceptionalSequence
/-! ### Mutation exchange triangles and thick-envelope preservation -/

section MutationExchange
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A **left mutation exchange triangle** witnessing `M` as a left mutation of `F` across `E` has
`T ∈ distTriang C`, `T.obj₂ = F`, `T.obj₃ = M`, and `T.obj₁ ∈ (singleton E).thickClosure`. -/
def IsLeftMutationTriangle (E F M : C) (T : Triangle C) : Prop :=
  T ∈ distTriang C ∧ T.obj₂ = F ∧ T.obj₃ = M ∧ (ObjectProperty.singleton E).thickClosure T.obj₁
/-- Definitional equation for `IsLeftMutationTriangle`. -/
theorem isLeftMutationTriangle_def (E F M : C) (T : Triangle C) :
    IsLeftMutationTriangle E F M T = (T ∈ distTriang C ∧ T.obj₂ = F ∧ T.obj₃ = M ∧
      (ObjectProperty.singleton E).thickClosure T.obj₁) := rfl
/-- Equivalence unfolding `IsLeftMutationTriangle`. -/
@[simp, grind =] theorem isLeftMutationTriangle_iff (E F M : C) (T : Triangle C) :
    IsLeftMutationTriangle E F M T ↔ T ∈ distTriang C ∧ T.obj₂ = F ∧ T.obj₃ = M ∧
      (ObjectProperty.singleton E).thickClosure T.obj₁ := Iff.rfl
/-- `Triangle.mk f g h` is a left mutation triangle for `(E, F, M)` iff it is distinguished and
its first object lies in `(ObjectProperty.singleton E).thickClosure`. -/
theorem isLeftMutationTriangle_mk_iff {E U F M : C} (f : U ⟶ F) (g : F ⟶ M) (h : M ⟶ U⟦(1 : ℤ)⟧) :
    IsLeftMutationTriangle E F M (Triangle.mk f g h) ↔
      Triangle.mk f g h ∈ distTriang C ∧ (ObjectProperty.singleton E).thickClosure U := by
  simp [IsLeftMutationTriangle]
/-- In a triangulated category `C`, `IsLeftMutationTriangle` is equivalently expressed via
`ObjectProperty.triangEnvelope`. -/
theorem isLeftMutationTriangle_iff_triangEnvelope [IsTriangulated C] (E F M : C) (T : Triangle C) :
    IsLeftMutationTriangle E F M T ↔ T ∈ distTriang C ∧ T.obj₂ = F ∧ T.obj₃ = M ∧
      (ObjectProperty.singleton E).triangEnvelope T.obj₁ := by
  rw [isLeftMutationTriangle_iff, ObjectProperty.thickClosure_eq_triangEnvelope]

/-- A **right mutation exchange triangle** witnessing `N` as a right mutation of `E` across `F` has
`T ∈ distTriang C`, `T.obj₁ = N`, `T.obj₂ = E`, and `T.obj₃ ∈ (singleton F).thickClosure`. -/
def IsRightMutationTriangle (E F N : C) (T : Triangle C) : Prop :=
  T ∈ distTriang C ∧ T.obj₁ = N ∧ T.obj₂ = E ∧ (ObjectProperty.singleton F).thickClosure T.obj₃
/-- Definitional equation for `IsRightMutationTriangle`. -/
theorem isRightMutationTriangle_def (E F N : C) (T : Triangle C) :
    IsRightMutationTriangle E F N T = (T ∈ distTriang C ∧ T.obj₁ = N ∧ T.obj₂ = E ∧
      (ObjectProperty.singleton F).thickClosure T.obj₃) := rfl
/-- Equivalence unfolding `IsRightMutationTriangle`. -/
@[simp, grind =] theorem isRightMutationTriangle_iff (E F N : C) (T : Triangle C) :
    IsRightMutationTriangle E F N T ↔ T ∈ distTriang C ∧ T.obj₁ = N ∧ T.obj₂ = E ∧
      (ObjectProperty.singleton F).thickClosure T.obj₃ := Iff.rfl
/-- `Triangle.mk f g h` is a right mutation triangle for `(E, F, N)` iff it is distinguished and
its third object lies in `(ObjectProperty.singleton F).thickClosure`. -/
theorem isRightMutationTriangle_mk_iff {E F N V : C} (f : N ⟶ E) (g : E ⟶ V) (h : V ⟶ N⟦(1 : ℤ)⟧) :
    IsRightMutationTriangle E F N (Triangle.mk f g h) ↔
      Triangle.mk f g h ∈ distTriang C ∧ (ObjectProperty.singleton F).thickClosure V := by
  simp [IsRightMutationTriangle]
/-- In a triangulated category `C`, `IsRightMutationTriangle` is equivalently expressed via
`ObjectProperty.triangEnvelope`. -/
theorem isRightMutationTriangle_iff_triangEnvelope [IsTriangulated C] (E F N : C) (T : Triangle C) :
    IsRightMutationTriangle E F N T ↔ T ∈ distTriang C ∧ T.obj₁ = N ∧ T.obj₂ = E ∧
      (ObjectProperty.singleton F).triangEnvelope T.obj₃ := by
  rw [isRightMutationTriangle_iff, ObjectProperty.thickClosure_eq_triangEnvelope]

/-- Left mutation thick-envelope equality `(pair M E).thickClosure = (pair E F).thickClosure`
in any pretriangulated category `C`. -/
theorem IsLeftMutationTriangle.pair_thickClosure_eq {E F M : C}
    {T : Triangle C} (h : IsLeftMutationTriangle E F M T) :
    (ObjectProperty.pair M E).thickClosure = (ObjectProperty.pair E F).thickClosure := by
  rcases h with ⟨hT, rfl, rfl, hU⟩
  have hEF := ObjectProperty.thickClosure_mono (T := ObjectProperty.pair E T.obj₂)
    (by intro _ h; simp_all) _ hU
  have hME := ObjectProperty.thickClosure_mono (T := ObjectProperty.pair T.obj₃ E)
    (by intro _ h; simp_all) _ hU
  refine le_antisymm ?_ ?_ <;> rw [ObjectProperty.thickClosure_le_iff] <;> intro X hX <;>
    rcases (ObjectProperty.pair_iff _ _ X).mp hX with rfl | rfl
  exacts [ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hEF
      (ObjectProperty.le_thickClosure _ _ (by simp)),
    ObjectProperty.le_thickClosure _ _ (by simp), ObjectProperty.le_thickClosure _ _ (by simp),
    ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hT hME
      (ObjectProperty.le_thickClosure _ _ (by simp))]
/-- Unbundled left mutation thick-envelope equality for `U ⟶ F ⟶ M ⟶ U⟦1⟧` in any
pretriangulated category `C`. -/
theorem pair_thickClosure_eq_of_leftMutation {E U F M : C}
    {f : U ⟶ F} {g : F ⟶ M} {h : M ⟶ U⟦(1 : ℤ)⟧} (hdist : Triangle.mk f g h ∈ distTriang C)
    (hU : (ObjectProperty.singleton E).thickClosure U) :
    (ObjectProperty.pair M E).thickClosure = (ObjectProperty.pair E F).thickClosure :=
  ((isLeftMutationTriangle_mk_iff f g h).mpr ⟨hdist, hU⟩).pair_thickClosure_eq
/-- Right mutation thick-envelope equality `(pair F N).thickClosure = (pair E F).thickClosure`
in any pretriangulated category `C`. -/
theorem IsRightMutationTriangle.pair_thickClosure_eq {E F N : C}
    {T : Triangle C} (h : IsRightMutationTriangle E F N T) :
    (ObjectProperty.pair F N).thickClosure = (ObjectProperty.pair E F).thickClosure := by
  rcases h with ⟨hT, rfl, rfl, hV⟩
  have hEF := ObjectProperty.thickClosure_mono (T := ObjectProperty.pair T.obj₂ F)
    (by intro _ h; simp_all) _ hV
  have hFN := ObjectProperty.thickClosure_mono (T := ObjectProperty.pair F T.obj₁)
    (by intro _ h; simp_all) _ hV
  refine le_antisymm ?_ ?_ <;> rw [ObjectProperty.thickClosure_le_iff] <;> intro X hX <;>
    rcases (ObjectProperty.pair_iff _ _ X).mp hX with rfl | rfl
  exacts [ObjectProperty.le_thickClosure _ _ (by simp),
    ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ hT
      (ObjectProperty.le_thickClosure _ _ (by simp)) hEF,
    ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hT
      (ObjectProperty.le_thickClosure _ _ (by simp)) hFN,
    ObjectProperty.le_thickClosure _ _ (by simp)]
/-- Unbundled right mutation thick-envelope equality for `N ⟶ E ⟶ V ⟶ N⟦1⟧` in any
pretriangulated category `C`. -/
theorem pair_thickClosure_eq_of_rightMutation {E F N V : C}
    {f : N ⟶ E} {g : E ⟶ V} {h : V ⟶ N⟦(1 : ℤ)⟧} (hdist : Triangle.mk f g h ∈ distTriang C)
    (hV : (ObjectProperty.singleton F).thickClosure V) :
    (ObjectProperty.pair F N).thickClosure = (ObjectProperty.pair E F).thickClosure :=
  ((isRightMutationTriangle_mk_iff f g h).mpr ⟨hdist, hV⟩).pair_thickClosure_eq

/-- In a triangulated category `C`, left mutation preserves `ObjectProperty.triangEnvelope`. -/
theorem IsLeftMutationTriangle.pair_triangEnvelope_eq [IsTriangulated C] {E F M : C}
    {T : Triangle C} (h : IsLeftMutationTriangle E F M T) :
    (ObjectProperty.pair M E).triangEnvelope = (ObjectProperty.pair E F).triangEnvelope := by
  rw [← ObjectProperty.thickClosure_eq_triangEnvelope,
    ← ObjectProperty.thickClosure_eq_triangEnvelope, h.pair_thickClosure_eq]
/-- In a triangulated category `C`, right mutation preserves `ObjectProperty.triangEnvelope`. -/
theorem IsRightMutationTriangle.pair_triangEnvelope_eq [IsTriangulated C] {E F N : C}
    {T : Triangle C} (h : IsRightMutationTriangle E F N T) :
    (ObjectProperty.pair F N).triangEnvelope = (ObjectProperty.pair E F).triangEnvelope := by
  rw [← ObjectProperty.thickClosure_eq_triangEnvelope,
    ← ObjectProperty.thickClosure_eq_triangEnvelope, h.pair_thickClosure_eq]
end MutationExchange
/-! ### Non-zeroness, irreflexivity, and shift / equivalence invariance -/

section ExceptionalProperties
private lemma bijective_toSpanSingleton_id_obj_iff_of_full_faithful (k : Type w) [DivisionRing k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    (F : C ⥤ D) [F.Linear k] [F.Full] [F.Faithful] (E : C) :
    Function.Bijective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  have hc : (F.map : (E ⟶ E) → _) ∘ LinearMap.toSpanSingleton k _ (𝟙 E) =
      LinearMap.toSpanSingleton k _ (𝟙 (F.obj E)) := by funext c; simp
  exact hc ▸ Function.Bijective.of_comp_iff' ⟨F.map_injective, F.map_surjective⟩ _
private lemma hom_iso_eq_zero_iff (k : Type w) [DivisionRing k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    (F : C ⥤ D) [F.Linear k] [F.Full] [F.Faithful] (X Z : C) {W : D} (e : F.obj Z ≅ W) :
    (∀ g : F.obj X ⟶ W, g = 0) ↔ ∀ f : X ⟶ Z, f = 0 := by
  have h0 : F.map (0 : X ⟶ Z) = 0 := by
    have := F.map_smul (0 : k) (0 : X ⟶ Z); rwa [zero_smul, zero_smul] at this
  refine ⟨fun h f ↦ F.map_injective (?_ : F.map f = F.map 0), fun h g ↦ ?_⟩
  · rw [h0, ← comp_id (F.map f), ← e.hom_inv_id, ← assoc, h (F.map f ≫ e.hom), zero_comp]
  · obtain ⟨f, hf⟩ := F.map_surjective (g ≫ e.inv)
    have hc : g ≫ e.inv = 0 := by rw [← hf, h f, h0]
    rw [← comp_id g, ← e.inv_hom_id, ← assoc, hc, zero_comp]
section ShiftInvariance
variable {k : Type w} [DivisionRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
/-- Every `k`-exceptional object `E : C` over a division ring `k` is non-zero (`¬ IsZero E`). -/
theorem IsExceptional.not_isZero {E : C} (hE : IsExceptional k E) : ¬ IsZero E :=
  not_isZero_of_injective_toSpanSingleton_id hE.bijective_toSpanSingleton_id.injective
variable (k) in
/-- Irreflexivity: no object `X : C` forms a `k`-exceptional pair `(X, X)` with itself. -/
theorem not_isExceptionalPair_self (X : C) : ¬ IsExceptionalPair k X X := fun h ↦
  h.1.not_isZero ((IsZero.iff_id_eq_zero X).mpr (by
    have h0 := h.2.2 0 ((shiftFunctorZero C ℤ).inv.app X)
    change 𝟙 ((𝟭 C).obj X) = 0; rw [← (shiftFunctorZero C ℤ).inv_hom_id_app X, h0, zero_comp]))
variable (k) in
/-- Isomorphic objects in `C` have equivalent `IsExceptional k` predicates. -/
theorem isExceptional_congr {E E' : C} (e : E ≅ E') :
    IsExceptional k E ↔ IsExceptional k E' := by
  rw [isExceptional_iff_bijective_toSpanSingleton_id,
    isExceptional_iff_bijective_toSpanSingleton_id, e.bijective_toSpanSingleton_id_iff k]
  refine and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ imp_congr_right fun _ ↦
    ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
  · simpa [assoc, ← Functor.map_comp, e.inv_hom_id] using
      congrArg (fun u ↦ e.inv ≫ u ≫ e.hom⟦ℓ⟧') (h (e.hom ≫ g ≫ e.inv⟦ℓ⟧'))
  · simpa [assoc, ← Functor.map_comp, e.hom_inv_id] using
      congrArg (fun u ↦ e.hom ≫ u ≫ e.inv⟦ℓ⟧') (h (e.inv ≫ f ≫ e.hom⟦ℓ⟧'))
variable (k) in
private lemma hom_shift_shift_eq_zero_iff [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (X Y : C) (a b ℓ d : ℤ) (hd : b + ℓ = d + a) :
    (∀ g : X⟦a⟧ ⟶ (Y⟦b⟧)⟦ℓ⟧, g = 0) ↔ ∀ f : X ⟶ Y⟦d⟧, f = 0 :=
  hom_iso_eq_zero_iff k (shiftFunctor C a) X (Y⟦d⟧)
    (((shiftFunctorAdd' C d a (b + ℓ) hd.symm).symm.app Y).trans ((shiftFunctorAdd C b ℓ).app Y))
variable (k) in
/-- When shift functors on `C` are `k`-linear, `E⟦m⟧` is `k`-exceptional iff `E` is. -/
@[simp, grind =] theorem isExceptional_shift_iff [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (E : C) (m : ℤ) : IsExceptional k (E⟦m⟧) ↔ IsExceptional k E := by
  rw [isExceptional_iff_bijective_toSpanSingleton_id,
    isExceptional_iff_bijective_toSpanSingleton_id,
    bijective_toSpanSingleton_id_obj_iff_of_full_faithful k (shiftFunctor C m) E]
  exact and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ imp_congr_right fun _ ↦
    hom_shift_shift_eq_zero_iff k E E m m ℓ ℓ (add_comm m ℓ)
variable (k) in
/-- Shifting both components `(E, F) ↦ (E⟦a⟧, F⟦b⟧)` preserves and reflects `IsExceptionalPair`. -/
@[simp, grind =] theorem isExceptionalPair_shift_iff [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (E F : C) (a b : ℤ) : IsExceptionalPair k (E⟦a⟧) (F⟦b⟧) ↔ IsExceptionalPair k E F := by
  rw [isExceptionalPair_iff, isExceptionalPair_iff, isExceptional_shift_iff,
    isExceptional_shift_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ℓ ↦ (hom_shift_shift_eq_zero_iff k F E b a (ℓ + b - a) ℓ (by omega)).mp (h (ℓ + b - a)),
      fun h ℓ ↦ (hom_shift_shift_eq_zero_iff k F E b a ℓ (a + ℓ - b) (by omega)).mpr
        (h (a + ℓ - b))⟩
variable (k) in
/-- Shifting each term `E i ↦ (E i)⟦m i⟧` preserves and reflects `IsExceptionalSequence`. -/
theorem isExceptionalSequence_shift_iff [∀ r : ℤ, (shiftFunctor C r).Linear k]
    {n : ℕ} (E : Fin n → C) (m : Fin n → ℤ) :
    IsExceptionalSequence k (fun i ↦ (E i)⟦m i⟧) ↔ IsExceptionalSequence k E := by
  rw [isExceptionalSequence_iff, isExceptionalSequence_iff]
  refine and_congr (forall_congr' fun i ↦ isExceptional_shift_iff k (E i) (m i))
    (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ⟨fun h ℓ ↦ ?_, fun h ℓ ↦ ?_⟩)
  · exact (hom_shift_shift_eq_zero_iff k (E i) (E j) (m i) (m j) (ℓ + m i - m j) ℓ (by omega)).mp
      (h (ℓ + m i - m j))
  · exact (hom_shift_shift_eq_zero_iff k (E i) (E j) (m i) (m j) ℓ (m j + ℓ - m i) (by omega)).mpr
      (h (m j + ℓ - m i))
end ShiftInvariance
section FullShiftInvariance
variable (k : Type w) [DivisionRing k] {C : Type u} [Category.{v} C] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
/-- Shifting each term `E i ↦ (E i)⟦m i⟧` preserves and reflects `IsFullExceptionalSequence`. -/
theorem isFullExceptionalSequence_shift_iff {n : ℕ} (E : Fin n → C) (m : Fin n → ℤ) :
    IsFullExceptionalSequence k (fun i ↦ (E i)⟦m i⟧) ↔ IsFullExceptionalSequence k E := by
  rw [isFullExceptionalSequence_iff, isFullExceptionalSequence_iff, isExceptionalSequence_shift_iff]
  suffices (ObjectProperty.ofObj (fun i ↦ (E i)⟦m i⟧)).thickClosure =
      (ObjectProperty.ofObj E).thickClosure by rw [this]
  have hLe : ∀ (F : Fin n → C) (d : Fin n → ℤ),
      (ObjectProperty.ofObj (fun i ↦ (F i)⟦d i⟧)).thickClosure ≤
        (ObjectProperty.ofObj F).thickClosure := fun F d ↦
    ObjectProperty.thickClosure_le_iff.mpr fun _ hY ↦ by
      obtain ⟨j, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hY
      have hj := (ObjectProperty.ofObj F).le_thickClosure _ (ObjectProperty.ofObj_apply F j)
      exact ((ObjectProperty.ofObj F).thickClosure.prop_shift_iff_of_isStableUnderShift
        (F j) (d j)).mpr hj
  have hIso : ObjectProperty.ofObj E ≤
      (ObjectProperty.ofObj (fun j ↦ ((E j)⟦m j⟧)⟦-m j⟧)).isoClosure := fun _ hX ↦ by
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff E _).mp hX
    exact ⟨((E i)⟦m i⟧)⟦-m i⟧, ObjectProperty.ofObj_apply (fun j ↦ ((E j)⟦m j⟧)⟦-m j⟧) i,
      ⟨((shiftFunctorZero C ℤ).symm.app (E i)).trans
        ((shiftFunctorAdd' C (m i) (-m i) 0 (add_neg_cancel (m i))).app (E i))⟩⟩
  exact le_antisymm (hLe E m) (((ObjectProperty.thickClosure_mono hIso).trans
    (isoClosure_thickClosure_eq _).le).trans (hLe (fun j ↦ (E j)⟦m j⟧) (-m)))
end FullShiftInvariance
section EquivalenceInvariance
variable (k : Type w) [DivisionRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [HasShift D ℤ]
private lemma hom_shift_obj_eq_zero_iff
    (F : C ⥤ D) [F.Linear k] [F.CommShift ℤ] [F.Full] [F.Faithful] (X Y : C) (ℓ : ℤ) :
    (∀ g : F.obj X ⟶ (F.obj Y)⟦ℓ⟧, g = 0) ↔ ∀ f : X ⟶ Y⟦ℓ⟧, f = 0 :=
  hom_iso_eq_zero_iff k F X (Y⟦ℓ⟧) ((F.commShiftIso ℓ).app Y)
/-- Any full and faithful `k`-linear shift-commuting functor preserves and reflects
`IsExceptional`. -/
theorem isExceptional_obj_iff (F : C ⥤ D) [F.Linear k] [F.CommShift ℤ] [F.Full] [F.Faithful]
    (E : C) : IsExceptional k (F.obj E) ↔ IsExceptional k E := by
  rw [isExceptional_iff_bijective_toSpanSingleton_id,
    isExceptional_iff_bijective_toSpanSingleton_id,
    bijective_toSpanSingleton_id_obj_iff_of_full_faithful k F E]
  exact and_congr_right fun _ ↦ forall_congr' fun ℓ ↦
    imp_congr_right fun _ ↦ hom_shift_obj_eq_zero_iff k F E E ℓ
/-- Any `k`-linear shift-commuting equivalence preserves and reflects `IsExceptional`. -/
@[simp, grind =] theorem isExceptional_functor_obj_iff (Φ : C ≌ D) [Φ.functor.Linear k]
    [Φ.functor.CommShift ℤ] (E : C) : IsExceptional k (Φ.functor.obj E) ↔ IsExceptional k E :=
  isExceptional_obj_iff k Φ.functor E
/-- Any `k`-linear shift-commuting equivalence preserves and reflects `IsExceptionalPair`. -/
@[simp, grind =] theorem isExceptionalPair_functor_obj_iff (Φ : C ≌ D) [Φ.functor.Linear k]
    [Φ.functor.CommShift ℤ] (E F : C) :
    IsExceptionalPair k (Φ.functor.obj E) (Φ.functor.obj F) ↔ IsExceptionalPair k E F := by
  rw [isExceptionalPair_iff, isExceptionalPair_iff, isExceptional_functor_obj_iff,
    isExceptional_functor_obj_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun ℓ ↦ hom_shift_obj_eq_zero_iff k Φ.functor F E ℓ
/-- Any `k`-linear shift-commuting equivalence preserves and reflects `IsExceptionalSequence`. -/
theorem isExceptionalSequence_functor_obj_iff (Φ : C ≌ D) [Φ.functor.Linear k]
    [Φ.functor.CommShift ℤ] {n : ℕ} (E : Fin n → C) :
    IsExceptionalSequence k (fun i ↦ Φ.functor.obj (E i)) ↔ IsExceptionalSequence k E := by
  rw [isExceptionalSequence_iff, isExceptionalSequence_iff]
  exact and_congr (forall_congr' fun i ↦ isExceptional_functor_obj_iff k Φ (E i))
    (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦
      forall_congr' fun ℓ ↦ hom_shift_obj_eq_zero_iff k Φ.functor (E i) (E j) ℓ)
/-- Any `k`-linear triangulated equivalence preserves and reflects `IsFullExceptionalSequence`. -/
theorem isFullExceptionalSequence_functor_obj_iff [HasZeroObject C] [HasZeroObject D]
    [∀ r : ℤ, (shiftFunctor C r).Additive] [∀ r : ℤ, (shiftFunctor D r).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (Φ : C ≌ D) [Φ.functor.Linear k] [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    {n : ℕ} (E : Fin n → C) :
    IsFullExceptionalSequence k (fun i ↦ Φ.functor.obj (E i)) ↔ IsFullExceptionalSequence k E := by
  let _ : Φ.inverse.CommShift ℤ := Φ.commShiftInverse ℤ
  have : Φ.CommShift ℤ := Φ.commShift_of_functor ℤ
  have : Φ.IsTriangulated := Equivalence.IsTriangulated.mk' (E := Φ) inferInstance
  rw [isFullExceptionalSequence_iff, isFullExceptionalSequence_iff,
    isExceptionalSequence_functor_obj_iff]
  refine and_congr_right fun _ ↦ ⟨fun hD ↦ eq_top_iff.mpr fun X _ ↦ ?_,
    fun hC ↦ eq_top_iff.mpr fun Y _ ↦ ?_⟩
  · have hsub : (ObjectProperty.ofObj (fun i ↦ Φ.functor.obj (E i))).map Φ.inverse ≤
        (ObjectProperty.ofObj E).isoClosure := fun _ ⟨_, hW, ⟨e⟩⟩ ↦ by
      obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hW
      exact ⟨E i, ObjectProperty.ofObj_apply E i, ⟨e.symm.trans (Φ.unitIso.symm.app (E i))⟩⟩
    exact isoClosure_thickClosure_eq (ObjectProperty.ofObj E) ▸
      ObjectProperty.thickClosure_mono hsub X (map_thickClosure_le _ Φ.inverse _
        ⟨Φ.functor.obj X, hD.symm ▸ trivial, ⟨Φ.unitIso.symm.app X⟩⟩)
  · have hsub : (ObjectProperty.ofObj E).map Φ.functor ≤
        (ObjectProperty.ofObj (fun i ↦ Φ.functor.obj (E i))).isoClosure := fun _ ⟨_, hW, ⟨e⟩⟩ ↦ by
      obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff E _).mp hW
      exact ⟨Φ.functor.obj (E i), ObjectProperty.ofObj_apply _ i, ⟨e.symm⟩⟩
    exact isoClosure_thickClosure_eq (ObjectProperty.ofObj (fun i ↦ Φ.functor.obj (E i))) ▸
      ObjectProperty.thickClosure_mono hsub Y (map_thickClosure_le _ Φ.functor _
        ⟨Φ.inverse.obj Y, hC.symm ▸ trivial, ⟨Φ.counitIso.app Y⟩⟩)
end EquivalenceInvariance
end ExceptionalProperties
/-! ### Bilinear Euler pairings, reflection mutations, and Artin braid relations -/

section NumericEulerBraid
variable {K : Type*} [AddCommGroup K] (χ : K →+ K →+ ℤ)

/-- An element `e : K` is **numerically exceptional** with respect to `χ` if `χ e e = 1`. -/
def IsNumericallyExceptional (e : K) : Prop := χ e e = 1
/-- Definitional equation for `IsNumericallyExceptional`. -/
theorem isNumericallyExceptional_def (e : K) : IsNumericallyExceptional χ e = (χ e e = 1) := rfl
/-- Equivalence unfolding `IsNumericallyExceptional`. -/
@[simp, grind =] theorem isNumericallyExceptional_iff (e : K) :
    IsNumericallyExceptional χ e ↔ χ e e = 1 := Iff.rfl
/-- An ordered pair `(e, f)` in `K` is a **numerically exceptional pair** if `χ e e = 1`,
`χ f f = 1`, and `χ f e = 0`. -/
def IsNumericallyExceptionalPair (e f : K) : Prop :=
  IsNumericallyExceptional χ e ∧ IsNumericallyExceptional χ f ∧ χ f e = 0
/-- Definitional equation for `IsNumericallyExceptionalPair`. -/
theorem isNumericallyExceptionalPair_def (e f : K) : IsNumericallyExceptionalPair χ e f =
    (IsNumericallyExceptional χ e ∧ IsNumericallyExceptional χ f ∧ χ f e = 0) := rfl
/-- Equivalence unfolding `IsNumericallyExceptionalPair`. -/
@[simp, grind =] theorem isNumericallyExceptionalPair_iff (e f : K) :
    IsNumericallyExceptionalPair χ e f ↔
      IsNumericallyExceptional χ e ∧ IsNumericallyExceptional χ f ∧ χ f e = 0 := Iff.rfl
/-- A finite sequence `e : Fin n → K` is a **numerically exceptional sequence** if
`χ (e i) (e i) = 1` for all `i` and `χ (e i) (e j) = 0` for all `j < i`. -/
def IsNumericallyExceptionalSequence {n : ℕ} (e : Fin n → K) : Prop :=
  (∀ i : Fin n, IsNumericallyExceptional χ (e i)) ∧ ∀ i j : Fin n, j < i → χ (e i) (e j) = 0
/-- Definitional equation for `IsNumericallyExceptionalSequence`. -/
theorem isNumericallyExceptionalSequence_def {n : ℕ} (e : Fin n → K) :
    IsNumericallyExceptionalSequence χ e = ((∀ i : Fin n, IsNumericallyExceptional χ (e i)) ∧
      ∀ i j : Fin n, j < i → χ (e i) (e j) = 0) := rfl
/-- Equivalence unfolding `IsNumericallyExceptionalSequence`. -/
@[grind =] theorem isNumericallyExceptionalSequence_iff {n : ℕ} (e : Fin n → K) :
    IsNumericallyExceptionalSequence χ e ↔ (∀ i : Fin n, IsNumericallyExceptional χ (e i)) ∧
      ∀ i j : Fin n, j < i → χ (e i) (e j) = 0 := Iff.rfl
/-- A two-term sequence `![e, f]` is numerically exceptional iff `(e, f)` is a numerically
exceptional pair. -/
@[simp, grind =] theorem isNumericallyExceptionalSequence_pair_iff (e f : K) :
    IsNumericallyExceptionalSequence χ ![e, f] ↔ IsNumericallyExceptionalPair χ e f := by
  rw [isNumericallyExceptionalSequence_iff, isNumericallyExceptionalPair_iff]
  refine ⟨fun ⟨hd, ho⟩ ↦ ⟨hd 0, hd 1, ho 1 0 (by decide)⟩,
    fun ⟨he, hf, hfe⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩⟩
  · interval_cases i <;> assumption
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 1 := by change j < i at hij; omega
    exact hfe

/-- The **left numerical reflection endomorphism** `s^L_e : K →+ K` sending `x ↦ x - χ(e, x) e`. -/
def leftReflection (e : K) : K →+ K :=
  AddMonoidHom.mk' (fun x ↦ x - χ e x • e) fun x y ↦ by rw [map_add, add_zsmul]; abel
/-- Underlying function formula for `leftReflection`. -/
theorem leftReflection_def (e : K) : (leftReflection χ e : K → K) = fun x ↦ x - χ e x • e := rfl
/-- Evaluation formula for `leftReflection`: `leftReflection χ e x = x - χ e x • e`. -/
@[simp, grind =] theorem leftReflection_apply (e x : K) :
    leftReflection χ e x = x - χ e x • e := rfl
/-- The **right numerical reflection endomorphism** `s^R_e : K →+ K` sending `x ↦ x - χ(x, e) e`. -/
def rightReflection (e : K) : K →+ K :=
  AddMonoidHom.mk' (fun x ↦ x - χ x e • e) fun x y ↦ by
    rw [AddMonoidHom.map_add, AddMonoidHom.add_apply, add_zsmul]; abel
/-- Underlying function formula for `rightReflection`. -/
theorem rightReflection_def (e : K) : (rightReflection χ e : K → K) = fun x ↦ x - χ x e • e := rfl
/-- Evaluation formula for `rightReflection`: `rightReflection χ e x = x - χ x e • e`. -/
@[simp, grind =] theorem rightReflection_apply (e x : K) :
    rightReflection χ e x = x - χ x e • e := rfl
/-- The **right Euler-orthogonal subgroup** `e^{⊥_χ} = {x ∈ K | χ(e, x) = 0}` as `(χ e).ker`. -/
def eulerRightOrthogonal (e : K) : AddSubgroup K := (χ e).ker
/-- Definitional equation identifying `eulerRightOrthogonal χ e` with `(χ e).ker`. -/
theorem eulerRightOrthogonal_def (e : K) : eulerRightOrthogonal χ e = (χ e).ker := rfl
/-- Membership characterization for `eulerRightOrthogonal`: `x ∈ eulerRightOrthogonal χ e` iff
`χ e x = 0`. -/
@[simp, grind =] theorem mem_eulerRightOrthogonal_iff (e x : K) :
    x ∈ eulerRightOrthogonal χ e ↔ χ e x = 0 := Iff.rfl
/-- The **left pair braid operator** `σ(x, y) = (s^L_x(y), x)` on `K × K`. -/
def pairBraidLeft (p : K × K) : K × K := (leftReflection χ p.1 p.2, p.1)
/-- Evaluation formula for `pairBraidLeft`. -/
@[simp, grind =] theorem pairBraidLeft_apply (p : K × K) :
    pairBraidLeft χ p = (leftReflection χ p.1 p.2, p.1) := rfl
/-- The **right pair braid operator** `σ'(u, v) = (v, s^R_v(u))` on `K × K`. -/
def pairBraidRight (p : K × K) : K × K := (p.2, rightReflection χ p.2 p.1)
/-- Evaluation formula for `pairBraidRight`. -/
@[simp, grind =] theorem pairBraidRight_apply (p : K × K) :
    pairBraidRight χ p = (p.2, rightReflection χ p.2 p.1) := rfl
/-- First adjacent braid generator `σ₁(x, y, z) = (s^L_x(y), x, z)` on `K × K × K`. -/
def tripleBraid₁ (t : K × K × K) : K × K × K := (leftReflection χ t.1 t.2.1, t.1, t.2.2)
/-- Evaluation formula for `tripleBraid₁`. -/
@[simp, grind =] theorem tripleBraid₁_apply (t : K × K × K) :
    tripleBraid₁ χ t = (leftReflection χ t.1 t.2.1, t.1, t.2.2) := rfl
/-- Second adjacent braid generator `σ₂(x, y, z) = (x, s^L_y(z), y)` on `K × K × K`. -/
def tripleBraid₂ (t : K × K × K) : K × K × K := (t.1, leftReflection χ t.2.1 t.2.2, t.2.1)
/-- Evaluation formula for `tripleBraid₂`. -/
@[simp, grind =] theorem tripleBraid₂_apply (t : K × K × K) :
    tripleBraid₂ χ t = (t.1, leftReflection χ t.2.1 t.2.2, t.2.1) := rfl

/-- When `IsNumericallyExceptional χ e`, `leftReflection χ e x` lies in `eulerRightOrthogonal χ e`
for every `x : K`. -/
theorem leftReflection_mem_eulerRightOrthogonal {e : K} (he : IsNumericallyExceptional χ e)
    (x : K) : leftReflection χ e x ∈ eulerRightOrthogonal χ e := by
  rw [mem_eulerRightOrthogonal_iff, leftReflection_apply, map_sub, map_zsmul, smul_eq_mul,
    (isNumericallyExceptional_iff χ e).mp he, mul_one, sub_self]
/-- Idempotent projection: when `IsNumericallyExceptional χ e`,
`(leftReflection χ e).comp (leftReflection χ e) = leftReflection χ e`. -/
theorem leftReflection_comp_self {e : K} (he : IsNumericallyExceptional χ e) :
    (leftReflection χ e).comp (leftReflection χ e) = leftReflection χ e := by
  ext x; have hx : χ e (leftReflection χ e x) = 0 := leftReflection_mem_eulerRightOrthogonal χ he x
  rw [AddMonoidHom.comp_apply, leftReflection_apply, hx, zero_zsmul, sub_zero]
/-- Range characterization: when `IsNumericallyExceptional χ e`,
`(leftReflection χ e).range = eulerRightOrthogonal χ e`. -/
theorem range_leftReflection {e : K} (he : IsNumericallyExceptional χ e) :
    (leftReflection χ e).range = eulerRightOrthogonal χ e := by
  ext x; rw [AddMonoidHom.mem_range, mem_eulerRightOrthogonal_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ leftReflection_mem_eulerRightOrthogonal χ he y,
    fun hx ↦ ⟨x, by rw [leftReflection_apply, hx, zero_zsmul, sub_zero]⟩⟩

/-- **Orthogonal lattice direct-sum splitting**: when `IsNumericallyExceptional χ e`,
`x ↦ (χ e x, leftReflection χ e x)` is `K ≃+ ℤ × eulerRightOrthogonal χ e` with inverse
`(m, z) ↦ m • e + z`. -/
def eulerSplittingAddEquiv {e : K} (he : IsNumericallyExceptional χ e) :
    K ≃+ ℤ × eulerRightOrthogonal χ e where
  toFun x := (χ e x, ⟨leftReflection χ e x, leftReflection_mem_eulerRightOrthogonal χ he x⟩)
  invFun p := p.1 • e + p.2.1
  left_inv x := by dsimp only; rw [leftReflection_apply, add_sub_cancel]
  right_inv := fun ⟨m, z, hz⟩ ↦ by
    have he1 : χ e e = 1 := he; have hz0 : χ e z = 0 := hz; ext <;> dsimp only
    · simp [he1, hz0]
    · rw [leftReflection_apply]; simp [he1, hz0]
  map_add' x y := by ext; exacts [map_add (χ e) x y, map_add (leftReflection χ e) x y]
/-- Underlying function formula for `eulerSplittingAddEquiv`. -/
theorem eulerSplittingAddEquiv_def {e : K} (he : IsNumericallyExceptional χ e) :
    (eulerSplittingAddEquiv χ he : K → ℤ × eulerRightOrthogonal χ e) =
      fun x ↦ (χ e x, ⟨leftReflection χ e x, leftReflection_mem_eulerRightOrthogonal χ he x⟩) := rfl
/-- Forward evaluation formula for `eulerSplittingAddEquiv`. -/
@[simp, grind =] theorem eulerSplittingAddEquiv_apply {e : K} (he : IsNumericallyExceptional χ e)
    (x : K) : eulerSplittingAddEquiv χ he x =
      (χ e x, ⟨leftReflection χ e x, leftReflection_mem_eulerRightOrthogonal χ he x⟩) := rfl
/-- Inverse evaluation formula for `eulerSplittingAddEquiv`: `(m, z) ↦ m • e + z`. -/
@[simp, grind =] theorem eulerSplittingAddEquiv_symm_apply {e : K}
    (he : IsNumericallyExceptional χ e) (p : ℤ × eulerRightOrthogonal χ e) :
    (eulerSplittingAddEquiv χ he).symm p = p.1 • e + p.2.1 := rfl

variable {χ} in
/-- Left pair braiding preserves numerically exceptional pairs. -/
theorem IsNumericallyExceptionalPair.pairBraidLeft {e f : K}
    (h : IsNumericallyExceptionalPair χ e f) : IsNumericallyExceptionalPair χ
      (CategoryTheory.pairBraidLeft χ (e, f)).1 (CategoryTheory.pairBraidLeft χ (e, f)).2 := by
  rcases h with ⟨he, hf, hfe⟩; rw [isNumericallyExceptional_iff] at he hf
  refine ⟨?_, he, leftReflection_mem_eulerRightOrthogonal χ he f⟩
  rw [isNumericallyExceptional_iff, pairBraidLeft_apply, leftReflection_apply]; dsimp only
  simp [he, hf, hfe]
variable {χ} in
/-- Right pair braiding preserves numerically exceptional pairs. -/
theorem IsNumericallyExceptionalPair.pairBraidRight {u v : K}
    (h : IsNumericallyExceptionalPair χ u v) : IsNumericallyExceptionalPair χ
      (CategoryTheory.pairBraidRight χ (u, v)).1 (CategoryTheory.pairBraidRight χ (u, v)).2 := by
  rcases h with ⟨hu, hv, hvu⟩; rw [isNumericallyExceptional_iff] at hu hv; refine ⟨hv, ?_, ?_⟩
  · rw [isNumericallyExceptional_iff, pairBraidRight_apply, rightReflection_apply]; dsimp only
    simp [hu, hv, hvu]
  · rw [pairBraidRight_apply, rightReflection_apply]; dsimp only
    simp [hv]
variable {χ} in
/-- Right pair braiding inverts left pair braiding: `σ'(σ(e, f)) = (e, f)`. -/
theorem IsNumericallyExceptionalPair.pairBraidRight_pairBraidLeft {e f : K}
    (h : IsNumericallyExceptionalPair χ e f) :
    CategoryTheory.pairBraidRight χ (CategoryTheory.pairBraidLeft χ (e, f)) = (e, f) := by
  rcases h with ⟨he, _, hfe⟩; rw [isNumericallyExceptional_iff] at he; ext; · rfl
  dsimp only [CategoryTheory.pairBraidRight, CategoryTheory.pairBraidLeft,
    rightReflection_apply, leftReflection_apply]
  have hue : χ (f - χ e f • e) e = -χ e f := by simp [hfe, he]
  rw [hue, neg_zsmul, sub_neg_eq_add, sub_add_cancel]
variable {χ} in
/-- Left pair braiding inverts right pair braiding: `σ(σ'(u, v)) = (u, v)`. -/
theorem IsNumericallyExceptionalPair.pairBraidLeft_pairBraidRight {u v : K}
    (h : IsNumericallyExceptionalPair χ u v) :
    CategoryTheory.pairBraidLeft χ (CategoryTheory.pairBraidRight χ (u, v)) = (u, v) := by
  rcases h with ⟨_, hv, hvu⟩; rw [isNumericallyExceptional_iff] at hv; ext; swap; · rfl
  dsimp only [CategoryTheory.pairBraidLeft, CategoryTheory.pairBraidRight,
    leftReflection_apply, rightReflection_apply]
  have hve : χ v (u - χ u v • v) = -χ u v := by simp [hvu, hv]
  rw [hve, neg_zsmul, sub_neg_eq_add, sub_add_cancel]

variable {χ} in
/-- First adjacent braid `tripleBraid₁` preserves numerically exceptional triples. -/
theorem IsNumericallyExceptionalSequence.tripleBraid₁ {e₁ e₂ e₃ : K}
    (h : IsNumericallyExceptionalSequence χ ![e₁, e₂, e₃]) :
    let t := CategoryTheory.tripleBraid₁ χ (e₁, e₂, e₃)
    IsNumericallyExceptionalSequence χ ![t.1, t.2.1, t.2.2] := by
  rcases h with ⟨hd, ho⟩
  have hp := IsNumericallyExceptionalPair.pairBraidLeft ⟨hd 0, hd 1, ho 1 0 (by decide)⟩
  have h31 : χ e₃ e₁ = 0 := ho 2 0 (by decide); have h32 : χ e₃ e₂ = 0 := ho 2 1 (by decide)
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
  · interval_cases i; exacts [hp.1, hp.2.1, hd 2]
  · change j < i at hij; interval_cases i <;> interval_cases j <;> try omega
    exacts [hp.2.2, by change χ e₃ (e₂ - χ e₁ e₂ • e₁) = 0; simp [h32, h31], h31]
variable {χ} in
/-- Second adjacent braid `tripleBraid₂` preserves numerically exceptional triples. -/
theorem IsNumericallyExceptionalSequence.tripleBraid₂ {e₁ e₂ e₃ : K}
    (h : IsNumericallyExceptionalSequence χ ![e₁, e₂, e₃]) :
    let t := CategoryTheory.tripleBraid₂ χ (e₁, e₂, e₃)
    IsNumericallyExceptionalSequence χ ![t.1, t.2.1, t.2.2] := by
  rcases h with ⟨hd, ho⟩
  have hp := IsNumericallyExceptionalPair.pairBraidLeft ⟨hd 1, hd 2, ho 2 1 (by decide)⟩
  have h21 : χ e₂ e₁ = 0 := ho 1 0 (by decide); have h31 : χ e₃ e₁ = 0 := ho 2 0 (by decide)
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
  · interval_cases i; exacts [hd 0, hp.1, hp.2.1]
  · change j < i at hij; interval_cases i <;> interval_cases j <;> try omega
    · change χ (e₃ - χ e₂ e₃ • e₂) e₁ = 0; simp [h31, h21]
    · exact h21
    · exact hp.2.2

/-- Sharp **Artin braid relation** (`σ₁ ∘ σ₂ ∘ σ₁ = σ₂ ∘ σ₁ ∘ σ₂`) if `χ e₁ e₁ = 1, χ e₂ e₁ = 0`. -/
theorem tripleBraid_artin_of_left {e₁ e₂ e₃ : K}
    (he₁ : IsNumericallyExceptional χ e₁) (h₂₁ : χ e₂ e₁ = 0) :
    tripleBraid₁ χ (tripleBraid₂ χ (tripleBraid₁ χ (e₁, e₂, e₃))) =
      tripleBraid₂ χ (tripleBraid₁ χ (tripleBraid₂ χ (e₁, e₂, e₃))) := by
  have he1 : χ e₁ e₁ = 1 := he₁
  have hχL : χ (e₂ - χ e₁ e₂ • e₁) (e₃ - χ e₁ e₃ • e₁) = χ e₂ e₃ := by simp [he1, h₂₁]
  ext
  · simp only [tripleBraid₁_apply, tripleBraid₂_apply, leftReflection_apply]
    rw [hχL, map_sub (χ e₁), map_zsmul, smul_eq_mul, sub_zsmul, zsmul_sub, mul_zsmul]; abel
  · rfl
  · rfl
variable {χ} in
/-- **Artin braid relation** (`σ₁ ∘ σ₂ ∘ σ₁ = σ₂ ∘ σ₁ ∘ σ₂`) for `IsNumericallyExceptionalSequence`
of length `3`. -/
theorem IsNumericallyExceptionalSequence.tripleBraid_artin {e : Fin 3 → K}
    (h : IsNumericallyExceptionalSequence χ e) :
    CategoryTheory.tripleBraid₁ χ
        (CategoryTheory.tripleBraid₂ χ (CategoryTheory.tripleBraid₁ χ (e 0, e 1, e 2))) =
      CategoryTheory.tripleBraid₂ χ
        (CategoryTheory.tripleBraid₁ χ (CategoryTheory.tripleBraid₂ χ (e 0, e 1, e 2))) :=
  tripleBraid_artin_of_left χ (h.1 0) (h.2 1 0 (by decide))
variable {χ} in
/-- Vector form of `IsNumericallyExceptionalSequence.tripleBraid_artin` on `![e₁, e₂, e₃]`. -/
theorem IsNumericallyExceptionalSequence.tripleBraid_artin_vec {e₁ e₂ e₃ : K}
    (h : IsNumericallyExceptionalSequence χ ![e₁, e₂, e₃]) :
    CategoryTheory.tripleBraid₁ χ
        (CategoryTheory.tripleBraid₂ χ (CategoryTheory.tripleBraid₁ χ (e₁, e₂, e₃))) =
      CategoryTheory.tripleBraid₂ χ
        (CategoryTheory.tripleBraid₁ χ (CategoryTheory.tripleBraid₂ χ (e₁, e₂, e₃))) :=
  h.tripleBraid_artin
end NumericEulerBraid
section TriangulatedK0Compatibility
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
open TauCeti in
/-- **$K_0$-compatibility of left mutation triangles**: `[T.obj₃] = s^L_{[E]}([T.obj₂])`. -/
theorem triangulatedK0_of_eq_leftReflection (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) (E : C)
    {T : Triangle C} (hT : T ∈ distTriang C)
    (hU : TriangulatedK0.of T.obj₁ = χ (.of E) (.of T.obj₂) • .of E) :
    TriangulatedK0.of T.obj₃ = leftReflection χ (.of E) (.of T.obj₂) := by
  rw [leftReflection_apply, TriangulatedK0.of_eq_sub_of_distTriang hT, hU]
open TauCeti in
/-- Unbundled `Triangle.mk` form of `CategoryTheory.triangulatedK0_of_eq_leftReflection`. -/
theorem triangulatedK0_of_mk_eq_leftReflection (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ)
    {E U F M : C} {f : U ⟶ F} {g : F ⟶ M} {h : M ⟶ U⟦(1 : ℤ)⟧}
    (hdist : Triangle.mk f g h ∈ distTriang C)
    (hU : TriangulatedK0.of U = χ (.of E) (.of F) • .of E) :
    TriangulatedK0.of M = leftReflection χ (.of E) (.of F) :=
  triangulatedK0_of_eq_leftReflection χ E hdist hU
open TauCeti in
/-- **$K_0$-compatibility of right mutation triangles**: `[T.obj₁] = s^R_{[F]}([T.obj₂])`. -/
theorem triangulatedK0_of_eq_rightReflection (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) (F : C)
    {T : Triangle C} (hT : T ∈ distTriang C)
    (hV : TriangulatedK0.of T.obj₃ = χ (.of T.obj₂) (.of F) • .of F) :
    TriangulatedK0.of T.obj₁ = rightReflection χ (.of F) (.of T.obj₂) := by
  rw [rightReflection_apply, ← hV, TriangulatedK0.of_distTriang hT, add_sub_cancel_right]
end TriangulatedK0Compatibility
/-! ### Domain-authentic `[Nontrivial]` categorical and numerical witnesses -/

section HomotopyWitnesses
/-- Positive categorical witness: `ℚ[0]` in `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`
is `ℚ`-exceptional. -/
theorem isExceptional_ratSingleZero :
    IsExceptional ℚ
      ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  rw [isExceptional_iff_bijective_toSpanSingleton_id]
  exact ⟨((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0
      ).bijective_toSpanSingleton_id_obj_iff_of_bijective ℚ
        ⟨HomotopyCategory.singleFunctor_map_injective 0,
          HomotopyCategory.singleFunctor_map_surjective 0⟩).mpr
      (ModuleCat.bijective_toSpanSingleton_id_self ℚ),
    HomotopyCategory.isPretilting_singleFunctor_obj _ 0⟩
/-- Negative categorical witness (zero object): `0` is not `ℚ`-exceptional. -/
theorem not_isExceptional_ratZero :
    ¬ IsExceptional ℚ (0 : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :=
  fun h ↦ h.not_isZero (isZero_zero _)
/-- Negative categorical witness (nonzero rank-two stalk): `(ℚ ⊞ ℚ)[0]` is non-zero yet not
`ℚ`-exceptional. -/
theorem not_isExceptional_ratBiprodSingleZero :
    ¬ IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
        (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ)) ∧
      ¬ IsExceptional ℚ ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
        (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ)) := by
  let F := HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0; let Q := ModuleCat.of ℚ ℚ
  have hbij : Function.Bijective (F.map (X := Q ⊞ Q) (Y := Q ⊞ Q)) :=
    ⟨HomotopyCategory.singleFunctor_map_injective 0,
      HomotopyCategory.singleFunctor_map_surjective 0⟩
  have hQ0 : ¬ IsZero Q := not_isZero_of_injective_toSpanSingleton_id
    (ModuleCat.bijective_toSpanSingleton_id_self ℚ).injective
  refine ⟨fun hZ ↦ hQ0 ?_, fun hExc ↦ not_bijective_toSpanSingleton_id_biprod_self ℚ hQ0
    ((F.bijective_toSpanSingleton_id_obj_iff_of_bijective ℚ hbij).mp
      hExc.bijective_toSpanSingleton_id)⟩
  have hid : 𝟙 (Q ⊞ Q) = 0 := hbij.injective (by
    rw [Functor.map_id, Functor.map_zero]; exact (IsZero.iff_id_eq_zero _).mp hZ)
  exact (IsZero.iff_id_eq_zero _).mpr
    (by simpa using congrArg (fun g ↦ biprod.inl ≫ g ≫ biprod.fst) hid)
/-- Positive and negative `[Nontrivial]` witnesses for `IsLeftMutationTriangle` and
`IsRightMutationTriangle` in `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`. -/
theorem isLeftAndRightMutationTriangle_ratWitness :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let T := binaryBiproductTriangle E₀ E₀
    IsLeftMutationTriangle E₀ (E₀ ⊞ E₀) E₀ T ∧ IsRightMutationTriangle (E₀ ⊞ E₀) E₀ E₀ T ∧
      ¬ IsLeftMutationTriangle (0 : H) (E₀ ⊞ E₀) E₀ T ∧
      ¬ IsRightMutationTriangle (E₀ ⊞ E₀) (0 : H) E₀ T := by
  intro H E₀ T
  have hMem := ObjectProperty.le_thickClosure (ObjectProperty.singleton E₀) E₀ (by simp)
  have hZLe : (ObjectProperty.singleton (0 : H)).thickClosure ≤ (IsZero : ObjectProperty H) :=
    ObjectProperty.thickClosure_le_iff.mpr (ObjectProperty.singleton_le_iff.mpr (isZero_zero H))
  exact ⟨⟨binaryBiproductTriangle_distinguished E₀ E₀, rfl, rfl, hMem⟩,
    ⟨binaryBiproductTriangle_distinguished E₀ E₀, rfl, rfl, hMem⟩,
    fun h ↦ isExceptional_ratSingleZero.not_isZero (hZLe E₀ h.2.2.2),
    fun h ↦ isExceptional_ratSingleZero.not_isZero (hZLe E₀ h.2.2.2)⟩
/-- Positive pair and sequence witness in `H × H`: `(ℚ[0], 0)` and `(0, ℚ[0])` form a
`ℚ`-exceptional pair and sequence, whereas `![(ℚ[0], 0)]` is not full. -/
theorem isExceptionalPair_ratProdSingleZero :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let E₁ : H × H := (Prod.sectL H (0 : H)).obj E₀; let E₂ : H × H := (Prod.sectR (0 : H) H).obj E₀
    IsExceptionalPair ℚ E₁ E₂ ∧ IsExceptionalSequence ℚ ![E₁, E₂] ∧
      ¬ IsFullExceptionalSequence ℚ ![E₁] := by
  intro H E₀ E₁ E₂
  have : (Prod.sectL H (0 : H)).Full :=
    { map_surjective := fun f ↦ ⟨f.1, Prod.hom_ext rfl ((isZero_zero H).eq_of_src _ _)⟩ }
  have : (Prod.sectL H (0 : H)).Faithful := { map_injective := fun h ↦ congrArg _root_.Prod.fst h }
  have : (Prod.sectR (0 : H) H).Full :=
    { map_surjective := fun f ↦ ⟨f.2, Prod.hom_ext ((isZero_zero H).eq_of_src _ _) rfl⟩ }
  have : (Prod.sectR (0 : H) H).Faithful := { map_injective := fun h ↦ congrArg _root_.Prod.snd h }
  have hPair : IsExceptionalPair ℚ E₁ E₂ :=
    ⟨(isExceptional_obj_iff ℚ (Prod.sectL H (0 : H)) E₀).mpr isExceptional_ratSingleZero,
      (isExceptional_obj_iff ℚ (Prod.sectR (0 : H) H) E₀).mpr isExceptional_ratSingleZero,
      fun ℓ f ↦ Prod.hom_ext ((isZero_zero H).eq_of_src f.1 0)
        (((shiftFunctor H ℓ).map_isZero (isZero_zero H)).eq_of_tgt f.2 0)⟩
  refine ⟨hPair, (isExceptionalSequence_pair_iff ℚ E₁ E₂).mpr hPair, fun hFull ↦ ?_⟩
  have hFull' := ((isFullExceptionalSequence_iff ℚ ![E₁]).mp hFull).2
  have hMapLe : ((ObjectProperty.ofObj ![E₁]).map (CategoryTheory.Prod.snd H H)).thickClosure ≤
      (IsZero : ObjectProperty H) := by
    rw [ObjectProperty.thickClosure_le_iff]; rintro X ⟨W, hW, ⟨e⟩⟩
    obtain ⟨i, hi⟩ := (ObjectProperty.ofObj_iff ![E₁] W).mp hW; obtain rfl : i = 0 := by omega
    exact (isZero_zero H).of_iso
      (e.symm.trans ((CategoryTheory.Prod.snd H H).mapIso (eqToIso hi.symm)))
  exact isExceptional_ratSingleZero.not_isZero (hMapLe E₀ (map_thickClosure_le _
    (CategoryTheory.Prod.snd H H) E₀ ⟨E₂, hFull'.symm ▸ trivial, ⟨Iso.refl E₀⟩⟩))
/-- Positive full exceptional sequence witness: in `[Nontrivial]`
`D = (ObjectProperty.singleton ℚ[0]).thickClosure.FullSubcategory`, `![ℚ[0]]` is full. -/
theorem isFullExceptionalSequence_ratSingleZeroFullSubcategory :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let P : ObjectProperty H := (ObjectProperty.singleton E₀).thickClosure
    let X₀ : P.FullSubcategory := ⟨E₀, ObjectProperty.le_thickClosure _ _ (by simp)⟩
    Nontrivial P.FullSubcategory ∧ IsFullExceptionalSequence ℚ ![X₀] := by
  intro H E₀ P X₀
  have hNontriv : Nontrivial P.FullSubcategory := ⟨⟨⟨0, P.prop_zero⟩, X₀, fun h ↦ by
    have hZ : IsZero E₀ := by rw [← show (0 : H) = E₀ from congrArg (·.obj) h]; exact isZero_zero H
    exact isExceptional_ratSingleZero.not_isZero hZ⟩⟩
  refine ⟨hNontriv, (isFullExceptionalSequence_iff ℚ ![X₀]).mpr
    ⟨(isExceptionalSequence_singleton_iff ℚ ![X₀]).mpr
      ((isExceptional_obj_iff ℚ P.ι X₀).mp isExceptional_ratSingleZero), ?_⟩⟩
  let S : ObjectProperty P.FullSubcategory := (ObjectProperty.ofObj ![X₀]).thickClosure
  let Q : ObjectProperty H := S.map P.ι
  have : Q.IsStableUnderRetracts := { of_retract := fun r ⟨W, hW, ⟨e⟩⟩ ↦
    ⟨⟨_, P.prop_of_retract r (P.prop_of_iso e W.2)⟩, S.prop_of_retract
      ⟨P.fullyFaithfulι.preimage (r.i ≫ e.inv), P.fullyFaithfulι.preimage (e.hom ≫ r.r),
        P.ι.map_injective (by
          rw [Functor.map_comp, Functor.map_id, P.fullyFaithfulι.map_preimage,
            P.fullyFaithfulι.map_preimage, assoc, ← assoc e.inv, e.inv_hom_id, id_comp]
          exact r.retract)⟩
      hW, ⟨Iso.refl _⟩⟩ }
  have : Q.IsTriangulated := inferInstance
  have : Q.IsThick := { toIsTriangulated := inferInstance, toIsStableUnderRetracts := ‹_› }
  have hP_le_Q : P ≤ Q := by
    rw [ObjectProperty.thickClosure_le_iff, ObjectProperty.singleton_le_iff]
    exact ⟨X₀, ObjectProperty.le_thickClosure _ _ (ObjectProperty.ofObj_apply ![X₀] 0),
      ⟨Iso.refl _⟩⟩
  rw [eq_top_iff]; rintro ⟨Y, hY⟩ _; obtain ⟨W, hW, ⟨e⟩⟩ := hP_le_Q Y hY
  exact S.prop_of_iso (P.fullyFaithfulι.preimageIso e) hW
end HomotopyWitnesses
section NumericalWitnesses
/-- Explicit non-symmetric unimodular upper-triangular `ℤ`-bilinear form on `ℤ × ℤ × ℤ` given by
`χ(x, y) = x₁ y₁ + x₂ y₂ + x₃ y₃ + x₁ y₂ + x₂ y₃`. -/
def upperTriangularUnimodularForm : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) →+ ℤ where
  toFun x :=
    { toFun := fun y ↦ x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 + x.1 * y.2.1 + x.2.1 * y.2.2
      map_zero' := by simp
      map_add' := fun y z ↦ by
        change x.1 * (y.1 + z.1) + x.2.1 * (y.2.1 + z.2.1) + x.2.2 * (y.2.2 + z.2.2) +
          x.1 * (y.2.1 + z.2.1) + x.2.1 * (y.2.2 + z.2.2) = _; ring }
  map_zero' := by ext y; simp
  map_add' x₁ x₂ := by
    ext y; change (x₁.1 + x₂.1) * y.1 + (x₁.2.1 + x₂.2.1) * y.2.1 + (x₁.2.2 + x₂.2.2) * y.2.2 +
        (x₁.1 + x₂.1) * y.2.1 + (x₁.2.1 + x₂.2.1) * y.2.2 =
      (x₁.1 * y.1 + x₁.2.1 * y.2.1 + x₁.2.2 * y.2.2 + x₁.1 * y.2.1 + x₁.2.1 * y.2.2) +
        (x₂.1 * y.1 + x₂.2.1 * y.2.1 + x₂.2.2 * y.2.2 + x₂.1 * y.2.1 + x₂.2.1 * y.2.2); ring
/-- Evaluation formula for `upperTriangularUnimodularForm`. -/
@[simp, grind =] theorem upperTriangularUnimodularForm_apply (x y : ℤ × ℤ × ℤ) :
    upperTriangularUnimodularForm x y =
      x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 + x.1 * y.2.1 + x.2.1 * y.2.2 := rfl
/-- Positive numerical witness: `((1, 0, 0), (0, 1, 0), (0, 0, 1))` in `ℤ × ℤ × ℤ` is a
numerically exceptional sequence for `upperTriangularUnimodularForm`. -/
theorem isNumericallyExceptionalSequence_stdBasis :
    IsNumericallyExceptionalSequence upperTriangularUnimodularForm
      ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ))] := by
  simp only [isNumericallyExceptionalSequence_iff, isNumericallyExceptional_iff]; decide
/-- Non-triviality of the braid action on the standard basis triple for
`upperTriangularUnimodularForm`: `σ₁(e₁, e₂, e₃) ≠ (e₁, e₂, e₃)` with Artin's braid relation. -/
theorem tripleBraid₁_upperTriangular_ne_self :
    let t : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    let χ := upperTriangularUnimodularForm
    tripleBraid₁ χ t ≠ t ∧
      tripleBraid₁ χ (tripleBraid₂ χ (tripleBraid₁ χ t)) =
        tripleBraid₂ χ (tripleBraid₁ χ (tripleBraid₂ χ t)) :=
  ⟨by decide, isNumericallyExceptionalSequence_stdBasis.tripleBraid_artin_vec⟩
/-- Negative numerical witnesses: `(0, 0, 0)` is not numerically exceptional, and `((0, 1, 0),
(1, 0, 0))` fails numerical semiorthogonality since `χ((1, 0, 0), (0, 1, 0)) = 1 ≠ 0`. -/
theorem not_isNumericallyExceptional_zero_and_reversedPair :
    ¬ IsNumericallyExceptional upperTriangularUnimodularForm ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∧
      ¬ IsNumericallyExceptionalPair upperTriangularUnimodularForm
        ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
  simp [isNumericallyExceptionalPair_iff, isNumericallyExceptional_iff]
end NumericalWitnesses
end CategoryTheory
