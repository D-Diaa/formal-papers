module

public import PaperLib.AlgebraicGeometry.DerivedCategory.PointLike
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Exceptional Objects, Exceptional Collections, and the Beilinson Pair on `ℙ¹_k`

Exceptional objects (`CategoryTheory.Triangulated.IsExceptional`), exceptional collections
(`IsExceptionalCollection`), and strong exceptional collections (`IsStrongExceptionalCollection`)
in `k`-linear categories with `ℤ`-shifts; isomorphism, shift, and fully faithful shift-commuting
`k`-linear functor invariance; division-ring indecomposability and biproduct-splitting rigidity;
upper unitriangular Euler Gram matrices (`det = 1`) and `ℤ`-linear independence in
`TauCeti.TriangulatedK0`; the derived Hom--cohomology and invertible-tensor bridges for `k`-schemes;
and Beilinson's strong exceptional pair `(𝒪(-1)[0], 𝒪[0])` in `D(ℙ¹_k)` and `D^b(ℙ¹_k)`.

## Main declarations

* `CategoryTheory.Triangulated.IsExceptional`, `IsExceptionalCollection`,
  `IsStrongExceptionalCollection`, `IsExceptional.isPointLike`, `IsExceptional.scalarLinearEquiv`,
  `IsExceptional.scalarEndAlgEquiv`, `IsExceptional.indecomposable`,
  `IsExceptionalCollection.det_eulerGramMatrix`, `linearIndependent_triangulatedK0`.
* `AlgebraicGeometry.extStructureSheafCohomologyLinearEquiv`, `structureComplexHomShiftLinearEquiv`,
  `invertibleTensorHomShiftLinearEquiv`, `projectiveLineTwistingHomShiftLinearEquiv`,
  `isExceptional_projectiveLineTwistingComplex`,
  `isStrongExceptionalCollection_beilinsonPair_projectiveLine`,
  `isStrongExceptionalCollection_bounded_beilinsonPair_projectiveLine`.
-/

@[expose] public section
namespace CategoryTheory
open Limits
universe w w' v v' u u'
namespace Triangulated
section Definitions
variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- `E : C` is *exceptional* over `k` if `c ↦ c • 𝟙 E` (`k → E ⟶ E`) is bijective and `E ⟶ E⟦n⟧`
is a subsingleton for all `n ≠ 0`. -/
def IsExceptional (E : C) : Prop :=
  Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧
    ∀ ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧)

/-- Definitional equality expanding `IsExceptional k E`. -/
theorem isExceptional_def (E : C) : IsExceptional k E = (Function.Bijective
    (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧ ∀ ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧)) := rfl

/-- Characterization of `IsExceptional k E`. -/
@[grind =] theorem isExceptional_iff (E : C) : IsExceptional k E ↔ Function.Bijective
    (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧ ∀ ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧) :=
  Iff.rfl

/-- `E : Fin m → C` is an *exceptional collection* over `k` if each `E r` is exceptional over `k`
and `E j ⟶ (E i)⟦n⟧` is a subsingleton for all `i < j` and `n : ℤ`. -/
def IsExceptionalCollection {m : ℕ} (E : Fin m → C) : Prop :=
  (∀ r : Fin m, IsExceptional k (E r)) ∧
    ∀ ⦃i j : Fin m⦄, i < j → ∀ n : ℤ, Subsingleton (E j ⟶ (E i)⟦n⟧)

/-- Definitional equality expanding `IsExceptionalCollection k E`. -/
theorem isExceptionalCollection_def {m : ℕ} (E : Fin m → C) :
    IsExceptionalCollection k E = ((∀ r : Fin m, IsExceptional k (E r)) ∧
      ∀ ⦃i j : Fin m⦄, i < j → ∀ n : ℤ, Subsingleton (E j ⟶ (E i)⟦n⟧)) := rfl

/-- Characterization of `IsExceptionalCollection k E`. -/
@[grind =] theorem isExceptionalCollection_iff {m : ℕ} (E : Fin m → C) :
    IsExceptionalCollection k E ↔ (∀ r : Fin m, IsExceptional k (E r)) ∧
      ∀ ⦃i j : Fin m⦄, i < j → ∀ n : ℤ, Subsingleton (E j ⟶ (E i)⟦n⟧) := Iff.rfl

/-- `E : Fin m → C` is a *strong exceptional collection* over `k` if it is an exceptional collection
and `E i ⟶ (E j)⟦n⟧` is a subsingleton for all `i, j` and `n ≠ 0`. -/
def IsStrongExceptionalCollection {m : ℕ} (E : Fin m → C) : Prop :=
  IsExceptionalCollection k E ∧ ∀ (i j : Fin m) ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E i ⟶ (E j)⟦n⟧)

/-- Definitional equality expanding `IsStrongExceptionalCollection k E`. -/
theorem isStrongExceptionalCollection_def {m : ℕ} (E : Fin m → C) :
    IsStrongExceptionalCollection k E = (IsExceptionalCollection k E ∧
      ∀ (i j : Fin m) ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E i ⟶ (E j)⟦n⟧)) := rfl

/-- Characterization of `IsStrongExceptionalCollection k E`. -/
@[grind =] theorem isStrongExceptionalCollection_iff {m : ℕ} (E : Fin m → C) :
    IsStrongExceptionalCollection k E ↔ IsExceptionalCollection k E ∧
      ∀ (i j : Fin m) ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E i ⟶ (E j)⟦n⟧) := Iff.rfl
end Definitions
section BasicAPI
private lemma subsingleton_hom_shift_of_iso {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (n : ℤ) (h : Subsingleton (X ⟶ Y⟦n⟧)) :
    Subsingleton (X' ⟶ Y'⟦n⟧) := ⟨fun f g ↦ by
  have hfg : eX.hom ≫ f ≫ (shiftFunctor C n).map eY.inv =
      eX.hom ≫ g ≫ (shiftFunctor C n).map eY.inv := h.elim _ _
  exact (cancel_mono ((shiftFunctor C n).map eY.inv)).mp ((Iso.cancel_iso_hom_left eX _ _).mp hfg)⟩
variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- The scalar endomorphism map `c ↦ c • 𝟙 E` is bijective for every `k`-exceptional object `E`. -/
theorem IsExceptional.bijective_toSpanSingleton_id {E : C} (hE : Triangulated.IsExceptional k E) :
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := hE.1

/-- For a `k`-exceptional object `E` and `n ≠ 0`, `Hom(E, E⟦n⟧)` is subsingleton. -/
theorem IsExceptional.subsingleton_hom_shift {E : C} (hE : IsExceptional k E) {n : ℤ}
    (hn : n ≠ 0) : Subsingleton (E ⟶ E⟦n⟧) := hE.2 hn

/-- Every morphism `E ⟶ E⟦n⟧` (`n ≠ 0`) on a `k`-exceptional object `E` vanishes. -/
theorem IsExceptional.hom_shift_eq_zero {E : C} (hE : IsExceptional k E) {n : ℤ} (hn : n ≠ 0)
    (f : E ⟶ E⟦n⟧) : f = 0 := (hE.2 hn).elim f 0

/-- Every `k`-exceptional object is `k`-point-like (`CategoryTheory.IsPointLike`). -/
theorem IsExceptional.isPointLike {E : C} (hE : IsExceptional k E) : IsPointLike k E :=
  (isPointLike_iff k E).mpr ⟨hE.1, fun _ hm ↦ hE.2 (ne_of_lt hm)⟩

/-- Canonical `k`-linear equivalence `k ≃ₗ[k] (E ⟶ E)` (`c ↦ c • 𝟙 E`) for `k`-exceptional `E`. -/
noncomputable def IsExceptional.scalarLinearEquiv {E : C} (hE : IsExceptional k E) :
    k ≃ₗ[k] (E ⟶ E) := toSpanSingletonIdLinearEquiv hE.1

/-- Definitional equality expanding `IsExceptional.scalarLinearEquiv`. -/
theorem IsExceptional.scalarLinearEquiv_def {E : C} (hE : IsExceptional k E) :
    hE.scalarLinearEquiv = toSpanSingletonIdLinearEquiv hE.1 := rfl

/-- Evaluation of `IsExceptional.scalarLinearEquiv` on a scalar `c : k`. -/
@[simp, grind =] theorem IsExceptional.scalarLinearEquiv_apply {E : C} (hE : IsExceptional k E)
    (c : k) : hE.scalarLinearEquiv c = c • 𝟙 E := toSpanSingletonIdLinearEquiv_apply hE.1 c

/-- The inverse of `IsExceptional.scalarLinearEquiv` maps `𝟙 E` to `1`. -/
@[simp, grind =] theorem IsExceptional.scalarLinearEquiv_symm_id {E : C} (hE : IsExceptional k E) :
    hE.scalarLinearEquiv.symm (𝟙 E) = 1 := toSpanSingletonIdLinearEquiv_symm_id hE.1

/-- Over a nontrivial semiring `k`, every `k`-exceptional object is nonzero. -/
theorem IsExceptional.not_isZero [Nontrivial k] {E : C} (hE : IsExceptional k E) : ¬ IsZero E :=
  hE.isPointLike.not_isZero

/-- Over a nontrivial semiring `k`, the identity morphism of a `k`-exceptional object is nonzero. -/
theorem IsExceptional.id_ne_zero [Nontrivial k] {E : C} (hE : IsExceptional k E) :
    (𝟙 E : E ⟶ E) ≠ 0 := id_ne_zero_of_injective_toSpanSingleton_id hE.1.injective

/-- Over a nontrivial semiring `k`, no self-biproduct `E ⊞ E` is `k`-exceptional. -/
theorem not_isExceptional_biprod_self [Nontrivial k] [HasBinaryBiproducts C] (E : C) :
    ¬ IsExceptional k (E ⊞ E) := fun hEE ↦ by
  by_cases hE : IsZero E
  · refine hEE.id_ne_zero ((biprod.total (X := E) (Y := E)).symm.trans ?_)
    rw [hE.eq_of_src biprod.inl 0, hE.eq_of_src biprod.inr 0, Limits.comp_zero, Limits.comp_zero,
      add_zero]
  · exact not_bijective_toSpanSingleton_id_biprod_self k hE hEE.1

/-- Each member `E r` of a `k`-exceptional collection is `k`-exceptional. -/
theorem IsExceptionalCollection.isExceptional {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) (r : Fin m) : IsExceptional k (E r) := hE.1 r

/-- Backward shifted Hom spaces `Hom(E j, (E i)⟦n⟧)` (`i < j`) are subsingleton. -/
theorem IsExceptionalCollection.subsingleton_hom_shift {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) {i j : Fin m} (hij : i < j) (n : ℤ) :
    Subsingleton (E j ⟶ (E i)⟦n⟧) := hE.2 hij n

/-- Every backward shifted morphism `E j ⟶ (E i)⟦n⟧` (`i < j`) vanishes. -/
theorem IsExceptionalCollection.hom_shift_eq_zero {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) {i j : Fin m} (hij : i < j) (n : ℤ)
    (f : E j ⟶ (E i)⟦n⟧) : f = 0 := (hE.2 hij n).elim f 0

/-- Every strong exceptional collection is an exceptional collection. -/
theorem IsStrongExceptionalCollection.isExceptionalCollection {m : ℕ} {E : Fin m → C}
    (hE : IsStrongExceptionalCollection k E) : IsExceptionalCollection k E := hE.1

/-- Each member `E r` of a strong exceptional collection is `k`-exceptional. -/
theorem IsStrongExceptionalCollection.isExceptional {m : ℕ} {E : Fin m → C}
    (hE : IsStrongExceptionalCollection k E) (r : Fin m) : IsExceptional k (E r) := hE.1.1 r

/-- For a strong exceptional collection and `n ≠ 0`, `Hom(E i, (E j)⟦n⟧)` is subsingleton. -/
theorem IsStrongExceptionalCollection.subsingleton_hom_shift {m : ℕ} {E : Fin m → C}
    (hE : IsStrongExceptionalCollection k E) (i j : Fin m) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (E i ⟶ (E j)⟦n⟧) := hE.2 i j hn

/-- Every nonzero-degree shifted morphism `E i ⟶ (E j)⟦n⟧` (`n ≠ 0`) vanishes. -/
theorem IsStrongExceptionalCollection.hom_shift_eq_zero {m : ℕ} {E : Fin m → C}
    (hE : IsStrongExceptionalCollection k E) (i j : Fin m) {n : ℤ} (hn : n ≠ 0)
    (f : E i ⟶ (E j)⟦n⟧) : f = 0 := (hE.2 i j hn).elim f 0

/-- Exceptionality over `k` is preserved along an isomorphism `e : E ≅ E'`. -/
theorem IsExceptional.of_iso {E E' : C} (e : E ≅ E') (hE : IsExceptional k E) :
    IsExceptional k E' :=
  ⟨(e.bijective_toSpanSingleton_id_iff k).mp hE.1,
    fun n hn ↦ subsingleton_hom_shift_of_iso e e n (hE.2 hn)⟩

/-- Componentwise isomorphisms preserve exceptional collections. -/
theorem IsExceptionalCollection.of_iso {m : ℕ} {E E' : Fin m → C} (e : ∀ r, E r ≅ E' r)
    (hE : IsExceptionalCollection k E) : IsExceptionalCollection k E' :=
  ⟨fun r ↦ (hE.1 r).of_iso (e r),
    fun i j hij n ↦ subsingleton_hom_shift_of_iso (e j) (e i) n (hE.2 hij n)⟩

/-- Componentwise isomorphisms preserve strong exceptional collections. -/
theorem IsStrongExceptionalCollection.of_iso {m : ℕ} {E E' : Fin m → C} (e : ∀ r, E r ≅ E' r)
    (hE : IsStrongExceptionalCollection k E) : IsStrongExceptionalCollection k E' :=
  ⟨hE.1.of_iso e, fun i j n hn ↦ subsingleton_hom_shift_of_iso (e i) (e j) n (hE.2 i j hn)⟩

/-- Exceptionality over `k` is preserved under any additive `k`-linear shift `E ↦ E⟦d⟧`. -/
theorem IsExceptional.shift {E : C} (hE : IsExceptional k E) (d : ℤ) [(shiftFunctor C d).Additive]
    [(shiftFunctor C d).Linear k] : IsExceptional k (E⟦d⟧) := by
  refine ⟨((shiftFunctor C d).bijective_toSpanSingleton_id_obj_iff k E).mpr hE.1,
    fun n hn ↦ ⟨fun f g ↦ ?_⟩⟩
  have := hE.2 hn; let eC : (E⟦d⟧)⟦n⟧ ≅ (E⟦n⟧)⟦d⟧ := (shiftFunctorComm C d n).app E
  have hfg : (shiftFunctor C d).preimage (f ≫ eC.hom) = (shiftFunctor C d).preimage (g ≫ eC.hom) :=
    Subsingleton.elim _ _
  exact (Iso.cancel_iso_hom_right f g eC).mp (by simpa using congrArg (shiftFunctor C d).map hfg)

variable (k) in
/-- Additive `k`-linear shifts preserve and reflect `k`-exceptionality. -/
@[simp, grind =] theorem isExceptional_shift_iff
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] (E : C) (d : ℤ) :
    IsExceptional k (E⟦d⟧) ↔ IsExceptional k E :=
  ⟨fun h ↦ (h.shift (-d)).of_iso ((shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).app E),
    fun h ↦ h.shift d⟩
end BasicAPI
section CommSemiringEndAlg
variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- Canonical `k`-algebra equivalence `End E ≃ₐ[k] k` for `k`-exceptional `E`. -/
noncomputable def IsExceptional.scalarEndAlgEquiv {E : C} (hE : IsExceptional k E) :
    End E ≃ₐ[k] k := CategoryTheory.scalarEndAlgEquiv hE.1

/-- Definitional equality expanding `IsExceptional.scalarEndAlgEquiv`. -/
theorem IsExceptional.scalarEndAlgEquiv_def {E : C} (hE : IsExceptional k E) :
    hE.scalarEndAlgEquiv = CategoryTheory.scalarEndAlgEquiv hE.1 := rfl

/-- Multiplying `𝟙 E` by `hE.scalarEndAlgEquiv f` recovers `f.asHom`. -/
@[simp, grind =] theorem IsExceptional.scalarEndAlgEquiv_smul_id {E : C} (hE : IsExceptional k E)
    (f : End E) : hE.scalarEndAlgEquiv f • (𝟙 E : E ⟶ E) = f.asHom :=
  CategoryTheory.scalarEndAlgEquiv_smul_id hE.1 f
end CommSemiringEndAlg
end Triangulated
section FunctorAndIsoInvariance
private lemma subsingleton_hom_shift_iff_of_commShift {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {D : Type u'} [Category.{v'} D] [HasShift D ℤ] (F : C ⥤ D) [F.Full] [F.Faithful]
    (hShift : ∀ n : ℤ, Nonempty (F ⋙ shiftFunctor D n ≅ shiftFunctor C n ⋙ F))
    (X Y : C) (n : ℤ) : Subsingleton (F.obj X ⟶ (F.obj Y)⟦n⟧) ↔ Subsingleton (X ⟶ Y⟦n⟧) := by
  obtain ⟨eI⟩ := hShift n
  refine ⟨fun h ↦ ⟨fun f g ↦ F.map_injective ((Iso.cancel_iso_inv_right _ _ (eI.app Y)).mp
      (h.elim (F.map f ≫ (eI.app Y).inv : F.obj X ⟶ (F.obj Y)⟦n⟧) _))⟩,
    fun h ↦ ⟨fun f g ↦ (Iso.cancel_iso_hom_right f g (eI.app Y)).mp (by
      have hfg : F.preimage (f ≫ (eI.app Y).hom) = F.preimage (g ≫ (eI.app Y).hom) := h.elim _ _
      simpa using congrArg F.map hfg)⟩⟩
variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- Isomorphisms preserve and reflect `k`-exceptionality. -/
theorem Iso.isExceptional_iff {E E' : C} (e : E ≅ E') :
    Triangulated.IsExceptional k E ↔ Triangulated.IsExceptional k E' :=
  ⟨Triangulated.IsExceptional.of_iso e, Triangulated.IsExceptional.of_iso e.symm⟩

/-- Shift-commuting fully faithful `k`-linear functors preserve and reflect `IsExceptional`. -/
theorem Functor.isExceptional_obj_iff_of_commShift {D : Type u'} [Category.{v'} D] [Preadditive D]
    [CategoryTheory.Linear k D] [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (hShift : ∀ n : ℤ, Nonempty (F ⋙ shiftFunctor D n ≅ shiftFunctor C n ⋙ F))
    (E : C) : Triangulated.IsExceptional k (F.obj E) ↔ Triangulated.IsExceptional k E := by
  simp only [Triangulated.isExceptional_iff, F.bijective_toSpanSingleton_id_obj_iff k E,
    subsingleton_hom_shift_iff_of_commShift F hShift E E]

/-- `CommShift ℤ` specialization of `Functor.isExceptional_obj_iff_of_commShift`. -/
@[simp, grind =] theorem Functor.isExceptional_obj_iff {D : Type u'} [Category.{v'} D]
    [Preadditive D] [CategoryTheory.Linear k D] [HasShift D ℤ] (F : C ⥤ D) [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] [F.CommShift ℤ] (E : C) :
    Triangulated.IsExceptional k (F.obj E) ↔ Triangulated.IsExceptional k E :=
  F.isExceptional_obj_iff_of_commShift k (fun n ↦ ⟨(F.commShiftIso n).symm⟩) E

/-- Shift-commuting fully faithful `k`-linear functors preserve exceptional collections. -/
@[simp, grind =] theorem Functor.isExceptionalCollection_comp_iff {D : Type u'} [Category.{v'} D]
    [Preadditive D] [CategoryTheory.Linear k D] [HasShift D ℤ] (F : C ⥤ D) [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] [F.CommShift ℤ] {m : ℕ} (E : Fin m → C) :
    Triangulated.IsExceptionalCollection k (F.obj ∘ E) ↔
      Triangulated.IsExceptionalCollection k E := by
  have hS : ∀ n : ℤ, Nonempty (F ⋙ shiftFunctor D n ≅ shiftFunctor C n ⋙ F) :=
    fun n ↦ ⟨(F.commShiftIso n).symm⟩
  simp only [Triangulated.isExceptionalCollection_iff, Function.comp_apply,
    F.isExceptional_obj_iff k, subsingleton_hom_shift_iff_of_commShift F hS]

/-- Shift-commuting fully faithful `k`-linear functors preserve strong exceptional collections. -/
@[simp, grind =] theorem Functor.isStrongExceptionalCollection_comp_iff {D : Type u'}
    [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D] [HasShift D ℤ] (F : C ⥤ D)
    [F.Additive] [F.Linear k] [F.Full] [F.Faithful] [F.CommShift ℤ] {m : ℕ} (E : Fin m → C) :
    Triangulated.IsStrongExceptionalCollection k (F.obj ∘ E) ↔
      Triangulated.IsStrongExceptionalCollection k E := by
  have hS : ∀ n : ℤ, Nonempty (F ⋙ shiftFunctor D n ≅ shiftFunctor C n ⋙ F) :=
    fun n ↦ ⟨(F.commShiftIso n).symm⟩
  simp only [Triangulated.isStrongExceptionalCollection_iff,
    F.isExceptionalCollection_comp_iff k E, Function.comp_apply,
    subsingleton_hom_shift_iff_of_commShift F hS]
end FunctorAndIsoInvariance
namespace Triangulated
section DivisionRing
variable {k : Type w} [DivisionRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- Over a division ring `k`, every `k`-exceptional object has `1`-dimensional endomorphisms. -/
theorem IsExceptional.finrank_end_eq_one {E : C} (hE : IsExceptional k E) :
    Module.finrank k (E ⟶ E) = 1 := (bijective_toSpanSingleton_id_iff_finrank_eq_one k E).mp hE.1

/-- Over a division ring `k`, nonzero shifted Hom spaces `E ⟶ E⟦n⟧` (`n ≠ 0`) have `finrank` 0. -/
theorem IsExceptional.finrank_hom_shift_eq_zero {E : C} (hE : IsExceptional k E) {n : ℤ}
    (hn : n ≠ 0) : Module.finrank k (E ⟶ E⟦n⟧) = 0 :=
  have := hE.2 hn; Module.finrank_zero_of_subsingleton

/-- Over a division ring `k`, `E` is `k`-exceptional iff `finrank_k (E ⟶ E) = 1` and `E ⟶ E⟦n⟧`
vanishes for `n ≠ 0`. -/
theorem isExceptional_iff_finrank_eq_one (E : C) :
    IsExceptional k E ↔
      Module.finrank k (E ⟶ E) = 1 ∧ ∀ ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧) := by
  rw [isExceptional_iff, bijective_toSpanSingleton_id_iff_finrank_eq_one]

/-- Over a division ring `k`, idempotents in `E ⟶ E` of `k`-exceptional `E` are `0` or `𝟙 E`. -/
theorem IsExceptional.idempotent_eq_zero_or_id {E : C} (hE : IsExceptional k E) {e : E ⟶ E}
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 E := hE.isPointLike.idempotent_eq_zero_or_id he

/-- Over a division ring `k`, every `k`-exceptional object is indecomposable. -/
theorem IsExceptional.indecomposable [HasBinaryBiproducts C] {E : C} (hE : IsExceptional k E) :
    Indecomposable E := hE.isPointLike.indecomposable

/-- Over a division ring `k`, any `E ≅ X ⊞ Y` of `k`-exceptional `E` has `IsZero X ∨ IsZero Y`. -/
theorem IsExceptional.isZero_or_isZero_of_iso_biprod [HasBinaryBiproducts C] {E X Y : C}
    (hE : IsExceptional k E) (hIso : Nonempty (E ≅ X ⊞ Y)) : IsZero X ∨ IsZero Y :=
  let ⟨e⟩ := hIso; hE.indecomposable.2 X Y e
end DivisionRing
section EulerGramAndK0
open TauCeti (TriangulatedK0)
variable {k : Type w} [DivisionRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w'} C]
/-- Diagonal entries `χ([E i], [E i]) = 1` of the Euler pairing of an exceptional collection. -/
theorem IsExceptionalCollection.euler_diag_eq_one {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ)
    {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) (i : Fin m) :
    χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E i)) = 1 := by
  rw [hχ i i, Finset.sum_eq_single 0]
  · have h0 : Module.finrank k (E i ⟶ (E i)⟦(0 : ℤ)⟧) = 1 :=
      (Linear.homCongr k (Iso.refl (E i)) ((shiftFunctorZero C ℤ).app (E i))).finrank_eq.trans
        (hE.isExceptional i).finrank_end_eq_one
    rw [Int.negOnePow_zero, Units.val_one, h0, Nat.cast_one, mul_one]
  · intro n _ hn0
    rw [(hE.isExceptional i).finrank_hom_shift_eq_zero hn0, Nat.cast_zero, mul_zero]
  · intro h0; exact absurd hs0 h0

/-- Strict lower-triangular vanishing `χ([E j], [E i]) = 0` (`i < j`). -/
theorem IsExceptionalCollection.euler_of_lt {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ)
    (s : Finset ℤ)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ))
    {i j : Fin m} (hij : i < j) : χ (TriangulatedK0.of (E j)) (TriangulatedK0.of (E i)) = 0 := by
  rw [hχ j i]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  have := hE.subsingleton_hom_shift hij n
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- Upper triangularity (`Matrix.BlockTriangular _ id`) of the Euler Gram matrix. -/
theorem IsExceptionalCollection.blockTriangular_eulerGramMatrix {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ)
    (s : Finset ℤ)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) :
    (Matrix.of fun i j : Fin m ↦
      χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j))).BlockTriangular id :=
  fun _ _ hij ↦ hE.euler_of_lt χ s hχ hij

/-- The Euler Gram matrix of an exceptional collection is upper unitriangular (`det = 1`). -/
theorem IsExceptionalCollection.det_eulerGramMatrix {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ)
    {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) :
    (Matrix.of fun i j : Fin m ↦ χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j))).det = 1 :=
  (Matrix.det_of_isUpperTriangular (hE.blockTriangular_eulerGramMatrix χ s hχ)).trans
    (Finset.prod_eq_one fun i _ ↦ hE.euler_diag_eq_one χ hs0 hχ i)

/-- Grothendieck-group `ℤ`-linear independence of `[E 0], …, [E (m - 1)]` in `TriangulatedK0 C`. -/
theorem IsExceptionalCollection.linearIndependent_triangulatedK0 {m : ℕ} {E : Fin m → C}
    (hE : IsExceptionalCollection k E) (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ)
    {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) :
    LinearIndependent ℤ (fun i : Fin m ↦ TriangulatedK0.of (E i)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  suffices hrec : ∀ t : ℕ, ∀ r : Fin m, m - 1 - r.val = t → c r = 0 from fun r ↦ hrec _ r rfl
  intro t; induction t using Nat.strong_induction_on with | ind t ih =>
    intro r hr
    have hpair : χ (TriangulatedK0.of (E r)) (∑ i : Fin m, c i • TriangulatedK0.of (E i)) = 0 := by
      rw [hc, map_zero]
    rw [map_sum, Finset.sum_eq_single r] at hpair
    · rwa [map_zsmul, hE.euler_diag_eq_one χ hs0 hχ r, smul_eq_mul, mul_one] at hpair
    · intro i _ hir
      rcases lt_trichotomy i r with hlt | rfl | hgt
      · rw [map_zsmul, hE.euler_of_lt χ s hχ hlt, smul_zero]
      · exact absurd rfl hir
      · rw [ih (m - 1 - i.val) (by subst hr; have := Fin.lt_def.mp hgt; omega) i rfl,
          zero_smul, map_zero]
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
end EulerGramAndK0
end Triangulated
end CategoryTheory
end

public section
namespace DerivedCategory.Bounded
open CategoryTheory
universe w v u
variable (k : Type*) [Ring k] {A : Type u} [Category.{v} A] [Abelian A] [CategoryTheory.Linear k A]
  [HasDerivedCategory.{w} A]
/-- Canonical `k`-linear structure on `DerivedCategory.Bounded A`. -/
noncomputable instance instLinearBoundedDerivedCategory :
    CategoryTheory.Linear k (DerivedCategory.Bounded A) :=
  inferInstanceAs
    (CategoryTheory.Linear k (DerivedCategory.TStructure.t (C := A)).bounded.FullSubcategory)

/-- The canonical embedding `DerivedCategory.Bounded.ι : D^b(A) ⥤ D(A)` is `k`-linear. -/
noncomputable instance instLinearBoundedDerivedCategoryι :
    (DerivedCategory.Bounded.ι (C := A)).Linear k := ⟨fun _ _ ↦ rfl⟩

/-- Every bounded single functor `singleFunctor A n` (`A ⥤ D^b(A)`) is `k`-linear. -/
noncomputable instance instLinearBoundedSingleFunctor (n : ℤ) :
    (TauCeti.DerivedCategory.Bounded.singleFunctor A n).Linear k where
  map_smul {_ _} f c := ObjectProperty.hom_ext _
    (Functor.map_smul (DerivedCategory.singleFunctor A n) c f)

/-- Every shift endofunctor on `DerivedCategory.Bounded A` is `k`-linear. -/
noncomputable instance instLinearBoundedShiftFunctor (n : ℤ) :
    (shiftFunctor (DerivedCategory.Bounded A) n).Linear k :=
  have := Functor.linear_of_iso k ((DerivedCategory.Bounded.ι (C := A)).commShiftIso n).symm
  Functor.linear_of_comp_faithful k _ DerivedCategory.Bounded.ι
end DerivedCategory.Bounded
namespace AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.Triangulated Opposite
open TauCeti.AlgebraicGeometry (InvertibleSheaf projectiveLine)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe w u
section SchemeCohomologyAndTensorBridge
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
/-- Canonical `𝒪_X`-module carrier for the structure sheaf `SheafOfModules.unit X.ringCatSheaf`. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private noncomputable def unitHomTopLinearEquiv (F : X.Modules) :
    (structureModule X ⟶ F) ≃ₗ[k] Γ(F, ⊤) where
  toFun := F.unitHomEquivTop; invFun := F.unitHomEquivTop.symm
  left_inv := F.unitHomEquivTop.left_inv; right_inv := F.unitHomEquivTop.right_inv
  map_add' φ ψ := (Scheme.Modules.unitHomEquivTop_apply F (φ + ψ)).trans
    ((Scheme.Modules.unitHomEquivTop_apply F φ) ▸
      (Scheme.Modules.unitHomEquivTop_apply F ψ) ▸ rfl)
  map_smul' c φ := by
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
    let r := Scheme.Modules.baseRingToGlobalSections k X c
    let oneTop : Γ(structureModule X, ⊤) := (1 : X.ringCatSheaf.obj.obj (op ⊤))
    have hcomp : F.unitHomEquivTop (c • φ) =
        φ.app ⊤ ((structureModule X).unitHomEquivTop ((structureModule X).globalSectionsSmul r)) :=
      Scheme.Modules.unitHomEquivTop_comp (M := structureModule X) (N := F) _ φ
    have h1 : F.unitHomEquivTop φ = φ.app ⊤ oneTop := Scheme.Modules.unitHomEquivTop_apply F φ
    have h2 : (structureModule X).unitHomEquivTop ((structureModule X).globalSectionsSmul r) =
        r • oneTop := by
      refine (Scheme.Modules.unitHomEquivTop_apply (structureModule X) _).trans ?_
      change ((structureModule X).globalSectionsSmul r).app ⊤ oneTop = _
      rw [Scheme.Modules.globalSectionsSmul_app]
      change X.presheaf.map (⊤ : X.Opens).leTop.op r • oneTop = _
      rw [Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id]; rfl
    exact hcomp.trans ((congrArg (φ.app ⊤) h2).trans ((φ.app_smul _ _).trans (h1 ▸ rfl)))

private noncomputable def extUnitZeroLinearEquiv [HasExt.{u} X.Modules] (F : X.Modules) :
    Ext.{u} (structureModule X) F 0 ≃ₗ[k] Cohomology F 0 :=
  (Ext.linearEquiv₀ (R := k)).trans ((unitHomTopLinearEquiv k F).trans
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X F).symm)

private theorem extUnitZeroLinearEquiv_postcomp [HasExt.{u} X.Modules] {F G : X.Modules}
    (g : F ⟶ G) (e : Ext.{u} (structureModule X) F 0) :
    extUnitZeroLinearEquiv k G (Ext.postcompOfLinear (Ext.mk₀ g) k _ (add_zero 0) e) =
      Scheme.Modules.cohomologyMapBaseLinear k X g 0 (extUnitZeroLinearEquiv k F e) := by
  obtain ⟨φ, rfl⟩ := (Ext.linearEquiv₀ (R := k)).symm.surjective e
  apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X G).injective
  rw [show Ext.postcompOfLinear (Ext.mk₀ g) k (structureModule X) (add_zero 0)
        ((Ext.linearEquiv₀ (R := k)).symm φ) = (Ext.linearEquiv₀ (R := k)).symm (φ ≫ g) from
      Ext.mk₀_comp_mk₀ φ g, Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality]
  simp only [extUnitZeroLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact Scheme.Modules.unitHomEquivTop_comp (M := F) (N := G) φ g

private noncomputable def extUnitOneLinearEquiv [HasExt.{u} X.Modules] (F : X.Modules) :
    Ext.{u} (structureModule X) F 1 ≃ₗ[k] Cohomology F 1 := by
  let IP : InjectivePresentation F := Classical.arbitrary _
  let S : ShortComplex X.Modules := ShortComplex.mk _ _ (cokernel.condition IP.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel IP.f }
  have : Injective S.X₂ := IP.injective
  let postG := Ext.postcompOfLinear (Ext.mk₀ S.g) k (structureModule X) (add_zero 0)
  let conn1 := Ext.postcompOfLinear hS.extClass k (structureModule X) (zero_add 1)
  have hsurj : Function.Surjective conn1 := fun y ↦
    Ext.covariant_sequence_exact₁ (structureModule X) hS y (Ext.eq_zero_of_injective _) (zero_add 1)
  have hker : LinearMap.ker conn1 = LinearMap.range postG := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hx ↦ Ext.covariant_sequence_exact₃ (structureModule X) hS x (zero_add 1) hx,
      fun ⟨y, hy⟩ ↦ ?_⟩
    subst hy; change (y.comp (Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass (zero_add 1) = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  let qEquiv : (Ext.{u} (structureModule X) S.X₃ 0 ⧸ LinearMap.range postG) ≃ₗ[k]
      (Cohomology S.X₃ 0 ⧸ LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear k X S.g 0)) :=
    Submodule.Quotient.equiv _ _ (extUnitZeroLinearEquiv k S.X₃) <| by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_range]
      refine ⟨fun ⟨x, ⟨y, hy⟩, hzx⟩ ↦ ⟨extUnitZeroLinearEquiv k S.X₂ y, ?_⟩,
        fun ⟨w, hw⟩ ↦ ⟨postG ((extUnitZeroLinearEquiv k S.X₂).symm w), ⟨_, rfl⟩, ?_⟩⟩
      · rw [← hzx, ← hy]; exact (extUnitZeroLinearEquiv_postcomp k S.g y).symm
      · exact (extUnitZeroLinearEquiv_postcomp k S.g
          ((extUnitZeroLinearEquiv k S.X₂).symm w)).trans (by rw [LinearEquiv.apply_symm_apply, hw])
  exact (conn1.quotKerEquivOfSurjective hsurj).symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans
    (qEquiv.trans (cohomologyOneLinearEquivOfIsFlasque k hS)))

private noncomputable def extUnitSuccEquiv [HasExt.{u} X.Modules] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Ext.{u} (structureModule X) S.X₁ (n + 2) ≃ₗ[k] Ext.{u} (structureModule X) S.X₃ (n + 1) := by
  let conn := Ext.postcompOfLinear hS.extClass k (structureModule X) (rfl : (n + 1) + 1 = n + 2)
  have hsurj : Function.Surjective conn := fun y ↦
    Ext.covariant_sequence_exact₁ (structureModule X) hS y (Ext.eq_zero_of_injective _) rfl
  have hinj : Function.Injective conn := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ (structureModule X) hS x
      (rfl : (n + 1) + 1 = n + 2) (LinearMap.mem_ker.mp hx)
    rw [Ext.eq_zero_of_injective z, Ext.zero_comp]; exact Submodule.zero_mem _
  exact (LinearEquiv.ofBijective conn ⟨hinj, hsurj⟩).symm

/-- For any scheme `X` over `Spec (.of k)` and `F : X.Modules`, `Ext^n(𝒪_X, F) ≃ₗ[k] H^n(X, F)`. -/
noncomputable def extStructureSheafCohomologyLinearEquiv [HasExt.{u} X.Modules] :
    (n : ℕ) → (F : X.Modules) → Ext.{u} (structureModule X) F n ≃ₗ[k] Cohomology F n
  | 0, F => extUnitZeroLinearEquiv k F
  | 1, F => extUnitOneLinearEquiv k F
  | n + 2, F =>
      let IP : InjectivePresentation F := Classical.arbitrary _
      let S : ShortComplex X.Modules := .mk _ _ (cokernel.condition IP.f)
      have hS : S.ShortExact := ⟨ShortComplex.exact_cokernel IP.f⟩
      have : Injective S.X₂ := IP.injective
      (extUnitSuccEquiv k hS n).trans ((extStructureSheafCohomologyLinearEquiv (n + 1) S.X₃).trans
        (cohomologySuccLinearEquivOfIsFlasque k hS n))

/-- In degree `0`, `extStructureSheafCohomologyLinearEquiv` sends `e : Ext⁰(𝒪_X, F)` to the
class of the global section `F.unitHomEquivTop (Ext.linearEquiv₀ (R := k) e)` in `H⁰(X, F)`. -/
theorem extStructureSheafCohomologyLinearEquiv_zero_apply [HasExt.{u} X.Modules] (F : X.Modules)
    (e : Ext.{u} (structureModule X) F 0) :
    extStructureSheafCohomologyLinearEquiv k 0 F e =
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X F).symm
        (F.unitHomEquivTop (Ext.linearEquiv₀ (C := X.Modules) (R := k) e)) := by rfl

/-- Standard `t`-structure orthogonality: `Hom_{D(𝒪_X)}(M[0], N[0]⟦n⟧)` vanishes for `n < 0`. -/
theorem subsingleton_single_hom_shift_of_neg {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (M N : X.Modules) {n : ℤ} (hn : n < 0) :
    Subsingleton ((DerivedCategory.singleFunctor X.Modules 0).obj M ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj N)⟦n⟧) :=
  subsingleton_of_forall_eq 0 fun f ↦ by
    let t := DerivedCategory.TStructure.t (C := X.Modules)
    have : t.IsGE (((DerivedCategory.singleFunctor X.Modules 0).obj N)⟦n⟧) (-n) :=
      t.isGE_shift ((DerivedCategory.singleFunctor X.Modules 0).obj N) 0 n (-n) (by lia)
    exact t.zero f 0 (-n) (by lia)

/-- Negative-degree vanishing for morphisms `𝒪_X[0] ⟶ F[0]⟦n⟧` (`n < 0`) in `D(𝒪_X)`. -/
theorem subsingleton_structureComplex_hom_shift_of_neg {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] (F : X.Modules) {n : ℤ} (hn : n < 0) :
    Subsingleton ((DerivedCategory.singleFunctor X.Modules 0).obj (structureModule X) ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦n⟧) :=
  subsingleton_single_hom_shift_of_neg _ F hn

/-- Natural-degree bridge `Hom_{D(𝒪_X)}(𝒪_X[0], F[0]⟦(q : ℤ)⟧) ≃ₗ[k] H^q(X, F)`. -/
noncomputable def structureComplexHomShiftNatLinearEquiv [HasDerivedCategory.{w} X.Modules]
    (F : X.Modules) (q : ℕ) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj (structureModule X) ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦(q : ℤ)⟧) ≃ₗ[k] Cohomology F q :=
  have := hasExt_of_enoughInjectives.{u} X.Modules
  (Ext.homLinearEquiv (R := k) (n := q)).symm.trans (extStructureSheafCohomologyLinearEquiv k q F)

/-- Definitional expansion of `structureComplexHomShiftNatLinearEquiv`. -/
theorem structureComplexHomShiftNatLinearEquiv_def [HasDerivedCategory.{w} X.Modules]
    (F : X.Modules) (q : ℕ) :
    let _ := hasExt_of_enoughInjectives.{u} X.Modules
    structureComplexHomShiftNatLinearEquiv k F q =
      (Ext.homLinearEquiv (R := k) (n := q)).symm.trans
        (extStructureSheafCohomologyLinearEquiv k q F) := by rfl

/-- For `n ≥ 0`, `Hom_{D(𝒪_X)}(𝒪_X[0], F[0]⟦n⟧) ≃ₗ[k] H^{n.toNat}(X, F)`. -/
noncomputable def structureComplexHomShiftLinearEquiv [HasDerivedCategory.{w} X.Modules]
    (F : X.Modules) {n : ℤ} (hn : 0 ≤ n) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj (structureModule X) ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦n⟧) ≃ₗ[k] Cohomology F n.toNat :=
  let eShift : ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦n⟧ ≅
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦(n.toNat : ℤ)⟧ :=
    eqToIso (congrArg (fun m : ℤ ↦ ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦m⟧)
      (Int.toNat_of_nonneg hn).symm)
  (Linear.homCongr k (Iso.refl _) eShift).trans (structureComplexHomShiftNatLinearEquiv k F n.toNat)

/-- Definitional expansion of `structureComplexHomShiftLinearEquiv`. -/
theorem structureComplexHomShiftLinearEquiv_def [HasDerivedCategory.{w} X.Modules]
    (F : X.Modules) {n : ℤ} (hn : 0 ≤ n) :
    structureComplexHomShiftLinearEquiv k F hn =
      (Linear.homCongr k (Iso.refl _)
        (eqToIso (congrArg (fun m : ℤ ↦ ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦m⟧)
          (Int.toNat_of_nonneg hn).symm))).trans
        (structureComplexHomShiftNatLinearEquiv k F n.toNat) := by rfl

private noncomputable instance instMonoidalPreadditiveSchemeModules (X : Scheme.{u}) :
    MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf

private theorem whiskerLeft_globalSectionsSmul (X : Scheme.{u}) (M A : X.Modules) (r : Γ(X, ⊤)) :
    M ◁ A.globalSectionsSmul r = (M ⊗ A).globalSectionsSmul r := by
  refine ((ihom.adjunction M).homEquiv A (M ⊗ A)).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h1 := ((ihom.adjunction M).unit.naturality (A.globalSectionsSmul r)).symm
  have h2 := Scheme.Modules.globalSectionsSmul_naturality ((ihom.adjunction M).unit.app A) r
  exact h1.trans (h2.trans (congrArg ((ihom.adjunction M).unit.app A ≫ ·)
    (Scheme.Modules.ihom_map_globalSectionsSmul M (M ⊗ A) r).symm))

private theorem whiskerRight_globalSectionsSmul (X : Scheme.{u}) (A M : X.Modules) (r : Γ(X, ⊤)) :
    A.globalSectionsSmul r ▷ M = (A ⊗ M).globalSectionsSmul r := by
  rw [← cancel_mono (β_ A M).hom, BraidedCategory.braiding_naturality_left,
    whiskerLeft_globalSectionsSmul, Scheme.Modules.globalSectionsSmul_naturality]

/-- Tensoring on the right with any `M : X.Modules` on a `k`-scheme `X` is `k`-linear. -/
noncomputable instance Scheme.Modules.instLinearTensorRight (M : X.Modules) :
    (tensorRight M).Linear k where
  map_smul {A _} φ c := by
    change (A.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c) ≫ φ) ▷ M =
      (A ⊗ M).globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c) ≫ (φ ▷ M)
    rw [comp_whiskerRight, whiskerRight_globalSectionsSmul]

/-- Tensoring on the right with `L : InvertibleSheaf X` is an autoequivalence of `X.Modules`. -/
noncomputable def invertibleTensorRightEquivalence {X : Scheme.{u}} (L : InvertibleSheaf X) :
    X.Modules ≌ X.Modules :=
  let L' : X.Modules := L.dual.obj
  let eDual : L.obj ⊗ L' ≅ 𝟙_ X.Modules :=
    whiskerLeftIso L.obj (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫ L.evaluationDualIsoSheaf
  let eDual' : L' ⊗ L.obj ≅ 𝟙_ X.Modules := (β_ L' L.obj) ≪≫ eDual
  .mk (tensorRight L.obj) (tensorRight L')
    (NatIso.ofComponents (fun M ↦ (ρ_ M).symm ≪≫ whiskerLeftIso M eDual.symm ≪≫
      (α_ M L.obj L').symm)
      fun {M N} f ↦ by
        change f ≫ (ρ_ N).inv ≫ (N ◁ eDual.inv) ≫ (α_ N L.obj L').inv =
          ((ρ_ M).inv ≫ (M ◁ eDual.inv) ≫ (α_ M L.obj L').inv) ≫ ((f ▷ L.obj) ▷ L')
        rw [Category.assoc, Category.assoc, ← associator_inv_naturality_left,
          whisker_exchange_assoc, ← cancel_epi (ρ_ M).hom, Iso.hom_inv_id_assoc,
          ← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc])
    (NatIso.ofComponents (fun M ↦ α_ M L' L.obj ≪≫ whiskerLeftIso M eDual' ≪≫ ρ_ M) fun {M N} f ↦ by
        change ((f ▷ L') ▷ L.obj) ≫ (α_ N L' L.obj).hom ≫ (N ◁ eDual'.hom) ≫ (ρ_ N).hom =
          ((α_ M L' L.obj).hom ≫ (M ◁ eDual'.hom) ≫ (ρ_ M).hom) ≫ f
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, Category.assoc,
          Category.assoc, rightUnitor_naturality])

private noncomputable instance instIsEquivInvertibleTensorRight {X : Scheme.{u}}
    (L : InvertibleSheaf X) : CategoryTheory.Functor.IsEquivalence (tensorRight L.obj) :=
  (invertibleTensorRightEquivalence L).isEquivalence_functor

/-- Tensoring with `L : InvertibleSheaf X` induces `k`-linear isomorphisms on shifted Hom spaces. -/
noncomputable def invertibleTensorHomShiftLinearEquiv [HasDerivedCategory.{w} X.Modules]
    (L : InvertibleSheaf X) (M N : X.Modules) (n : ℤ) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj M ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj N)⟦n⟧) ≃ₗ[k]
    ((DerivedCategory.singleFunctor X.Modules 0).obj (M ⊗ L.obj) ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj (N ⊗ L.obj))⟦n⟧) := by
  by_cases hn : n < 0
  · have := subsingleton_single_hom_shift_of_neg M N hn
    have := subsingleton_single_hom_shift_of_neg (M ⊗ L.obj) (N ⊗ L.obj) hn
    exact LinearEquiv.ofSubsingleton _ _
  · have := hasExt_of_enoughInjectives.{u} X.Modules
    have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (not_lt.mp hn)
    let e1 := eqToIso (congrArg (fun m : ℤ ↦ ((DerivedCategory.singleFunctor X.Modules 0).obj N)⟦m⟧)
      hn_eq.symm)
    let e2 := eqToIso (congrArg (fun m : ℤ ↦
      ((DerivedCategory.singleFunctor X.Modules 0).obj (N ⊗ L.obj))⟦m⟧) hn_eq)
    exact (Linear.homCongr k (Iso.refl _) e1).trans ((Ext.homLinearEquiv (R := k)
      (n := n.toNat)).symm.trans ((LinearEquiv.ofBijective ((tensorRight L.obj).mapExtLinearMap k
        M N n.toNat) ((tensorRight L.obj).mapExt_bijective_of_preservesInjectiveObjects M N
          n.toNat)).trans ((Ext.homLinearEquiv (R := k) (n := n.toNat)).trans
            (Linear.homCongr k (Iso.refl _) e2))))

/-- For `n < 0`, `invertibleTensorHomShiftLinearEquiv` is the zero map between subsingleton Homs. -/
theorem invertibleTensorHomShiftLinearEquiv_apply_of_neg [HasDerivedCategory.{w} X.Modules]
    (L : InvertibleSheaf X) (M N : X.Modules) {n : ℤ} (hn : n < 0)
    (f : (DerivedCategory.singleFunctor X.Modules 0).obj M ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj N)⟦n⟧) :
    invertibleTensorHomShiftLinearEquiv k L M N n f = 0 :=
  (subsingleton_single_hom_shift_of_neg (M ⊗ L.obj) (N ⊗ L.obj) hn).elim _ 0
end SchemeCohomologyAndTensorBridge
section ProjectiveLineBeilinson
variable (k : Type u) [Field k]
/-- The twisting `𝒪_{ℙ¹_k}`-module `𝒪(a)` on `ℙ¹_k = projectiveLine k`. -/
noncomputable abbrev projectiveLineTwistingSheaf (a : ℤ) : (projectiveLine k).Modules :=
  Proj.twistingSheaf (homogeneousSubmodule k (Fin 2 → k)) a

/-- The degree-`0` twisting complex `𝒪(a)[0]` in `DerivedCategory (projectiveLine k).Modules`. -/
noncomputable abbrev projectiveLineTwistingComplex
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a : ℤ) :
    DerivedCategory (projectiveLine k).Modules :=
  (DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj (projectiveLineTwistingSheaf k a)

/-- The degree-`0` twisting complex `𝒪(a)[0]` in `D^b(projectiveLine k).Modules`. -/
noncomputable abbrev projectiveLineBoundedTwistingComplex
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a : ℤ) :
    DerivedCategory.Bounded (projectiveLine k).Modules :=
  (TauCeti.DerivedCategory.Bounded.singleFunctor (projectiveLine k).Modules 0).obj
    (projectiveLineTwistingSheaf k a)

private noncomputable def projectiveLineTwistingInvertible (a : ℤ) :
    InvertibleSheaf (projectiveLine k) :=
  ⟨Proj.twistingSheaf (homogeneousSubmodule k (Fin 2 → k)) a, inferInstance⟩

private noncomputable def projectiveLineTwistingTensorIso (a b : ℤ) :
    projectiveLineTwistingSheaf k a ⊗ projectiveLineTwistingSheaf k b ≅
      projectiveLineTwistingSheaf k (a + b) :=
  let L := projectiveLineTwistingInvertible k a; let K := projectiveLineTwistingInvertible k b
  (InvertibleSheaf.tensorProductObjIso L K).symm ≪≫
    eqToIso (InvertibleSheaf.tensorProduct_obj L K) ≪≫
    Scheme.Modules.isoOfSheafIso (projectiveLine k)
      (Proj.twistingSheaf.tensorProductIso (projectiveLine.coord k) (projectiveLine.coord_mem k)
        (projectiveLine.iSup_basicOpen_coord_eq_top k) a b)

private noncomputable def p1UnitComplexIsoZero [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    (DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
      (structureModule (projectiveLine k)) ≅ projectiveLineTwistingComplex k 0 :=
  (DerivedCategory.singleFunctor (projectiveLine k).Modules 0).mapIso
    (Proj.unitIsoTwistingSheafZero (homogeneousSubmodule k (Fin 2 → k)))

private lemma comp_pair {α β : Type*} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  ext r; fin_cases r <;> rfl

/-- Twisting-sheaf tensor reduction on `ℙ¹_k`: tensoring with `𝒪(-a)` identifies
`Hom_{D(ℙ¹_k)}(𝒪(a)[0], 𝒪(b)[0]⟦n⟧) ≃ₗ[k] Hom_{D(ℙ¹_k)}(𝒪(0)[0], 𝒪(b - a)[0]⟦n⟧)`. -/
noncomputable def projectiveLineTwistingHomShiftLinearEquiv
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a b n : ℤ) :
    (projectiveLineTwistingComplex k a ⟶ (projectiveLineTwistingComplex k b)⟦n⟧) ≃ₗ[k]
      (projectiveLineTwistingComplex k 0 ⟶ (projectiveLineTwistingComplex k (b - a))⟦n⟧) :=
  let S0 := DerivedCategory.singleFunctor (projectiveLine k).Modules 0
  let eL := projectiveLineTwistingTensorIso k a (-a) ≪≫
    eqToIso (congrArg (projectiveLineTwistingSheaf k) (add_neg_cancel a))
  let eR := projectiveLineTwistingTensorIso k b (-a) ≪≫
    eqToIso (congrArg (projectiveLineTwistingSheaf k) (sub_eq_add_neg b a).symm)
  (invertibleTensorHomShiftLinearEquiv k (projectiveLineTwistingInvertible k (-a))
    (projectiveLineTwistingSheaf k a) (projectiveLineTwistingSheaf k b) n).trans
    (Linear.homCongr k (S0.mapIso eL) ((shiftFunctor _ n).mapIso (S0.mapIso eR)))

/-- Structure-sheaf unit form of `projectiveLineTwistingHomShiftLinearEquiv`. -/
noncomputable def projectiveLineTwistingHomShiftUnitLinearEquiv
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a b n : ℤ) :
    (projectiveLineTwistingComplex k a ⟶ (projectiveLineTwistingComplex k b)⟦n⟧) ≃ₗ[k]
      ((DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
        (structureModule (projectiveLine k)) ⟶ (projectiveLineTwistingComplex k (b - a))⟦n⟧) :=
  (projectiveLineTwistingHomShiftLinearEquiv k a b n).trans
    (Linear.homCongr k (p1UnitComplexIsoZero k).symm (Iso.refl _))

private noncomputable def p1HomZeroCohomologyLinearEquiv
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a b : ℤ) :
    (projectiveLineTwistingComplex k a ⟶ projectiveLineTwistingComplex k b) ≃ₗ[k]
      Cohomology (projectiveLineTwistingSheaf k (b - a)) 0 :=
  (Linear.homCongr k (Iso.refl _)
    (((shiftFunctorZero (DerivedCategory (projectiveLine k).Modules) ℤ).app _).symm)).trans
    ((projectiveLineTwistingHomShiftUnitLinearEquiv k a b 0).trans
      (structureComplexHomShiftNatLinearEquiv k (projectiveLineTwistingSheaf k (b - a)) 0))

private theorem subsingleton_unit_to_twisting_shift_of_pos
    [HasDerivedCategory.{w} (projectiveLine k).Modules] {d : ℤ} (hd : -1 ≤ d) {n : ℤ}
    (hn : 0 < n) :
    Subsingleton ((DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
      (structureModule (projectiveLine k)) ⟶ (projectiveLineTwistingComplex k d)⟦n⟧) := by
  have h1 : n = (1 : ℕ) ∨ 2 ≤ n.toNat := by omega
  rcases h1 with rfl | hge2
  · have : Subsingleton (Cohomology (projectiveLineTwistingSheaf k d) 1) :=
      (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by rw [Fintype.card_fin]; lia) (by decide)
    exact (structureComplexHomShiftNatLinearEquiv k (projectiveLineTwistingSheaf k d)
      1).toEquiv.subsingleton
  · have : Subsingleton (Cohomology (projectiveLineTwistingSheaf k d) n.toNat) :=
      (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le
        (Proj.twistingSheaf (homogeneousSubmodule k (Fin 2 → k)) d) n.toNat
        (by simpa [Fintype.card_fin] using hge2)
    exact (structureComplexHomShiftLinearEquiv k (projectiveLineTwistingSheaf k d)
      (le_of_lt hn)).toEquiv.subsingleton

/-- For every `a : ℤ`, `End_{D(ℙ¹_k)}(𝒪(a)[0]) ≃ₗ[k] k`. -/
noncomputable def projectiveLineTwistingEndLinearEquiv
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a : ℤ) :
    (projectiveLineTwistingComplex k a ⟶ projectiveLineTwistingComplex k a) ≃ₗ[k] k :=
  (p1HomZeroCohomologyLinearEquiv k a a).trans ((Scheme.Modules.cohomologyBaseLinearEquivOfIso k
    (eqToIso (congrArg (projectiveLineTwistingSheaf k) (sub_self a)) ≪≫
      (Proj.unitIsoTwistingSheafZero _).symm ≪≫
      (InvertibleSheaf.trivialObjIsoUnit (projectiveLine k)).symm) 0).trans
    (projectiveLine.cohomologyZeroTrivialLinearEquiv k))

/-- For every `a : ℤ` and `n ≠ 0`, `Hom_{D(ℙ¹_k)}(𝒪(a)[0], 𝒪(a)[0]⟦n⟧)` is a subsingleton. -/
theorem subsingleton_projectiveLineTwisting_hom_shift
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a : ℤ) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (projectiveLineTwistingComplex k a ⟶ (projectiveLineTwistingComplex k a)⟦n⟧) := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact subsingleton_single_hom_shift_of_neg _ _ hneg
  · have := subsingleton_unit_to_twisting_shift_of_pos k (d := a - a) (by lia) hpos
    exact (projectiveLineTwistingHomShiftUnitLinearEquiv k a a n).toEquiv.subsingleton

/-- Every degree-`0` twisting complex `𝒪(a)[0]` (`a : ℤ`) in `D(ℙ¹_k)` is exceptional over `k`. -/
theorem isExceptional_projectiveLineTwistingComplex
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a : ℤ) :
    IsExceptional k (projectiveLineTwistingComplex k a) :=
  ⟨(bijective_toSpanSingleton_id_iff_nonempty_linearEquiv k _).mpr
    ⟨projectiveLineTwistingEndLinearEquiv k a⟩,
    fun _ hn ↦ subsingleton_projectiveLineTwisting_hom_shift k a hn⟩

/-- Every degree-`0` twisting complex `𝒪(a)[0]` (`a : ℤ`) in `D^b(ℙ¹_k)` is exceptional over `k`. -/
theorem isExceptional_projectiveLineBoundedTwistingComplex
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (a : ℤ) :
    IsExceptional k (projectiveLineBoundedTwistingComplex k a) :=
  (CategoryTheory.Functor.isExceptional_obj_iff k DerivedCategory.Bounded.ι
    (projectiveLineBoundedTwistingComplex k a)).mp (isExceptional_projectiveLineTwistingComplex k a)

/-- Semiorthogonality on `ℙ¹_k`: `Hom_{D(ℙ¹_k)}(𝒪(0)[0], 𝒪(-1)[0]⟦n⟧)` vanishes for all `n : ℤ`. -/
theorem subsingleton_projectiveLine_zero_to_neg_one_shift
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (n : ℤ) :
    Subsingleton (projectiveLineTwistingComplex k 0 ⟶
      (projectiveLineTwistingComplex k (-1))⟦n⟧) := by
  have : Subsingleton ((DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
      (structureModule (projectiveLine k)) ⟶ (projectiveLineTwistingComplex k (-1 - 0))⟦n⟧) := by
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · exact subsingleton_structureComplex_hom_shift_of_neg _ hneg
    · have : Subsingleton (Cohomology (projectiveLineTwistingSheaf k (-1 - 0)) 0) :=
        TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by lia)
          (Pi.basisFun k (Fin 2))
      exact (structureComplexHomShiftNatLinearEquiv k
        (projectiveLineTwistingSheaf k (-1 - 0)) 0).toEquiv.subsingleton
    · exact subsingleton_unit_to_twisting_shift_of_pos k (d := -1 - 0) (by lia) hpos
  exact (projectiveLineTwistingHomShiftUnitLinearEquiv k 0 (-1) n).toEquiv.subsingleton

/-- Structure-sheaf unit form of `subsingleton_projectiveLine_zero_to_neg_one_shift`. -/
theorem subsingleton_projectiveLine_unit_to_neg_one_shift
    [HasDerivedCategory.{w} (projectiveLine k).Modules] (n : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
      (structureModule (projectiveLine k)) ⟶ (projectiveLineTwistingComplex k (-1))⟦n⟧) :=
  have := subsingleton_projectiveLine_zero_to_neg_one_shift.{w} k n
  (Linear.homCongr k (p1UnitComplexIsoZero k)
    (Iso.refl ((projectiveLineTwistingComplex k (-1))⟦n⟧))).toEquiv.subsingleton

/-- Forward Hom dimension on `ℙ¹_k`: `dim_k Hom_{D(ℙ¹_k)}(𝒪(-1)[0], 𝒪(0)[0]) = 2`. -/
theorem finrank_projectiveLine_neg_one_to_zero [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    Module.finrank k (projectiveLineTwistingComplex k (-1) ⟶
      projectiveLineTwistingComplex k 0) = 2 :=
  ((p1HomZeroCohomologyLinearEquiv k (-1) 0).trans
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (eqToIso (congrArg (projectiveLineTwistingSheaf k) (by lia : (0 : ℤ) - -1 = 1)))
      0)).finrank_eq.trans (projectiveLine.finrank_cohomology_zero_twistingSheaf k 1)

/-- Structure-sheaf unit form of `finrank_projectiveLine_neg_one_to_zero`. -/
theorem finrank_projectiveLine_neg_one_to_unit [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    Module.finrank k (projectiveLineTwistingComplex k (-1) ⟶
      (DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
        (structureModule (projectiveLine k))) = 2 :=
  ((Linear.homCongr k (Iso.refl (projectiveLineTwistingComplex k (-1)))
    (p1UnitComplexIsoZero k).symm).finrank_eq).symm.trans
      (finrank_projectiveLine_neg_one_to_zero k)

/-- Strongness on `ℙ¹_k`: `Hom_{D(ℙ¹_k)}(𝒪(-1)[0], 𝒪(0)[0]⟦n⟧)` vanishes for all `n ≠ 0`. -/
theorem subsingleton_projectiveLine_neg_one_to_zero_shift
    [HasDerivedCategory.{w} (projectiveLine k).Modules] {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (projectiveLineTwistingComplex k (-1) ⟶
      (projectiveLineTwistingComplex k 0)⟦n⟧) := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact subsingleton_single_hom_shift_of_neg _ _ hneg
  · have := subsingleton_unit_to_twisting_shift_of_pos k (d := 0 - -1) (by lia) hpos
    exact (projectiveLineTwistingHomShiftUnitLinearEquiv k (-1) 0 n).toEquiv.subsingleton

/-- Structure-sheaf unit form of `subsingleton_projectiveLine_neg_one_to_zero_shift`. -/
theorem subsingleton_projectiveLine_neg_one_to_unit_shift
    [HasDerivedCategory.{w} (projectiveLine k).Modules] {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (projectiveLineTwistingComplex k (-1) ⟶
      ((DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
        (structureModule (projectiveLine k)))⟦n⟧) :=
  have := subsingleton_projectiveLine_neg_one_to_zero_shift.{w} k hn
  (Linear.homCongr k (Iso.refl (projectiveLineTwistingComplex k (-1)))
    ((shiftFunctor _ n).mapIso (p1UnitComplexIsoZero k))).toEquiv.subsingleton

/-- **Beilinson's strong exceptional pair** `![𝒪(-1)[0], 𝒪(0)[0]]` in `D(ℙ¹_k)`. -/
theorem isStrongExceptionalCollection_beilinsonPair_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    IsStrongExceptionalCollection k
      ![projectiveLineTwistingComplex k (-1), projectiveLineTwistingComplex k 0] := by
  refine ⟨⟨fun r ↦ ?_, fun i j hij n ↦ ?_⟩, fun i j n hn ↦ ?_⟩
  · fin_cases r <;> exact isExceptional_projectiveLineTwistingComplex k _
  · fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide)
                    | exact subsingleton_projectiveLine_zero_to_neg_one_shift k n
  · fin_cases i <;> fin_cases j
    · exact subsingleton_projectiveLineTwisting_hom_shift k (-1) hn
    · exact subsingleton_projectiveLine_neg_one_to_zero_shift k hn
    · exact subsingleton_projectiveLine_zero_to_neg_one_shift k n
    · exact subsingleton_projectiveLineTwisting_hom_shift k 0 hn

/-- Structure-sheaf unit form of `isStrongExceptionalCollection_beilinsonPair_projectiveLine`. -/
theorem isStrongExceptionalCollection_beilinsonUnitPair_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    IsStrongExceptionalCollection k ![projectiveLineTwistingComplex k (-1),
      (DerivedCategory.singleFunctor (projectiveLine k).Modules 0).obj
        (structureModule (projectiveLine k))] :=
  (isStrongExceptionalCollection_beilinsonPair_projectiveLine k).of_iso
    (Fin.cases (Iso.refl _) (Fin.cases (p1UnitComplexIsoZero k).symm fun i ↦ i.elim0))

/-- **Beilinson's strong exceptional pair** `![𝒪(-1)[0], 𝒪(0)[0]]` in `D^b(ℙ¹_k)`. -/
theorem isStrongExceptionalCollection_bounded_beilinsonPair_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    IsStrongExceptionalCollection k
      ![projectiveLineBoundedTwistingComplex k (-1), projectiveLineBoundedTwistingComplex k 0] :=
  (CategoryTheory.Functor.isStrongExceptionalCollection_comp_iff k DerivedCategory.Bounded.ι _).mp
    ((comp_pair (DerivedCategory.Bounded.ι (C := (projectiveLine k).Modules)).obj
      (projectiveLineBoundedTwistingComplex k (-1)) (projectiveLineBoundedTwistingComplex k 0)) ▸
      isStrongExceptionalCollection_beilinsonPair_projectiveLine k)

/-- Unit form of `isStrongExceptionalCollection_bounded_beilinsonPair_projectiveLine`. -/
theorem isStrongExceptionalCollection_bounded_beilinsonUnitPair_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    IsStrongExceptionalCollection k ![projectiveLineBoundedTwistingComplex k (-1),
      (TauCeti.DerivedCategory.Bounded.singleFunctor (projectiveLine k).Modules 0).obj
        (structureModule (projectiveLine k))] :=
  (CategoryTheory.Functor.isStrongExceptionalCollection_comp_iff k DerivedCategory.Bounded.ι _).mp
    ((comp_pair (DerivedCategory.Bounded.ι (C := (projectiveLine k).Modules)).obj
      (projectiveLineBoundedTwistingComplex k (-1))
      ((TauCeti.DerivedCategory.Bounded.singleFunctor (projectiveLine k).Modules 0).obj
        (structureModule (projectiveLine k)))) ▸
      isStrongExceptionalCollection_beilinsonUnitPair_projectiveLine k)

/-- Negative witness in `D(ℙ¹_k)`: `![𝒪(0)[0], 𝒪(-1)[0]]` is *not* an exceptional collection. -/
theorem not_isExceptionalCollection_reverse_beilinsonPair_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    ¬ IsExceptionalCollection k
      ![projectiveLineTwistingComplex k 0, projectiveLineTwistingComplex k (-1)] := fun hRev ↦ by
  have : Subsingleton (projectiveLineTwistingComplex k (-1) ⟶
      (projectiveLineTwistingComplex k 0)⟦(0 : ℤ)⟧) :=
    hRev.subsingleton_hom_shift (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) 0
  have : Subsingleton (projectiveLineTwistingComplex k (-1) ⟶ projectiveLineTwistingComplex k 0) :=
    (Linear.homCongr k (Iso.refl _) (((shiftFunctorZero _ ℤ).app
      (projectiveLineTwistingComplex k 0)).symm)).toEquiv.subsingleton
  have h0 : Module.finrank k (projectiveLineTwistingComplex k (-1) ⟶
      projectiveLineTwistingComplex k 0) = 0 := Module.finrank_zero_of_subsingleton
  have h2 := finrank_projectiveLine_neg_one_to_zero.{w} k; omega

/-- Negative witness in `D^b(ℙ¹_k)`: `![𝒪(0)[0], 𝒪(-1)[0]]` is *not* an exceptional collection. -/
theorem not_isExceptionalCollection_bounded_reverse_beilinsonPair_projectiveLine
    [HasDerivedCategory.{w} (projectiveLine k).Modules] :
    ¬ IsExceptionalCollection k
      ![projectiveLineBoundedTwistingComplex k 0, projectiveLineBoundedTwistingComplex k (-1)] :=
  fun hRev ↦ not_isExceptionalCollection_reverse_beilinsonPair_projectiveLine k
    ((comp_pair (DerivedCategory.Bounded.ι (C := (projectiveLine k).Modules)).obj
      (projectiveLineBoundedTwistingComplex k 0) (projectiveLineBoundedTwistingComplex k (-1))) ▸
      (CategoryTheory.Functor.isExceptionalCollection_comp_iff k
        DerivedCategory.Bounded.ι _).mpr hRev)
end ProjectiveLineBeilinson
end AlgebraicGeometry
end
