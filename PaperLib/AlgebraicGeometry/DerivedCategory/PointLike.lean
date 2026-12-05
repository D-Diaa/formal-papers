module

public import PaperLib.CategoryTheory.Linear.ScalarEndomorphism
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Int.Interval

/-!
# Point-Like Objects, Skyscraper Complexes, Amplitude Collapse, and Shift Constancy

Bondal--Orlov point-like and codimension-`n` point objects (`IsPointLike`, `IsBondalOrlovPoint`),
division-ring indecomposability and socle-cosocle rigidity (`socleCosocleIso`), `t`-cohomology
support, truncation-sandwich vanishing, abelian-heart amplitude collapse, shifted scheme skyscrapers
on `X / Spec k`, `ℙ^n_k`, `ℙ^1_k`, and `𝔸^1_k`, Huybrechts's affine classification in `D(Mod-R)`,
and topological shift constancy on connected spaces.

## Main declarations

* `CategoryTheory.IsPointLike`, `CategoryTheory.IsBondalOrlovPoint`,
  `CategoryTheory.socleCosocleIso`, `CategoryTheory.Triangulated.TStructure.cohomologySupport`,
  `DerivedCategory.eq_and_nonempty_iso_singleFunctor_of_isPointLike`.
* `AlgebraicGeometry.pointSkyscraperComplex`, `ModuleCat.affinePointSkyscraperComplex`,
  `DerivedCategory.existsUnique_shift_iso_affinePointSkyscraperComplex_of_isPointLike`.
-/
@[expose] public section
namespace CategoryTheory
open Limits
universe w v v' u u'
section PointLike
variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- `E : C` is point-like over `k` if `σ_E` is bijective and `E ⟶ E⟦m⟧` vanishes for `m < 0`. -/
def IsPointLike (E : C) : Prop := Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧
  ∀ ⦃m : ℤ⦄, m < 0 → Subsingleton (E ⟶ E⟦m⟧)

/-- Definitional equality expanding `IsPointLike k E`. -/
theorem isPointLike_def (E : C) : IsPointLike k E = (Function.Bijective
    (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧ ∀ ⦃m : ℤ⦄, m < 0 → Subsingleton (E ⟶ E⟦m⟧)) := rfl

/-- Characterization of `IsPointLike k E`. -/
@[grind =] theorem isPointLike_iff (E : C) : IsPointLike k E ↔ Function.Bijective
    (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧ ∀ ⦃m : ℤ⦄, m < 0 → Subsingleton (E ⟶ E⟦m⟧) :=
  Iff.rfl

/-- Codimension-`n` Bondal--Orlov point object relative to `S : C ⥤ C`. -/
def IsBondalOrlovPoint (S : C ⥤ C) (n : ℤ) (E : C) : Prop :=
  IsPointLike k E ∧ Nonempty (S.obj E ≅ E⟦n⟧)

/-- Definitional equality expanding `IsBondalOrlovPoint k S n E`. -/
theorem isBondalOrlovPoint_def (S : C ⥤ C) (n : ℤ) (E : C) :
    IsBondalOrlovPoint k S n E = (IsPointLike k E ∧ Nonempty (S.obj E ≅ E⟦n⟧)) := rfl

/-- Characterization of `IsBondalOrlovPoint k S n E`. -/
@[simp, grind =] theorem isBondalOrlovPoint_iff (S : C ⥤ C) (n : ℤ) (E : C) :
    IsBondalOrlovPoint k S n E ↔ IsPointLike k E ∧ Nonempty (S.obj E ≅ E⟦n⟧) := Iff.rfl
end PointLike
section Invariance
variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] [HasShift C ℤ]
/-- Every negative self-extension `f : E ⟶ E⟦m⟧` (`m < 0`) of a point-like object vanishes. -/
theorem IsPointLike.hom_shift_eq_zero {E : C} (hE : IsPointLike k E) {m : ℤ} (hm : m < 0)
    (f : E ⟶ E⟦m⟧) : f = 0 := (hE.2 hm).elim f 0

/-- Over `[Nontrivial k]`, every `k`-point-like object `E : C` is nonzero. -/
theorem IsPointLike.not_isZero [Nontrivial k] {E : C} (hE : IsPointLike k E) : ¬ IsZero E :=
  not_isZero_of_injective_toSpanSingleton_id hE.1.injective

/-- Point-likeness over `k` is preserved along an isomorphism `e : E ≅ E'`. -/
theorem IsPointLike.of_iso {E E' : C} (e : E ≅ E') (hE : IsPointLike k E) : IsPointLike k E' := by
  refine ⟨(e.bijective_toSpanSingleton_id_iff k).mp hE.1, fun m hm ↦ ⟨fun f g ↦ ?_⟩⟩
  have := hE.2 hm; have hfg : e.hom ≫ f ≫ (shiftFunctor C m).map e.inv =
    e.hom ≫ g ≫ (shiftFunctor C m).map e.inv := Subsingleton.elim _ _
  exact (cancel_mono ((shiftFunctor C m).map e.inv)).mp ((Iso.cancel_iso_hom_left e _ _).mp hfg)

variable (k) in /-- Isomorphisms preserve and reflect `k`-point-likeness. -/
theorem Iso.isPointLike_iff {E E' : C} (e : E ≅ E') : IsPointLike k E ↔ IsPointLike k E' :=
  ⟨IsPointLike.of_iso e, IsPointLike.of_iso e.symm⟩

/-- Point-likeness over `k` is preserved under any additive `k`-linear shift `E ↦ E⟦d⟧`. -/
theorem IsPointLike.shift {E : C} (hE : IsPointLike k E) (d : ℤ) [(shiftFunctor C d).Additive]
    [(shiftFunctor C d).Linear k] : IsPointLike k (E⟦d⟧) := by
  refine ⟨((shiftFunctor C d).bijective_toSpanSingleton_id_obj_iff k E).mpr hE.1,
    fun m hm ↦ ⟨fun f g ↦ ?_⟩⟩
  have := hE.2 hm; let eC : (E⟦d⟧)⟦m⟧ ≅ (E⟦m⟧)⟦d⟧ := (shiftFunctorComm C d m).app E
  have hfg : (shiftFunctor C d).preimage (f ≫ eC.hom) = (shiftFunctor C d).preimage (g ≫ eC.hom) :=
    Subsingleton.elim _ _
  exact (Iso.cancel_iso_hom_right f g eC).mp (by simpa using congrArg (shiftFunctor C d).map hfg)

variable (k) in
/-- Additive `k`-linear shifts preserve and reflect `k`-point-likeness. -/
@[simp, grind =] theorem isPointLike_shift_iff
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] (E : C) (d : ℤ) :
    IsPointLike k (E⟦d⟧) ↔ IsPointLike k E :=
  ⟨fun h ↦ (h.shift (-d)).of_iso ((shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).app E),
    fun h ↦ h.shift d⟩

variable (k) in /-- Shift-commuting fully faithful `k`-linear functors preserve `IsPointLike`. -/
theorem Functor.isPointLike_obj_iff_of_commShift {D : Type u'} [Category.{v'} D] [Preadditive D]
    [CategoryTheory.Linear k D] [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (hShift : ∀ m : ℤ, Nonempty (F ⋙ shiftFunctor D m ≅ shiftFunctor C m ⋙ F))
    (E : C) : IsPointLike k (F.obj E) ↔ IsPointLike k E := by
  refine ⟨fun hFE ↦ ⟨(F.bijective_toSpanSingleton_id_obj_iff k E).mp hFE.1, fun m hm ↦ ?_⟩,
    fun hE ↦ ⟨(F.bijective_toSpanSingleton_id_obj_iff k E).mpr hE.1, fun m hm ↦ ?_⟩⟩
  · have := hFE.2 hm; obtain ⟨eI⟩ := hShift m; exact ⟨fun f g ↦ F.map_injective
      ((Iso.cancel_iso_inv_right _ _ (eI.app E)).mp
        (Subsingleton.elim (F.map f ≫ (eI.app E).inv : F.obj E ⟶ (F.obj E)⟦m⟧) _))⟩
  · have := hE.2 hm; obtain ⟨eI⟩ := hShift m; exact ⟨fun f g ↦
      (Iso.cancel_iso_hom_right f g (eI.app E)).mp (by
        have hfg : F.preimage (f ≫ (eI.app E).hom) = F.preimage (g ≫ (eI.app E).hom) :=
          Subsingleton.elim _ _
        simpa using congrArg F.map hfg)⟩

variable (k) in
/-- `CommShift ℤ` specialization of `Functor.isPointLike_obj_iff_of_commShift`. -/
@[simp, grind =] theorem Functor.isPointLike_obj_iff {D : Type u'} [Category.{v'} D]
    [Preadditive D] [CategoryTheory.Linear k D] [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] [F.CommShift ℤ] (E : C) : IsPointLike k (F.obj E) ↔ IsPointLike k E :=
  F.isPointLike_obj_iff_of_commShift k (fun m ↦ ⟨(F.commShiftIso m).symm⟩) E

variable (k) in /-- Shift-commuting `k`-linear equivalences preserve `IsBondalOrlovPoint`. -/
theorem Equivalence.isBondalOrlovPoint_iff_of_commShift {D : Type u'} [Category.{v'} D]
    [Preadditive D] [CategoryTheory.Linear k D] [HasShift D ℤ] (Φ : C ≌ D) [Φ.functor.Additive]
    [Φ.functor.Linear k]
    (hShift : ∀ m : ℤ, Nonempty (Φ.functor ⋙ shiftFunctor D m ≅ shiftFunctor C m ⋙ Φ.functor))
    (SC : C ⥤ C) (SD : D ⥤ D) (hIntertwine : Nonempty (Φ.functor ⋙ SD ≅ SC ⋙ Φ.functor)) (n : ℤ)
    (E : C) : IsBondalOrlovPoint k SD n (Φ.functor.obj E) ↔ IsBondalOrlovPoint k SC n E := by
  obtain ⟨eS⟩ := hIntertwine; obtain ⟨eN⟩ := hShift n
  have hFF : Φ.functor.FullyFaithful := .ofFullyFaithful Φ.functor
  refine ⟨fun ⟨hPL, ⟨eO⟩⟩ ↦ ⟨(Φ.functor.isPointLike_obj_iff_of_commShift k hShift E).mp hPL,
      ⟨hFF.preimageIso ((eS.app E).symm ≪≫ eO ≪≫ eN.app E)⟩⟩,
    fun ⟨hPL, ⟨eO⟩⟩ ↦ ⟨(Φ.functor.isPointLike_obj_iff_of_commShift k hShift E).mpr hPL,
      ⟨eS.app E ≪≫ Φ.functor.mapIso eO ≪≫ (eN.app E).symm⟩⟩⟩

variable (k) in /-- `CommShift ℤ` specialization of `isBondalOrlovPoint_iff_of_commShift`. -/
theorem Equivalence.isBondalOrlovPoint_iff {D : Type u'} [Category.{v'} D] [Preadditive D]
    [CategoryTheory.Linear k D] [HasShift D ℤ] (Φ : C ≌ D) [Φ.functor.Additive] [Φ.functor.Linear k]
    [Φ.functor.CommShift ℤ] (SC : C ⥤ C) (SD : D ⥤ D)
    (hI : Nonempty (Φ.functor ⋙ SD ≅ SC ⋙ Φ.functor)) (n : ℤ) (E : C) :
    IsBondalOrlovPoint k SD n (Φ.functor.obj E) ↔ IsBondalOrlovPoint k SC n E :=
  Φ.isBondalOrlovPoint_iff_of_commShift k (fun m ↦ ⟨(Φ.functor.commShiftIso m).symm⟩) SC SD hI n E
end Invariance
section DivisionRingAndSocleCosocle
variable {k : Type w} [DivisionRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]
/-- Over `[DivisionRing k]`, every idempotent in `End E` of a `k`-point-like `E` is `0` or `𝟙 E`. -/
theorem IsPointLike.idempotent_eq_zero_or_id [HasShift C ℤ] {E : C} (hE : IsPointLike k E)
    {e : E ⟶ E} (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 E :=
  idempotent_eq_zero_or_id_of_bijective_toSpanSingleton_id hE.1
    (fun _ hc ↦ IsIdempotentElem.iff_eq_zero_or_one.mp hc) he

/-- Over `[DivisionRing k]` with binary biproducts, every `k`-point-like `E` is indecomposable. -/
theorem IsPointLike.indecomposable [HasShift C ℤ] [HasBinaryBiproducts C] {E : C}
    (hE : IsPointLike k E) : Indecomposable E :=
  indecomposable_of_bijective_toSpanSingleton_id_of_isDomain hE.1

/-- Scaling `π : F ⟶ S` by `(Function.surjInv hF (π ≫ ι))⁻¹` gives a left inverse to `ι : S ⟶ F`. -/
theorem inv_surjInv_smul_comp_eq_id {S F : C} (hS : ¬ IsZero S) (ι : S ⟶ F) [Mono ι] (π : F ⟶ S)
    [Epi π] (hF : Function.Surjective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F))) :
    ((Function.surjInv hF (π ≫ ι))⁻¹ • π) ≫ ι = 𝟙 F := by
  let c : k := Function.surjInv hF (π ≫ ι)
  have hc : c • (𝟙 F : F ⟶ F) = π ≫ ι := by simpa [c] using Function.surjInv_eq hF (π ≫ ι)
  have hc0 : c ≠ 0 := fun h0 ↦ hS ((IsZero.iff_id_eq_zero S).mpr ((cancel_epi π).mp (by
    have hπ : π = 0 := (cancel_mono ι).mp (by simpa [h0] using hc.symm)
    simp [hπ])))
  change (c⁻¹ • π) ≫ ι = 𝟙 F; rw [Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- Socle-cosocle isomorphism `S ≅ F` over `[DivisionRing k]` when `σ_F` is surjective. -/
noncomputable def socleCosocleIso {S F : C} (hS : ¬ IsZero S) (ι : S ⟶ F) [Mono ι] (π : F ⟶ S)
    [Epi π] (hF : Function.Surjective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F))) : S ≅ F :=
  ⟨ι, (Function.surjInv hF (π ≫ ι))⁻¹ • π, (cancel_mono ι).mp (by
    rw [Category.assoc, inv_surjInv_smul_comp_eq_id hS ι π hF, Category.comp_id, Category.id_comp]),
    inv_surjInv_smul_comp_eq_id hS ι π hF⟩

/-- The forward morphism of `socleCosocleIso` is `ι`. -/
@[simp, grind =] theorem socleCosocleIso_hom {S F : C} (hS : ¬ IsZero S) (ι : S ⟶ F) [Mono ι]
    (π : F ⟶ S) [Epi π] (hF : Function.Surjective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F))) :
    (socleCosocleIso hS ι π hF).hom = ι := rfl

/-- The inverse morphism of `socleCosocleIso` is the rescaled epimorphism `π`. -/
@[simp, grind =] theorem socleCosocleIso_inv {S F : C} (hS : ¬ IsZero S) (ι : S ⟶ F) [Mono ι]
    (π : F ⟶ S) [Epi π] (hF : Function.Surjective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F))) :
    (socleCosocleIso hS ι π hF).inv = (Function.surjInv hF (π ≫ ι))⁻¹ • π := rfl

/-- Surjective `σ_F`, `¬ IsZero S`, `[Mono ι]`, and `[Epi π]` imply `IsIso ι`. -/
theorem isIso_of_mono_of_epi_of_surjective_id {S F : C} (hS : ¬ IsZero S) (ι : S ⟶ F) [Mono ι]
    (π : F ⟶ S) [Epi π] (hF : Function.Surjective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F))) :
    IsIso ι := (socleCosocleIso hS ι π hF).isIso_hom

/-- Surjective `σ_F`, `¬ IsZero S`, `[Mono ι]`, and `[Epi π]` imply `IsIso π`. -/
theorem isIso_epi_of_mono_of_epi_of_surjective_id {S F : C} (hS : ¬ IsZero S) (ι : S ⟶ F) [Mono ι]
    (π : F ⟶ S) [Epi π] (hF : Function.Surjective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F))) :
    IsIso π := ⟨(Function.surjInv hF (π ≫ ι))⁻¹ • ι,
  by rw [Linear.comp_smul, ← Linear.smul_comp]; exact inv_surjInv_smul_comp_eq_id hS ι π hF,
  by rw [Linear.smul_comp, ← Linear.comp_smul]; exact (socleCosocleIso hS ι π hF).hom_inv_id⟩
end DivisionRingAndSocleCosocle
end CategoryTheory
namespace CategoryTheory.Triangulated.TStructure
open Limits Pretriangulated ZeroObject
universe v u
section CohomologySupport
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
/-- The `t`-cohomology support `{i : ℤ | ¬ IsZero ((t.truncGELT i (i + 1)).obj E)}` of `E : C`. -/
def cohomologySupport (E : C) : Set ℤ := {i : ℤ | ¬ IsZero ((t.truncGELT i (i + 1)).obj E)}

/-- Definitional equality expanding `t.cohomologySupport E`. -/
theorem cohomologySupport_def (E : C) :
    t.cohomologySupport E = {i : ℤ | ¬ IsZero ((t.truncGELT i (i + 1)).obj E)} := rfl

/-- Membership characterization for `t.cohomologySupport E`. -/
@[simp, grind =] theorem mem_cohomologySupport_iff (E : C) (i : ℤ) :
    i ∈ t.cohomologySupport E ↔ ¬ IsZero ((t.truncGELT i (i + 1)).obj E) := Iff.rfl

private theorem cohomologySupport_eq_of_iso {E F : C} (e : E ≅ F) :
    t.cohomologySupport E = t.cohomologySupport F := by
  ext i; exact not_congr ((t.truncGELT i (i + 1)).mapIso e).isZero_iff

private theorem isZero_of_isLE_of_isGE_of_lt (E : C) (a b : ℤ) (hab : a < b) [t.IsLE E a]
    [t.IsGE E b] : IsZero E := (IsZero.iff_id_eq_zero E).mpr (t.zero (𝟙 E) a b hab)

private theorem isZero_truncGELT_of_lt {E : C} {i a : ℤ} [t.IsGE E a] (hia : i < a) :
    IsZero ((t.truncGELT i (i + 1)).obj E) := by
  have : t.IsGE E (i + 1) := t.isGE_of_ge E (i + 1) a (by lia)
  exact (t.truncGE i).map_isZero (t.isZero_truncLT_obj_of_isGE (i + 1) E)

private theorem isZero_truncGELT_of_gt {E : C} {i b : ℤ} [t.IsLE E b] (hbi : b < i) :
    IsZero ((t.truncGELT i (i + 1)).obj E) := by
  have : IsIso ((t.truncLTι (i + 1)).app E) :=
    (t.isLE_iff_isIso_truncLTι_app i (i + 1) rfl E).mp (t.isLE_of_le E b i (by lia))
  let e1 : (t.truncLT (i + 1)).obj E ≅ E := asIso ((t.truncLTι (i + 1)).app E)
  have : t.IsLE ((t.truncLT (i + 1)).obj E) (i - 1) :=
    @isLE_of_iso _ _ _ _ _ _ _ t _ _ e1.symm (i - 1) (t.isLE_of_le E b (i - 1) (by lia))
  exact t.isZero_truncGE_obj_of_isLE (i - 1) i (by lia) ((t.truncLT (i + 1)).obj E)

/-- For nonzero `A` in `t.heart`, `t.cohomologySupport (A⟦d⟧) = {-d}`. -/
@[simp, grind =] theorem cohomologySupport_shift_of_heart {A : C} (hA : t.heart A)
    (hA0 : ¬ IsZero A) (d : ℤ) : t.cohomologySupport (A⟦d⟧) = {-d} := by
  obtain ⟨_, _⟩ := (t.mem_heart_iff A).mp hA
  have : t.IsLE (A⟦d⟧) (-d) := t.isLE_shift A 0 d (-d) (by lia)
  have : t.IsGE (A⟦d⟧) (-d) := t.isGE_shift A 0 d (-d) (by lia)
  ext i; simp only [mem_cohomologySupport_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ h ?_, fun hEq hZ ↦ ?_⟩
  · exact (lt_trichotomy i (-d)).elim t.isZero_truncGELT_of_lt
      (fun h0 ↦ h0.elim (fun h1 ↦ absurd h1 hne) t.isZero_truncGELT_of_gt)
  · subst hEq; have : IsIso ((t.truncLTι (-d + 1)).app (A⟦d⟧)) :=
      (t.isLE_iff_isIso_truncLTι_app (-d) (-d + 1) rfl (A⟦d⟧)).mp inferInstance
    let e1 : (t.truncLT (-d + 1)).obj (A⟦d⟧) ≅ A⟦d⟧ := asIso ((t.truncLTι (-d + 1)).app (A⟦d⟧))
    have : t.IsGE ((t.truncLT (-d + 1)).obj (A⟦d⟧)) (-d) := t.isGE_of_iso e1.symm (-d)
    have : IsIso ((t.truncGEπ (-d)).app ((t.truncLT (-d + 1)).obj (A⟦d⟧))) :=
      (t.isGE_iff_isIso_truncGEπ_app (-d) _).mp inferInstance
    exact hA0 (((shiftFunctor C (-d)).map_isZero
      (hZ.of_iso (e1.symm ≪≫ asIso ((t.truncGEπ (-d)).app _)))).of_iso
      ((shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).symm.app A))

private theorem shift_eq_of_heart_shift_iso {A B : C} (hA : t.heart A) (hA0 : ¬ IsZero A)
    {d₁ d₂ : ℤ} (e : A⟦d₁⟧ ≅ B⟦d₂⟧) (hB : t.heart B) : d₁ = d₂ := by
  have hB0 : ¬ IsZero B := fun hZB ↦
    hA0 (((shiftFunctor C (-d₁)).map_isZero (((shiftFunctor C d₂).map_isZero hZB).of_iso e)).of_iso
      ((shiftFunctorCompIsoId C d₁ (-d₁) (add_neg_cancel d₁)).symm.app A))
  have hEq := t.cohomologySupport_eq_of_iso e
  rw [t.cohomologySupport_shift_of_heart hA hA0 d₁, t.cohomologySupport_shift_of_heart hB hB0 d₂,
    Set.singleton_eq_singleton_iff] at hEq; lia

private theorem exists_max_isGE_aux (E : C) (hE : ¬ IsZero E) : ∀ (k : ℕ) (a b : ℤ),
    (b - a).toNat = k → t.IsGE E a → t.IsLE E b → ∃ a₀ : ℤ, t.IsGE E a₀ ∧ ¬ t.IsGE E (a₀ + 1)
  | 0, a, b, _, ha, hb => ⟨a, ha, fun ha1 ↦
      hE (@isZero_of_isLE_of_isGE_of_lt _ _ _ _ _ _ _ t E b (a + 1) (by omega) hb ha1)⟩
  | k + 1, a, b, _, ha, hb => by
      classical exact if ha1 : t.IsGE E (a + 1) then
        exists_max_isGE_aux E hE k (a + 1) b (by omega) ha1 hb else ⟨a, ha, ha1⟩

private theorem exists_min_isLE_aux (E : C) (hE : ¬ IsZero E) : ∀ (k : ℕ) (a b : ℤ),
    (b - a).toNat = k → t.IsGE E a → t.IsLE E b → ∃ b₀ : ℤ, t.IsLE E b₀ ∧ ¬ t.IsLE E (b₀ - 1)
  | 0, a, b, _, ha, hb => ⟨b, hb, fun hb1 ↦
      hE (@isZero_of_isLE_of_isGE_of_lt _ _ _ _ _ _ _ t E (b - 1) a (by omega) hb1 ha)⟩
  | k + 1, a, b, _, ha, hb => by
      classical exact if hb1 : t.IsLE E (b - 1) then
        exists_min_isLE_aux E hE k a (b - 1) (by omega) ha hb1 else ⟨b, hb, hb1⟩
end CohomologySupport
section TruncationSandwich
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
/-- Truncation-sandwich vanishing forces `b ≤ a` when negative self-extensions of `E` vanish. -/
theorem le_of_isGE_of_isLE_of_nonzero_hom_trunc {E : C} {a b : ℤ} [t.IsGE E a] [t.IsLE E b]
    (hNeg : ∀ m : ℤ, m < 0 → ∀ f : E ⟶ E⟦m⟧, f = 0)
    (hHom : ∃ φ : ((t.truncGE b).obj E)⟦b⟧ ⟶ ((t.truncLT (a + 1)).obj E)⟦a⟧, φ ≠ 0) : b ≤ a := by
  obtain ⟨φ, hφ⟩ := hHom; by_contra! hab
  let e1 : (t.truncGE b).obj E ≅ (((t.truncGE b).obj E)⟦b⟧)⟦-b⟧ :=
    (shiftFunctorCompIsoId C b (-b) (add_neg_cancel b)).symm.app _
  let e2 : (((t.truncLT (a + 1)).obj E)⟦a⟧)⟦-b⟧ ≅ ((t.truncLT (a + 1)).obj E)⟦a - b⟧ :=
    (shiftFunctorAdd' C a (-b) (a - b) (sub_eq_add_neg a b).symm).symm.app _
  let f : (t.truncGE b).obj E ⟶ ((t.truncLT (a + 1)).obj E)⟦a - b⟧ := e1.hom ≫ φ⟦-b⟧' ≫ e2.hom
  have : t.IsGE (((t.truncLT (a + 1)).obj E)⟦a - b⟧) b :=
    t.isGE_shift ((t.truncLT (a + 1)).obj E) a (a - b) b (by lia)
  have hf0 : f = 0 := t.from_truncGE_obj_ext <| by
    rw [Limits.comp_zero]; let ιE : (t.truncLT (a + 1)).obj E ⟶ E := (t.truncLTι (a + 1)).app E
    let g : E ⟶ ((t.truncLT (a + 1)).obj E)⟦a - b⟧ := (t.truncGEπ b).app E ≫ f
    have hg0 : g ≫ ιE⟦a - b⟧' = 0 := hNeg (a - b) (by lia) _
    let e := shiftFunctorCompIsoId C (a - b) (b - a) (by lia)
    let g' : E⟦b - a⟧ ⟶ (t.truncLT (a + 1)).obj E :=
      (shiftFunctor C (b - a)).map g ≫ e.hom.app ((t.truncLT (a + 1)).obj E)
    have : t.IsLE (E⟦b - a⟧) ((a + 1) - 1) := t.isLE_shift E b (b - a) ((a + 1) - 1) (by lia)
    have hg'0 : g' = 0 := t.to_truncLT_obj_ext <| by
      rw [Limits.zero_comp]; dsimp only [g', ιE]
      have hnat : e.hom.app ((t.truncLT (a + 1)).obj E) ≫ (t.truncLTι (a + 1)).app E =
          ((t.truncLTι (a + 1)).app E)⟦a - b⟧'⟦b - a⟧' ≫ e.hom.app E :=
        (e.hom.naturality ((t.truncLTι (a + 1)).app E)).symm
      rw [Category.assoc, hnat, ← Category.assoc, ← (shiftFunctor C (b - a)).map_comp, hg0,
        (shiftFunctor C (b - a)).map_zero, Limits.zero_comp]
    have hmap0 : (shiftFunctor C (b - a)).map g = 0 := by
      simpa [g'] using (show g' ≫ e.inv.app _ = 0 by simp [hg'0])
    exact (shiftFunctor C (b - a)).map_injective
      (hmap0.trans ((shiftFunctor C (b - a)).map_zero _ _).symm)
  exact hφ ((shiftFunctor C (-b)).map_injective ((Iso.cancel_iso_hom_right _ _ e2).mp
    ((Iso.cancel_iso_hom_left e1 _ _).mp (by simpa [f] using hf0))))
end TruncationSandwich
section ShiftConstancy
variable {X : Type*} [TopologicalSpace X] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C) (F A : X → C) (d : X → ℤ)
private theorem isClosed_shiftLevelSet
    (hClosed : ∀ i : ℤ, IsClosed {x : X | i ∈ t.cohomologySupport (F x)})
    (hHeart : ∀ x : X, t.heart (A x)) (hNonzero : ∀ x : X, ¬ IsZero (A x))
    (hIso : ∀ x : X, Nonempty (F x ≅ (A x)⟦d x⟧)) (m : ℤ) : IsClosed {x : X | d x = m} := by
  have hEq : {x : X | d x = m} = {x : X | -m ∈ t.cohomologySupport (F x)} := by
    ext x; obtain ⟨e⟩ := hIso x; simp only [Set.mem_ofPred_eq, t.cohomologySupport_eq_of_iso e,
      t.cohomologySupport_shift_of_heart (hHeart x) (hNonzero x) (d x), Set.mem_singleton_iff]; lia
  exact hEq ▸ hClosed (-m)

/-- Under uniform amplitude bounds and closed `t`-support loci, `{x : X | d x = m}` is clopen. -/
theorem isClopen_shiftLevelSet {a b : ℤ} (hAmp : ∀ x : X, t.IsGE (F x) a ∧ t.IsLE (F x) b)
    (hClosed : ∀ i : ℤ, IsClosed {x : X | i ∈ t.cohomologySupport (F x)})
    (hHeart : ∀ x : X, t.heart (A x)) (hNonzero : ∀ x : X, ¬ IsZero (A x))
    (hIso : ∀ x : X, Nonempty (F x ≅ (A x)⟦d x⟧)) (m : ℤ) : IsClopen {x : X | d x = m} := by
  refine ⟨t.isClosed_shiftLevelSet F A d hClosed hHeart hNonzero hIso m, isClosed_compl_iff.mp ?_⟩
  have hBound : ∀ x : X, -b ≤ d x ∧ d x ≤ -a := fun x ↦ by
    obtain ⟨_, _⟩ := hAmp x; obtain ⟨e⟩ := hIso x
    have hMem : -d x ∈ t.cohomologySupport (F x) := by
      rw [t.cohomologySupport_eq_of_iso e,
        t.cohomologySupport_shift_of_heart (hHeart x) (hNonzero x) (d x)]; rfl
    exact ⟨by_contra fun _ ↦ hMem (t.isZero_truncGELT_of_gt (b := b) (by lia)),
      by_contra fun _ ↦ hMem (t.isZero_truncGELT_of_lt (a := a) (by lia))⟩
  have hCompl : ({x : X | d x = m}ᶜ : Set X) =
      ⋃ k ∈ (Finset.Icc (-b) (-a)).erase m, {x : X | d x = k} := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_Icc]
    exact ⟨fun hne ↦ ⟨d x, ⟨hne, hBound x⟩, rfl⟩, fun ⟨_, ⟨hne, _⟩, hdx⟩ ↦ hdx ▸ hne⟩
  rw [hCompl]; exact ((Finset.Icc (-b) (-a)).erase m).finite_toSet.isClosed_biUnion fun k _ ↦
    t.isClosed_shiftLevelSet F A d hClosed hHeart hNonzero hIso k

/-- Global shift constancy on `[ConnectedSpace X]`: `d x = d y` for all `x, y : X`. -/
theorem shift_eq_of_isClosed_cohomologySupport [ConnectedSpace X] {a b : ℤ}
    (hAmp : ∀ x : X, t.IsGE (F x) a ∧ t.IsLE (F x) b)
    (hClosed : ∀ i : ℤ, IsClosed {x : X | i ∈ t.cohomologySupport (F x)})
    (hHeart : ∀ x : X, t.heart (A x)) (hNonzero : ∀ x : X, ¬ IsZero (A x))
    (hIso : ∀ x : X, Nonempty (F x ≅ (A x)⟦d x⟧)) (x y : X) : d x = d y :=
  (isClopen_iff.mp (t.isClopen_shiftLevelSet F A d hAmp hClosed hHeart hNonzero hIso (d y))).elim
    (fun h0 ↦ False.elim ((Set.eq_empty_iff_forall_notMem.mp h0 y) rfl))
    (fun hU ↦ Set.eq_univ_iff_forall.mp hU x)

/-- Existential constancy form on `[ConnectedSpace X]`: `∃ m : ℤ, ∀ x : X, d x = m`. -/
theorem exists_const_shift_of_isClosed_cohomologySupport [ConnectedSpace X] {a b : ℤ}
    (hAmp : ∀ x : X, t.IsGE (F x) a ∧ t.IsLE (F x) b)
    (hClosed : ∀ i : ℤ, IsClosed {x : X | i ∈ t.cohomologySupport (F x)})
    (hHeart : ∀ x : X, t.heart (A x)) (hNonzero : ∀ x : X, ¬ IsZero (A x))
    (hIso : ∀ x : X, Nonempty (F x ≅ (A x)⟦d x⟧)) : ∃ m : ℤ, ∀ x : X, d x = m :=
  ⟨d (Classical.arbitrary X), fun x ↦
    t.shift_eq_of_isClosed_cohomologySupport F A d hAmp hClosed hHeart hNonzero hIso x _⟩
end ShiftConstancy
end CategoryTheory.Triangulated.TStructure
namespace ModuleCat
open CategoryTheory
universe w u
section AffineSkyscraper
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
/-- Affine skyscraper `R`-module `ModuleCat.of R (R ⧸ RingHom.ker x)` at `x : R →ₐ[k] k`. -/
def affinePointSkyscraper (x : R →ₐ[k] k) : ModuleCat.{u} R := ModuleCat.of R (R ⧸ RingHom.ker x)

/-- Definitional equality expanding `affinePointSkyscraper x`. -/
theorem affinePointSkyscraper_def (x : R →ₐ[k] k) :
    affinePointSkyscraper x = ModuleCat.of R (R ⧸ RingHom.ker x) := rfl

/-- Canonical `k`-linear equivalence `(R ⧸ RingHom.ker x) ≃ₗ[k] k` induced by `x : R →ₐ[k] k`. -/
def affinePointSkyscraperLinearEquiv (x : R →ₐ[k] k) : (R ⧸ RingHom.ker x) ≃ₗ[k] k where
  __ := (Ideal.Quotient.liftₐ (RingHom.ker x) x fun _ hr ↦ RingHom.mem_ker.mp hr).toLinearMap
  invFun c := Ideal.Quotient.mk (RingHom.ker x) (algebraMap k R c)
  left_inv q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; exact Ideal.Quotient.eq.mpr
      (RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr (x.commutes (x r))))
  right_inv c := x.commutes c

/-- Action of `affinePointSkyscraperLinearEquiv x` on quotient classes. -/
@[simp, grind =] theorem affinePointSkyscraperLinearEquiv_apply (x : R →ₐ[k] k) (r : R) :
    affinePointSkyscraperLinearEquiv x (Ideal.Quotient.mk (RingHom.ker x) r) = x r := rfl

/-- Inverse action of `affinePointSkyscraperLinearEquiv x` on scalars. -/
@[simp, grind =] theorem affinePointSkyscraperLinearEquiv_symm_apply (x : R →ₐ[k] k) (c : k) :
    (affinePointSkyscraperLinearEquiv x).symm c =
      Ideal.Quotient.mk (RingHom.ker x) (algebraMap k R c) := rfl

/-- Degree-`0` derived skyscraper complex `(affinePointSkyscraper x)⟦0⟧` in `D(Mod-R)`. -/
noncomputable def affinePointSkyscraperComplex [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (x : R →ₐ[k] k) : DerivedCategory (ModuleCat.{u} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (affinePointSkyscraper x)

/-- Definitional equality expanding `affinePointSkyscraperComplex x`. -/
theorem affinePointSkyscraperComplex_def [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (x : R →ₐ[k] k) :
    affinePointSkyscraperComplex x =
      (DerivedCategory.singleFunctor _ 0).obj (affinePointSkyscraper x) := rfl
end AffineSkyscraper
end ModuleCat
namespace DerivedCategory
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ModuleCat Polynomial
open scoped ModuleCat ModuleCat.Algebra
universe w' w v u
section AbelianHeartCollapse
variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
private theorem nonempty_truncLT_add_one_iso_single_homology (E : DerivedCategory A) (a₀ : ℤ)
    [E.IsGE a₀] : Nonempty ((TStructure.t.truncLT (a₀ + 1)).obj E ≅
      (singleFunctor A a₀).obj ((homologyFunctor A a₀).obj E)) := by
  let t := TStructure.t (C := A); have hT := t.triangleLTGE_distinguished (a₀ + 1) E
  have : ((t.truncLT (a₀ + 1)).obj E).IsLE a₀ := t.isLE_truncLT_obj E (a₀ + 1) a₀ (by lia)
  obtain ⟨M₁, ⟨e₁⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncLT (a₀ + 1)).obj E) a₀
  have : Mono ((homologyFunctor A a₀).map ((t.truncLTι (a₀ + 1)).app E)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT (a₀ - 1) a₀ (by lia)).mpr
      ((isZero_of_isGE _ (a₀ + 1) (a₀ - 1) (by lia)).eq_of_src _ _)
  have : Epi ((homologyFunctor A a₀).map ((t.truncLTι (a₀ + 1)).app E)) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hT a₀).mpr
      ((isZero_of_isGE _ (a₀ + 1) a₀ (by lia)).eq_of_tgt _ _)
  have : IsIso ((homologyFunctor A a₀).map ((t.truncLTι (a₀ + 1)).app E)) := isIso_of_mono_of_epi _
  exact ⟨e₁ ≪≫ (singleFunctor A a₀).mapIso (((singleFunctorCompHomologyFunctorIso A a₀).symm.app M₁)
    ≪≫ (homologyFunctor A a₀).mapIso e₁.symm ≪≫
    asIso ((homologyFunctor A a₀).map ((t.truncLTι (a₀ + 1)).app E)))⟩

private theorem nonempty_truncGE_iso_single_homology (E : DerivedCategory A) (b₀ : ℤ) [E.IsLE b₀] :
    Nonempty ((TStructure.t.truncGE b₀).obj E ≅
      (singleFunctor A b₀).obj ((homologyFunctor A b₀).obj E)) := by
  let t := TStructure.t (C := A); have hT := t.triangleLTGE_distinguished b₀ E
  obtain ⟨M₂, ⟨e₂⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE b₀).obj E) b₀
  have : ((t.truncLT b₀).obj E).IsLE (b₀ - 1) := t.isLE_truncLT_obj E b₀ (b₀ - 1) (by lia)
  have : Mono ((homologyFunctor A b₀).map ((t.truncGEπ b₀).app E)) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ hT b₀).mpr
      ((isZero_of_isLE _ (b₀ - 1) b₀ (by lia)).eq_of_src _ _)
  have : Epi ((homologyFunctor A b₀).map ((t.truncGEπ b₀).app E)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ hT b₀ (b₀ + 1) (by lia)).mpr
      ((isZero_of_isLE _ (b₀ - 1) (b₀ + 1) (by lia)).eq_of_tgt _ _)
  have : IsIso ((homologyFunctor A b₀).map ((t.truncGEπ b₀).app E)) := isIso_of_mono_of_epi _
  exact ⟨e₂ ≪≫ (singleFunctor A b₀).mapIso (((singleFunctorCompHomologyFunctorIso A b₀).symm.app M₂)
    ≪≫ (homologyFunctor A b₀).mapIso e₂.symm ≪≫
    (asIso ((homologyFunctor A b₀).map ((t.truncGEπ b₀).app E))).symm)⟩

/-- Abelian-heart amplitude collapse in `DerivedCategory A` over `[DivisionRing k]`. -/
theorem eq_and_nonempty_iso_singleFunctor_of_isPointLike {k : Type w'} [DivisionRing k]
    [CategoryTheory.Linear k A] {E : DerivedCategory A} {a₀ b₀ : ℤ} [E.IsGE a₀] [E.IsLE b₀]
    (hab : a₀ ≤ b₀) (hE : IsPointLike k E) {S : A} (hS : ¬ IsZero S)
    (π : (homologyFunctor A b₀).obj E ⟶ S) [Epi π] (ι : S ⟶ (homologyFunctor A a₀).obj E) [Mono ι] :
    a₀ = b₀ ∧ Nonempty (E ≅ (singleFunctor A a₀).obj S) := by
  let t := TStructure.t (C := A)
  obtain ⟨e₁⟩ := nonempty_truncLT_add_one_iso_single_homology E a₀
  obtain ⟨e₂⟩ := nonempty_truncGE_iso_single_homology E b₀
  let eL : ((t.truncLT (a₀ + 1)).obj E)⟦a₀⟧ ≅
      (singleFunctor A 0).obj ((homologyFunctor A a₀).obj E) :=
    (shiftFunctor _ a₀).mapIso e₁ ≪≫ ((singleFunctors A).shiftIso a₀ 0 a₀ (by lia)).app _
  let eR : ((t.truncGE b₀).obj E)⟦b₀⟧ ≅ (singleFunctor A 0).obj ((homologyFunctor A b₀).obj E) :=
    (shiftFunctor _ b₀).mapIso e₂ ≪≫ ((singleFunctors A).shiftIso b₀ 0 b₀ (by lia)).app _
  have hcomp : π ≫ ι ≠ 0 := fun h0 ↦ hS ((IsZero.iff_id_eq_zero S).mpr ((cancel_epi π).mp
    (by simp [(cancel_mono ι).mp (h0.trans (Limits.zero_comp (f := ι)).symm)])))
  let φ : ((t.truncGE b₀).obj E)⟦b₀⟧ ⟶ ((t.truncLT (a₀ + 1)).obj E)⟦a₀⟧ :=
    eR.hom ≫ (singleFunctor A 0).map (π ≫ ι) ≫ eL.inv
  have hφ : φ ≠ 0 := fun h0 ↦ hcomp ((singleFunctor A 0).map_injective
    ((show (singleFunctor A 0).map (π ≫ ι) = 0 by
      simpa [φ] using congrArg (fun g ↦ eR.inv ≫ g ≫ eL.hom) h0).trans
      ((singleFunctor A 0).map_zero _ _).symm))
  have hEq : a₀ = b₀ := le_antisymm hab
    (t.le_of_isGE_of_isLE_of_nonzero_hom_trunc (fun _ hm f ↦ hE.hom_shift_eq_zero hm f) ⟨φ, hφ⟩)
  subst hEq; have : IsIso ((t.truncLTι (a₀ + 1)).app E) :=
    (t.isLE_iff_isIso_truncLTι_app a₀ (a₀ + 1) rfl E).mp inferInstance
  let eEH : E ≅ (singleFunctor A a₀).obj ((homologyFunctor A a₀).obj E) :=
    (asIso ((t.truncLTι (a₀ + 1)).app E)).symm ≪≫ e₁
  have hBijH := ((singleFunctor A a₀).bijective_toSpanSingleton_id_obj_iff k _).mp
    ((eEH.bijective_toSpanSingleton_id_iff k).mp hE.1)
  exact ⟨rfl, ⟨eEH ≪≫ (singleFunctor A a₀).mapIso (socleCosocleIso hS ι π hBijH.surjective).symm⟩⟩

/-- Shifted degree-`0` formulation of `eq_and_nonempty_iso_singleFunctor_of_isPointLike`. -/
theorem eq_and_nonempty_iso_single_shift_of_isPointLike {k : Type w'} [DivisionRing k]
    [CategoryTheory.Linear k A] {E : DerivedCategory A} {a₀ b₀ : ℤ} [E.IsGE a₀] [E.IsLE b₀]
    (hab : a₀ ≤ b₀) (hE : IsPointLike k E) {S : A} (hS : ¬ IsZero S)
    (π : (homologyFunctor A b₀).obj E ⟶ S) [Epi π] (ι : S ⟶ (homologyFunctor A a₀).obj E) [Mono ι] :
    a₀ = b₀ ∧ Nonempty (E ≅ ((singleFunctor A 0).obj S)⟦-a₀⟧) := by
  obtain ⟨hEq, ⟨e⟩⟩ := eq_and_nonempty_iso_singleFunctor_of_isPointLike hab hE hS π ι
  exact ⟨hEq, ⟨e ≪≫ ((singleFunctors A).shiftIso (-a₀) a₀ 0 (by lia)).symm.app S⟩⟩

private theorem isPointLike_singleFunctor_zero_shift {k : Type w'} [Ring k]
    [CategoryTheory.Linear k A] {M : A}
    (hM : Function.Bijective (LinearMap.toSpanSingleton k (M ⟶ M) (𝟙 M))) (n : ℤ) :
    IsPointLike k (((singleFunctor A 0).obj M)⟦n⟧) := by
  refine IsPointLike.shift ⟨((singleFunctor A 0).bijective_toSpanSingleton_id_obj_iff k M).mpr hM,
    fun m hm ↦ subsingleton_of_forall_eq 0 fun f ↦ ?_⟩ n
  have : (TStructure.t (C := A)).IsGE (((singleFunctor A 0).obj M)⟦m⟧) (-m) :=
    (TStructure.t (C := A)).isGE_shift ((singleFunctor A 0).obj M) 0 m (-m) (by lia)
  exact (TStructure.t (C := A)).zero f 0 (-m) (by lia)
end AbelianHeartCollapse
section AffineClassification
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
private lemma conj_smul_id {R₀ : Type*} [Semiring R₀] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear R₀ C] {X Y : C} (e : X ≅ Y) (a : R₀) (g : Y ⟶ Y)
    (h : a • (𝟙 X : X ⟶ X) = e.hom ≫ g ≫ e.inv) : a • (𝟙 Y : Y ⟶ Y) = g := by
  rw [← cancel_epi e.hom, Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom,
    ← Linear.smul_comp, h, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
    Category.id_comp]

private lemma conj_smul_id_eq {R₀ : Type*} [Semiring R₀] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear R₀ C] {X Y : C} (e : X ≅ Y) {a b : R₀}
    (h : a • (𝟙 X : X ⟶ X) = b • 𝟙 X) : a • (𝟙 Y : Y ⟶ Y) = b • 𝟙 Y :=
  conj_smul_id e a (b • 𝟙 Y) (by rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    e.hom_inv_id])

private theorem algebraMap_smul_hom_moduleCat {M N : ModuleCat.{u} R} (c : k) (f : M ⟶ N) :
    (algebraMap k R c) • f = c • f :=
  ModuleCat.hom_ext (LinearMap.ext fun m ↦ algebraMap_smul R c (f.hom m))

private theorem smul_id_affinePointSkyscraper (x : R →ₐ[k] k) (r : R) :
    r • 𝟙 (affinePointSkyscraper x) = (x r) • 𝟙 (affinePointSkyscraper x) := by
  rw [← algebraMap_smul_hom_moduleCat]; refine ModuleCat.hom_ext (LinearMap.ext fun q ↦ ?_)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr (by simp))

private theorem bijective_toSpanSingleton_id_affinePointSkyscraper (x : R →ₐ[k] k) :
    Function.Bijective (LinearMap.toSpanSingleton k
      (affinePointSkyscraper x ⟶ affinePointSkyscraper x) (𝟙 (affinePointSkyscraper x))) := by
  let oneQ : affinePointSkyscraper x := Ideal.Quotient.mk (RingHom.ker x) 1
  have heval : ∀ c : k, affinePointSkyscraperLinearEquiv x
      ((c • 𝟙 (affinePointSkyscraper x)).hom oneQ) = c := fun c ↦ by
    rw [← algebraMap_smul_hom_moduleCat]; change affinePointSkyscraperLinearEquiv x
      (Ideal.Quotient.mk (RingHom.ker x) (algebraMap k R c * 1)) = c
    rw [mul_one, affinePointSkyscraperLinearEquiv_apply, x.commutes]; rfl
  refine ⟨fun a b h ↦ ?_, fun f ↦ ⟨affinePointSkyscraperLinearEquiv x (f.hom oneQ), ?_⟩⟩
  · simpa only [LinearMap.toSpanSingleton_apply, heval] using congrArg
      (fun g : affinePointSkyscraper x ⟶ affinePointSkyscraper x ↦
        affinePointSkyscraperLinearEquiv x (g.hom oneQ)) h
  · refine ModuleCat.hom_ext (LinearMap.ext fun q ↦ ?_)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr1 : r • oneQ = Ideal.Quotient.mk (RingHom.ker x) r :=
      congrArg (Ideal.Quotient.mk (RingHom.ker x)) (mul_one r)
    rw [LinearMap.toSpanSingleton_apply, ← hr1, LinearMap.map_smul, f.hom.map_smul]
    exact congrArg (r • ·) ((affinePointSkyscraperLinearEquiv x).injective (by rw [heval]))
section WithDerived
variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]
/-- Every shifted affine skyscraper `(affinePointSkyscraperComplex x)⟦n⟧` is `k`-point-like. -/
theorem isPointLike_affinePointSkyscraperComplex_shift (x : R →ₐ[k] k) (n : ℤ) :
    IsPointLike k ((affinePointSkyscraperComplex x)⟦n⟧) :=
  isPointLike_singleFunctor_zero_shift (bijective_toSpanSingleton_id_affinePointSkyscraper x) n

/-- The degree-`0` affine skyscraper `affinePointSkyscraperComplex x` is `k`-point-like. -/
theorem isPointLike_affinePointSkyscraperComplex (x : R →ₐ[k] k) :
    IsPointLike k (affinePointSkyscraperComplex x) :=
  (isPointLike_affinePointSkyscraperComplex_shift x 0).of_iso ((shiftFunctorZero _ ℤ).app _)

/-- Compatibility of `algebraMap k R` and `k`-scalar endomorphisms on `D(Mod-R)`. -/
theorem algebraMap_smul_id_derivedModuleCat (E : DerivedCategory (ModuleCat.{u} R)) (c : k) :
    (algebraMap k R c) • (𝟙 E : E ⟶ E) = c • (𝟙 E : E ⟶ E) := by
  let K := Q.objPreimage E
  have hK : (algebraMap k R c) • (𝟙 K : K ⟶ K) = c • (𝟙 K : K ⟶ K) :=
    HomologicalComplex.hom_ext _ _ fun i ↦ algebraMap_smul_hom_moduleCat c (𝟙 (K.X i))
  exact conj_smul_id_eq (Q.objObjPreimageIso E)
    (by rw [← Q.map_id, ← Functor.map_smul, ← Functor.map_smul]; exact congrArg Q.map hK)

/-- Central `k`-point `x_E : R →ₐ[k] k` induced by the central `R`-action on `k`-point-like `E`. -/
noncomputable def centralPointAlgHom {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : IsPointLike k E) : R →ₐ[k] k :=
  (scalarEndAlgEquiv hE.1).toAlgHom.comp
    { toFun := fun r ↦ End.of (r • 𝟙 E), map_one' := End.ext (one_smul R (𝟙 E))
      map_mul' := fun r s ↦ End.ext <| by
        change (r * s) • (𝟙 E : E ⟶ E) = (s • 𝟙 E) ≫ (r • 𝟙 E)
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, mul_comm, mul_smul]
      map_zero' := End.ext (zero_smul R (𝟙 E)), map_add' := fun r s ↦ End.ext (add_smul r s (𝟙 E))
      commutes' := fun c ↦ End.ext (algebraMap_smul_id_derivedModuleCat E c) }

/-- The scalar action of `centralPointAlgHom hE r` on `𝟙 E` agrees with `r • 𝟙 E`. -/
@[simp, grind =] theorem centralPointAlgHom_smul_id {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : IsPointLike k E) (r : R) : centralPointAlgHom hE r • (𝟙 E : E ⟶ E) = r • 𝟙 E :=
  scalarEndAlgEquiv_smul_id hE.1 (End.of (r • 𝟙 E))

/-- `centralPointAlgHom hE` is the unique `x : R →ₐ[k] k` with `x r • 𝟙 E = r • 𝟙 E`. -/
theorem eq_centralPointAlgHom_of_smul_id {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : IsPointLike k E) {x : R →ₐ[k] k} (hx : ∀ r : R, x r • (𝟙 E : E ⟶ E) = r • 𝟙 E) :
    x = centralPointAlgHom hE := by
  ext r; refine hE.1.injective ?_
  simpa only [LinearMap.toSpanSingleton_apply] using
    (hx r).trans (centralPointAlgHom_smul_id hE r).symm

private theorem centralPointAlgHom_of_iso {E F : DerivedCategory (ModuleCat.{u} R)} (e : E ≅ F)
    (hE : IsPointLike k E) (hF : IsPointLike k F) : centralPointAlgHom hE = centralPointAlgHom hF :=
  eq_centralPointAlgHom_of_smul_id hF fun r ↦ conj_smul_id e (centralPointAlgHom hE r) (r • 𝟙 F)
    (by rw [centralPointAlgHom_smul_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      e.hom_inv_id])

/-- Shifting a `k`-point-like object leaves `centralPointAlgHom` unchanged. -/
@[simp, grind =] theorem centralPointAlgHom_shift {E : DerivedCategory (ModuleCat.{u} R)}
    (hE : IsPointLike k E) (n : ℤ) : centralPointAlgHom (hE.shift n) = centralPointAlgHom hE := by
  refine (eq_centralPointAlgHom_of_smul_id (hE.shift n) fun r ↦ ?_).symm
  rw [← (shiftFunctor _ n).map_id, ← Functor.map_smul, centralPointAlgHom_smul_id,
    Functor.map_smul, (shiftFunctor _ n).map_id]

/-- The central point of `affinePointSkyscraperComplex x` is `x`. -/
@[simp, grind =] theorem centralPointAlgHom_affinePointSkyscraperComplex (x : R →ₐ[k] k) :
    centralPointAlgHom (isPointLike_affinePointSkyscraperComplex x) = x := by
  symm; refine eq_centralPointAlgHom_of_smul_id _ fun r ↦ ?_
  have h := congrArg (singleFunctor (ModuleCat.{u} R) 0).map
    ((smul_id_affinePointSkyscraper x r).trans
      (algebraMap_smul_hom_moduleCat (x r) (𝟙 (affinePointSkyscraper x))).symm)
  rw [Functor.map_smul, Functor.map_smul, (singleFunctor (ModuleCat.{u} R) 0).map_id] at h
  exact (algebraMap_smul_id_derivedModuleCat _ (x r)).symm.trans h.symm
end WithDerived
end AffineClassification
section AffineFieldClassification
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
private theorem exists_mono_and_epi_affinePointSkyscraper (x : R →ₐ[k] k) {M : ModuleCat.{u} R}
    (hM : ¬ IsZero M) (hact : ∀ r : R, r • (𝟙 M : M ⟶ M) = (algebraMap k R (x r)) • 𝟙 M) :
    (∃ ι : affinePointSkyscraper x ⟶ M, Mono ι) ∧ ∃ p : M ⟶ affinePointSkyscraper x, Epi p := by
  have : Nontrivial M := by_contra fun h ↦
    hM (ModuleCat.isZero_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp h))
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hsmul : ∀ r : R, ∀ m : M, r • m = (algebraMap k R (x r)) • m :=
    fun r m ↦ congrArg (fun f : M ⟶ M ↦ f.hom m) (hact r)
  refine ⟨?_, ?_⟩
  · let f : (R ⧸ RingHom.ker x) →ₗ[R] M := Submodule.liftQ (RingHom.ker x)
      (LinearMap.toSpanSingleton R M m₀) fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hsmul r m₀, RingHom.mem_ker.mp hr,
          map_zero, zero_smul]
    refine ⟨ModuleCat.ofHom f, (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr ?_⟩
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (RingHom.ker x) q
    have hrm : (algebraMap k R (x r)) • m₀ = 0 := (hsmul r m₀).symm.trans (LinearMap.mem_ker.mp hq)
    by_cases hxr : x r = 0
    · exact (Submodule.Quotient.mk_eq_zero _).mpr (RingHom.mem_ker.mpr hxr)
    · exact False.elim <| hm₀ <| by
        rw [← one_smul R m₀, ← map_one (algebraMap k R), ← inv_mul_cancel₀ hxr, map_mul, mul_smul,
          hrm, smul_zero]
  · let : Module k M := Module.compHom M (algebraMap k R)
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Submodule.span k ({m₀} : Set M))
    let φ : M →ₗ[k] k := (LinearEquiv.toSpanNonzeroSingleton k M m₀ hm₀).symm.toLinearMap.comp
      ((Submodule.span k ({m₀} : Set M)).projectionOnto q hq)
    have hφm₀ : φ m₀ = 1 := by
      have hm : m₀ ∈ Submodule.span k ({m₀} : Set M) := Submodule.mem_span_singleton_self m₀
      have hts : (LinearEquiv.toSpanNonzeroSingleton k M m₀ hm₀) 1 = ⟨m₀, hm⟩ := by ext; simp
      simp only [φ, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hq ⟨m₀, hm⟩, ← hts,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    let g : M →ₗ[R] (R ⧸ RingHom.ker x) :=
      { toFun := fun m ↦ (affinePointSkyscraperLinearEquiv x).symm (φ m)
        map_add' := fun m₁ m₂ ↦ by rw [map_add, map_add]
        map_smul' := fun r m ↦ (affinePointSkyscraperLinearEquiv x).injective <| by
          rw [RingHom.id_apply, hsmul r m, (_ : (algebraMap k R (x r)) • m = (x r) • m),
            φ.map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply]
          · change x r * φ m = x (r * algebraMap k R (φ m)); rw [map_mul, x.commutes]; rfl
          · rfl }
    refine ⟨ModuleCat.ofHom g, (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr fun y ↦
      ⟨(affinePointSkyscraperLinearEquiv x y) • m₀, ?_⟩⟩
    change (affinePointSkyscraperLinearEquiv x).symm
        (φ ((affinePointSkyscraperLinearEquiv x y) • m₀)) = y
    rw [φ.map_smul, hφm₀, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- Point and shift uniqueness for shifted affine skyscraper complexes over `[Field k]`. -/
theorem point_and_shift_eq_of_affinePointSkyscraperComplex_shift_iso
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {x y : R →ₐ[k] k} {m n : ℤ}
    (e : (affinePointSkyscraperComplex x)⟦m⟧ ≅ (affinePointSkyscraperComplex y)⟦n⟧) :
    x = y ∧ m = n := by
  have hxPL := isPointLike_affinePointSkyscraperComplex x
  have hyPL := isPointLike_affinePointSkyscraperComplex y
  have hxy : x = y := (centralPointAlgHom_affinePointSkyscraperComplex x).symm.trans
    ((centralPointAlgHom_shift hxPL m).symm.trans ((centralPointAlgHom_of_iso e (hxPL.shift m)
      (hyPL.shift n)).trans ((centralPointAlgHom_shift hyPL n).trans
        (centralPointAlgHom_affinePointSkyscraperComplex y))))
  let t := TStructure.t (C := ModuleCat.{u} R)
  have hxH : t.heart (affinePointSkyscraperComplex x) :=
    (t.mem_heart_iff ((singleFunctor _ 0).obj _)).mpr ⟨inferInstance, inferInstance⟩
  have hyH : t.heart (affinePointSkyscraperComplex y) :=
    (t.mem_heart_iff ((singleFunctor _ 0).obj _)).mpr ⟨inferInstance, inferInstance⟩
  exact ⟨hxy, t.shift_eq_of_heart_shift_iso hxH hxPL.not_isZero e hyH⟩

/-- Huybrechts's affine classification of bounded `k`-point-like objects in `D(Mod-R)`. -/
theorem existsUnique_shift_iso_affinePointSkyscraperComplex_of_isPointLike
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (E : DerivedCategory (ModuleCat.{u} R)) {a b : ℤ}
    [ha : E.IsGE a] [hb : E.IsLE b] (hE : IsPointLike k E) :
    ∃! n : ℤ, Nonempty (E ≅ (affinePointSkyscraperComplex (centralPointAlgHom hE))⟦n⟧) := by
  let t := TStructure.t (C := ModuleCat.{u} R); let x := centralPointAlgHom hE
  obtain ⟨a₀, hGEa, hNota1⟩ :=
    TStructure.exists_max_isGE_aux t E hE.not_isZero (b - a).toNat a b rfl ha hb
  obtain ⟨b₀, hLEb, hNotb1⟩ :=
    TStructure.exists_min_isLE_aux t E hE.not_isZero (b - a).toNat a b rfl ha hb
  have : E.IsGE a₀ := hGEa; have : E.IsLE b₀ := hLEb
  have hab : a₀ ≤ b₀ := by_contra fun _ ↦
    hE.not_isZero (TStructure.isZero_of_isLE_of_isGE_of_lt t E b₀ a₀ (by lia))
  obtain ⟨e₁⟩ := nonempty_truncLT_add_one_iso_single_homology E a₀
  obtain ⟨e₂⟩ := nonempty_truncGE_iso_single_homology E b₀
  have hHa₀ : ¬ IsZero ((homologyFunctor (ModuleCat.{u} R) a₀).obj E) := fun hz ↦
    hNota1 ((t.isGE_iff_isZero_truncLT_obj (a₀ + 1) E).mpr
      (((singleFunctor (ModuleCat.{u} R) a₀).map_isZero hz).of_iso e₁))
  have hHb₀ : ¬ IsZero ((homologyFunctor (ModuleCat.{u} R) b₀).obj E) := fun hz ↦
    hNotb1 ((t.isLE_iff_isZero_truncGE_obj (b₀ - 1) b₀ (by lia) E).mpr
      (((singleFunctor (ModuleCat.{u} R) b₀).map_isZero hz).of_iso e₂))
  have hActH : ∀ i : ℤ, ∀ r : R, r • 𝟙 ((homologyFunctor (ModuleCat.{u} R) i).obj E) =
      (algebraMap k R (x r)) • 𝟙 ((homologyFunctor (ModuleCat.{u} R) i).obj E) := fun i r ↦ by
    let K := Q.objPreimage E; let eQ : Q.obj K ≅ E := Q.objObjPreimageIso E
    have hQK : r • 𝟙 (Q.obj K) = (algebraMap k R (x r)) • 𝟙 (Q.obj K) := conj_smul_id_eq eQ.symm
      (by rw [algebraMap_smul_id_derivedModuleCat, centralPointAlgHom_smul_id])
    let eF := (homologyFunctorFactors (ModuleCat.{u} R) i).app K
    have hK_smul : ∀ s : R, (homologyFunctor (ModuleCat.{u} R) i).map (s • 𝟙 (Q.obj K)) =
        s • 𝟙 ((homologyFunctor (ModuleCat.{u} R) i).obj (Q.obj K)) := fun s ↦ by
      rw [← Q.map_id, ← Functor.map_smul, ← cancel_mono eF.hom]
      have hnat := (homologyFunctorFactors (ModuleCat.{u} R) i).hom.naturality (s • 𝟙 K)
      change (homologyFunctor (ModuleCat.{u} R) i).map (Q.map (s • 𝟙 K)) ≫ eF.hom =
        eF.hom ≫ (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) i).map (s • 𝟙 K)
        at hnat
      have hcyc : HomologicalComplex.cyclesMap (s • 𝟙 K) i = s • 𝟙 (K.cycles i) := by
        rw [← cancel_mono (K.iCycles i), HomologicalComplex.cyclesMap_i,
          HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, Linear.comp_smul,
          Linear.smul_comp, Category.comp_id, Category.id_comp]
      have hsm : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) i).map (s • 𝟙 K) =
          s • 𝟙 ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) i).obj K) := by
        change HomologicalComplex.homologyMap (s • 𝟙 K) i = s • 𝟙 (K.homology i)
        rw [← cancel_epi (K.homologyπ i), HomologicalComplex.homologyπ_naturality, hcyc,
          Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      rw [hnat, hsm, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
    exact conj_smul_id_eq ((homologyFunctor _ i).mapIso eQ) (by rw [← hK_smul r, hQK, hK_smul])
  obtain ⟨⟨ι, _⟩, _⟩ := exists_mono_and_epi_affinePointSkyscraper x hHa₀ (hActH a₀)
  obtain ⟨_, ⟨π, _⟩⟩ := exists_mono_and_epi_affinePointSkyscraper x hHb₀ (hActH b₀)
  have hSky0 : ¬ IsZero (affinePointSkyscraper x) := fun hz ↦
    (isPointLike_affinePointSkyscraperComplex x).not_isZero
      ((singleFunctor (ModuleCat.{u} R) 0).map_isZero hz)
  obtain ⟨_, ⟨eIso⟩⟩ := eq_and_nonempty_iso_single_shift_of_isPointLike hab hE hSky0 π ι
  exact ⟨-a₀, ⟨eIso⟩, fun m ⟨em⟩ ↦
    (point_and_shift_eq_of_affinePointSkyscraperComplex_shift_iso (em.symm ≪≫ eIso)).2⟩
end AffineFieldClassification
private theorem ker_aeval_zero (k : Type u) [Field k] :
    RingHom.ker (Polynomial.aeval (0 : k) : Polynomial k →ₐ[k] k) = Ideal.span {X} := by
  ext p; rw [RingHom.mem_ker, coe_aeval_eq_eval, Ideal.mem_span_singleton, ← IsRoot.def]
  simpa only [map_zero, sub_zero] using (dvd_iff_isRoot (a := (0 : k))).symm

/-- Non-exceptionality on `𝔸^1_k`: over `[Field k]`, `Hom(k_0⟦0⟧, k_0⟦1⟧) ≠ 0` in `D(Mod-k[X])`. -/
theorem exists_hom_ne_zero_affinePointSkyscraperComplex_polynomial_zero (k : Type u) [Field k]
    [HasDerivedCategory.{w} (ModuleCat.{u} (Polynomial k))] :
    ∃ f : affinePointSkyscraperComplex (Polynomial.aeval (0 : k)) ⟶
        (affinePointSkyscraperComplex (Polynomial.aeval (0 : k)))⟦(1 : ℤ)⟧, f ≠ 0 := by
  let x0 : Polynomial k →ₐ[k] k := Polynomial.aeval (0 : k); let I2 := Ideal.span {(X : k[X]) ^ 2}
  have hle : I2 ≤ RingHom.ker x0 :=
    ker_aeval_zero k ▸ Ideal.span_singleton_le_span_singleton.mpr ⟨X, sq X⟩
  let inc : (k[X] ⧸ RingHom.ker x0) →ₗ[k[X]] (k[X] ⧸ I2) := Submodule.liftQ (RingHom.ker x0)
    ((Submodule.mkQ I2).comp (LinearMap.mulLeft k[X] X)) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (ker_aeval_zero k ▸ hp)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.mulLeft_apply,
        ← mul_assoc, ← sq, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  let prj := Submodule.factor hle
  let f : affinePointSkyscraper x0 ⟶ ModuleCat.of _ (k[X] ⧸ I2) := ModuleCat.ofHom inc
  let g : ModuleCat.of _ (k[X] ⧸ I2) ⟶ affinePointSkyscraper x0 := ModuleCat.ofHom prj
  have hfg : f ≫ g = 0 := ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q; exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (ker_aeval_zero k ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right X p))
  let S : ShortComplex (ModuleCat.{u} (Polynomial k)) := ShortComplex.mk f g hfg
  have hinj : Function.Injective inc := fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub] at hab; rw [← sub_eq_zero]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (a - b); rw [← hp] at hab ⊢
    change Ideal.Quotient.mk I2 (X * p) = 0 at hab
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, sq] at hab
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (ker_aeval_zero k ▸ Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left X_ne_zero).mp hab))
  have hexact : LinearMap.range inc = LinearMap.ker prj := by
    ext q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ a, inc a = Ideal.Quotient.mk I2 p) ↔ Ideal.Quotient.mk (RingHom.ker x0) p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem := ker_aeval_zero k ▸ hle (Ideal.Quotient.eq.mp ha)
      exact ker_aeval_zero k ▸ Ideal.mem_span_singleton.mpr
        ((dvd_sub_right (dvd_mul_right X r)).mp (Ideal.mem_span_singleton.mp hmem))
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (ker_aeval_zero k ▸ hp)
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have hSE : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr hexact
      mono_f := (ModuleCat.mono_iff_injective f).mpr hinj
      epi_g := (ModuleCat.epi_iff_surjective g).mpr fun q ↦
        let ⟨p, hp⟩ := Ideal.Quotient.mk_surjective q; ⟨Ideal.Quotient.mk I2 p, hp⟩ }
  refine ⟨hSE.singleδ, fun h0 ↦ ?_⟩
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ hSE.singleTriangle hSE.singleTriangle_distinguished
    (𝟙 _) (by rw [Category.id_comp]; exact h0)
  obtain ⟨sec, rfl⟩ := (singleFunctor _ 0).map_surjective s
  have hid : sec ≫ g = 𝟙 _ := (singleFunctor _ 0).map_injective
    (by simpa [← Functor.map_comp] using hs.symm)
  let oneQ : k[X] ⧸ RingHom.ker x0 := Ideal.Quotient.mk _ 1
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (sec.hom oneQ)
  have hsec1 : prj (sec.hom oneQ) = oneQ :=
    congrArg (fun h : affinePointSkyscraper x0 ⟶ affinePointSkyscraper x0 ↦ h.hom oneQ) hid
  rw [← hq] at hsec1
  have hq1 := Ideal.mem_span_singleton.mp (ker_aeval_zero k ▸ Ideal.Quotient.eq.mp hsec1)
  have ht1 : (X : k[X]) • oneQ = 0 := by
    change Ideal.Quotient.mk (RingHom.ker x0) (X * 1) = 0; rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker_aeval_zero k ▸ Ideal.mem_span_singleton_self X)
  have hts : Ideal.Quotient.mk I2 (X * q) = 0 := (congrArg ((X : k[X]) • ·) hq).trans <|
    (sec.hom.map_smul X oneQ).symm.trans ((congrArg sec.hom ht1).trans sec.hom.map_zero)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, sq] at hts
  obtain ⟨r, hr⟩ := (dvd_sub_right ((mul_dvd_mul_iff_left X_ne_zero).mp hts)).mp hq1
  simpa using congrArg (Polynomial.eval 0) hr
end DerivedCategory
namespace AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomogeneousLocalization
universe w u
/-- Canonical `k`-linear structure on `X.Modules` for `X : Scheme.{u}` over `Spec (.of k)`. -/
noncomputable instance Scheme.Modules.instLinearOverField (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : CategoryTheory.Linear k X.Modules where
  homModule M N :=
    { smul c φ := M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c) ≫ φ
      one_smul φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X 1) ≫ φ = φ
        rw [map_one, Scheme.Modules.globalSectionsSmul_one, Category.id_comp]
      mul_smul a b φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X (a * b)) ≫ φ =
          M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X a) ≫
            M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X b) ≫ φ
        rw [map_mul, Scheme.Modules.globalSectionsSmul_mul, Category.assoc,
          Scheme.Modules.globalSectionsSmul_naturality_assoc]
      smul_zero _ := Limits.comp_zero, smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
      add_smul a b φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X (a + b)) ≫ φ =
          M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X a) ≫ φ +
            M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X b) ≫ φ
        rw [map_add, Scheme.Modules.globalSectionsSmul_add, Preadditive.add_comp]
      zero_smul φ := by
        change M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X 0) ≫ φ = 0
        rw [map_zero, Scheme.Modules.globalSectionsSmul_zero, Limits.zero_comp] }
  smul_comp _ _ _ _ f g := Category.assoc _ f g
  comp_smul _ _ _ f c g := by
    change f ≫ Scheme.Modules.globalSectionsSmul _ _ ≫ g =
      Scheme.Modules.globalSectionsSmul _ (Scheme.Modules.baseRingToGlobalSections k X c) ≫ f ≫ g
    rw [Scheme.Modules.globalSectionsSmul_naturality_assoc]
section Skyscraper
variable {k : Type u}
private lemma Scheme.Modules.smul_hom_eq [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M N : X.Modules} (c : k) (φ : M ⟶ N) :
    c • φ = M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c) ≫ φ := rfl

/-- The skyscraper `𝒪_X`-module `x_* 𝒪_{Spec k}` at `x : Spec (.of k) ⟶ X`. -/
noncomputable def pointSkyscraperSheaf [CommRing k] {X : Scheme.{u}} (x : Spec (.of k) ⟶ X) :
    X.Modules := (Scheme.Modules.pushforward x).obj (SheafOfModules.unit _)

/-- Definitional equality expanding `pointSkyscraperSheaf x`. -/
theorem pointSkyscraperSheaf_def [CommRing k] {X : Scheme.{u}} (x : Spec (.of k) ⟶ X) :
    pointSkyscraperSheaf x = (Scheme.Modules.pushforward x).obj (SheafOfModules.unit _) := rfl

/-- Degree-`0` derived skyscraper complex `(pointSkyscraperSheaf x)⟦0⟧` in `D(𝒪_X)`. -/
noncomputable def pointSkyscraperComplex [CommRing k] {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] (x : Spec (.of k) ⟶ X) : DerivedCategory X.Modules :=
  (DerivedCategory.singleFunctor X.Modules 0).obj (pointSkyscraperSheaf x)

/-- Definitional equality expanding `pointSkyscraperComplex x`. -/
theorem pointSkyscraperComplex_def [CommRing k] {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (x : Spec (.of k) ⟶ X) : pointSkyscraperComplex x =
      (DerivedCategory.singleFunctor X.Modules 0).obj (pointSkyscraperSheaf x) := rfl

private noncomputable def toSkyTop [CommRing k] {X : Scheme.{u}} (x : Spec (.of k) ⟶ X) :
    Γ(Spec (.of k), ⊤) → Γ(pointSkyscraperSheaf x, ⊤) := id

private noncomputable def ofSkyTop [CommRing k] {X : Scheme.{u}} (x : Spec (.of k) ⟶ X) :
    Γ(pointSkyscraperSheaf x, ⊤) → Γ(Spec (.of k), ⊤) := id

private theorem skyscraper_smul_top_one [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (x : Spec (.of k) ⟶ X) (hx : x ≫ (X ↘ Spec (.of k)) = 𝟙 _) (c : k) :
    ofSkyTop x ((c • 𝟙 (pointSkyscraperSheaf x)).app ⊤ (toSkyTop x 1)) =
      (Scheme.ΓSpecIso (.of k)).inv c := by
  rw [Scheme.Modules.smul_hom_eq, Category.comp_id, Scheme.Modules.globalSectionsSmul_app]
  change X.presheaf.map (⊤ : X.Opens).leTop.op (Scheme.Modules.baseRingToGlobalSections k X c) •
      (toSkyTop x 1) = (Scheme.ΓSpecIso (.of k)).inv c
  rw [Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id]
  change x.appTop (Scheme.Modules.baseRingToGlobalSections k X c) * (1 : Γ(Spec (.of k), ⊤)) = _
  rw [mul_one, Scheme.Modules.baseRingToGlobalSections_apply]
  change ((X ↘ Spec (.of k)).appTop ≫ x.appTop) ((Scheme.ΓSpecIso (.of k)).inv c) = _
  rw [← Scheme.Hom.comp_appTop, hx, Scheme.Hom.id_appTop]; rfl
end Skyscraper
private theorem bijective_toSpanSingleton_id_pointSkyscraperSheaf (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (x : Spec (.of k) ⟶ X)
    (hx : x ≫ (X ↘ Spec (.of k)) = 𝟙 _) : Function.Bijective
      (LinearMap.toSpanSingleton k (pointSkyscraperSheaf x ⟶ pointSkyscraperSheaf x)
        (𝟙 (pointSkyscraperSheaf x))) := by
  refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
  · simpa [LinearMap.toSpanSingleton_apply, skyscraper_smul_top_one x hx] using congrArg
      (fun ψ : pointSkyscraperSheaf x ⟶ pointSkyscraperSheaf x ↦
        (Scheme.ΓSpecIso (.of k)).hom (ofSkyTop x (ψ.app ⊤ (toSkyTop x 1)))) hab
  · let val1 : Γ(Spec (.of k), ⊤) := ofSkyTop x (φ.app ⊤ (toSkyTop x 1))
    let c : k := (Scheme.ΓSpecIso (.of k)).hom val1; refine ⟨c, ?_⟩
    let unitK : (Spec (.of k)).Modules := SheafOfModules.unit (Spec (.of k)).ringCatSheaf
    have htop : (c • 𝟙 (pointSkyscraperSheaf x)).app ⊤ = φ.app ⊤ := by
      ext s; let a : k := (Scheme.ΓSpecIso (.of k)).hom (ofSkyTop x s)
      have hact : Scheme.Modules.baseRingToGlobalSections k X a • toSkyTop x 1 = s := by
        change x.appTop (Scheme.Modules.baseRingToGlobalSections k X a) * (1 : Γ(Spec (.of k), ⊤)) =
          ofSkyTop x s; rw [mul_one, Scheme.Modules.baseRingToGlobalSections_apply]
        change ((X ↘ Spec (.of k)).appTop ≫ x.appTop) ((Scheme.ΓSpecIso (.of k)).inv a) = _
        rw [← Scheme.Hom.comp_appTop, hx, Scheme.Hom.id_appTop]; simp [a]
      rw [← hact, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
      change x.appTop (Scheme.Modules.baseRingToGlobalSections k X a) *
          ofSkyTop x ((c • 𝟙 (pointSkyscraperSheaf x)).app ⊤ (toSkyTop x 1)) =
        x.appTop (Scheme.Modules.baseRingToGlobalSections k X a) * val1
      rw [skyscraper_smul_top_one x hx c]; simp [c]
    have : Subsingleton (Spec (.of k)) := ⟨fun p q ↦ PrimeSpectrum.ext
      (((Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top).trans
        ((Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top).symm)⟩
    ext U s; by_cases hne : ((x ⁻¹ᵁ U : (Spec (.of k)).Opens) : Set (Spec (.of k))).Nonempty
    · obtain ⟨q, hq⟩ := hne; have htopU : x ⁻¹ᵁ U = ⊤ :=
        Opens.ext (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y q ▸ hq)
      let j : (x ⁻¹ᵁ U : (Spec (.of k)).Opens) ⟶ (x ⁻¹ᵁ ⊤) :=
        (Opens.map x.base).map (homOfLE (le_top : U ≤ ⊤))
      have : IsIso j := ⟨⟨homOfLE (by change x ⁻¹ᵁ ⊤ ≤ x ⁻¹ᵁ U; rw [htopU]; exact le_top),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      have : IsIso ((pointSkyscraperSheaf x).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) :=
        inferInstanceAs (IsIso (unitK.presheaf.map j.op))
      refine ConcreteCategory.congr_hom ((cancel_epi
        ((pointSkyscraperSheaf x).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)).mp ?_) s
      refine ((c • 𝟙 (pointSkyscraperSheaf x)).mapPresheaf.naturality
        (homOfLE (le_top : U ≤ ⊤)).op).trans ((?_ : _ = φ.mapPresheaf.app (op ⊤) ≫ _).trans
        (φ.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op).symm)
      change (c • 𝟙 (pointSkyscraperSheaf x)).app ⊤ ≫ _ = φ.app ⊤ ≫ _; rw [htop]
    · have hbot : x ⁻¹ᵁ U = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hne ⟨y, hy⟩)
      exact (by rw [hbot]; exact Module.subsingleton Γ(Spec (.of k), ⊥) Γ(unitK, ⊥) :
        Subsingleton Γ(unitK, x ⁻¹ᵁ U)).elim _ _

/-- Shifted skyscraper `(pointSkyscraperComplex x)⟦m⟧` at a `k`-rational point `x` is point-like. -/
theorem isPointLike_pointSkyscraperComplex_shift (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [HasDerivedCategory.{w} X.Modules] (x : Spec (.of k) ⟶ X)
    (hx : x ≫ (X ↘ Spec (.of k)) = 𝟙 _) (m : ℤ) : IsPointLike k ((pointSkyscraperComplex x)⟦m⟧) :=
  DerivedCategory.isPointLike_singleFunctor_zero_shift
    (bijective_toSpanSingleton_id_pointSkyscraperSheaf k x hx) m

/-- The `k`-rational origin section `[1 : 0 : ... : 0] : Spec (.of k) ⟶ ℙ^n_k`. -/
noncomputable def symProjOriginSection (k : Type u) [CommRing k] (n : ℕ) :
    Spec (.of k) ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k)) :=
  let x₀ := SymmetricAlgebra.ι k (Fin (n + 1) → k) (Pi.single 0 1)
  Spec.map (CommRingCat.ofHom (Away.lift _ (SymmetricAlgebra.lift
    ((Pi.basisFun k (Fin (n + 1))).constr k fun j ↦ if j = 0 then (1 : k) else 0)).toRingHom
    (by change IsUnit (SymmetricAlgebra.lift _ x₀); simp [x₀]))) ≫
  Proj.awayι _ x₀ (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ _) one_pos

/-- `symProjOriginSection k n` is a section of `ℙ^n_k ⟶ Spec (.of k)`. -/
@[simp, grind =] theorem symProjOriginSection_over (k : Type u) [CommRing k] (n : ℕ) :
    symProjOriginSection k n ≫
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k)) ↘ Spec (.of k)) =
    𝟙 (Spec (.of k)) := by
  rw [symProjOriginSection, Category.assoc, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
    TauCeti.SymmetricAlgebra.awayι_projToSpec, ← Spec.map_comp, ← Spec.map_id (.of k)]
  congr 1; ext c; exact (Away.lift_algebraMap _ _ _).trans (AlgHom.commutes _ c)

/-- Concrete `ℙ^n_k` instantiation: shifted skyscrapers at `[1 : 0 : ... : 0]` are point-like. -/
theorem isPointLike_pointSkyscraperComplex_projectiveSpace (k : Type u) [Field k] (n : ℕ)
    [HasDerivedCategory.{w}
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 1) → k))).Modules] (m : ℤ) :
    IsPointLike k ((pointSkyscraperComplex (symProjOriginSection k n))⟦m⟧) :=
  isPointLike_pointSkyscraperComplex_shift k _ (symProjOriginSection_over k n) m

/-- Concrete `ℙ^1_k` instantiation: shifted skyscrapers at `[0 : 1]` are point-like over `k`. -/
theorem isPointLike_pointSkyscraperComplex_projectiveLine_infinity (k : Type u) [Field k]
    [HasDerivedCategory.{w} (TauCeti.AlgebraicGeometry.projectiveLine k).Modules] (m : ℤ) :
    IsPointLike k
      ((pointSkyscraperComplex (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection k))⟦m⟧) :=
  isPointLike_pointSkyscraperComplex_shift k _
    (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_over k) m

/-- Canonical `Algebra ↑(.of k) ↑(.of (Polynomial k))` instance. -/
noncomputable scoped instance instAlgebraCommRingCatOfPolynomial (k : Type u) [CommRing k] :
    Algebra (CommRingCat.of k) (CommRingCat.of (Polynomial k)) := inferInstanceAs (Algebra k _)

/-- The `k`-rational point `x_a : Spec (.of k) ⟶ Spec (.of (Polynomial k))` at `a : k`. -/
noncomputable def specPolynomialPointSection (k : Type u) [CommRing k] (a : k) :
    Spec (.of k) ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- `specPolynomialPointSection k a` is a section of `Spec (.of (Polynomial k)) ⟶ Spec (.of k)`. -/
@[simp, grind =] theorem specPolynomialPointSection_over (k : Type u) [CommRing k] (a : k) :
    specPolynomialPointSection k a ≫ (Spec (.of (Polynomial k)) ↘ Spec (.of k)) =
      𝟙 (Spec (.of k)) := by
  rw [specPolynomialPointSection, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Spec.map_id]; congr 2; ext c; change Polynomial.eval a (Polynomial.C c) = c; simp

/-- Concrete `𝔸^1_k` instantiation: shifted skyscrapers at `x_a` are point-like over `k`. -/
theorem isPointLike_pointSkyscraperComplex_specPolynomial (k : Type u) [Field k] (a : k)
    [HasDerivedCategory.{w} (Spec (.of (Polynomial k))).Modules] (m : ℤ) :
    IsPointLike k ((pointSkyscraperComplex (specPolynomialPointSection k a))⟦m⟧) :=
  isPointLike_pointSkyscraperComplex_shift k _ (specPolynomialPointSection_over k a) m

/-- On `𝔸^1_k = Spec (.of (Polynomial k))` over `[Field k]`, `𝒪_{𝔸^1_k}⟦0⟧` is NOT point-like. -/
theorem not_isPointLike_structureComplex_specPolynomial (k : Type u) [Field k]
    [HasDerivedCategory.{w} (Spec (.of (Polynomial k))).Modules] :
    ¬ IsPointLike k ((DerivedCategory.singleFunctor (Spec (.of (Polynomial k))).Modules 0).obj
      (SheafOfModules.unit (Spec (.of (Polynomial k))).ringCatSheaf)) := by
  let X := Spec (.of (Polynomial k)); let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  intro hPL; have hBij := ((DerivedCategory.singleFunctor X.Modules 0
    ).bijective_toSpanSingleton_id_obj_iff k O).mp hPL.1
  let polyX : Γ(X, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X
  obtain ⟨c, hc⟩ := hBij.surjective (Scheme.Modules.globalSectionsSmul O polyX)
  have h1 := congrArg (fun ψ : O ⟶ O ↦ ψ.app ⊤ (1 : Γ(X, ⊤))) hc
  rw [LinearMap.toSpanSingleton_apply, Scheme.Modules.smul_hom_eq, Category.comp_id,
    Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.globalSectionsSmul_app] at h1
  change X.presheaf.map (⊤ : X.Opens).leTop.op (Scheme.Modules.baseRingToGlobalSections k X c) *
      (1 : Γ(X, ⊤)) = X.presheaf.map (⊤ : X.Opens).leTop.op polyX * (1 : Γ(X, ⊤)) at h1
  rw [Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id] at h1
  change Scheme.Modules.baseRingToGlobalSections k X c * 1 = polyX * 1 at h1
  rw [mul_one, mul_one, Scheme.Modules.baseRingToGlobalSections_apply, specOverSpec_over] at h1
  have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (R := .of k) (S := .of _)
    (CommRingCat.ofHom (algebraMap (CommRingCat.of k) (CommRingCat.of (Polynomial k)))))
    ((Scheme.ΓSpecIso (.of k)).inv c)
  simpa using congrArg (fun p : Polynomial k ↦ p.coeff 1) (show Polynomial.C c = Polynomial.X by
    simpa [polyX, Polynomial.algebraMap_eq] using
      hnat.symm.trans (congrArg (Scheme.ΓSpecIso (.of (Polynomial k))).hom h1))
end AlgebraicGeometry
namespace CategoryTheory.Triangulated.TStructure
open Limits
universe w
/-- Non-vacuity witness on a nontrivial connected space (`Bool` with indiscrete topology `⊤`). -/
theorem derived_rat_const_shift_witness [HasDerivedCategory.{w} (ModuleCat.{0} ℚ)] :
    ∃ τ : TopologicalSpace Bool, Nontrivial Bool ∧ @ConnectedSpace Bool τ ∧
      ∃ (F A : Bool → DerivedCategory (ModuleCat.{0} ℚ)) (d : Bool → ℤ),
        (∀ x, DerivedCategory.TStructure.t.IsGE (F x) (-1) ∧
          DerivedCategory.TStructure.t.IsLE (F x) (-1)) ∧
        (∀ i, @IsClosed _ τ {x | i ∈ DerivedCategory.TStructure.t.cohomologySupport (F x)}) ∧
        (∀ x, DerivedCategory.TStructure.t.heart (A x)) ∧ (∀ x, ¬ IsZero (A x)) ∧
        (∀ x, Nonempty (F x ≅ (A x)⟦d x⟧)) ∧ ∀ x y, d x = d y := by
  let τ : TopologicalSpace Bool := ⊤; let t := DerivedCategory.TStructure.t (C := ModuleCat.{0} ℚ)
  let A₀ : DerivedCategory (ModuleCat.{0} ℚ) := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ)
    0).obj (ModuleCat.affinePointSkyscraper (AlgHom.id ℚ ℚ))
  have hHeart : t.heart A₀ := (t.mem_heart_iff A₀).mpr ⟨inferInstance, inferInstance⟩
  have h0 : ¬ IsZero A₀ :=
    (DerivedCategory.isPointLike_affinePointSkyscraperComplex (AlgHom.id ℚ ℚ)).not_isZero
  let F : Bool → DerivedCategory (ModuleCat.{0} ℚ) := fun _ ↦ A₀⟦(1 : ℤ)⟧
  exact ⟨τ, inferInstance, @connectedSpace_iff_clopen Bool τ |>.mpr
      ⟨inferInstance, fun _ hs ↦ (_root_.TopologicalSpace.isOpen_top_iff _).mp hs.2⟩,
    F, fun _ ↦ A₀, fun _ ↦ 1, fun _ ↦ ⟨t.isGE_shift A₀ 0 1 (-1) (by lia),
      t.isLE_shift A₀ 0 1 (-1) (by lia)⟩, fun i ↦ by
      rw [← @isOpen_compl_iff Bool _ τ, _root_.TopologicalSpace.isOpen_top_iff]
      by_cases hi : i = -1
      · left; ext x; simp [F, t, hi, t.cohomologySupport_shift_of_heart hHeart h0 1]
      · right; ext x; simp [F, t, hi, t.cohomologySupport_shift_of_heart hHeart h0 1],
    fun _ ↦ hHeart, fun _ ↦ h0, fun _ ↦ ⟨Iso.refl _⟩, fun _ _ ↦ rfl⟩
end CategoryTheory.Triangulated.TStructure
