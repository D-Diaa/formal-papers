module

public import PaperLib.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Factorization
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Pullback
import TauCeti.AlgebraicGeometry.RelativeProj.Affine

/-!
# Symmetric-Algebra Base Change and Arithmetic Projective-Line Witnesses

For an arbitrary scheme morphism `f : Y ⟶ X` and a quasi-coherent `𝒪_X`-module `F`, this module
establishes the graded symmetric-algebra base-change isomorphism
`f^* (Sym_{𝒪_X} F) ≅ Sym_{𝒪_Y}(f^* F)` and the resulting Cartesian square for relative projective
bundles `Proj_Y(Sym_{𝒪_Y}(f^* F)) ≅ Proj_X(Sym_{𝒪_X} F) ×_X Y`. Specializing to the rank-two
free sheaf `𝒪 ⊕ 𝒪` over `Spec ℚ ⟶ Spec ℤ` yields a non-vacuous arithmetic base-change witness
identifying `ℙ¹_ℚ` with `ℙ¹_ℤ ×_{Spec ℤ} Spec ℚ`, with both total spaces nonempty and non-affine.

## Main declarations

* `pullbackGradedSymmetricAlgebraIso`, `relativeProjGradedSymmetricAlgebraFst`,
  `relativeProjGradedSymmetricAlgebraFst_def`, `relativeProjGradedSymmetricAlgebraFst_toBase`,
  `isPullback_relativeProj_gradedSymmetricAlgebra`: base change of the graded symmetric algebra
  and its relative projective spectrum.
* `rankTwoFree`, `rankTwoFree_def`, `pullbackRankTwoFreeIso`, `relativeProjRankTwoFreeFst`,
  `relativeProjRankTwoFreeFst_def`, `relativeProjRankTwoFreeFst_toBase`,
  `isPullback_relativeProj_rankTwoFree`: rank-two free bundle and base change of its relative
  projective spectrum.
* `relativeProjRankTwoFreeSpecIso`, `nonempty_relativeProj_rankTwoFree_spec`,
  `not_isAffine_relativeProj_rankTwoFree_spec_field`,
  `not_isAffine_relativeProj_rankTwoFree_specInt`,
  `relativeProj_rankTwoFree_specInt_specRat_witness`: identification with `projectiveLine R`,
  non-emptiness, non-affineness, and arithmetic base-change witness over `Spec ℚ ⟶ Spec ℤ`.
-/

public section

open CategoryTheory Limits MonoidalCategory DirectSum Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

section ArithmeticWitness

private lemma inv_mul_abstract {C : Type*} [Category C] [MonoidalCategory C]
    {a₁ a₂ a₃ b₁ b₂ b₃ : C} (e₁ : a₁ ≅ b₁) (e₂ : a₂ ≅ b₂) (e₃ : a₃ ≅ b₃)
    {m : a₁ ⊗ a₂ ⟶ a₃} {n : b₁ ⊗ b₂ ⟶ b₃}
    (h : (e₁.hom ⊗ₘ e₂.hom) ≫ n = m ≫ e₃.hom) :
    (e₁.inv ⊗ₘ e₂.inv) ≫ m = n ≫ e₃.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, ← Category.assoc, tensorHom_comp_tensorHom,
    e₁.inv_hom_id, e₂.inv_hom_id, id_tensorHom_id, Category.id_comp]

private lemma isIso_component_of_retract {C : Type*} [Category C]
    {a b tA tB : C} (φ : a ⟶ b) (f : tA ⟶ tB) [IsIso f]
    {iA : a ⟶ tA} {pA : tA ⟶ a} {iB : b ⟶ tB} {pB : tB ⟶ b}
    (hretA : iA ≫ pA = 𝟙 a) (hretB : iB ≫ pB = 𝟙 b)
    (hcomm1 : iA ≫ f = φ ≫ iB) (hcomm2 : f ≫ pB = pA ≫ φ) : IsIso φ :=
  ⟨⟨iB ≫ inv f ≫ pA,
    by rw [← Category.assoc, ← hcomm1, Category.assoc, IsIso.hom_inv_id_assoc, hretA],
    by rw [Category.assoc, Category.assoc, ← hcomm2, IsIso.inv_hom_id_assoc, hretB]⟩⟩

private def directSumProj {Z : Scheme.{u}} (B : GradedQuasicoherentAlgebra Z) (n : ℕ) :
    (toQuasicoherentAlgebra.obj B).obj.X ⟶ B.obj.X n :=
  Cofan.IsColimit.desc (isColimitιTotal B) fun m ↦
    if h : m = n then eqToHom (congrArg B.obj.X h) else 0

private lemma ιTotal_directSumProj_self {Z : Scheme.{u}} (B : GradedQuasicoherentAlgebra Z)
    (n : ℕ) : ιTotal B n ≫ directSumProj B n = 𝟙 (B.obj.X n) :=
  (Cofan.IsColimit.fac (isColimitιTotal B) _ n).trans (by simp)

private lemma ιTotal_directSumProj_of_ne {Z : Scheme.{u}} (B : GradedQuasicoherentAlgebra Z)
    {m n : ℕ} (h : m ≠ n) : ιTotal B m ≫ directSumProj B n = 0 :=
  (Cofan.IsColimit.fac (isColimitιTotal B) _ m).trans (by simp [h])

private def isoOfIsIsoToQuasicoherentAlgebraMap {Z : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra Z} (φ : A ⟶ B)
    [IsIso (toQuasicoherentAlgebra.map φ)] : A ≅ B := by
  have hnat (n : ℕ) : (toQuasicoherentAlgebra.map φ).hom.hom.hom ≫ directSumProj B n =
      directSumProj A n ≫ φ.hom.hom.hom n := by
    refine toQuasicoherentAlgebra_hom_ext fun m ↦ ?_
    have hL := ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ directSumProj B n) (ιTotal_toQuasicoherentAlgebra_map φ m))).trans
      (Category.assoc _ _ _)
    by_cases hmn : m = n
    · subst hmn
      exact (hL.trans ((congrArg (_ ≫ ·) (ιTotal_directSumProj_self B m)).trans
        (Category.comp_id _))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ.hom.hom.hom m) (ιTotal_directSumProj_self A m)).trans
          (Category.id_comp _))).symm
    · exact (hL.trans ((congrArg (_ ≫ ·) (ιTotal_directSumProj_of_ne B hmn)).trans
        comp_zero)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ.hom.hom.hom n)
          (ιTotal_directSumProj_of_ne A hmn)).trans zero_comp)).symm
  have hdeg (n : ℕ) : IsIso (φ.hom.hom.hom n) := by
    have : IsIso (toQuasicoherentAlgebra.map φ).hom.hom.hom := inferInstance
    exact isIso_component_of_retract (φ.hom.hom.hom n) (toQuasicoherentAlgebra.map φ).hom.hom.hom
      (ιTotal_directSumProj_self A n) (ιTotal_directSumProj_self B n)
      (ιTotal_toQuasicoherentAlgebra_map φ n) (hnat n)
  let e (n : ℕ) : A.obj.X n ≅ B.obj.X n := @asIso _ _ _ _ (φ.hom.hom.hom n) (hdeg n)
  have hone : B.obj.toMon.one ≫ (e 0).inv = A.obj.toMon.one :=
    (congrArg (· ≫ (e 0).inv) (Mon.one_map φ.hom.hom).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (e 0).hom_inv_id).trans (Category.comp_id _)))
  exact
    { hom := φ
      inv := homMk (fun n ↦ (e n).inv) hone
        (fun i j ↦ inv_mul_abstract (e i) (e j) (e (i + j)) (Mon.map_mul φ.hom.hom i j))
      hom_inv_id := hom_ext _ _ fun n ↦ by
        simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom,
          GradedObject.categoryOfGradedObjects_comp]
        exact (congrArg (_ ≫ ·) (congrFun (homMk_hom_hom_hom ..) n)).trans (e n).hom_inv_id
      inv_hom_id := hom_ext _ _ fun n ↦ by
        simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom,
          GradedObject.categoryOfGradedObjects_comp]
        exact (congrArg (· ≫ _) (congrFun (homMk_hom_hom_hom ..) n)).trans (e n).inv_hom_id }

private def symPullbackComparisonInv (F : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F) ⟶
      (pullback f).obj ((gradedSymmetricAlgebra X).obj F) := gradedSymmetricAlgebraLift
    ((QuasicoherentSheaf.pullback f).map ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F) ≫
      (pullbackDegreeIso f 1).inv.app ((gradedSymmetricAlgebra X).obj F))

private lemma eqToHom_chain_lhs {C : Type*} [Category C] {a b c d e p q r s t : C}
    (h1 : b = c) (h2 : d = e) (h3 : a = p) (h4 : q = r) (h5 : r = s) (h6 : s = e)
    (u : a ⟶ b) (v : c ⟶ d) (w : p ⟶ q) (ι : d ⟶ t)
    (heq : u ≫ eqToHom h1 ≫ v ≫ eqToHom h2 =
      eqToHom h3 ≫ w ≫ eqToHom h4 ≫ eqToHom (h5.trans h6)) :
    u ≫ eqToHom h1 ≫ v ≫ ι =
      eqToHom h3 ≫ w ≫ eqToHom ((h4.trans h5).trans (h6.trans h2.symm)) ≫ ι := by
  subst h1 h2 h3 h4 h5 h6; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at heq ⊢
  rw [← Category.assoc, heq]

private lemma eqToHom_chain_rhs {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {a b c d : C} {pa pc t : D} (hpa : pa = P.obj a) (hbc : b = c) (hpc : P.obj c = pc)
    (u : a ⟶ b) (ι : c ⟶ d) (s : P.obj d ⟶ t) (i : pc ⟶ t)
    (hs : P.map ι ≫ s = eqToHom hpc ≫ i) :
    eqToHom hpa ≫ P.map (u ≫ eqToHom hbc ≫ ι) ≫ s =
      eqToHom hpa ≫ P.map u ≫ eqToHom ((congrArg P.obj hbc).trans hpc) ≫ i := by
  subst hpa hbc hpc
  simp only [Functor.map_comp, eqToHom_refl, Category.id_comp, Category.assoc] at hs ⊢
  rw [hs]

private lemma toQuasicoherentAlgebra_map_symPullbackComparisonInv_lhs (F : QuasicoherentSheaf X) :
    symmetricAlgebraι ((QuasicoherentSheaf.pullback f).obj F) ≫
      (toQuasicoherentAlgebra.map (symPullbackComparisonInv f F)).hom.hom.hom =
    eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
      (Scheme.Modules.pullback f).map ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom ≫
      eqToHom ((congrArg (Scheme.Modules.pullback f).obj
          (degree_obj_obj ((gradedSymmetricAlgebra X).obj F) 1)).trans
        (pullback_obj_obj_X f ((gradedSymmetricAlgebra X).obj F) 1).symm) ≫
      ιTotal ((pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1 := by
  let φ := symPullbackComparisonInv f F
  let G := (QuasicoherentSheaf.pullback f).obj F
  let S := (gradedSymmetricAlgebra X).obj F
  let e₁ := (gradedSymmetricAlgebraDegreeOneIso X).inv.app F
  have hdeg1 : ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app G).hom ≫
      eqToHom (degree_obj_obj ((gradedSymmetricAlgebra Y).obj G) 1) ≫ φ.hom.hom.hom 1 ≫
        eqToHom (degree_obj_obj ((pullback f).obj S) 1).symm =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
        (Scheme.Modules.pullback f).map e₁.hom ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f _).symm ≫
        eqToHom (((QuasicoherentSheaf.pullback_obj_obj f _).trans
          (congrArg (Scheme.Modules.pullback f).obj (degree_obj_obj S 1))).trans
            ((degree_obj_obj ((pullback f).obj S) 1).trans (pullback_obj_obj_X f S 1)).symm) :=
    (congrArg (((gradedSymmetricAlgebraDegreeOneIso Y).inv.app G).hom ≫ ·)
      (degree_map_hom φ 1).symm).trans <|
    (congrArg (fun k : G ⟶ degreeOne.obj _ ↦ k.hom)
      (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift _)).trans <|
    (congrArg (· ≫ ((pullbackDegreeIso f 1).inv.app S).hom)
      (QuasicoherentSheaf.pullback_map_hom f e₁)).trans <|
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (pullbackDegreeIso_inv_app_hom f 1 S)))))
  have hL0 : symmetricAlgebraι G ≫ (toQuasicoherentAlgebra.map φ).hom.hom.hom =
      ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app G).hom ≫
        eqToHom (degree_obj_obj ((gradedSymmetricAlgebra Y).obj G) 1) ≫ φ.hom.hom.hom 1 ≫
          ιTotal ((pullback f).obj S) 1 :=
    (congrArg (· ≫ _) (symmetricAlgebraι_def G)).trans <| (Category.assoc _ _ _).trans <|
      congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (ιTotal_toQuasicoherentAlgebra_map φ 1)))
  exact hL0.trans (eqToHom_chain_lhs _ _ _ _
    ((QuasicoherentSheaf.pullback_obj_obj f _).trans
      (congrArg (Scheme.Modules.pullback f).obj (degree_obj_obj S 1)))
    ((degree_obj_obj ((pullback f).obj S) 1).trans (pullback_obj_obj_X f S 1)).symm
    _ _ _ _ hdeg1)

private lemma toQuasicoherentAlgebra_map_symPullbackComparisonInv_rhs (F : QuasicoherentSheaf X) :
    symmetricAlgebraι ((QuasicoherentSheaf.pullback f).obj F) ≫
      ((pullbackSymmetricAlgebraIso f F).inv ≫
        (pullbackToQuasicoherentAlgebraIso f).hom.app
          ((gradedSymmetricAlgebra X).obj F)).hom.hom.hom =
    eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
      (Scheme.Modules.pullback f).map ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom ≫
      eqToHom ((congrArg (Scheme.Modules.pullback f).obj
          (degree_obj_obj ((gradedSymmetricAlgebra X).obj F) 1)).trans
        (pullback_obj_obj_X f ((gradedSymmetricAlgebra X).obj F) 1).symm) ≫
      ιTotal ((pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1 := by
  let S := (gradedSymmetricAlgebra X).obj F
  refine ((Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv f F)).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
  rw [symmetricAlgebraι_def]
  exact eqToHom_chain_rhs (Scheme.Modules.pullback f) (QuasicoherentSheaf.pullback_obj_obj f F)
    (degree_obj_obj S 1) (pullback_obj_obj_X f S 1).symm
    ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom (ιTotal S 1) _ _
    (pullback_map_ιTotal_pullbackToQuasicoherentAlgebraIso_hom_app f S 1)

/-- **Base change of the graded symmetric algebra**:
`f^* (Sym_{𝒪_X} F) ≅ Sym_{𝒪_Y}(f^* F)`. -/
def pullbackGradedSymmetricAlgebraIso (F : QuasicoherentSheaf X) :
    (pullback f).obj ((gradedSymmetricAlgebra X).obj F) ≅
      (gradedSymmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F) := by
  have heq : toQuasicoherentAlgebra.map (symPullbackComparisonInv f F) =
      (pullbackSymmetricAlgebraIso f F).inv ≫
        (pullbackToQuasicoherentAlgebraIso f).hom.app ((gradedSymmetricAlgebra X).obj F) :=
    ObjectProperty.hom_ext _ (symmetricAlgebra_hom_ext
      ((toQuasicoherentAlgebra_map_symPullbackComparisonInv_lhs f F).trans
        (toQuasicoherentAlgebra_map_symPullbackComparisonInv_rhs f F).symm))
  have : IsIso (toQuasicoherentAlgebra.map (symPullbackComparisonInv f F)) := by
    rw [heq]; infer_instance
  exact (isoOfIsIsoToQuasicoherentAlgebraMap (symPullbackComparisonInv f F)).symm

/-- Canonical projection `Proj_Y(Sym_{𝒪_Y}(f^* F)) ⟶ Proj_X(Sym_{𝒪_X} F)` induced by
`pullbackGradedSymmetricAlgebraIso`. -/
def relativeProjGradedSymmetricAlgebraFst (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProj ⟶
      ((gradedSymmetricAlgebra X).obj F).obj.relativeProj :=
  (relativeProjIsoOfIso (pullbackGradedSymmetricAlgebraIso f F)).hom ≫
    relativeProjPullbackFst f ((gradedSymmetricAlgebra X).obj F)

/-- Definitional expansion of `relativeProjGradedSymmetricAlgebraFst`. -/
lemma relativeProjGradedSymmetricAlgebraFst_def (F : QuasicoherentSheaf X) :
    relativeProjGradedSymmetricAlgebraFst f F =
      (relativeProjIsoOfIso (pullbackGradedSymmetricAlgebraIso f F)).hom ≫
        relativeProjPullbackFst f ((gradedSymmetricAlgebra X).obj F) := by rfl

/-- Base change of the relative projective spectrum of a graded symmetric algebra yields a
Cartesian square `Proj_Y(Sym_{𝒪_Y}(f^* F)) ≅ Proj_X(Sym_{𝒪_X} F) ×_X Y`. -/
theorem isPullback_relativeProj_gradedSymmetricAlgebra (F : QuasicoherentSheaf X) :
    IsPullback (relativeProjGradedSymmetricAlgebraFst f F)
      ((gradedSymmetricAlgebra Y).obj
        ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProjToBase
      ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase f :=
  (isPullback_relativeProjPullbackFst f ((gradedSymmetricAlgebra X).obj F)).of_iso
    (relativeProjIsoOfIso (pullbackGradedSymmetricAlgebraIso f F)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [relativeProjGradedSymmetricAlgebraFst_def]) (by simp) (by simp) (by simp)

/-- `relativeProjGradedSymmetricAlgebraFst` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjGradedSymmetricAlgebraFst_toBase (F : QuasicoherentSheaf X) :
    relativeProjGradedSymmetricAlgebraFst f F ≫
        ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase =
      ((gradedSymmetricAlgebra Y).obj
        ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProjToBase ≫ f :=
  (isPullback_relativeProj_gradedSymmetricAlgebra f F).w

/-- The free rank-two quasi-coherent sheaf `𝒪_Z ⊕ 𝒪_Z` on a scheme `Z`. -/
def rankTwoFree (Z : Scheme.{u}) : QuasicoherentSheaf Z :=
  𝟙_ (QuasicoherentSheaf Z) ⊞ 𝟙_ (QuasicoherentSheaf Z)

/-- Definitional unfolding of `rankTwoFree`. -/
lemma rankTwoFree_def (Z : Scheme.{u}) :
    rankTwoFree Z = (𝟙_ (QuasicoherentSheaf Z) ⊞ 𝟙_ (QuasicoherentSheaf Z)) := (rfl)

private lemma functor_map_zero_of_eqToHom {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Additive] {a b : C} {c d : D}
    (p : c = G.obj a) (q : G.obj b = d) : eqToHom p ≫ G.map (0 : a ⟶ b) ≫ eqToHom q = 0 := by
  rw [G.map_zero, zero_comp, comp_zero]

private lemma functor_map_add_of_eqToHom {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Additive] {a b : C} {c d : D}
    (p : c = G.obj a) (q : G.obj b = d) (u v : a ⟶ b) :
    eqToHom p ≫ G.map (u + v) ≫ eqToHom q =
      (eqToHom p ≫ G.map u ≫ eqToHom q) + (eqToHom p ≫ G.map v ≫ eqToHom q) := by
  rw [G.map_add, Preadditive.add_comp, Preadditive.comp_add]

private lemma pullback_qcoh_map_zero {F G : QuasicoherentSheaf X} :
    (QuasicoherentSheaf.pullback f).map (0 : F ⟶ G) = 0 := by
  refine ObjectProperty.hom_ext _ ?_; rw [QuasicoherentSheaf.pullback_map_hom]
  exact functor_map_zero_of_eqToHom (Scheme.Modules.pullback f) _ _

private lemma pullback_qcoh_map_add {F G : QuasicoherentSheaf X} (u v : F ⟶ G) :
    (QuasicoherentSheaf.pullback f).map (u + v) =
      (QuasicoherentSheaf.pullback f).map u + (QuasicoherentSheaf.pullback f).map v := by
  refine ObjectProperty.hom_ext _ ?_
  change ((QuasicoherentSheaf.pullback f).map (u + v)).hom =
    ((QuasicoherentSheaf.pullback f).map u).hom + ((QuasicoherentSheaf.pullback f).map v).hom
  rw [QuasicoherentSheaf.pullback_map_hom, QuasicoherentSheaf.pullback_map_hom,
    QuasicoherentSheaf.pullback_map_hom]
  exact functor_map_add_of_eqToHom (Scheme.Modules.pullback f) _ _ u.hom v.hom

/-- Canonical isomorphism `f^* (𝒪_X ⊕ 𝒪_X) ≅ 𝒪_Y ⊕ 𝒪_Y` of rank-two free quasi-coherent
sheaves. -/
def pullbackRankTwoFreeIso :
    (QuasicoherentSheaf.pullback f).obj (rankTwoFree X) ≅ rankTwoFree Y := by
  let P := QuasicoherentSheaf.pullback f
  let U : QuasicoherentSheaf X := 𝟙_ (QuasicoherentSheaf X)
  let V : QuasicoherentSheaf Y := 𝟙_ (QuasicoherentSheaf Y)
  let e : P.obj U ≅ V := ObjectProperty.isoMk _
    (eqToIso (QuasicoherentSheaf.pullback_obj_obj f _) ≪≫ Scheme.Modules.pullbackObjUnitIso f)
  change P.obj (U ⊞ U) ≅ V ⊞ V
  refine
    { hom := biprod.lift (P.map (biprod.fst : U ⊞ U ⟶ U) ≫ e.hom)
        (P.map (biprod.snd : U ⊞ U ⟶ U) ≫ e.hom)
      inv := biprod.desc (e.inv ≫ P.map (biprod.inl : U ⟶ U ⊞ U))
        (e.inv ≫ P.map (biprod.inr : U ⟶ U ⊞ U))
      hom_inv_id := by
        rw [biprod.lift_desc]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← P.map_comp]
        rw [← pullback_qcoh_map_add, biprod.total, P.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
            biprod.lift_snd, Category.comp_id, ← P.map_comp_assoc]
        · rw [biprod.inl_fst, P.map_id, Category.id_comp, Iso.inv_hom_id, biprod.inl_fst]
        · rw [biprod.inl_snd, pullback_qcoh_map_zero, zero_comp, comp_zero, biprod.inl_snd]
        · rw [biprod.inr_fst, pullback_qcoh_map_zero, zero_comp, comp_zero, biprod.inr_fst]
        · rw [biprod.inr_snd, P.map_id, Category.id_comp, Iso.inv_hom_id, biprod.inr_snd] }

/-- Canonical projection
`Proj_Y(Sym_{𝒪_Y}(𝒪_Y ⊕ 𝒪_Y)) ⟶ Proj_X(Sym_{𝒪_X}(𝒪_X ⊕ 𝒪_X))`. -/
def relativeProjRankTwoFreeFst :
    ((gradedSymmetricAlgebra Y).obj (rankTwoFree Y)).obj.relativeProj ⟶
      ((gradedSymmetricAlgebra X).obj (rankTwoFree X)).obj.relativeProj :=
  (relativeProjIsoOfIso ((gradedSymmetricAlgebra Y).mapIso (pullbackRankTwoFreeIso f))).hom ≫
    relativeProjGradedSymmetricAlgebraFst f (rankTwoFree X)

/-- Definitional expansion of `relativeProjRankTwoFreeFst`. -/
lemma relativeProjRankTwoFreeFst_def :
    relativeProjRankTwoFreeFst f =
      (relativeProjIsoOfIso ((gradedSymmetricAlgebra Y).mapIso (pullbackRankTwoFreeIso f))).hom ≫
        relativeProjGradedSymmetricAlgebraFst f (rankTwoFree X) := by rfl

/-- For any morphism `f : Y ⟶ X`, `Proj_Y(Sym_{𝒪_Y}(𝒪_Y ⊕ 𝒪_Y))` is the base change of
`Proj_X(Sym_{𝒪_X}(𝒪_X ⊕ 𝒪_X))` along `f`. -/
theorem isPullback_relativeProj_rankTwoFree :
    IsPullback (relativeProjRankTwoFreeFst f)
      ((gradedSymmetricAlgebra Y).obj (rankTwoFree Y)).obj.relativeProjToBase
      ((gradedSymmetricAlgebra X).obj (rankTwoFree X)).obj.relativeProjToBase f :=
  (isPullback_relativeProj_gradedSymmetricAlgebra f (rankTwoFree X)).of_iso
    (relativeProjIsoOfIso ((gradedSymmetricAlgebra Y).mapIso (pullbackRankTwoFreeIso f))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [relativeProjRankTwoFreeFst_def]) (by simp) (by simp) (by simp)

/-- `relativeProjRankTwoFreeFst` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjRankTwoFreeFst_toBase :
    relativeProjRankTwoFreeFst f ≫
        ((gradedSymmetricAlgebra X).obj (rankTwoFree X)).obj.relativeProjToBase =
      ((gradedSymmetricAlgebra Y).obj (rankTwoFree Y)).obj.relativeProjToBase ≫ f :=
  (isPullback_relativeProj_rankTwoFree f).w

private lemma sectionsFunctor_map_comp_apply {Z : Scheme.{u}} {M₁ M₂ M₃ : Z.Modules}
    (u : M₁ ⟶ M₂) (v : M₂ ⟶ M₃) (x : (Scheme.Modules.sectionsFunctor ⊤).obj M₁) :
    ((Scheme.Modules.sectionsFunctor ⊤).map v) (((Scheme.Modules.sectionsFunctor ⊤).map u) x) =
      ((Scheme.Modules.sectionsFunctor ⊤).map (u ≫ v)) x := by
  rw [(Scheme.Modules.sectionsFunctor ⊤).map_comp]; rfl

private def rankTwoSectionsEquiv (Z : Scheme.{u}) :
    ((Scheme.Modules.sectionsFunctor ⊤).obj (rankTwoFree Z).obj : Type u) ≃ₗ[Γ(Z, ⊤)]
      (Fin 2 → Γ(Z, ⊤)) := by
  let U : QuasicoherentSheaf Z := 𝟙_ (QuasicoherentSheaf Z)
  let M : Z.Modules := (rankTwoFree Z).obj
  let N : Z.Modules := U.obj
  let eU : ((Scheme.Modules.sectionsFunctor ⊤).obj N : Type u) ≃ₗ[Γ(Z, ⊤)] Γ(Z, ⊤) :=
    { toFun s := (show Γ(Z, ⊤) from s), map_add' _ _ := rfl
      map_smul' r s := Scheme.Modules.unit_smul_eq_mul Z ⊤ r s
      invFun r := (show Γ(N, ⊤) from r), left_inv _ := rfl, right_inv _ := rfl }
  let ΓT := Scheme.Modules.sectionsFunctor (X := Z) ⊤
  let f0 : M ⟶ N := (biprod.fst : U ⊞ U ⟶ U).hom
  let f1 : M ⟶ N := (biprod.snd : U ⊞ U ⟶ U).hom
  let g0 : N ⟶ M := (biprod.inl : U ⟶ U ⊞ U).hom
  let g1 : N ⟶ M := (biprod.inr : U ⟶ U ⊞ U).hom
  let p0 := eU.toLinearMap.comp (ΓT.map f0).hom; let p1 := eU.toLinearMap.comp (ΓT.map f1).hom
  let i0 := (ΓT.map g0).hom.comp eU.symm.toLinearMap
  let i1 := (ΓT.map g1).hom.comp eU.symm.toLinearMap
  have hcomp_id {a : N ⟶ M} {b : M ⟶ N} (h : a ≫ b = 𝟙 N) (r : Γ(Z, ⊤)) :
      eU ((ΓT.map b) ((ΓT.map a) (eU.symm r))) = r := by
    rw [sectionsFunctor_map_comp_apply, h]; exact eU.apply_symm_apply r
  have hcomp_zero {a : N ⟶ M} {b : M ⟶ N} (h : a ≫ b = 0) (r : Γ(Z, ⊤)) :
      eU ((ΓT.map b) ((ΓT.map a) (eU.symm r))) = 0 := by
    rw [sectionsFunctor_map_comp_apply, h]; exact map_zero eU
  refine
    { toFun x := ![p0 x, p1 x]
      map_add' x y := by ext j; fin_cases j <;> [exact p0.map_add x y; exact p1.map_add x y]
      map_smul' r x := by ext j; fin_cases j <;> [exact p0.map_smul r x; exact p1.map_smul r x]
      invFun v := i0 (v 0) + i1 (v 1)
      left_inv x := by
        change (ΓT.map g0) (eU.symm (eU ((ΓT.map f0) x))) +
          (ΓT.map g1) (eU.symm (eU ((ΓT.map f1) x))) = x
        rw [eU.symm_apply_apply, eU.symm_apply_apply,
          sectionsFunctor_map_comp_apply, sectionsFunctor_map_comp_apply]
        have htot : f0 ≫ g0 + f1 ≫ g1 = 𝟙 M :=
          congrArg (fun k : U ⊞ U ⟶ U ⊞ U ↦ k.hom) (biprod.total (X := U) (Y := U))
        change (ΓT.map (f0 ≫ g0 + f1 ≫ g1)) x = x; rw [htot]; rfl
      right_inv v := by
        have hhom {k₁ k₂ : U ⟶ U} (h : k₁ = k₂) : k₁.hom = k₂.hom :=
          congrArg (fun k ↦ k.hom) h
        ext j; fin_cases j
        · change p0 (i0 (v 0) + i1 (v 1)) = v 0
          refine (p0.map_add (i0 (v 0)) (i1 (v 1))).trans ?_
          rw [show p0 (i0 (v 0)) = v 0 from hcomp_id (hhom (biprod.inl_fst (X := U) (Y := U))) _,
            show p0 (i1 (v 1)) = 0 from hcomp_zero (hhom (biprod.inr_fst (X := U) (Y := U))) _,
            add_zero]
        · change p1 (i0 (v 0) + i1 (v 1)) = v 1
          refine (p1.map_add (i0 (v 0)) (i1 (v 1))).trans ?_
          rw [show p1 (i0 (v 0)) = 0 from hcomp_zero (hhom (biprod.inl_snd (X := U) (Y := U))) _,
            show p1 (i1 (v 1)) = v 1 from hcomp_id (hhom (biprod.inr_snd (X := U) (Y := U))) _,
            zero_add] }

private def projFinTwoRingEquivIso {R S : Type u} [CommRing R] [CommRing S] (re : R ≃+* S) :
    projectiveLine S ≅ projectiveLine R :=
  let mk {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
      (Fin 2 → A) →ₛₗ[e.toRingHom] (Fin 2 → B) :=
    { toFun v i := e (v i), map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
  let gmk {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A) →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule B (Fin 2 → B) :=
    { __ := _root_.SymmetricAlgebra.mapₛₗ (mk e)
      map_mem := TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule (mk e) }
  Proj.mapIso (gmk re) (gmk re.symm)
    (fun x ↦ RingHom.congr_fun ((_root_.SymmetricAlgebra.mapₛₗ_comp_mapₛₗ
      (mk re.symm) (mk re) LinearMap.id re.apply_symm_apply
      fun v ↦ by ext i; exact re.apply_symm_apply (v i)).trans
      (_root_.SymmetricAlgebra.mapₛₗ_eq_id (fun _ ↦ rfl) (fun _ ↦ rfl))) x)
    (fun x ↦ RingHom.congr_fun ((_root_.SymmetricAlgebra.mapₛₗ_comp_mapₛₗ
      (mk re) (mk re.symm) LinearMap.id re.symm_apply_apply
      fun v ↦ by ext i; exact re.symm_apply_apply (v i)).trans
      (_root_.SymmetricAlgebra.mapₛₗ_eq_id (fun _ ↦ rfl) (fun _ ↦ rfl))) x)

/-- Canonical isomorphism identifying `Proj_{Spec R}(Sym(𝒪 ⊕ 𝒪))` with
`projectiveLine R`. -/
def relativeProjRankTwoFreeSpecIso (R : Type u) [CommRing R] :
    ((gradedSymmetricAlgebra (Spec (.of R))).obj (rankTwoFree (Spec (.of R)))).obj.relativeProj ≅
      projectiveLine R :=
  let X := Spec (.of R)
  ((gradedSymmetricAlgebra X).obj (rankTwoFree X)).obj.relativeProjIsoProj ≪≫
    (X.projSymSectionsIso (rankTwoFree X) (isAffineOpen_top X)).symm ≪≫
    Proj.symmetricAlgebraMapIso Γ(X, ⊤) (rankTwoSectionsEquiv X).symm ≪≫
    projFinTwoRingEquivIso (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv

/-- For any nontrivial commutative ring `R`, `Proj_{Spec R}(Sym(𝒪 ⊕ 𝒪))` is nonempty. -/
scoped instance nonempty_relativeProj_rankTwoFree_spec (R : Type u) [CommRing R] [Nontrivial R] :
    Nonempty (((gradedSymmetricAlgebra (Spec (.of R))).obj
      (rankTwoFree (Spec (.of R)))).obj.relativeProj) := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  exact ⟨(relativeProjRankTwoFreeSpecIso R).inv (projectiveLine.infinitySection R x)⟩

private theorem not_isAffine_projectiveLine_field (K : Type u) [Field K] :
    ¬ IsAffine (projectiveLine K) := by
  intro _
  let eRing : CommRingCat.of K ≅ Γ(projectiveLine K, ⊤) :=
    (RingEquiv.ofBijective _ (projectiveLine.bijective_baseRingToGlobalSections K)).toCommRingCatIso
  let eSch : projectiveLine K ≅ Spec (.of K) :=
    (projectiveLine K).isoSpec ≪≫ Scheme.Spec.mapIso eRing.op
  have : Subsingleton (projectiveLine K) := eSch.schemeIsoToHomeo.symm.surjective.subsingleton
  obtain ⟨p⟩ : Nonempty (Spec (.of (Polynomial K))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Polynomial K)))
  exact projectiveLine.infinity_notMem_range_polynomialChartι K ⟨p, Subsingleton.elim _ _⟩

/-- Over any field `K`, `Proj_{Spec K}(Sym(𝒪 ⊕ 𝒪))` is not affine. -/
theorem not_isAffine_relativeProj_rankTwoFree_spec_field (K : Type u) [Field K] :
    ¬ IsAffine (((gradedSymmetricAlgebra (Spec (.of K))).obj
      (rankTwoFree (Spec (.of K)))).obj.relativeProj) := fun _ ↦
  not_isAffine_projectiveLine_field K (IsAffine.of_isIso (relativeProjRankTwoFreeSpecIso K).inv)

/-- Over `Spec (.of ℤ)`, `Proj_{Spec ℤ}(Sym(𝒪 ⊕ 𝒪))` is not affine, since its base change
to `Spec (.of ℚ)` is `ℙ¹_ℚ`. -/
theorem not_isAffine_relativeProj_rankTwoFree_specInt :
    ¬ IsAffine (((gradedSymmetricAlgebra (Spec (.of ℤ))).obj
      (rankTwoFree (Spec (.of ℤ)))).obj.relativeProj) := fun _ ↦ by
  let f : Spec (.of ℚ) ⟶ Spec (.of ℤ) := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
  have : IsAffineHom (((gradedSymmetricAlgebra (Spec (.of ℚ))).obj
      (rankTwoFree (Spec (.of ℚ)))).obj.relativeProjToBase) :=
    MorphismProperty.of_isPullback (isPullback_relativeProj_rankTwoFree f)
      (isAffineHom_of_isAffine _)
  exact not_isAffine_relativeProj_rankTwoFree_spec_field ℚ (isAffine_of_isAffineHom
    (((gradedSymmetricAlgebra (Spec (.of ℚ))).obj
      (rankTwoFree (Spec (.of ℚ)))).obj.relativeProjToBase))

/-- **Non-vacuous arithmetic base-change witness**: over `Spec (.of ℚ) ⟶ Spec (.of ℤ)`, base
change identifies `ℙ¹_ℚ` with `ℙ¹_ℤ ×_{Spec ℤ} Spec ℚ` via `Sym(𝒪 ⊕ 𝒪)`, with both total
spaces nonempty and not affine. -/
theorem relativeProj_rankTwoFree_specInt_specRat_witness :
    let X : Scheme.{0} := Spec (.of ℤ); let Y : Scheme.{0} := Spec (.of ℚ)
    let f : Y ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
    let Pℤ := ((gradedSymmetricAlgebra X).obj (rankTwoFree X)).obj
    let Pℚ := ((gradedSymmetricAlgebra Y).obj (rankTwoFree Y)).obj
    IsPullback (relativeProjRankTwoFreeFst f) Pℚ.relativeProjToBase Pℤ.relativeProjToBase f ∧
      Nonempty Pℤ.relativeProj ∧ Nonempty Pℚ.relativeProj ∧
      ¬ IsAffine Pℤ.relativeProj ∧ ¬ IsAffine Pℚ.relativeProj :=
  ⟨isPullback_relativeProj_rankTwoFree _, inferInstance, inferInstance,
    not_isAffine_relativeProj_rankTwoFree_specInt,
    not_isAffine_relativeProj_rankTwoFree_spec_field ℚ⟩

end ArithmeticWitness

end

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
