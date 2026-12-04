module

public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Factorization
public import PaperLib.AlgebraicGeometry.RelativeProj.Twist.Iso

import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Surjective

/-!
# Generation in Degree One and Projective Bundle Twist Invariance

Continuing `PaperLib.AlgebraicGeometry.RelativeProj.Twist`, this module proves that twisting a
graded quasicoherent $\mathcal{O}_X$-algebra $\mathcal{A}$ by an invertible sheaf $\mathcal{L}$
preserves generation in degree one, identifies the symmetric algebra of
$\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{L}$ with the twist of
$\mathrm{Sym}_{\mathcal{O}_X}(\mathcal{E})$, and deduces the canonical $X$-scheme isomorphism
$\mathbb{P}_X(\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{L}) \cong \mathbb{P}_X(\mathcal{E})$.

## Main declarations

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isGeneratedInDegreeOne_twist_iff`:
  $\mathcal{A}_{(\mathcal{L})}$ is generated in degree one if and only if $\mathcal{A}$ is.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSymmetricAlgebraTwistHom`,
  `gradedSymmetricAlgebraTwistIso`, `gradedSymmetricAlgebraTwistIso_hom`: canonical graded algebra
  isomorphism $\mathrm{Sym}_{\mathcal{O}_X}(\mathcal{E} \otimes \mathcal{L}) \cong
  (\mathrm{Sym}_{\mathcal{O}_X}(\mathcal{E}))_{(\mathcal{L})}$.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.projectiveBundleTwistIso`,
  `projectiveBundleTwistIso_def`, `projectiveBundleTwistIso_hom_toBase`,
  `projectiveBundleTwistIso_inv_toBase`: canonical $X$-scheme isomorphism
  $\mathbb{P}_X(\mathcal{E} \otimes \mathcal{L}) \cong \mathbb{P}_X(\mathcal{E})$.
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open _root_.DirectSum TopologicalSpace

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

variable {X : Scheme.{u}}

private abbrev TrivializingAffineChart (L : InvertibleSheaf X) : Type u :=
  {p : Σ U : X.AffineZariskiSite, Γ(L.obj, U.toOpens) // L.obj.nonvanishingLocus p.2 = p.1.toOpens}

private lemma exists_trivializingAffineChart_mem (L : InvertibleSheaf X) {U : X.Opens} {x : X}
    (hx : x ∈ U) :
    ∃ p : TrivializingAffineChart L, x ∈ p.1.1.toOpens ∧ p.1.1.toOpens ≤ U := by
  obtain ⟨V, e, he, hxV, hVU⟩ := exists_affine_nonvanishing_mem L hx
  exact ⟨⟨⟨V, e⟩, he⟩, hxV, hVU⟩

private lemma eqToHom_cancel_right {C : Type*} [Category C] {A B D E : C}
    (f : A ⟶ B) (h₁ : B = D) (h₂ : D = E) :
    (f ≫ eqToHom h₁ ≫ eqToHom h₂) ≫ eqToHom h₂.symm = f ≫ eqToHom h₁ := by
  subst h₁; subst h₂; simp

private lemma eqToHom_trans_cancel {C : Type*} [Category C] {A B D E F G : C}
    (f : A ⟶ B) (g : E ⟶ F) (h₁ : B = D) (h₂ : D = E) (h₁₂ : B = E) (h₃ : F = G) :
    ((f ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ g ≫ eqToHom h₃) ≫ eqToHom h₃.symm =
      f ≫ eqToHom h₁₂ ≫ g := by
  subst h₁; subst h₂; subst h₃; simp

/-! ### Preservation of generation in degree one -/

private lemma adjoin_eq_top_of_algEquiv {R A' B' : Type*} [CommRing R] [CommRing A'] [CommRing B']
    [Algebra R A'] [Algebra R B'] {𝒜 : ℕ → Submodule R A'} {ℬ : ℕ → Submodule R B'}
    (e : A' ≃ₐ[R] B') (h0 : ∀ x, e x ∈ ℬ 0 ↔ x ∈ 𝒜 0) (h1 : ∀ x, e x ∈ ℬ 1 ↔ x ∈ 𝒜 1)
    (hA : Algebra.adjoin R ((𝒜 0 : Set A') ∪ (𝒜 1 : Set A')) = ⊤) :
    Algebra.adjoin R ((ℬ 0 : Set B') ∪ (ℬ 1 : Set B')) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  have hmem : ∀ z, z ∈ Algebra.adjoin R ((𝒜 0 : Set A') ∪ (𝒜 1 : Set A')) →
      e z ∈ Algebra.adjoin R ((ℬ 0 : Set B') ∪ (ℬ 1 : Set B')) := fun z hz ↦ by
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      exact Algebra.subset_adjoin (hw.elim (fun h ↦ Or.inl ((h0 w).mpr h))
        (fun h ↦ Or.inr ((h1 w).mpr h)))
    | algebraMap r => rw [AlgEquiv.commutes]; exact algebraMap_mem _ r
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact mul_mem ih₁ ih₂
  exact hmem x (hA.symm ▸ trivial)

private lemma isGeneratedInDegreeOne_of_exists_affine_adjoin (B : GradedQuasicoherentAlgebra X)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U ∧
      Algebra.adjoin Γ(X, V)
        ((B.obj.gradedSectionsGrading V 0 : Set (⨁ n, Γ(B.obj.X n, V))) ∪
          (B.obj.gradedSectionsGrading V 1 : Set (⨁ n, Γ(B.obj.X n, V)))) = ⊤) :
    B.obj.IsGeneratedInDegreeOne := by
  let S := (gradedSymmetricAlgebra X).obj (degreeOne.obj B)
  let φ := gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj B))
  have hepi : ∀ n : ℕ, 0 < n → Epi (φ.hom.hom.hom n) := fun n hn ↦ by
    have hloc : Sheaf.IsLocallySurjective
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map (φ.hom.hom.hom n)) := by
      constructor; intro U s x hx
      obtain ⟨V, hV, hxV, hVU, hadj⟩ := h U x hx
      obtain ⟨y, hy⟩ := grade_subset_range_gradedSymmetricAlgebraLift B V hV hadj n hn
        (DirectSum.mem_summand.mpr ⟨(B.obj.X n).presheaf.map (homOfLE hVU).op s, rfl⟩)
      refine ⟨V, homOfLE hVU, ⟨y n, ?_⟩, hxV⟩
      have hyn := congrArg (· n) hy
      simp only [CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_apply] at hyn
      exact hyn.trans (DirectSum.of_eq_same (β := fun i ↦ Γ(B.obj.X i, V)) n _)
    exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).epi_of_epi_map
      (Sheaf.epi_of_isLocallySurjective _)
  have hmap_mem : ∀ (U : X.Opens) (y : ⨁ m, Γ(S.obj.X m, U)),
      y ∈ Algebra.adjoin Γ(X, U)
        ((S.obj.gradedSectionsGrading U 0 : Set (⨁ m, Γ(S.obj.X m, U))) ∪
          (S.obj.gradedSectionsGrading U 1 : Set (⨁ m, Γ(S.obj.X m, U)))) →
      CommMon.gradedSectionsMap φ.hom U y ∈ Algebra.adjoin Γ(X, U)
        ((B.obj.gradedSectionsGrading U 0 : Set (⨁ m, Γ(B.obj.X m, U))) ∪
          (B.obj.gradedSectionsGrading U 1 : Set (⨁ m, Γ(B.obj.X m, U)))) := fun U y hy ↦ by
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz0 | hz1
      · obtain ⟨c, rfl⟩ := DirectSum.mem_summand.mp hz0
        rw [CommMon.gradedSectionsMap_of]
        exact Algebra.subset_adjoin (Or.inl (B.obj.of_mem_gradedSectionsGrading 0 _))
      · obtain ⟨c, rfl⟩ := DirectSum.mem_summand.mp hz1
        rw [CommMon.gradedSectionsMap_of]
        exact Algebra.subset_adjoin (Or.inr (B.obj.of_mem_gradedSectionsGrading 1 _))
    | algebraMap r => rw [AlgHom.commutes]; exact algebraMap_mem _ r
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact mul_mem ih₁ ih₂
  refine CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mpr fun U hU ↦
    eq_top_iff.mpr fun x _ ↦ ?_
  have hS := CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp
    (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (degreeOne.obj B)) U hU
  have hxmem : ∀ z : ⨁ m, Γ(B.obj.X m, U), z ∈ Algebra.adjoin Γ(X, U)
      ((B.obj.gradedSectionsGrading U 0 : Set (⨁ m, Γ(B.obj.X m, U))) ∪
        (B.obj.gradedSectionsGrading U 1 : Set (⨁ m, Γ(B.obj.X m, U)))) := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add _ _ hx₁ hx₂ => exact add_mem hx₁ hx₂
    | of n a =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Algebra.subset_adjoin (Or.inl (B.obj.of_mem_gradedSectionsGrading 0 a))
      · obtain ⟨b, hb⟩ := @Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen _
          (S.obj.X n) (B.obj.X n) (φ.hom.hom.hom n) (hepi n hn)
          (by have := S.property; infer_instance) (by have := B.property; infer_instance) U hU a
        have hmap : CommMon.gradedSectionsMap φ.hom U
            (DirectSum.of (fun m ↦ Γ(S.obj.X m, U)) n b) =
            DirectSum.of (fun m ↦ Γ(B.obj.X m, U)) n a :=
          (CommMon.gradedSectionsMap_of φ.hom U n b).trans (congrArg (DirectSum.of _ n) hb)
        exact hmap ▸ hmap_mem U _ (hS.symm ▸ trivial)
  exact hxmem x

/-- Twisting a graded quasicoherent $\mathcal{O}_X$-algebra by an invertible sheaf preserves
generation in degree one. -/
@[simp, grind =]
theorem isGeneratedInDegreeOne_twist_iff (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) :
    (A.twist L).obj.IsGeneratedInDegreeOne ↔ A.obj.IsGeneratedInDegreeOne := by
  refine ⟨fun hAL ↦ isGeneratedInDegreeOne_of_exists_affine_adjoin A fun U x hx ↦ ?_,
    fun hA ↦ isGeneratedInDegreeOne_of_exists_affine_adjoin (A.twist L) fun U x hx ↦ ?_⟩
  · obtain ⟨p, hxp, hpU⟩ := exists_trivializingAffineChart_mem L hx
    refine ⟨p.1.1.toOpens, p.1.1.2, hxp, hpU,
      adjoin_eq_top_of_algEquiv (twistSectionsAlgEquiv A L p.1.2 p.2).symm
        (fun y ↦ by
          simpa using (twistSectionsAlgEquiv_mem_grade_iff A L p.1.2 p.2 0
            ((twistSectionsAlgEquiv A L p.1.2 p.2).symm y)).symm)
        (fun y ↦ by
          simpa using (twistSectionsAlgEquiv_mem_grade_iff A L p.1.2 p.2 1
            ((twistSectionsAlgEquiv A L p.1.2 p.2).symm y)).symm)
        (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hAL
          p.1.1.toOpens p.1.1.2)⟩
  · obtain ⟨p, hxp, hpU⟩ := exists_trivializingAffineChart_mem L hx
    refine ⟨p.1.1.toOpens, p.1.1.2, hxp, hpU,
      adjoin_eq_top_of_algEquiv (twistSectionsAlgEquiv A L p.1.2 p.2)
        (twistSectionsAlgEquiv_mem_grade_iff A L p.1.2 p.2 0)
        (twistSectionsAlgEquiv_mem_grade_iff A L p.1.2 p.2 1)
        (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA
          p.1.1.toOpens p.1.1.2)⟩

/-! ### Symmetric algebra and projective bundle twist invariance -/

private lemma symmetricPowerSectionsIso_one_hom_inv (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (m : Γ(F, U)) :
    (F.symmetricPowerSectionsIso hU 1).hom
        ((ModuleCat.symmetricPower.iso₁
          (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))).inv m) =
      ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F).val.app (op U) m := by
  let S : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := F
  let e1 := (PresheafOfModulesOfCommRing.symmetricPowerOneIso X.sheaf.obj).hom.app S.val
  let P₁ := (PresheafOfModulesOfCommRing.symmetricPower (R := X.sheaf.obj) 1).obj S.val
  let x₁ : P₁.obj (op U) :=
    (ModuleCat.symmetricPower.iso₁
      (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))).inv m
  have h1 : (_root_.SheafOfModules.symmetricPowerIso (R := X.sheaf) 1 S).inv ≫
      (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S =
    (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).map e1 ≫
      (TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) S).hom :=
    (congrArg ((_root_.SheafOfModules.symmetricPowerIso (R := X.sheaf) 1 S).inv ≫ ·)
      (_root_.SheafOfModules.symmetricPowerOneIso_hom_app (R := X.sheaf) S)).trans
      (Iso.inv_hom_id_assoc _ _)
  have hunit : (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app P₁ ≫
      (((_root_.SheafOfModules.symmetricPowerIso (R := X.sheaf) 1 S).inv ≫
        (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S)).val = e1 :=
    (congrArg _ (congrArg SheafOfModules.Hom.val h1)).trans
      (TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := TauCeti.SheafOfModules.ringCatSheaf X.sheaf) (P := P₁) (M := S) e1)
  have he1 : e1.app (op U) x₁ = m :=
    (ConcreteCategory.congr_hom
      (PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app
        (R := X.sheaf.obj) S.val (op U)) x₁).trans
      ((ModuleCat.symmetricPower.iso₁
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))).inv_hom_id_apply m)
  have hkey : ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S).val.app (op U)
      ((F.symmetricPowerSectionsIso hU 1).hom x₁) = m :=
    (congrArg (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S).val.app (op U))
      (Scheme.Modules.symmetricPowerSectionsIso_hom_apply F hU 1 x₁)).trans
      ((ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app (op U)) hunit) x₁).trans he1)
  have hl : ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app S).val.app (op U)
      (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S).val.app (op U)
        ((F.symmetricPowerSectionsIso hU 1).hom x₁)) =
      (F.symmetricPowerSectionsIso hU 1).hom x₁ :=
    ConcreteCategory.congr_hom
      (congrArg (fun α ↦ α.val.app (op U))
        ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom_inv_id_app S))
      ((F.symmetricPowerSectionsIso hU 1).hom x₁)
  exact hl.symm.trans (congrArg
    (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app S).val.app (op U)) hkey)

private lemma gradedSymmetricAlgebraSectionsEquiv_ι (F : QuasicoherentSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) (m : Γ(F.obj, U)) :
    gradedSymmetricAlgebraSectionsEquiv F hU
        (SymmetricAlgebra.ι Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) m) =
      DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n, U)) 1
        (((eqToHom (gradedSymmetricAlgebra_obj_obj_X F 1).symm).app U)
          (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F.obj).val.app
            (op U) m)) := by
  let M_U : ModuleCat.{u} Γ(X, U) := (Scheme.Modules.sectionsFunctor U).obj F.obj
  let x₁ : M_U.symmetricPower 1 := (ModuleCat.symmetricPower.iso₁ M_U).inv m
  have h1 : SymmetricAlgebra.ι Γ(X, U) M_U m = x₁.1 :=
    (ModuleCat.symmetricPower.coe_iso₁_inv_apply M_U m).symm
  exact (congrArg (gradedSymmetricAlgebraSectionsEquiv F hU) h1).trans <|
    (gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU 1 x₁).trans <|
      congrArg (DirectSum.of _ 1) (congrArg
        ((eqToHom (gradedSymmetricAlgebra_obj_obj_X F 1).symm).app U)
        (symmetricPowerSectionsIso_one_hom_inv F.obj hU m))

private lemma symmetricAlgebra_bijective_of_gradeOne_bijective {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N)
    (e : M ≃ₗ[R] N) (he : ∀ m : M, f (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R N (e m)) :
    Function.Bijective f := by
  have hEq : f = SymmetricAlgebra.map R e.toLinearMap :=
    (SymmetricAlgebra.map_unique R e.toLinearMap f).mp he
  rw [hEq]
  exact ⟨(SymmetricAlgebra.map_leftInverse R e.symm_apply_apply).injective,
    (SymmetricAlgebra.map_rightInverse R e.apply_symm_apply).surjective⟩

/-- The canonical degree-one morphism
`E ⊗ L.toQuasicoherent ⟶ degreeOne.obj (((gradedSymmetricAlgebra X).obj E).twist L)` induced by
`E ≅ Sym¹ E` and `L ≅ Sym¹ L`. -/
private def gradedSymmetricAlgebraTwistDegOne (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    E ⊗ L.toQuasicoherent ⟶ degreeOne.obj (((gradedSymmetricAlgebra X).obj E).twist L) :=
  ObjectProperty.homMk <|
    ((((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj :
        E.obj ⟶ (_root_.SheafOfModules.symmetricPower X.sheaf 1).obj E.obj) ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm) ⊗ₘ
      L.degreeOneComponentIso.hom) ≫
    eqToHom (twist_obj_X ((gradedSymmetricAlgebra X).obj E) L 1).symm ≫
    eqToHom (degree_obj_obj (((gradedSymmetricAlgebra X).obj E).twist L) 1).symm

/-- The canonical morphism
`(gradedSymmetricAlgebra X).obj (E ⊗ L) ⟶ ((gradedSymmetricAlgebra X).obj E).twist L` induced by the
degree-one identification `E ⊗ L ≅ Sym¹ E ⊗ Sym¹ L`. -/
def gradedSymmetricAlgebraTwistHom (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    (gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent) ⟶
      ((gradedSymmetricAlgebra X).obj E).twist L :=
  gradedSymmetricAlgebraLift (gradedSymmetricAlgebraTwistDegOne E L)

private lemma gradedSymmetricAlgebraTwistHom_degOne_apply (E : QuasicoherentSheaf X)
    (L : InvertibleSheaf X) (U : X.Opens) (a : Γ(E.obj, U)) (e : Γ(L.obj, U)) :
    ((gradedSymmetricAlgebraTwistHom E L).hom.hom.hom 1).app U
      (((eqToHom (gradedSymmetricAlgebra_obj_obj_X (E ⊗ L.toQuasicoherent) 1).symm).app U)
        (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app
          (E ⊗ L.toQuasicoherent).obj).val.app (op U)
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (E.obj : X.Modules)
            (L.obj : X.Modules) (TensorProduct.tmul Γ(X, U) a e)))) =
    twistSectionsComponentLinearMap ((gradedSymmetricAlgebra X).obj E) L U e 1
      (((eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm).app U)
        (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj).val.app
          (op U) a)) := by
  let F := Scheme.Modules.sectionsFunctor U
  let μae : Γ((E ⊗ L.toQuasicoherent).obj, U) :=
    Functor.LaxMonoidal.μ F (E.obj : X.Modules) (L.obj : X.Modules)
      (TensorProduct.tmul Γ(X, U) a e)
  let ψ := gradedSymmetricAlgebraTwistHom E L
  have hlift := congrArg (ObjectProperty.ι _).map
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
      (gradedSymmetricAlgebraTwistDegOne E L))
  let iEL : (E ⊗ L.toQuasicoherent).obj ⟶
      ((_root_.SheafOfModules.symmetricPower X.sheaf 1).obj
        (E ⊗ L.toQuasicoherent).obj : X.Modules) :=
    (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app (E ⊗ L.toQuasicoherent).obj
  let iE : (E.obj : X.Modules) ⟶
      ((_root_.SheafOfModules.symmetricPower X.sheaf 1).obj E.obj : X.Modules) :=
    (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj
  have hmor : iEL ≫ eqToHom (gradedSymmetricAlgebra_obj_obj_X (E ⊗ L.toQuasicoherent) 1).symm ≫
        ψ.hom.hom.hom 1 =
      ((iE ≫ eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm) ⊗ₘ
        L.degreeOneComponentIso.hom) ≫
      eqToHom (twist_obj_X ((gradedSymmetricAlgebra X).obj E) L 1).symm := by
    have h := congrArg (· ≫ eqToHom (degree_obj_obj (((gradedSymmetricAlgebra X).obj E).twist L) 1))
      hlift
    change (((gradedSymmetricAlgebraDegreeOneIso X).inv.app (E ⊗ L.toQuasicoherent)).hom ≫
        (degreeOne.map ψ).hom) ≫ _ =
      (((iE ≫ eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm) ⊗ₘ
        L.degreeOneComponentIso.hom) ≫ _ ≫ _) ≫ _ at h
    rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, degree_map_hom] at h
    exact (eqToHom_trans_cancel iEL (ψ.hom.hom.hom 1) _ _ _ _).symm.trans <|
      h.trans (eqToHom_cancel_right _ _ _)
  have happ : F.map (ψ.hom.hom.hom 1)
      (F.map (eqToHom (gradedSymmetricAlgebra_obj_obj_X (E ⊗ L.toQuasicoherent) 1).symm)
        (F.map iEL μae)) =
      F.map (eqToHom (twist_obj_X ((gradedSymmetricAlgebra X).obj E) L 1).symm)
        (F.map ((iE ≫ eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm) ⊗ₘ
          L.degreeOneComponentIso.hom) μae) :=
    ConcreteCategory.congr_hom (congrArg F.map hmor) μae
  refine happ.trans ?_
  rw [twistSectionsComponentLinearMap_apply]
  refine congrArg ((eqToHom (twist_obj_X ((gradedSymmetricAlgebra X).obj E) L 1).symm).app U) ?_
  let fE : (E.obj : X.Modules) ⟶ ((gradedSymmetricAlgebra X).obj E).obj.X 1 :=
    iE ≫ eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm
  let a' : F.obj (E.obj : X.Modules) := a
  let e' : F.obj (L.obj : X.Modules) := e
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural F fE L.degreeOneComponentIso.hom)
    (TensorProduct.tmul Γ(X, U) a' e')
  have hL1 : F.map L.degreeOneComponentIso.hom e' = powDegreeOneSection L U e 1 :=
    DirectSum.of_injective (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) (i := 1) <| by
      rw [of_powDegreeOneSection, pow_one, L.toDegreeOneSection_apply]; rfl
  refine (hnat.symm.trans ?_)
  change Functor.LaxMonoidal.μ F _ _
    (F.map fE a' ⊗ₜ[Γ(X, U)] F.map L.degreeOneComponentIso.hom e') = _
  rw [hL1]; rfl

private lemma isIso_gradedSymmetricAlgebraTwistHom_component (E : QuasicoherentSheaf X)
    (L : InvertibleSheaf X) (n : ℕ) :
    IsIso ((gradedSymmetricAlgebraTwistHom E L).hom.hom.hom n) := by
  let ψ := gradedSymmetricAlgebraTwistHom E L
  have hqc1 : (((gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent)).obj.X n).IsQuasicoherent :=
    inferInstance
  have hqc2 : ((((gradedSymmetricAlgebra X).obj E).twist L).obj.X n).IsQuasicoherent :=
    inferInstance
  refine @Scheme.Modules.Hom.isIso_of_bijective_app X _ _ hqc1 hqc2 (ψ.hom.hom.hom n)
    (TrivializingAffineChart L) (fun p ↦ p.1.1.toOpens) (fun p ↦ p.1.1.2)
    (top_unique fun x _ ↦ by
      obtain ⟨p, hxp, -⟩ := exists_trivializingAffineChart_mem L (Opens.mem_top x)
      exact Opens.mem_iSup.mpr ⟨p, hxp⟩)
    fun p ↦ ?_
  let U := p.1.1.toOpens; have hU : IsAffineOpen U := p.1.1.2
  let e := p.1.2; have he : L.obj.nonvanishingLocus e = U := p.2
  let F := Scheme.Modules.sectionsFunctor U
  let eEL := gradedSymmetricAlgebraSectionsEquiv (E ⊗ L.toQuasicoherent) hU
  let eE := gradedSymmetricAlgebraSectionsEquiv E hU
  let eTw := twistSectionsAlgEquiv ((gradedSymmetricAlgebra X).obj E) L e he
  let Θ : SymmetricAlgebra Γ(X, U) (F.obj (E ⊗ L.toQuasicoherent).obj) →ₐ[Γ(X, U)]
      SymmetricAlgebra Γ(X, U) (F.obj E.obj) :=
    eE.symm.toAlgHom.comp (eTw.symm.toAlgHom.comp
      ((CommMon.gradedSectionsMap ψ.hom U).comp eEL.toAlgHom))
  let μe : F.obj E.obj →ₗ[Γ(X, U)] F.obj (E ⊗ L.toQuasicoherent).obj :=
    (Functor.LaxMonoidal.μ F E.obj L.obj).hom.comp
      ((TensorProduct.mk Γ(X, U) (F.obj E.obj) (F.obj L.obj)).flip e)
  let eLin : F.obj E.obj ≃ₗ[Γ(X, U)] F.obj (E ⊗ L.toQuasicoherent).obj :=
    LinearEquiv.ofBijective μe
      (bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq E.obj L.obj e he)
  have hΘ : ∀ m : F.obj (E ⊗ L.toQuasicoherent).obj,
      Θ (SymmetricAlgebra.ι Γ(X, U) (F.obj (E ⊗ L.toQuasicoherent).obj) m) =
      SymmetricAlgebra.ι Γ(X, U) (F.obj E.obj) (eLin.symm m) := fun m ↦ by
    obtain ⟨a, rfl⟩ := eLin.surjective m
    rw [LinearEquiv.symm_apply_apply]
    change eE.symm (eTw.symm (CommMon.gradedSectionsMap ψ.hom U
      (eEL (SymmetricAlgebra.ι Γ(X, U) _ (eLin a))))) = _
    have heLin : (eLin a : Γ((E ⊗ L.toQuasicoherent).obj, U)) =
        Functor.LaxMonoidal.μ F (E.obj : X.Modules) (L.obj : X.Modules)
          (TensorProduct.tmul Γ(X, U) a e) := rfl
    rw [gradedSymmetricAlgebraSectionsEquiv_ι (E ⊗ L.toQuasicoherent) hU (eLin a),
      CommMon.gradedSectionsMap_of, heLin, gradedSymmetricAlgebraTwistHom_degOne_apply E L U a e,
      ← twistSectionsAlgEquiv_of _ L e he 1, AlgEquiv.symm_apply_apply,
      ← gradedSymmetricAlgebraSectionsEquiv_ι E hU a, AlgEquiv.symm_apply_apply]
  have hbijΘ : Function.Bijective Θ :=
    symmetricAlgebra_bijective_of_gradeOne_bijective Θ eLin.symm hΘ
  have hbijMap : Function.Bijective (CommMon.gradedSectionsMap ψ.hom U) := by
    have h1 : Function.Bijective ((CommMon.gradedSectionsMap ψ.hom U).comp eEL.toAlgHom) :=
      (Function.Bijective.of_comp_iff' (eE.symm.bijective.comp eTw.symm.bijective) _).mp hbijΘ
    exact (Function.Bijective.of_comp_iff (CommMon.gradedSectionsMap ψ.hom U) eEL.bijective).mp h1
  refine ⟨fun x y hxy ↦ DirectSum.of_injective
    (β := fun m ↦ Γ(((gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent)).obj.X m, U))
    (i := n) (hbijMap.1 <|
      (CommMon.gradedSectionsMap_of ψ.hom U n x).trans <|
        (congrArg (DirectSum.of _ n) hxy).trans
          (CommMon.gradedSectionsMap_of ψ.hom U n y).symm), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbijMap.2 (DirectSum.of _ n y)
  refine ⟨x n, ?_⟩
  have := congrArg (· n) hx
  rw [CommMon.gradedSectionsMap_apply, DirectSum.of_eq_same] at this
  exact this

/-- Canonical isomorphism of $\mathbb{N}$-graded quasicoherent $\mathcal{O}_X$-algebras
$\mathrm{Sym}_{\mathcal{O}_X}(\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{L}) \cong
(\mathrm{Sym}_{\mathcal{O}_X}(\mathcal{E}))_{(\mathcal{L})}$. -/
def gradedSymmetricAlgebraTwistIso (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    (gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent) ≅
      ((gradedSymmetricAlgebra X).obj E).twist L :=
  isoMkOfEq rfl rfl (Category.comp_id _).symm (Category.comp_id _).symm
    (fun _ _ ↦ (Category.id_comp _).symm.trans (Category.comp_id _).symm)
    (fun _ _ ↦ (Category.id_comp _).symm.trans (Category.comp_id _).symm)
    (fun n ↦ @asIso _ _ _ _ ((gradedSymmetricAlgebraTwistHom E L).hom.hom.hom n)
      (isIso_gradedSymmetricAlgebraTwistHom_component E L n))
    (Mon.one_map (gradedSymmetricAlgebraTwistHom E L).hom.hom)
    (fun i j ↦ Mon.map_mul (gradedSymmetricAlgebraTwistHom E L).hom.hom i j)

/-- Forward morphism of `gradedSymmetricAlgebraTwistIso`. -/
lemma gradedSymmetricAlgebraTwistIso_hom (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    (gradedSymmetricAlgebraTwistIso E L).hom = gradedSymmetricAlgebraTwistHom E L :=
  hom_ext _ _ fun n ↦ (isoMkOfEq_hom_hom_hom_hom _ _ _ _ _ _ _ _ _ n).trans <| by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- Canonical $X$-scheme isomorphism $\mathbb{P}_X(\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{L})
\cong \mathbb{P}_X(\mathcal{E})$. -/
def projectiveBundleTwistIso (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    X.projectiveBundle (E ⊗ L.toQuasicoherent) ≅ X.projectiveBundle E :=
  relativeProjIsoOfIso (gradedSymmetricAlgebraTwistIso E L).symm ≪≫
    relativeProjTwistIso ((gradedSymmetricAlgebra X).obj E) L

/-- Definitional expansion of `projectiveBundleTwistIso`. -/
lemma projectiveBundleTwistIso_def (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    projectiveBundleTwistIso E L =
      relativeProjIsoOfIso (gradedSymmetricAlgebraTwistIso E L).symm ≪≫
        relativeProjTwistIso ((gradedSymmetricAlgebra X).obj E) L := by rfl

/-- `projectiveBundleTwistIso` commutes with `projectiveBundleToBase` (forward direction). -/
@[reassoc (attr := simp)]
theorem projectiveBundleTwistIso_hom_toBase (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    (projectiveBundleTwistIso E L).hom ≫ X.projectiveBundleToBase E =
      X.projectiveBundleToBase (E ⊗ L.toQuasicoherent) :=
  (Category.assoc _ _ _).trans <|
    (congrArg ((relativeProjIsoOfIso (gradedSymmetricAlgebraTwistIso E L).symm).hom ≫ ·)
      (relativeProjTwistIso_hom_relativeProjToBase ((gradedSymmetricAlgebra X).obj E) L)).trans
      (relativeProjIsoOfIso_hom_relativeProjToBase (gradedSymmetricAlgebraTwistIso E L).symm)

/-- `projectiveBundleTwistIso` commutes with `projectiveBundleToBase` (inverse direction). -/
@[reassoc (attr := simp)]
theorem projectiveBundleTwistIso_inv_toBase (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    (projectiveBundleTwistIso E L).inv ≫ X.projectiveBundleToBase (E ⊗ L.toQuasicoherent) =
      X.projectiveBundleToBase E := by
  rw [Iso.inv_comp_eq, projectiveBundleTwistIso_hom_toBase]

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
