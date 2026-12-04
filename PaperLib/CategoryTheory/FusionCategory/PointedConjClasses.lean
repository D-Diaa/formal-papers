/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.ConjClassFunctoriality
public import PaperLib.CategoryTheory.FusionCategory.ConjugacyClasses
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric

import TauCeti.CategoryTheory.Monoidal.Pivotal.Simple

/-!
# Conjugacy Classes of Pointed Fusion Categories and `PointedGradedVec`

Proves that every conjugacy class in a pointed fusion category over `ℂ` (with commutative `SplitK0`)
has Frobenius–Perron dimension `1`, and gives explicit `PointedGradedVec` identifications:
central elements `CentralElements k (PointedGradedVec k G ω) ≃ₐ[k] (G → k)`, pointedness,
global Frobenius–Perron dimension `Nat.card G`, weak integrality, positive symmetric pivotal left
dimensions, and `ConjClassIndex ℂ (PointedGradedVec ℂ G 1) ≃ (G →* ℂˣ)` for finite abelian `G`.

## Main declarations

* `CategoryTheory.frobeniusPerronDim_conjClass_eq_one_of_isPointedFusion`:
  every conjugacy class in a pointed complex fusion category has `FPdim = 1`.
* `CategoryTheory.MonoidalCategory.PointedGradedVec.instFintypeSimpleClasses`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.instEssentiallySmall`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.centralElementsAlgEquivFun`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.isPointedFusion`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.frobeniusPerronDim_simpleObj`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.frobeniusPerronGlobalDim_eq_card`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.isWeaklyIntegral`:
  general `PointedGradedVec k G ω` invariants and central elements algebra.
* `CategoryTheory.MonoidalCategory.PointedGradedVec.leftDim_simpleObj_trivial`,
  `CategoryTheory.MonoidalCategory.PointedGradedVec.conjClassIndexEquivMonoidHom`:
  explicit conjugacy-class character identification for abelian `PointedGradedVec ℂ G 1`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti

universe w' v u

namespace CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

section PointedConjClass

/-- In any pointed pivotal fusion category over `ℂ` with commutative Grothendieck ring, every
conjugacy class has Frobenius–Perron dimension `1`. -/
theorem frobeniusPerronDim_conjClass_eq_one_of_isPointedFusion
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hpt : IsPointedFusion.{w'} ℂ C) (j : ConjClassIndex ℂ C) :
    frobeniusPerronDim.{w'} ℂ j.1.repr.1 = 1 := by
  classical
  have hcard : Fintype.card (ConjClassIndex ℂ C) = Fintype.card (SimpleClasses C) := by
    rw [← Module.finrank_eq_card_basis (primClassIdemBasis ℂ C hcomm),
      Module.finrank_eq_card_basis (irredCharBasis ℂ C)]
  have hadj_fp : frobeniusPerronDim.{w'} ℂ (adjointObj C) =
      (Fintype.card (SimpleClasses C) : ℝ) := by
    rw [adjointObj_def]
    change frobeniusPerronDim.{w'} ℂ ((Center.forget C).obj ((Center.induction ℂ C).obj (𝟙_ C))) =
      (Fintype.card (SimpleClasses C) : ℝ)
    rw [Center.frobeniusPerronDim_forget_induction,
      frobeniusPerronDim_tensorUnit, mul_one, frobeniusPerronGlobalDim_def]
    have hS (S : SimpleClasses C) : frobeniusPerronDim.{w'} ℂ S.repr ^ 2 = 1 := by
      rw [(isInvertibleSimpleClass_iff _ _).mp (hpt S), one_pow]
    simp_rw [hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hiso : adjointObj C ≅ ⨁ fun l : ConjClassIndex ℂ C ↦ l.1.repr.1 :=
    (Center.forget C).mapIso (adjointCenterObjIso ℂ C hcomm) ≪≫
      (Center.forget C).mapBiproduct (fun l : ConjClassIndex ℂ C ↦ l.1.repr)
  let e := Fintype.equivFin (ConjClassIndex ℂ C)
  let f : ConjClassIndex ℂ C → C := fun l ↦ l.1.repr.1
  let fFin : Fin (Fintype.card (ConjClassIndex ℂ C)) → C := fun i ↦ f (e.symm i)
  let eFin : (⨁ f) ≅ (⨁ fFin) :=
    have h_cast : ∀ {a b : ConjClassIndex ℂ C} (h : b = a),
        (eqToIso (congrArg f h)).hom ≫ biproduct.ι f a = biproduct.ι f b := by
      intro a b h; subst h; simp
    have h_castFin : ∀ {j k : Fin (Fintype.card (ConjClassIndex ℂ C))}
        (h : e.symm j = e.symm k) (hj : j = k),
        (eqToIso (congrArg f h)).hom ≫ biproduct.ι fFin k = biproduct.ι fFin j := by
      intro j k _ hj; subst hj; simp
    { hom := biproduct.desc fun l ↦
        (eqToIso (congrArg f (e.symm_apply_apply l).symm)).hom ≫ biproduct.ι fFin (e l)
      inv := biproduct.desc fun i ↦ biproduct.ι f (e.symm i)
      hom_inv_id := biproduct.hom_ext' _ _ fun l ↦ by
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id]
        exact h_cast (e.symm_apply_apply l).symm
      inv_hom_id := biproduct.hom_ext' _ _ fun i ↦ by
        simp only [biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id]
        exact h_castFin (e.symm_apply_apply (e.symm i)).symm (e.apply_symm_apply i).symm }
  have hsum : ∑ l : ConjClassIndex ℂ C, frobeniusPerronDim.{w'} ℂ l.1.repr.1 =
      (Fintype.card (ConjClassIndex ℂ C) : ℝ) := by
    rw [hcard, ← hadj_fp, frobeniusPerronDim_eq_of_iso ℂ (hiso ≪≫ eFin),
      ← SplitK0.frobeniusPerronChar_of, SplitK0.of_biproduct, map_sum]
    simp_rw [SplitK0.frobeniusPerronChar_of]
    exact (Equiv.sum_comp e.symm fun l ↦ frobeniusPerronDim.{w'} ℂ l.1.repr.1).symm
  have hge (l : ConjClassIndex ℂ C) : 1 ≤ frobeniusPerronDim.{w'} ℂ l.1.repr.1 := by
    refine one_le_frobeniusPerronDim ℂ fun hz ↦ ?_
    have hzC : IsZero l.1.repr := (IsZero.iff_id_eq_zero _).mpr <|
      Center.ext (f := 𝟙 l.1.repr) (g := 0) (by
        change 𝟙 l.1.repr.1 = 0; rw [(IsZero.iff_id_eq_zero _).mp hz])
    exact (Simple.not_isZero l.1.repr) hzC
  have hsum' : ∑ _l ∈ (Finset.univ : Finset (ConjClassIndex ℂ C)), (1 : ℝ) =
      ∑ l ∈ (Finset.univ : Finset (ConjClassIndex ℂ C)), frobeniusPerronDim.{w'} ℂ l.1.repr.1 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ((Finset.sum_eq_sum_iff_of_le fun l _ ↦ hge l).mp hsum' j (Finset.mem_univ j)).symm

end PointedConjClass

namespace MonoidalCategory.PointedGradedVec

section PointedVecResults

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G]
  {ω : NormalizedThreeCocycle G k}

/-- `Fintype` instance on simple classes of `PointedGradedVec k G ω` transported along
`simpleClassesEquiv`. -/
instance instFintypeSimpleClasses [Fintype G] [DecidableEq G] :
    Fintype (SimpleClasses (PointedGradedVec k G ω)) :=
  Fintype.ofEquiv G (simpleClassesEquiv (k := k) (ω := ω)).symm

/-- `PointedGradedVec k G ω` is essentially small in the universe `u` of `k`. -/
instance instEssentiallySmall [Finite G] :
    EssentiallySmall.{u} (PointedGradedVec k G ω) := by
  classical
  let _ := Fintype.ofFinite G
  exact essentiallySmall_of_fusion k (PointedGradedVec k G ω)

/-- For a finite group `G`, `CentralElements k (PointedGradedVec k G ω)` is `k`-algebra
isomorphic to the pointwise function algebra `G → k`. -/
def centralElementsAlgEquivFun [Fintype G] [DecidableEq G] :
    CentralElements k (PointedGradedVec k G ω) ≃ₐ[k] (G → k) :=
  (centralElementsAlgEquivPi k (PointedGradedVec k G ω)).trans
    { toFun := fun φ g ↦ φ ((simpleClassesEquiv (k := k) (ω := ω)).symm g)
      invFun := fun ψ S ↦ ψ (simpleClassesEquiv (k := k) (ω := ω) S)
      left_inv := fun φ ↦ funext fun S ↦ by simp
      right_inv := fun ψ ↦ funext fun g ↦ by simp
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

/-- `PointedGradedVec k G ω` is a pointed fusion category. -/
theorem isPointedFusion [Fintype G] [DecidableEq G] :
    IsPointedFusion.{u} k (PointedGradedVec k G ω) := by
  intro S
  rw [isInvertibleSimpleClass_iff_nonempty_iso_unit]
  let g := simpleClassesEquiv (k := k) (ω := ω) S
  have heq : S = SimpleClasses.classOf (simpleObj (k := k) (ω := ω) g) :=
    (simpleClassesEquiv.symm_apply_apply S).symm.trans
      (simpleClassesEquiv_symm_apply (k := k) (ω := ω) g)
  have hS : S.repr ≅ simpleObj g :=
    eqToIso (congrArg SimpleClasses.repr heq) ≪≫ SimpleClasses.classOfReprIso (simpleObj g)
  exact ⟨tensorIso hS (hS.rightAdjointMate.symm ≪≫ simpleObjDualIso g) ≪≫
    simpleObjTensorIso g g⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]; rfl)⟩

/-- Every simple object `simpleObj g` in `PointedGradedVec k G ω` has Frobenius–Perron dimension
`1`. -/
@[simp]
theorem frobeniusPerronDim_simpleObj [Fintype G] [DecidableEq G] (g : G) :
    frobeniusPerronDim.{u} k (simpleObj (k := k) (ω := ω) g) = 1 := by
  have h := (isInvertibleSimpleClass_iff k
    (SimpleClasses.classOf (simpleObj (k := k) (ω := ω) g))).mp (isPointedFusion _)
  rwa [frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso _)] at h

/-- Global Frobenius–Perron dimension of `PointedGradedVec k G ω` equals `Nat.card G`. -/
theorem frobeniusPerronGlobalDim_eq_card [Fintype G] [DecidableEq G] :
    frobeniusPerronGlobalDim.{u} k (PointedGradedVec k G ω) = (Nat.card G : ℝ) := by
  rw [frobeniusPerronGlobalDim_def, ← Equiv.sum_comp (simpleClassesEquiv (k := k) (ω := ω)).symm]
  simp_rw [simpleClassesEquiv_symm_apply,
    frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso _),
    frobeniusPerronDim_simpleObj, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]

/-- `PointedGradedVec k G ω` is weakly integral. -/
theorem isWeaklyIntegral [Fintype G] [DecidableEq G] :
    IsWeaklyIntegral.{u} k (PointedGradedVec k G ω) :=
  ⟨Nat.card G, frobeniusPerronGlobalDim_eq_card⟩

end PointedVecResults

section AbelianPointedVec

variable (G : Type v) [CommGroup G] [Fintype G] [DecidableEq G]

/-- Exposed symmetric monoidal structure on `PointedGradedVec ℂ G 1` reusing
`PointedGradedVec.instBraidedCategory`. -/
@[expose, instance_reducible]
def symmetricCategoryTrivial :
    SymmetricCategory (PointedGradedVec ℂ G
      (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) where
  symmetry X Y := by
    have hsymS : ∀ (S : PointedGradedVec ℂ G
          (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) [Simple S]
        (W : PointedGradedVec ℂ G
          (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle),
        (β_ S W).hom ≫ (β_ W S).hom = 𝟙 (S ⊗ W) := by
      intro S _ W
      refine (tensorLeft S).hom_ext_of_simple fun T _ t ↦ ?_
      change (S ◁ t) ≫ (β_ S W).hom ≫ (β_ W S).hom = (S ◁ t) ≫ 𝟙 (S ⊗ W)
      rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]
      suffices hST : (β_ S T).hom ≫ (β_ T S).hom = 𝟙 (S ⊗ T) by
        rw [← Category.assoc, hST, Category.id_comp, Category.comp_id]
      obtain ⟨g, ⟨eS⟩, _⟩ := existsUnique_iso_simpleObj S
      obtain ⟨h, ⟨eT⟩, _⟩ := existsUnique_iso_simpleObj T
      have hm : (eS.hom ⊗ₘ eT.hom) ≫
          ((β_ (simpleObj (k := ℂ) (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle)
            g) (simpleObj h)).hom ≫ (β_ (simpleObj h) (simpleObj g)).hom) =
          ((β_ S T).hom ≫ (β_ T S).hom) ≫ (eS.hom ⊗ₘ eT.hom) := by
        rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
          Category.assoc]
      have hmon : (β_ (simpleObj (k := ℂ)
            (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) g)
            (simpleObj h)).hom ≫
          (β_ (simpleObj h) (simpleObj g)).hom = 𝟙 _ := by
        simpa using monodromy_simpleObj (k := ℂ) (ac := AbelianThreeCocycle.trivial G ℂ) g h
      rw [hmon, Category.comp_id, ← Category.id_comp (eS.hom ⊗ₘ eT.hom)] at hm
      exact (cancel_mono (eS.hom ⊗ₘ eT.hom)).mp hm.symm
    refine (tensorRight Y).hom_ext_of_simple fun S _ s ↦ ?_
    change (s ▷ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom = (s ▷ Y) ≫ 𝟙 (X ⊗ Y)
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
      ← Category.assoc, hsymS S Y, Category.id_comp, Category.comp_id]

variable {G}

/-- In `PointedGradedVec ℂ G` with trivial abelian 3-cocycle under the symmetric pivotal structure,
every simple object has left dimension `1 • 𝟙`. -/
theorem leftDim_simpleObj_trivial (g : G) :
    let _ := symmetricCategoryTrivial G
    TauCeti.leftDim (simpleObj (k := ℂ)
      (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) g) =
      (1 : ℂ) • 𝟙 (𝟙_ (PointedGradedVec ℂ G
        (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle)) := by
  let _ := symmetricCategoryTrivial G
  let _ := symmetricPivotalCategory (C := PointedGradedVec ℂ G
    (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle)
  dsimp only
  rw [← TauCeti.leftTrace_id, TauCeti.leftTrace_eq_braiding, whiskerLeft_id, Category.id_comp,
    coev_comp_braiding_comp_eval_simpleObj (k := ℂ) (ac := AbelianThreeCocycle.trivial G ℂ) g]
  simp

/-- For a finite abelian group `G`, conjugacy class indices of `PointedGradedVec ℂ G 1` identify
canonically with group characters `G →* ℂˣ`. -/
def conjClassIndexEquivMonoidHom :
    ConjClassIndex ℂ (PointedGradedVec ℂ G
      (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) ≃ (G →* ℂˣ) := by
  let _ := symmetricCategoryTrivial G
  let _ := symmetricPivotalCategory (C := PointedGradedVec ℂ G
    (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle)
  let C := PointedGradedVec ℂ G (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle
  have hPU : IsPseudoUnitary.{0} C :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ by
      obtain ⟨g, ⟨e⟩, _⟩ := existsUnique_iso_simpleObj X
      rw [TauCeti.leftDim_congr e, leftDim_simpleObj_trivial g,
        frobeniusPerronDim_eq_of_iso ℂ e, frobeniusPerronDim_simpleObj, Complex.ofReal_one]
  have hdim : TauCeti.globalDim C ≠ 0 := Center.globalDim_ne_zero_of_isPseudoUnitary
  let _ := Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero ℂ hdim
  let _ := Center.finite_simpleClasses_of_globalDim_ne_zero ℂ hdim
  have hcomm : ∀ x y : SplitK0.{0} C, x * y = y * x := fun x y ↦ mul_comm x y
  classical
  have hmul_irred (g h : G) :
      irredChar ℂ (simpleClassesEquiv.symm g : SimpleClasses C) *
          irredChar ℂ (simpleClassesEquiv.symm h : SimpleClasses C) =
        irredChar ℂ (simpleClassesEquiv.symm (g * h) : SimpleClasses C) := by
    rw [irredChar_mul]
    have hcoeff (U : SimpleClasses C) :
        fusionCoeff ℂ (simpleClassesEquiv.symm g : SimpleClasses C)
          (simpleClassesEquiv.symm h : SimpleClasses C) U =
          if U = simpleClassesEquiv.symm (g * h) then 1 else 0 := by
      rw [fusionCoeff_eq_simpleMultiplicities ℂ, simpleClassesEquiv_symm_apply,
        simpleClassesEquiv_symm_apply, simpleClassesEquiv_symm_apply]
      have hiso : (SimpleClasses.classOf (simpleObj (k := ℂ)
            (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) g)).repr ⊗
          (SimpleClasses.classOf (simpleObj (k := ℂ)
            (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) h)).repr ≅
          simpleObj (k := ℂ)
            (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) (g * h) :=
        tensorIso (SimpleClasses.classOfReprIso _) (SimpleClasses.classOfReprIso _) ≪≫
          simpleObjTensorIso g h
      rw [simpleMultiplicities_eq_of_iso hiso, simpleMultiplicities_simple, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single (simpleClassesEquiv.symm (g * h) : SimpleClasses C)]
    · simp
    · intro U _ hU; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, Nat.cast_zero, zero_smul]
    · simp
  have hone_irred : irredChar ℂ (simpleClassesEquiv.symm (1 : G) : SimpleClasses C) = 1 := by
    rw [simpleClassesEquiv_symm_apply]
    have heq : SimpleClasses.classOf (simpleObj (k := ℂ)
        (ω := (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle) 1) =
        SimpleClasses.classOf (𝟙_ C) := rfl
    rw [heq, irredChar_unit]
  let algOfHom (ψ : G →* ℂˣ) : ClassFunctions ℂ C →ₐ[ℂ] ℂ :=
    AlgHom.ofLinearMap
      ((irredCharBasis ℂ C).constr ℂ fun S ↦ (ψ (simpleClassesEquiv S) : ℂ))
      (by
        rw [← hone_irred, ← irredCharBasis_apply ℂ (simpleClassesEquiv.symm (1 : G)),
          Module.Basis.constr_basis, Equiv.apply_symm_apply, map_one, Units.val_one])
      (by
        have hbilin : LinearMap.compr₂ (LinearMap.mul ℂ (ClassFunctions ℂ C))
              ((irredCharBasis ℂ C).constr ℂ fun S ↦ (ψ (simpleClassesEquiv S) : ℂ)) =
            LinearMap.compl₁₂ (LinearMap.mul ℂ ℂ)
              ((irredCharBasis ℂ C).constr ℂ fun S ↦ (ψ (simpleClassesEquiv S) : ℂ))
              ((irredCharBasis ℂ C).constr ℂ fun S ↦ (ψ (simpleClassesEquiv S) : ℂ)) := by
          refine (irredCharBasis ℂ C).ext fun S ↦ (irredCharBasis ℂ C).ext fun T ↦ ?_
          obtain ⟨g, rfl⟩ := simpleClassesEquiv.symm.surjective S
          obtain ⟨h, rfl⟩ := simpleClassesEquiv.symm.surjective T
          simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
            irredCharBasis_apply]
          rw [hmul_irred, ← irredCharBasis_apply ℂ (simpleClassesEquiv.symm (g * h)),
            ← irredCharBasis_apply ℂ (simpleClassesEquiv.symm g),
            ← irredCharBasis_apply ℂ (simpleClassesEquiv.symm h),
            Module.Basis.constr_basis, Module.Basis.constr_basis, Module.Basis.constr_basis]
          simp [map_mul]
        exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y)
  have halg_apply (ψ : G →* ℂˣ) (S : SimpleClasses C) :
      algOfHom ψ (irredChar ℂ S) = (ψ (simpleClassesEquiv S) : ℂ) := by
    change ((irredCharBasis ℂ C).constr ℂ _) (irredChar ℂ S) = _
    rw [← irredCharBasis_apply ℂ S, Module.Basis.constr_basis]
  let mkHom (j : ConjClassIndex ℂ C) : G →* ℂˣ :=
    { toFun := fun g ↦ Units.mk0 (classFuncChar ℂ C hcomm j
        (irredChar ℂ (simpleClassesEquiv.symm g : SimpleClasses C))) <| by
          intro h0
          have hm := congrArg (classFuncChar ℂ C hcomm j) (hmul_irred g g⁻¹)
          rw [map_mul, h0, zero_mul, mul_inv_cancel, hone_irred, map_one] at hm
          exact one_ne_zero hm.symm
      map_one' := Units.ext <| by
        simp only [Units.val_mk0, Units.val_one]
        rw [hone_irred, map_one]
      map_mul' := fun g h ↦ Units.ext <| by
        simp only [Units.val_mk0, Units.val_mul, ← map_mul, hmul_irred] }
  exact
    { toFun := mkHom
      invFun := fun ψ ↦ (existsUnique_conjClassIndex_of_algHom ℂ C hcomm (algOfHom ψ)).choose
      left_inv := fun j ↦ by
        have huniq := existsUnique_conjClassIndex_of_algHom ℂ C hcomm (algOfHom (mkHom j))
        have heq_lin : (algOfHom (mkHom j)).toLinearMap =
            (classFuncChar ℂ C hcomm j).toLinearMap :=
          (irredCharBasis ℂ C).ext fun S ↦ by
            simp only [AlgHom.toLinearMap_apply, irredCharBasis_apply, halg_apply]
            change classFuncChar ℂ C hcomm j
                (irredChar ℂ (simpleClassesEquiv.symm (simpleClassesEquiv S))) = _
            simp
        have heq : algOfHom (mkHom j) = classFuncChar ℂ C hcomm j :=
          AlgHom.ext fun x ↦ LinearMap.congr_fun heq_lin x
        exact huniq.unique huniq.choose_spec.1 heq
      right_inv := fun ψ ↦ by
        ext g
        have hj := (existsUnique_conjClassIndex_of_algHom ℂ C hcomm (algOfHom ψ)).choose_spec.1
        have hval := DFunLike.congr_fun hj
          (irredChar ℂ (simpleClassesEquiv.symm g : SimpleClasses C))
        rw [halg_apply, Equiv.apply_symm_apply] at hval
        exact hval.symm }

end AbelianPointedVec

end MonoidalCategory.PointedGradedVec

end CategoryTheory
