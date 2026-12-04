module

public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.Map

/-!
# Coefficient Functoriality of Cellular Chain Complexes

This module develops covariant functoriality of cellular chain groups and cellular chain complexes
in the coefficient object of an abelian category possessing coproducts indexed by types in the
ambient universe, without requiring any ring structure or finiteness assumption on the relative CW
complex. It further proves compatibility of coefficient morphisms with the characteristic-map
coproduct summand identifications, induced chain maps of cellular maps, and the cellular-to-singular
homology comparison isomorphisms.

## Main declarations

- `TauCeti.cellularChainGroupCoeffMap`, `TauCeti.cellularChainComplexCoeffMap`,
  `TauCeti.cellularChainComplexCoeffFunctor`,
  `TauCeti.instAdditiveCellularChainComplexCoeffFunctor`: covariant coefficient morphisms on
  cellular chain groups and cellular chain complexes, assembling into an additive functor
  `A ⥤ ChainComplex A ℕ`.
- `TauCeti.ι_cellularChainGroupIso_inv_comp_cellularChainGroupCoeffMap`,
  `TauCeti.cellularChainGroupCoeffMap_comp_cellularChainGroupIso_hom`: compatibility of coefficient
  morphisms with characteristic-map coproduct summand inclusions.
- `TauCeti.cellularChainGroupMap_comp_coeffMap`, `TauCeti.cellularChainComplexMap_comp_coeffMap`:
  commutation of cellular map functoriality with coefficient functoriality.
- `TauCeti.cellularCyclesIso_hom_coeff_naturality`,
  `TauCeti.cellularHomologyIso_hom_coeff_naturality`,
  `TauCeti.cellularSingularHomologyIso_hom_coeff_naturality`: naturality of the cellular cycle,
  skeletal homology, and cellular-to-singular homology comparison isomorphisms in the coefficient
  morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module Topology Topology.RelCWComplex
  HomologicalComplex

universe w v u

namespace TauCeti

/-- Every real vector space is uniquely divisible (as a torsion-free `ℝ`-module). -/
private local instance instHasUniqueDivOfModuleReal {E : Type*} [AddCommGroup E] [Module ℝ E] :
    HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

/-! ### Internal relative and reduced singular coefficient naturality -/

section InternalCoeffNaturality

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

private lemma ssetPair_chainComplexFunctor_additive :
    (SSetPair.chainComplexFunctor.{w} A).Additive where
  map_add {_ _} f g := by
    rw [← cancel_epi ((SSetPair.chainComplexFunctorπ A).app _), Preadditive.comp_add,
      ← (SSetPair.chainComplexFunctorπ A).naturality (f + g),
      ← (SSetPair.chainComplexFunctorπ A).naturality f,
      ← (SSetPair.chainComplexFunctorπ A).naturality g]
    have : (SSetPair.chainComplexFunctorRight A).Additive :=
      inferInstanceAs
        (SSet.chainComplexFunctor.{w} A ⋙
          (Functor.whiskeringLeft ..).obj (SSetPair.forget ⋙ Arrow.rightFunc)).Additive
    rw [Functor.map_add, Preadditive.add_comp]

private def topPairSingularHomologyCoeffMap (P : TopPair.{w}) {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    P.singularHomology R n ⟶ P.singularHomology R' n :=
  homologyMap (((SSetPair.chainComplexFunctor A).map φ).app (TopPair.toSSetPair.obj P)) n

@[reassoc]
private lemma topPair_singularHomologyMap_coeff_naturality {P P' : TopPair.{w}} (f : P ⟶ P')
    {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    TopPair.singularHomologyMap f R n ≫ topPairSingularHomologyCoeffMap P' φ n =
      topPairSingularHomologyCoeffMap P φ n ≫ TopPair.singularHomologyMap f R' n := by
  dsimp [TopPair.singularHomologyMap, SSetPair.homologyMap, topPairSingularHomologyCoeffMap]
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (homologyMap · n)
    (((SSetPair.chainComplexFunctor A).map φ).naturality (TopPair.toSSetPair.map f))

@[reassoc]
private lemma topTriple_singularHomologyδ_coeff_naturality (T : TopTriple.{w}) {R R' : A}
    (φ : R ⟶ R') (n m : ℕ) (h : m + 1 = n := by lia) :
    T.singularHomologyδ R n m h ≫
        topPairSingularHomologyCoeffMap (TopTriple.innerPair.obj T) φ m =
      topPairSingularHomologyCoeffMap (TopTriple.outerPair.obj T) φ n ≫
        T.singularHomologyδ R' n m h := by
  rw [T.singularHomologyδ_def R n m h, T.singularHomologyδ_def R' n m h]
  exact HomologySequence.δ_naturality
    { τ₁ := ((SSetPair.chainComplexFunctor A).map φ).app
        (TopPair.toSSetPair.obj (TopTriple.innerPair.obj T))
      τ₂ := ((SSetPair.chainComplexFunctor A).map φ).app
        (TopPair.toSSetPair.obj (TopTriple.totalPair.obj T))
      τ₃ := ((SSetPair.chainComplexFunctor A).map φ).app
        (TopPair.toSSetPair.obj (TopTriple.outerPair.obj T))
      comm₁₂ := (((SSetPair.chainComplexFunctor A).map φ).naturality
        (TopPair.toSSetPair.map (TopTriple.innerToTotal.app T))).symm
      comm₂₃ := (((SSetPair.chainComplexFunctor A).map φ).naturality
        (TopPair.toSSetPair.map (TopTriple.totalToOuter.app T))).symm }
    (T.shortExact_singularChainComplexShortComplex R)
    (T.shortExact_singularChainComplexShortComplex R') n m (by simpa)

private lemma ιHomology₀_coeff_naturality {K : SSet.{w}} {R R' : A} (φ : R ⟶ R')
    (y : K.obj (Opposite.op (SimplexCategory.mk 0))) :
    SSet.ιHomology₀ R y ≫ homologyMap (((SSet.chainComplexFunctor A).map φ).app K) 0 =
      φ ≫ SSet.ιHomology₀ R' y := by
  rw [SSet.ιHomology₀_def, SSet.ιHomology₀_def, Category.assoc,
    homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((K.chainComplex R').iCycles 0)]; simp

private lemma singularHomology₀Section_coeff_naturality {X : TopCat.{w}} {R R' : A} (φ : R ⟶ R')
    (x : X) :
    singularHomology₀Section R x ≫ ((singularHomologyFunctor A 0).map φ).app X =
      φ ≫ singularHomology₀Section R' x := by
  rw [singularHomology₀Section_def, singularHomology₀Section_def]
  exact ιHomology₀_coeff_naturality φ (TopCat.toSSetObj₀Equiv.symm x)

private lemma singularHomology₀ε_coeff_naturality {X : TopCat.{w}} {R R' : A} (φ : R ⟶ R') :
    ((singularHomologyFunctor A 0).map φ).app X ≫ X.singularHomology₀ε R' =
      X.singularHomology₀ε R ≫ φ := by
  apply singularHomology₀_hom_ext R; intro x
  rw [← Category.assoc, singularHomology₀Section_coeff_naturality, Category.assoc,
    singularHomology₀Section_singularHomology₀ε, Category.comp_id,
    singularHomology₀Section_singularHomology₀ε_assoc]

private def reducedSingularHomologyCoeffMap (X : TopCat.{w}) {R R' : A} (φ : R ⟶ R') :
    (k : ℕ) → (reducedSingularHomologyFunctor R k).obj X ⟶
      (reducedSingularHomologyFunctor R' k).obj X
  | 0 => eqToHom (reducedSingularHomologyFunctor_zero_obj R X) ≫
      kernel.map _ _ (((singularHomologyFunctor A 0).map φ).app X) φ
        (singularHomology₀ε_coeff_naturality φ).symm ≫
      eqToHom (reducedSingularHomologyFunctor_zero_obj R' X).symm
  | k + 1 => eqToHom (Functor.congr_obj (reducedSingularHomologyFunctor_succ R k) X) ≫
      ((singularHomologyFunctor A (k + 1)).map φ).app X ≫
      eqToHom (Functor.congr_obj (reducedSingularHomologyFunctor_succ R' k) X).symm

@[reassoc]
private lemma reducedSingularHomologyCoeffMap_comp_ι {X : TopCat.{w}} {R R' : A} (φ : R ⟶ R')
    (k : ℕ) :
    reducedSingularHomologyCoeffMap X φ k ≫ (reducedSingularHomologyι R' k).app X =
      (reducedSingularHomologyι R k).app X ≫ ((singularHomologyFunctor A k).map φ).app X := by
  cases k <;> simp [reducedSingularHomologyCoeffMap]

@[reassoc]
private lemma reducedSingularHomology_map_comp_coeffMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    {R R' : A} (φ : R ⟶ R') (k : ℕ) :
    (reducedSingularHomologyFunctor R k).map f ≫ reducedSingularHomologyCoeffMap Y φ k =
      reducedSingularHomologyCoeffMap X φ k ≫ (reducedSingularHomologyFunctor R' k).map f := by
  rw [← cancel_mono ((reducedSingularHomologyι R' k).app Y), Category.assoc,
    reducedSingularHomologyCoeffMap_comp_ι, (reducedSingularHomologyι R k).naturality_assoc,
    Category.assoc, (reducedSingularHomologyι R' k).naturality,
    reducedSingularHomologyCoeffMap_comp_ι_assoc]
  exact congrArg (((reducedSingularHomologyι R k).app X) ≫ ·)
    (((singularHomologyFunctor A k).map φ).naturality f)

private lemma topCat_reducedMayerVietorisδ_coeff_naturality {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {R R' : A} (φ : R ⟶ R') (k : ℕ) :
    TopCat.reducedMayerVietorisδ R hU hV hUV k ≫
        reducedSingularHomologyCoeffMap (TopCat.of ↥(U ∩ V)) φ k =
      homologyMap (((SSet.chainComplexFunctor A).map φ).app (TopCat.toSSet.obj X)) (k + 1) ≫
        TopCat.reducedMayerVietorisδ R' hU hV hUV k := by
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V
  have hsq : SSet.mayerVietorisδ R sq (k + 1) k rfl ≫
      homologyMap (((SSet.chainComplexFunctor A).map φ).app _) k =
      homologyMap (((SSet.chainComplexFunctor A).map φ).app _) (k + 1) ≫
        SSet.mayerVietorisδ R' sq (k + 1) k rfl := by
    let ψ : (sq.map ((SSet.chainComplexFunctor A).obj R)).shortComplex ⟶
        (sq.map ((SSet.chainComplexFunctor A).obj R')).shortComplex :=
      { τ₁ := ((SSet.chainComplexFunctor A).map φ).app _
        τ₂ := biprod.map (((SSet.chainComplexFunctor A).map φ).app _)
            (((SSet.chainComplexFunctor A).map φ).app _)
        τ₃ := ((SSet.chainComplexFunctor A).map φ).app _
        comm₁₂ := by
          change _ ≫ biprod.lift (SSet.chainComplexMap _ R') (-SSet.chainComplexMap _ R') =
            biprod.lift (SSet.chainComplexMap _ R) (-SSet.chainComplexMap _ R) ≫ _
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
            exact (((SSet.chainComplexFunctor A).map φ).naturality _).symm
          · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
              Preadditive.comp_neg, Preadditive.neg_comp]
            exact congrArg Neg.neg (((SSet.chainComplexFunctor A).map φ).naturality _).symm
        comm₂₃ := by
          change _ ≫ biprod.desc (SSet.chainComplexMap _ R') (SSet.chainComplexMap _ R') =
            biprod.desc (SSet.chainComplexMap _ R) (SSet.chainComplexMap _ R) ≫ _
          apply biprod.hom_ext'
          · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
            exact (((SSet.chainComplexFunctor A).map φ).naturality _).symm
          · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
            exact (((SSet.chainComplexFunctor A).map φ).naturality _).symm }
    rw [SSet.mayerVietorisδ_def R sq (k + 1) k rfl, SSet.mayerVietorisδ_def R' sq (k + 1) k rfl]
    exact HomologySequence.δ_naturality ψ (SSet.shortExact_mayerVietorisShortComplex R sq)
      (SSet.shortExact_mayerVietorisShortComplex R' sq) (k + 1) k rfl
  have hmv : TopCat.mayerVietorisδ R hU hV hUV (k + 1) k rfl ≫
      homologyMap (((SSet.chainComplexFunctor A).map φ).app
        (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))) k =
      homologyMap (((SSet.chainComplexFunctor A).map φ).app (TopCat.toSSet.obj X)) (k + 1) ≫
        TopCat.mayerVietorisδ R' hU hV hUV (k + 1) k rfl := by
    have := isIso_homologyMap_smallSingularChainι R ![U, V] (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV) (k + 1)
    rw [← cancel_epi (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R (k + 1)),
      TopCat.homologyMap_ι_comp_mayerVietorisδ_assoc R hU hV hUV (k + 1) k rfl]
    have hcomm : SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R (k + 1) ≫
        homologyMap (((SSet.chainComplexFunctor A).map φ).app (TopCat.toSSet.obj X)) (k + 1) =
      homologyMap (((SSet.chainComplexFunctor A).map φ).app
        (X.smallSingularSubcomplex ![U, V] : SSet)) (k + 1) ≫
        SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R' (k + 1) := by
      dsimp [SSet.homologyMap]; rw [← homologyMap_comp, ← homologyMap_comp]
      exact congrArg (homologyMap · (k + 1))
        (((SSet.chainComplexFunctor A).map φ).naturality (X.smallSingularSubcomplex ![U, V]).ι)
    rw [← Category.assoc, hcomm, Category.assoc,
      TopCat.homologyMap_ι_comp_mayerVietorisδ R' hU hV hUV (k + 1) k rfl]
    exact hsq
  have hmono : Mono ((reducedSingularHomologyι R' k).app (TopCat.of ↥(U ∩ V))) := inferInstance
  apply hmono.right_cancellation
  have lhs := Category.assoc (TopCat.reducedMayerVietorisδ R hU hV hUV k)
    (reducedSingularHomologyCoeffMap (TopCat.of ↥(U ∩ V)) φ k)
    ((reducedSingularHomologyι R' k).app (TopCat.of ↥(U ∩ V)))
  rw [reducedSingularHomologyCoeffMap_comp_ι, ← Category.assoc,
    TopCat.reducedMayerVietorisδ_comp_ι] at lhs
  have rhs := Category.assoc
    (homologyMap (((SSet.chainComplexFunctor A).map φ).app (TopCat.toSSet.obj X)) (k + 1))
    (TopCat.reducedMayerVietorisδ R' hU hV hUV k)
    ((reducedSingularHomologyι R' k).app (TopCat.of ↥(U ∩ V)))
  rw [TopCat.reducedMayerVietorisδ_comp_ι] at rhs
  exact lhs.trans (hmv.trans rhs.symm)

private lemma reducedSingularHomologySphereIso_hom_coeff_naturality
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) {R R' : A} (φ : R ⟶ R') :
    reducedSingularHomologyCoeffMap (TopCat.of (sphere (0 : E) 1)) φ n ≫
        (reducedSingularHomologySphereIso R' b).hom =
      (reducedSingularHomologySphereIso R b).hom ≫ φ := by
  induction n generalizing E with
  | zero =>
    have hE : finrank ℝ E = 1 := by simp [finrank_eq_card_basis b.toBasis]
    have hzero : (reducedSingularHomologySphereZeroIso R hE ⟨b 0, by simp⟩).inv ≫
        reducedSingularHomologyCoeffMap (TopCat.of (sphere (0 : E) 1)) φ 0 =
        φ ≫ (reducedSingularHomologySphereZeroIso R' hE ⟨b 0, by simp⟩).inv := by
      rw [← cancel_mono ((reducedSingularHomologyι R' 0).app (TopCat.of (sphere (0 : E) 1))),
        Category.assoc, reducedSingularHomologyCoeffMap_comp_ι,
        reducedSingularHomologySphereZeroIso_inv_ι_assoc, Preadditive.sub_comp,
        singularHomology₀Section_coeff_naturality, singularHomology₀Section_coeff_naturality,
        Category.assoc, reducedSingularHomologySphereZeroIso_inv_ι, Preadditive.comp_sub]
    rw [reducedSingularHomologySphereIso_zero, reducedSingularHomologySphereIso_zero,
      ← cancel_epi (reducedSingularHomologySphereZeroIso R hE ⟨b 0, by simp⟩).inv,
      Iso.inv_hom_id_assoc, reassoc_of% hzero, Iso.inv_hom_id, Category.comp_id]
  | succ n ih =>
    let p : sphere (0 : E) 1 := ⟨b (Fin.last (n + 1)), by simp⟩
    have hsucc : reducedSingularHomologyCoeffMap (TopCat.of (sphere (0 : E) 1)) φ (n + 1) ≫
        (reducedSingularHomologySphereSuccIso R' p n).hom =
        (reducedSingularHomologySphereSuccIso R p n).hom ≫
          reducedSingularHomologyCoeffMap (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) φ n := by
      have h1 := reducedSingularHomologyCoeffMap_comp_ι
        (X := TopCat.of (sphere (0 : E) 1)) φ (n + 1)
      have h2 := topCat_reducedMayerVietorisδ_coeff_naturality
        (X := TopCat.of (sphere (0 : E) 1)) (U := {p}ᶜ) (V := {-p}ᶜ)
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg one_ne_zero p) φ n
      have h3 := reducedSingularHomology_map_comp_coeffMap
        (TopCat.ofHom (equatorHomotopyEquiv p).toFun) φ n
      rw [reducedSingularHomologySphereSuccIso_hom, reducedSingularHomologySphereSuccIso_hom]
      refine ((Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans (Category.assoc _ _ _))).trans ?_
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((h2.symm =≫ _).trans (Category.assoc _ _ _)))).trans ?_
      exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h3.symm)).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
    rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_succ,
      Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hsucc, Category.assoc, ih, Category.assoc]

@[reassoc]
private lemma singularHomologyDiskBoundaryPairIso_inv_coeff_naturality (n : ℕ) {R R' : A}
    (φ : R ⟶ R') :
    (singularHomologyDiskBoundaryPairIso R n).inv ≫
        topPairSingularHomologyCoeffMap (diskBoundaryPair.{w} n) φ n =
      φ ≫ (singularHomologyDiskBoundaryPairIso R' n).inv := by
  rw [← cancel_mono (singularHomologyDiskBoundaryPairIso R' n).hom, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  suffices hhom : topPairSingularHomologyCoeffMap (diskBoundaryPair.{w} n) φ n ≫
      (singularHomologyDiskBoundaryPairIso R' n).hom =
      (singularHomologyDiskBoundaryPairIso R n).hom ≫ φ by
    rw [hhom, Iso.inv_hom_id_assoc]
  cases n with
  | zero =>
    rw [singularHomologyDiskBoundaryPairIso_zero_hom, singularHomologyDiskBoundaryPairIso_zero_hom]
    have hepi : Epi ((diskBoundaryPair.{w} 0).singularHomologyπ R 0) := inferInstance
    apply hepi.left_cancellation
    let εR : (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right.homology R 0 ⟶ R :=
      (TopCat.disk.{w} 0).singularHomology₀ε R
    let εR' : (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right.homology R' 0 ⟶ R' :=
      (TopCat.disk.{w} 0).singularHomology₀ε R'
    have hπ : (diskBoundaryPair.{w} 0).singularHomologyπ R 0 ≫
        topPairSingularHomologyCoeffMap (diskBoundaryPair.{w} 0) φ 0 =
        homologyMap (((SSet.chainComplexFunctor A).map φ).app
          (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right) 0 ≫
          (diskBoundaryPair.{w} 0).singularHomologyπ R' 0 := by
      dsimp [TopPair.singularHomologyπ, SSetPair.homologyπ, topPairSingularHomologyCoeffMap]
      have h := (congrArg (fun η ↦ η.app (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)))
        ((SSetPair.chainComplexFunctorπ A).naturality φ)).symm
      exact (homologyMap_comp _ _ 0).symm.trans
        ((congrArg (homologyMap · 0) h).trans (homologyMap_comp _ _ 0))
    have hε := singularHomology₀ε_coeff_naturality (X := TopCat.disk.{w} 0) φ
    have lhs := (Category.assoc ((diskBoundaryPair.{w} 0).singularHomologyπ R 0)
        (topPairSingularHomologyCoeffMap (diskBoundaryPair.{w} 0) φ 0)
        (inv ((diskBoundaryPair.{w} 0).singularHomologyπ R' 0) ≫ εR')).symm.trans
      ((hπ =≫ (inv ((diskBoundaryPair.{w} 0).singularHomologyπ R' 0) ≫ εR')).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (IsIso.hom_inv_id_assoc ((diskBoundaryPair.{w} 0).singularHomologyπ R' 0) εR'))))
    have rhs := (Category.assoc ((diskBoundaryPair.{w} 0).singularHomologyπ R 0)
        (inv ((diskBoundaryPair.{w} 0).singularHomologyπ R 0) ≫ εR) φ).symm.trans
      (IsIso.hom_inv_id_assoc ((diskBoundaryPair.{w} 0).singularHomologyπ R 0) εR =≫ φ)
    exact lhs.trans (hε.trans rhs.symm)
  | succ m =>
    rw [singularHomologyDiskBoundaryPairIso_succ_hom, singularHomologyDiskBoundaryPairIso_succ_hom]
    let P := diskBoundaryPair.{w} (m + 1)
    have h1 : P.reducedSingularHomologyδ R m ≫ reducedSingularHomologyCoeffMap P.snd φ m =
        topPairSingularHomologyCoeffMap P φ (m + 1) ≫ P.reducedSingularHomologyδ R' m := by
      rw [← cancel_mono ((reducedSingularHomologyι R' m).app P.snd), Category.assoc,
        reducedSingularHomologyCoeffMap_comp_ι, TopPair.reducedSingularHomologyδ_comp_ι_assoc,
        Category.assoc, TopPair.reducedSingularHomologyδ_comp_ι]
      exact HomologySequence.δ_naturality
        { τ₁ := ((SSet.chainComplexFunctor A).map φ).app (TopPair.toSSetPair.obj P).left
          τ₂ := ((SSet.chainComplexFunctor A).map φ).app (TopPair.toSSetPair.obj P).right
          τ₃ := ((SSetPair.chainComplexFunctor A).map φ).app (TopPair.toSSetPair.obj P)
          comm₁₂ := (((SSet.chainComplexFunctor A).map φ).naturality
            (TopPair.toSSetPair.obj P).hom).symm
          comm₂₃ := congrArg (fun η ↦ η.app (TopPair.toSSetPair.obj P))
            ((SSetPair.chainComplexFunctorπ A).naturality φ) }
        ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex R)
        ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex R') (m + 1) m (by simp)
    have h2 : reducedSingularHomologyCoeffMap (TopCat.sphere.{w} m) φ m ≫
        (reducedSingularHomologyTopCatSphereIso R' m).hom =
        (reducedSingularHomologyTopCatSphereIso R m).hom ≫ φ := by
      have ha := reducedSingularHomology_map_comp_coeffMap
        (TopCat.ofHom (diskBoundaryHomeomorph (m + 1)).toHomotopyEquiv.toFun) φ m
      have hb := reducedSingularHomologySphereIso_hom_coeff_naturality
        ((EuclideanSpace.basisFun (ULift.{w} (Fin (m + 1))) ℝ).reindex Equiv.ulift) φ
      rw [reducedSingularHomologyTopCatSphereIso_hom, reducedSingularHomologyTopCatSphereIso_hom]
      exact ((Category.assoc _ _ _).symm.trans ((ha.symm =≫ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hb)))).trans (Category.assoc _ _ _).symm
    exact ((Category.assoc _ _ _).symm.trans ((h1.symm =≫ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm

end InternalCoeffNaturality

/-! ### 1. Coefficient functoriality of cellular chains -/

section CoeffFunctor

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- The morphism `C_n^{\mathrm{cell}}(C, D; φ) : C_n^{\mathrm{cell}}(C, D; R) ⟶
C_n^{\mathrm{cell}}(C, D; R')` induced on the degree-`n` cellular chain group by a morphism
`φ : R ⟶ R'` in `A`. -/
def cellularChainGroupCoeffMap {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    cellularChainGroup C R n ⟶ cellularChainGroup C R' n :=
  homologyMap (((SSetPair.chainComplexFunctor A).map φ).app
    (TopPair.toSSetPair.obj (skeletonPair C n))) n

/-- Definitional unfolding of `TauCeti.cellularChainGroupCoeffMap`. -/
lemma cellularChainGroupCoeffMap_def {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    cellularChainGroupCoeffMap C φ n =
      homologyMap (((SSetPair.chainComplexFunctor A).map φ).app
        (TopPair.toSSetPair.obj (skeletonPair C n))) n :=
  rfl

/-- `cellularChainGroupCoeffMap` sends the identity coefficient morphism to the identity. -/
@[simp, grind =]
lemma cellularChainGroupCoeffMap_id (R : A) (n : ℕ) :
    cellularChainGroupCoeffMap C (𝟙 R) n = 𝟙 (cellularChainGroup C R n) := by
  simp [cellularChainGroupCoeffMap]

/-- `cellularChainGroupCoeffMap` preserves composition of coefficient morphisms. -/
@[reassoc]
lemma cellularChainGroupCoeffMap_comp {R R' R'' : A} (φ : R ⟶ R') (ψ : R' ⟶ R'') (n : ℕ) :
    cellularChainGroupCoeffMap C (φ ≫ ψ) n =
      cellularChainGroupCoeffMap C φ n ≫ cellularChainGroupCoeffMap C ψ n := by
  simp [cellularChainGroupCoeffMap, ← homologyMap_comp]

/-- `cellularChainGroupCoeffMap` sends the zero coefficient morphism to zero. -/
@[simp, grind =]
lemma cellularChainGroupCoeffMap_zero (R R' : A) (n : ℕ) :
    cellularChainGroupCoeffMap C (0 : R ⟶ R') n = 0 := by
  have := ssetPair_chainComplexFunctor_additive (A := A)
  simp [cellularChainGroupCoeffMap, Functor.map_zero]

/-- `cellularChainGroupCoeffMap` is additive in the coefficient morphism. -/
lemma cellularChainGroupCoeffMap_add {R R' : A} (φ ψ : R ⟶ R') (n : ℕ) :
    cellularChainGroupCoeffMap C (φ + ψ) n =
      cellularChainGroupCoeffMap C φ n + cellularChainGroupCoeffMap C ψ n := by
  have := ssetPair_chainComplexFunctor_additive (A := A)
  simp [cellularChainGroupCoeffMap, Functor.map_add, homologyMap_add]

/-- Cellular chain-group coefficient morphisms commute with the cellular differential. -/
@[reassoc]
theorem cellularChainGroupCoeffMap_comp_cellularDifferential {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    cellularChainGroupCoeffMap C φ (n + 1) ≫ cellularDifferential C R' n =
      cellularDifferential C R n ≫ cellularChainGroupCoeffMap C φ n := by
  rw [cellularDifferential_eq_singularHomologyδ, cellularDifferential_eq_singularHomologyδ]
  exact (topTriple_singularHomologyδ_coeff_naturality (skeletonTriple C n) φ (n + 1) n rfl).symm

/-- The chain map `C_*^{\mathrm{cell}}(C, D; φ) : C_*^{\mathrm{cell}}(C, D; R) ⟶
C_*^{\mathrm{cell}}(C, D; R')` induced by a morphism `φ : R ⟶ R'` of coefficient objects. -/
def cellularChainComplexCoeffMap {R R' : A} (φ : R ⟶ R') :
    cellularChainComplex C R ⟶ cellularChainComplex C R' :=
  ChainComplex.ofHom
    (fun n ↦ eqToHom (cellularChainComplex_X C R n) ≫
      cellularChainGroupCoeffMap C φ n ≫
      eqToHom (cellularChainComplex_X C R' n).symm)
    (fun n ↦ by
      simp only [cellularChainComplex_d, Category.assoc]
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      simpa only [Category.assoc] using congrArg
        (fun a ↦ eqToHom (cellularChainComplex_X C R (n + 1)) ≫ a ≫
          eqToHom (cellularChainComplex_X C R' n).symm)
        (cellularChainGroupCoeffMap_comp_cellularDifferential C φ n))

/-- Definitional unfolding of `TauCeti.cellularChainComplexCoeffMap`. -/
lemma cellularChainComplexCoeffMap_def {R R' : A} (φ : R ⟶ R') :
    cellularChainComplexCoeffMap C φ =
      ChainComplex.ofHom
        (fun n ↦ eqToHom (cellularChainComplex_X C R n) ≫
          cellularChainGroupCoeffMap C φ n ≫
          eqToHom (cellularChainComplex_X C R' n).symm)
        (fun n ↦ by
          simp only [cellularChainComplex_d, Category.assoc]
          simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          simpa only [Category.assoc] using congrArg
            (fun a ↦ eqToHom (cellularChainComplex_X C R (n + 1)) ≫ a ≫
              eqToHom (cellularChainComplex_X C R' n).symm)
            (cellularChainGroupCoeffMap_comp_cellularDifferential C φ n)) :=
  rfl

/-- Degree-`n` component of `TauCeti.cellularChainComplexCoeffMap`. -/
@[simp, grind =]
lemma cellularChainComplexCoeffMap_f {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    (cellularChainComplexCoeffMap C φ).f n =
      eqToHom (cellularChainComplex_X C R n) ≫
        cellularChainGroupCoeffMap C φ n ≫
        eqToHom (cellularChainComplex_X C R' n).symm :=
  rfl

/-- `cellularChainComplexCoeffMap` sends the identity coefficient morphism to the identity. -/
@[simp, grind =]
lemma cellularChainComplexCoeffMap_id (R : A) :
    cellularChainComplexCoeffMap C (𝟙 R) = 𝟙 (cellularChainComplex C R) := by
  ext n; simp

/-- `cellularChainComplexCoeffMap` preserves composition of coefficient morphisms. -/
@[reassoc]
lemma cellularChainComplexCoeffMap_comp {R R' R'' : A} (φ : R ⟶ R') (ψ : R' ⟶ R'') :
    cellularChainComplexCoeffMap C (φ ≫ ψ) =
      cellularChainComplexCoeffMap C φ ≫ cellularChainComplexCoeffMap C ψ := by
  ext n; simp [cellularChainGroupCoeffMap_comp]

/-- `cellularChainComplexCoeffMap` sends the zero coefficient morphism to zero. -/
@[simp, grind =]
lemma cellularChainComplexCoeffMap_zero (R R' : A) :
    cellularChainComplexCoeffMap C (0 : R ⟶ R') = 0 := by
  ext n; simp

/-- `cellularChainComplexCoeffMap` is additive in the coefficient morphism. -/
lemma cellularChainComplexCoeffMap_add {R R' : A} (φ ψ : R ⟶ R') :
    cellularChainComplexCoeffMap C (φ + ψ) =
      cellularChainComplexCoeffMap C φ + cellularChainComplexCoeffMap C ψ := by
  ext n; simp [cellularChainGroupCoeffMap_add, Preadditive.comp_add, Preadditive.add_comp]

/-- The additive covariant cellular chain complex functor `C_*^{\mathrm{cell}}(C, D; -) :
A ⥤ ChainComplex A ℕ` in the coefficient object. -/
def cellularChainComplexCoeffFunctor : A ⥤ ChainComplex A ℕ where
  obj R := cellularChainComplex C R
  map φ := cellularChainComplexCoeffMap C φ
  map_id R := cellularChainComplexCoeffMap_id C R
  map_comp φ ψ := cellularChainComplexCoeffMap_comp C φ ψ

/-- Definitional unfolding of `TauCeti.cellularChainComplexCoeffFunctor`. -/
lemma cellularChainComplexCoeffFunctor_def :
    cellularChainComplexCoeffFunctor (A := A) C =
      { obj := fun R ↦ cellularChainComplex C R
        map := fun φ ↦ cellularChainComplexCoeffMap C φ
        map_id := fun R ↦ cellularChainComplexCoeffMap_id C R
        map_comp := fun φ ψ ↦ cellularChainComplexCoeffMap_comp C φ ψ } :=
  rfl

/-- Object action of `TauCeti.cellularChainComplexCoeffFunctor`. -/
@[simp, grind =]
lemma cellularChainComplexCoeffFunctor_obj (R : A) :
    (cellularChainComplexCoeffFunctor C).obj R = cellularChainComplex C R :=
  rfl

/-- Morphism action of `TauCeti.cellularChainComplexCoeffFunctor`. -/
@[simp, grind =]
lemma cellularChainComplexCoeffFunctor_map {R R' : A} (φ : R ⟶ R') :
    (cellularChainComplexCoeffFunctor C).map φ = cellularChainComplexCoeffMap C φ :=
  rfl

/-- `cellularChainComplexCoeffFunctor C` is an additive functor. -/
instance instAdditiveCellularChainComplexCoeffFunctor :
    (cellularChainComplexCoeffFunctor (A := A) C).Additive where
  map_add {_ _} φ ψ := cellularChainComplexCoeffMap_add C φ ψ

end CoeffFunctor

/-! ### 2. Compatibility with coproduct summands, cellular maps, and singular comparison -/

section CoeffNaturality

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- On each `n`-cell coproduct summand, `cellularChainGroupCoeffMap C φ n` acts by applying `φ`
prior to the characteristic-map summand embedding. -/
@[reassoc]
theorem ι_cellularChainGroupIso_inv_comp_cellularChainGroupCoeffMap {R R' : A} (φ : R ⟶ R')
    (n : ℕ) [HasExactColimitsOfShape (Discrete (cell C n)) A] (i : cell C n) :
    Sigma.ι (fun _ : cell C n ↦ R) i ≫ (cellularChainGroupIso C R n).inv ≫
        cellularChainGroupCoeffMap C φ n =
      φ ≫ Sigma.ι (fun _ : cell C n ↦ R') i ≫ (cellularChainGroupIso C R' n).inv := by
  rw [cellularChainGroupCoeffMap_def, ← topPairSingularHomologyCoeffMap,
    ι_cellularChainGroupIso_inv_assoc, ι_cellularChainGroupIso_inv,
    topPair_singularHomologyMap_coeff_naturality,
    singularHomologyDiskBoundaryPairIso_inv_coeff_naturality_assoc]

/-- The characteristic-map coproduct isomorphism `cellularChainGroupIso` is natural in the
coefficient morphism `φ : R ⟶ R'`. -/
@[reassoc]
lemma cellularChainGroupCoeffMap_comp_cellularChainGroupIso_hom {R R' : A} (φ : R ⟶ R')
    (n : ℕ) [HasExactColimitsOfShape (Discrete (cell C n)) A] :
    cellularChainGroupCoeffMap C φ n ≫ (cellularChainGroupIso C R' n).hom =
      (cellularChainGroupIso C R n).hom ≫ Limits.Sigma.map (fun _ : cell C n ↦ φ) := by
  rw [← cancel_epi (cellularChainGroupIso C R n).inv, Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun i ↦ ?_
  rw [ι_cellularChainGroupIso_inv_comp_cellularChainGroupCoeffMap_assoc,
    Iso.inv_hom_id, Category.comp_id, Sigma.ι_map]

section CellularMap

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] {E : Set Y}
  (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- Induced cellular chain-group morphisms commute with coefficient morphisms. -/
@[reassoc]
theorem cellularChainGroupMap_comp_coeffMap {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    cellularChainGroupMap C C' hf R n ≫ cellularChainGroupCoeffMap C' φ n =
      cellularChainGroupCoeffMap C φ n ≫ cellularChainGroupMap C C' hf R' n := by
  rw [cellularChainGroupMap_def, cellularChainGroupMap_def,
    cellularChainGroupCoeffMap_def, cellularChainGroupCoeffMap_def]
  exact topPair_singularHomologyMap_coeff_naturality (skeletonPairMap C C' hf n) φ n

/-- Induced cellular chain maps commute with coefficient chain maps. -/
@[reassoc]
theorem cellularChainComplexMap_comp_coeffMap {R R' : A} (φ : R ⟶ R') :
    cellularChainComplexMap C C' hf R ≫ cellularChainComplexCoeffMap C' φ =
      cellularChainComplexCoeffMap C φ ≫ cellularChainComplexMap C C' hf R' := by
  ext n
  simp only [HomologicalComplex.comp_f, cellularChainComplexMap_f, cellularChainComplexCoeffMap_f,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (cellularChainGroupMap C C' hf R n),
    cellularChainGroupMap_comp_coeffMap C C' hf φ n, Category.assoc]

end CellularMap

section SingularComparison

variable [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]

/-- The identification `cellularCyclesIso` of degree-`n` cellular cycles with `H_n(X^n, X^{-1}; -)`
is natural in the coefficient morphism `φ : R ⟶ R'`. -/
@[reassoc]
theorem cellularCyclesIso_hom_coeff_naturality {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    cyclesMap (cellularChainComplexCoeffMap C φ) n ≫ (cellularCyclesIso C R' n).hom =
      (cellularCyclesIso C R n).hom ≫
        homologyMap (((SSetPair.chainComplexFunctor A).map φ).app
          (TopPair.toSSetPair.obj (skeletonBasePair C n))) n := by
  apply (cancel_epi (cellularCyclesIso C R n).inv).1
  apply (cancel_mono ((cellularCyclesIso C R' n).inv ≫ (cellularChainComplex C R').iCycles n)).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [cyclesMap_i, cellularCyclesIso_inv_comp_iCycles_assoc,
    cellularCyclesIso_inv_comp_iCycles, cellularChainComplexCoeffMap_f]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cellularChainGroupCoeffMap_def, ← topPairSingularHomologyCoeffMap,
    ← topPairSingularHomologyCoeffMap, topPair_singularHomologyMap_coeff_naturality_assoc]

/-- The identification `cellularHomologyIso` of degree-`n` cellular homology with
`H_n(X^{n+1}, X^{-1}; -)` is natural in the coefficient morphism `φ : R ⟶ R'`. -/
@[reassoc]
theorem cellularHomologyIso_hom_coeff_naturality {R R' : A} (φ : R ⟶ R') (n : ℕ) :
    homologyMap (cellularChainComplexCoeffMap C φ) n ≫ (cellularHomologyIso C R' n).hom =
      (cellularHomologyIso C R n).hom ≫
        homologyMap (((SSetPair.chainComplexFunctor A).map φ).app
          (TopPair.toSSetPair.obj (skeletonBasePair C (n + 1)))) n := by
  apply (cancel_epi ((cellularChainComplex C R).homologyπ n)).1
  simp only [homologyπ_naturality_assoc, homologyπ_comp_cellularHomologyIso_hom,
    homologyπ_comp_cellularHomologyIso_hom_assoc, cellularCyclesIso_hom_coeff_naturality_assoc]
  exact congrArg ((cellularCyclesIso C R n).hom ≫ ·)
    (topPair_singularHomologyMap_coeff_naturality (skeletonBasePairToSucc C n) φ n).symm

/-- The cellular-to-singular homology comparison `cellularSingularHomologyIso` is natural in the
coefficient morphism `φ : R ⟶ R'`. -/
@[reassoc]
theorem cellularSingularHomologyIso_hom_coeff_naturality {R R' : A} (φ : R ⟶ R') (n : ℕ)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R n)]
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R' n)] :
    homologyMap (cellularChainComplexCoeffMap C φ) n ≫
        (cellularSingularHomologyIso C R' n).hom =
      (cellularSingularHomologyIso C R n).hom ≫
        homologyMap (((SSetPair.chainComplexFunctor A).map φ).app
          (TopPair.toSSetPair.obj (complexBasePair C))) n := by
  apply (cancel_epi ((cellularChainComplex C R).homologyπ n)).1
  simp only [homologyπ_naturality_assoc, homologyπ_comp_cellularSingularHomologyIso_hom,
    homologyπ_comp_cellularSingularHomologyIso_hom_assoc,
    cellularCyclesIso_hom_coeff_naturality_assoc]
  exact congrArg ((cellularCyclesIso C R n).hom ≫ ·)
    (topPair_singularHomologyMap_coeff_naturality (skeletonBasePairToComplex C n) φ n).symm

end SingularComparison

end CoeffNaturality

end TauCeti
