module

public import TauCeti.AlgebraicTopology.Cellular.Incidence

import PaperLib.AlgebraicTopology.Cellular.Coefficients
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Ring-Homomorphism Invariance and Universal Integrality of Cellular Incidence Numbers

This module proves that cellular incidence coefficients of any relative CW complex are invariant
under arbitrary unital ring homomorphisms `ρ : R →+* S` between (not necessarily commutative)
unital rings, and deduces that every cellular incidence coefficient in `R` is the canonical image
of a universal integral cellular incidence number in `ℤ`.

## Main declarations

- `TauCeti.cellularChainGroupRingHom`, `TauCeti.cellularChainGroupRingHom_smul`,
  `TauCeti.cellularChainGroupRingHom_cellularChainBasis`,
  `TauCeti.cellularChainGroupRingHom_cellularChainGroupIso_inv_ι_one`,
  `TauCeti.cellularChainGroupRingHom_cellularDifferential`: the canonical `ρ`-semilinear additive
  homomorphism `C_n^{\mathrm{cell}}(C, D; R) →+ C_n^{\mathrm{cell}}(C, D; S)` preserving cellular
  basis vectors and commuting with cellular differentials.
- `TauCeti.mapRange_cellularBoundaryColumn`, `TauCeti.map_cellularIncidence`: coefficientwise
  invariance of finitely supported boundary columns and cellular incidence numbers under `ρ`.
- `TauCeti.universalCellularIncidence`, `TauCeti.cellularIncidence_eq_intCast`,
  `TauCeti.universalCellularIncidence_eq_int`, `TauCeti.cellularIncidence_eq_intCast_zero`:
  universal integral cellular incidence numbers and integer-cast formulas in arbitrary unital rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module Topology Topology.RelCWComplex
  HomologicalComplex

universe w

namespace TauCeti

/-- Every real vector space is uniquely divisible (as a torsion-free `ℝ`-module). -/
private local instance instHasUniqueDivOfModuleReal {E : Type*} [AddCommGroup E] [Module ℝ E] :
    HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

/-! ### 3. Ring-homomorphism invariance and universal integrality of cellular incidence numbers -/

section IncidenceIntegrality

section RestrictScalarsHelpers

variable {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S) (M : ModuleCat.{w} S)

private abbrev resFunctor := ModuleCat.restrictScalars.{w} ρ

private lemma mapHomologicalComplexCompHomologyFunctorIso_inv_eq {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{w} S) c) (k : ι) :
    (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c k).inv.app K :
      (resFunctor ρ).obj (K.homology k) ⟶
        (((resFunctor ρ).mapHomologicalComplex c).obj K).homology k) =
      ((K.sc k).mapHomologyIso (resFunctor ρ)).inv := by
  have hepi_k : Epi (((K.sc k).mapHomologyIso (resFunctor ρ)).hom) := inferInstance
  apply hepi_k.left_cancellation
  have hhom_k := (resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso_hom_app c k K
  exact ((hhom_k.symm =≫ _).trans
    (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c k).hom_inv_id_app K)).trans
    ((K.sc k).mapHomologyIso (resFunctor ρ)).hom_inv_id.symm

private lemma restrictScalars_map_shortExact_δ {ι : Type*} {c : ComplexShape ι}
    {SC : ShortComplex (HomologicalComplex (ModuleCat.{w} S) c)} (hS : SC.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (resFunctor ρ).map (hS.δ i j hij) ≫
        ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c j).inv.app SC.X₁ =
      ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c i).inv.app SC.X₃ ≫
        (show (SC.map ((resFunctor ρ).mapHomologicalComplex c)).ShortExact from
          shortExact_of_degreewise_shortExact _ fun k ↦
            ((shortExact_iff_degreewise_shortExact SC).1 hS k).map_of_exact
              (resFunctor ρ)).δ i j hij := by
  let hSF : (SC.map ((resFunctor ρ).mapHomologicalComplex c)).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun k ↦
      ((shortExact_iff_degreewise_shortExact SC).1 hS k).map_of_exact (resFunctor ρ)
  have hepi : Epi ((resFunctor ρ).map (SC.X₃.homologyπ i)) := inferInstance
  apply hepi.left_cancellation; ext z₃R
  let z₃ : SC.X₃.cycles i := z₃R
  have hπ₃ := congrArg (fun f ↦ ((SC.X₃.sc i).mapCyclesIso (resFunctor ρ)).inv ≫ f ≫
      ((SC.X₃.sc i).mapHomologyIso (resFunctor ρ)).inv)
    ((SC.X₃.sc i).homologyπ_comp_mapHomologyIso_hom (resFunctor ρ))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at hπ₃
  have hπ₁ := congrArg (fun f ↦ ((SC.X₁.sc j).mapCyclesIso (resFunctor ρ)).inv ≫ f ≫
      ((SC.X₁.sc j).mapHomologyIso (resFunctor ρ)).inv)
    ((SC.X₁.sc j).homologyπ_comp_mapHomologyIso_hom (resFunctor ρ))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at hπ₁
  have hSi := (shortExact_iff_degreewise_shortExact SC).1 hS i
  have hSj := (shortExact_iff_degreewise_shortExact SC).1 hS j
  have : Epi (SC.g.f i) := hSi.epi_g
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective (SC.g.f i)).1 inferInstance
    ((SC.X₃.iCycles i).hom z₃)
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : SC.X₁.X j, (SC.f.f j).hom y₁ = (SC.X₂.d i j).hom x₂ :=
    (ShortComplex.moduleCat_exact_iff _).1 hSj.exact _
      ((Hom.comm_apply SC.g i j x₂).symm.trans
        ((congrArg _ hx₂).trans (SC.X₃.moduleCat_d_iCycles_apply i j z₃)))
  have hdy₁ : (SC.X₁.d j (c.next j)).hom y₁ = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply i j x₂ y₁ hy₁ _
  let z₁ := SC.X₁.moduleCatCyclesMk y₁ (c.next j) rfl hdy₁
  let z₁R : (resFunctor ρ).obj (SC.X₁.cycles j) := z₁
  have hz₁ : (SC.f.f j).hom ((SC.X₁.iCycles j).hom z₁) = (SC.X₂.d i j).hom x₂ :=
    (congrArg (SC.f.f j).hom (SC.X₁.iCycles_moduleCatCyclesMk j y₁ (c.next j) rfl hdy₁)).trans hy₁
  have keyS := hS.moduleCat_δ_homologyπ i j hij z₃ x₂ hx₂ z₁ hz₁
  let z₃' : ((SC.map ((resFunctor ρ).mapHomologicalComplex c)).X₃).cycles i :=
    ((SC.X₃.sc i).mapCyclesIso (resFunctor ρ)).inv z₃R
  let z₁' : ((SC.map ((resFunctor ρ).mapHomologicalComplex c)).X₁).cycles j :=
    ((SC.X₁.sc j).mapCyclesIso (resFunctor ρ)).inv z₁R
  let x₂R : ((SC.map ((resFunctor ρ).mapHomologicalComplex c)).X₂).X i := x₂
  have keyR := hSF.moduleCat_δ_homologyπ i j hij z₃' x₂R
    (hx₂.trans (ConcreteCategory.congr_hom
      ((SC.X₃.sc i).mapCyclesIso_inv_comp_iCycles (resFunctor ρ)) z₃R).symm) z₁'
    ((congrArg _ (ConcreteCategory.congr_hom
      ((SC.X₁.sc j).mapCyclesIso_inv_comp_iCycles (resFunctor ρ)) z₁R)).trans hz₁)
  have hπ₃_z : (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c i).inv.app
      SC.X₃).hom (((resFunctor ρ).map (SC.X₃.homologyπ i)).hom z₃R) =
      (((SC.map ((resFunctor ρ).mapHomologicalComplex c)).X₃).homologyπ i).hom z₃' := by
    rw [mapHomologicalComplexCompHomologyFunctorIso_inv_eq ρ SC.X₃ i]
    exact (ConcreteCategory.congr_hom hπ₃ z₃R).symm
  have hπ₁_z : (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c j).inv.app
      SC.X₁).hom (((resFunctor ρ).map (SC.X₁.homologyπ j)).hom z₁R) =
      (((SC.map ((resFunctor ρ).mapHomologicalComplex c)).X₁).homologyπ j).hom z₁' := by
    rw [mapHomologicalComplexCompHomologyFunctorIso_inv_eq ρ SC.X₁ j]
    exact (ConcreteCategory.congr_hom hπ₁ z₁R).symm
  exact (rfl : ((resFunctor ρ).map (SC.X₃.homologyπ i) ≫ _).hom z₃R =
      (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c j).inv.app SC.X₁).hom
        ((hS.δ i j hij).hom ((SC.X₃.homologyπ i).hom z₃))).trans
    (((congrArg (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso c j).inv.app
      SC.X₁).hom keyS).trans
      (hπ₁_z.trans (keyR.symm.trans (congrArg (hSF.δ i j hij).hom hπ₃_z.symm)))).trans rfl)

private def ssetPairChainComplexMapIso (P : SSetPair.{w}) :
    ((resFunctor ρ).mapHomologicalComplex (.down ℕ)).obj (P.chainComplex M) ≅
      P.chainComplex ((resFunctor ρ).obj M) := by
  have hcX (n : ℕ) : IsColimit (CokernelCofork.ofπ ((resFunctor ρ).map ((P.chainComplexπ M).f n))
      (by rw [← (resFunctor ρ).map_comp, P.chainComplex_condition_f, (resFunctor ρ).map_zero])) :=
    CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplexX M n) (resFunctor ρ)
  let eR := (SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).app P.right
  let φ_f (n : ℕ) : (resFunctor ρ).obj ((P.chainComplex M).X n) ⟶
      (P.chainComplex ((resFunctor ρ).obj M)).X n :=
    (hcX n).desc (CokernelCofork.ofπ (eR.hom.f n ≫ (P.chainComplexπ ((resFunctor ρ).obj M)).f n) (by
      have hn : (resFunctor ρ).map ((SSet.chainComplexMap P.hom M).f n) ≫ eR.hom.f n =
          ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app P.left).f n ≫
            (SSet.chainComplexMap P.hom ((resFunctor ρ).obj M)).f n :=
        congrArg (·.f n)
          ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.naturality P.hom)
      rw [← Category.assoc, hn, Category.assoc, P.chainComplex_condition_f, comp_zero]))
  have hπ (n : ℕ) : (resFunctor ρ).map ((P.chainComplexπ M).f n) ≫ φ_f n =
      eR.hom.f n ≫ (P.chainComplexπ ((resFunctor ρ).obj M)).f n :=
    (hcX n).fac _ WalkingParallelPair.one
  let ψ_f (n : ℕ) : (P.chainComplex ((resFunctor ρ).obj M)).X n ⟶
      (resFunctor ρ).obj ((P.chainComplex M).X n) :=
    (P.isColimitCokernelCoforkChainComplexX ((resFunctor ρ).obj M) n).desc
      (CokernelCofork.ofπ (eR.inv.f n ≫ (resFunctor ρ).map ((P.chainComplexπ M).f n)) (by
        have hn : (SSet.chainComplexMap P.hom ((resFunctor ρ).obj M)).f n ≫ eR.inv.f n =
            ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).inv.app P.left).f n ≫
              (resFunctor ρ).map ((SSet.chainComplexMap P.hom M).f n) :=
          congrArg (·.f n)
            ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).inv.naturality P.hom)
        rw [← Category.assoc, hn, Category.assoc, ← (resFunctor ρ).map_comp,
          P.chainComplex_condition_f, (resFunctor ρ).map_zero, comp_zero]))
  have hπ_inv (n : ℕ) : (P.chainComplexπ ((resFunctor ρ).obj M)).f n ≫ ψ_f n =
      eR.inv.f n ≫ (resFunctor ρ).map ((P.chainComplexπ M).f n) :=
    (P.isColimitCokernelCoforkChainComplexX ((resFunctor ρ).obj M) n).fac _ WalkingParallelPair.one
  refine Hom.isoOfComponents
    (fun n ↦
      { hom := φ_f n
        inv := ψ_f n
        hom_inv_id := by
          have : Epi ((resFunctor ρ).map ((P.chainComplexπ M).f n)) := Cofork.IsColimit.epi (hcX n)
          rw [← cancel_epi ((resFunctor ρ).map ((P.chainComplexπ M).f n)), ← Category.assoc, hπ,
            Category.assoc, hπ_inv, ← Category.assoc, ← HomologicalComplex.comp_f, eR.hom_inv_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        inv_hom_id := by
          rw [← cancel_epi ((P.chainComplexπ ((resFunctor ρ).obj M)).f n), ← Category.assoc,
            hπ_inv, Category.assoc, hπ, ← Category.assoc,
            ← HomologicalComplex.comp_f, eR.inv_hom_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm })
    (fun i j _ ↦ by
      dsimp
      have : Epi ((resFunctor ρ).map ((P.chainComplexπ M).f i)) := Cofork.IsColimit.epi (hcX i)
      rw [← cancel_epi ((resFunctor ρ).map ((P.chainComplexπ M).f i))]
      have comm_eR : (resFunctor ρ).map ((P.right.chainComplex M).d i j) ≫ eR.hom.f j =
          eR.hom.f i ≫ (P.right.chainComplex ((resFunctor ρ).obj M)).d i j :=
        (eR.hom.comm i j).symm
      have comm_π : (P.chainComplexπ M).f i ≫ (P.chainComplex M).d i j =
          (P.right.chainComplex M).d i j ≫ (P.chainComplexπ M).f j :=
        (P.chainComplexπ M).comm i j
      rw [← Category.assoc, hπ i, Category.assoc,
        (P.chainComplexπ ((resFunctor ρ).obj M)).comm i j, ← Category.assoc, ← comm_eR,
        Category.assoc, ← hπ j, ← Category.assoc, ← (resFunctor ρ).map_comp, ← comm_π,
        (resFunctor ρ).map_comp, Category.assoc])

private lemma map_chainComplexπ_comp_ssetPairChainComplexMapIso_hom (P : SSetPair.{w}) :
    ((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ M) ≫
        (ssetPairChainComplexMapIso ρ M P).hom =
      (SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app P.right ≫
        P.chainComplexπ ((resFunctor ρ).obj M) := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    ssetPairChainComplexMapIso, Hom.isoOfComponents_hom_f]
  exact (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplexX M n)
    (resFunctor ρ)).fac _ WalkingParallelPair.one

private lemma ssetPairChainComplexMapIso_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') :
    ((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map (SSetPair.chainComplexMap f M) ≫
        (ssetPairChainComplexMapIso ρ M P').hom =
      (ssetPairChainComplexMapIso ρ M P).hom ≫
        SSetPair.chainComplexMap f ((resFunctor ρ).obj M) := by
  ext n : 1
  have cX : IsColimit (CokernelCofork.ofπ ((resFunctor ρ).map ((P.chainComplexπ M).f n))
      (by rw [← (resFunctor ρ).map_comp, P.chainComplex_condition_f, (resFunctor ρ).map_zero])) :=
    CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplexX M n) (resFunctor ρ)
  have : Epi ((resFunctor ρ).map ((P.chainComplexπ M).f n)) := Cofork.IsColimit.epi cX
  rw [← cancel_epi ((resFunctor ρ).map ((P.chainComplexπ M).f n))]
  have h1 := congrArg (·.f n) (map_chainComplexπ_comp_ssetPairChainComplexMapIso_hom ρ M P)
  have h2 := congrArg (·.f n) (map_chainComplexπ_comp_ssetPairChainComplexMapIso_hom ρ M P')
  have hnat1 : (resFunctor ρ).map ((SSet.chainComplexMap f.right M).f n) ≫
      (resFunctor ρ).map ((P'.chainComplexπ M).f n) =
      (resFunctor ρ).map ((P.chainComplexπ M).f n) ≫
        (resFunctor ρ).map ((SSetPair.chainComplexMap f M).f n) := by
    rw [← (resFunctor ρ).map_comp, ← (resFunctor ρ).map_comp]
    exact congrArg (fun g ↦ (resFunctor ρ).map (g.f n)) (SSetPair.chainComplexπ_naturality M f)
  have hnat2 := congrArg (·.f n) (SSetPair.chainComplexπ_naturality ((resFunctor ρ).obj M) f)
  have hnat3 : (resFunctor ρ).map ((SSet.chainComplexMap f.right M).f n) ≫
      ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app P'.right).f n =
      ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app P.right).f n ≫
        (SSet.chainComplexMap f.right ((resFunctor ρ).obj M)).f n :=
    congrArg (·.f n)
      ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.naturality f.right)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at h1 h2 hnat2 ⊢
  rw [← Category.assoc, ← hnat1, Category.assoc, h2, ← Category.assoc, hnat3, Category.assoc,
    hnat2, ← Category.assoc, ← h1, Category.assoc]

private abbrev topPairSingularHomologyRestrictScalarsIso (P : TopPair.{w}) (n : ℕ) :
    (resFunctor ρ).obj (P.singularHomology M n) ≅ P.singularHomology ((resFunctor ρ).obj M) n :=
  (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app
    (P.singularChainComplex M)).symm ≪≫
    homologyMapIso (ssetPairChainComplexMapIso ρ M (TopPair.toSSetPair.obj P)) n

@[reassoc]
private lemma topPairSingularHomologyRestrictScalarsIso_hom_naturality
    {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    (resFunctor ρ).map (TopPair.singularHomologyMap f M n) ≫
        (topPairSingularHomologyRestrictScalarsIso ρ M P' n).hom =
      (topPairSingularHomologyRestrictScalarsIso ρ M P n).hom ≫
        TopPair.singularHomologyMap f ((resFunctor ρ).obj M) n := by
  have h1 : (resFunctor ρ).map (TopPair.singularHomologyMap f M n) ≫ _ = _ ≫
      homologyMap (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map
        (SSetPair.chainComplexMap (TopPair.toSSetPair.map f) M)) n :=
    ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality _
  have h2 : homologyMap (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map
        (SSetPair.chainComplexMap (TopPair.toSSetPair.map f) M)) n ≫
      homologyMap (ssetPairChainComplexMapIso ρ M (TopPair.toSSetPair.obj P')).hom n =
      homologyMap (ssetPairChainComplexMapIso ρ M (TopPair.toSSetPair.obj P)).hom n ≫
        TopPair.singularHomologyMap f ((resFunctor ρ).obj M) n :=
    (homologyMap_comp _ _ n).symm.trans ((congrArg (homologyMap · n)
      (ssetPairChainComplexMapIso_naturality ρ M (TopPair.toSSetPair.map f))).trans
      (homologyMap_comp _ _ n))
  dsimp only [topPairSingularHomologyRestrictScalarsIso, Iso.trans_hom, Iso.symm_hom,
    homologyMapIso_hom]
  exact ((Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm

private lemma topTriple_singularHomologyδ_restrictScalarsIso (T : TopTriple.{w}) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (resFunctor ρ).map (T.singularHomologyδ M n m h) ≫
        (topPairSingularHomologyRestrictScalarsIso ρ M (TopTriple.innerPair.obj T) m).hom =
      (topPairSingularHomologyRestrictScalarsIso ρ M (TopTriple.outerPair.obj T) n).hom ≫
        T.singularHomologyδ ((resFunctor ρ).obj M) n m h := by
  let hSF : ((T.singularChainComplexShortComplex M).map
      ((resFunctor ρ).mapHomologicalComplex (.down ℕ))).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun k ↦
      ((shortExact_iff_degreewise_shortExact _).1
        (T.shortExact_singularChainComplexShortComplex M) k).map_of_exact (resFunctor ρ)
  have h1 := restrictScalars_map_shortExact_δ ρ
    (T.shortExact_singularChainComplexShortComplex M) n m (by simpa)
  let P₁ := TopPair.toSSetPair.obj (TopTriple.innerPair.obj T)
  let P₂ := TopPair.toSSetPair.obj (TopTriple.totalPair.obj T)
  let P₃ := TopPair.toSSetPair.obj (TopTriple.outerPair.obj T)
  have h2 := HomologySequence.δ_naturality
    { τ₁ := (ssetPairChainComplexMapIso ρ M P₁).hom
      τ₂ := (ssetPairChainComplexMapIso ρ M P₂).hom
      τ₃ := (ssetPairChainComplexMapIso ρ M P₃).hom
      comm₁₂ := (ssetPairChainComplexMapIso_naturality ρ M
        (TopPair.toSSetPair.map (TopTriple.innerToTotal.app T))).symm
      comm₂₃ := (ssetPairChainComplexMapIso_naturality ρ M
        (TopPair.toSSetPair.map (TopTriple.totalToOuter.app T))).symm } hSF
    (T.shortExact_singularChainComplexShortComplex ((resFunctor ρ).obj M)) n m (by simpa)
  dsimp only [topPairSingularHomologyRestrictScalarsIso, Iso.trans_hom, Iso.symm_hom,
    homologyMapIso_hom]
  rw [T.singularHomologyδ_def M n m h, T.singularHomologyδ_def ((resFunctor ρ).obj M) n m h]
  exact ((Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm

private abbrev ssetHomologyRestrictScalarsIso (K : SSet.{w}) (n : ℕ) :
    (resFunctor ρ).obj (K.homology M n) ≅ K.homology ((resFunctor ρ).obj M) n :=
  (((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app
    (K.chainComplex M)).symm ≪≫
    homologyMapIso ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).app K) n

private lemma ssetHomologyRestrictScalarsIso_naturality {K L : SSet.{w}} (f : K ⟶ L) (n : ℕ) :
    (resFunctor ρ).map (SSet.homologyMap f M n) ≫ (ssetHomologyRestrictScalarsIso ρ M L n).hom =
      (ssetHomologyRestrictScalarsIso ρ M K n).hom ≫
        SSet.homologyMap f ((resFunctor ρ).obj M) n := by
  have h1 : (resFunctor ρ).map (SSet.homologyMap f M n) ≫ _ = _ ≫
      homologyMap (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap f M)) n :=
    ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality _
  have h2 : homologyMap (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap f M)) n ≫
      homologyMap (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app L)) n =
      homologyMap (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app K)) n ≫
        SSet.homologyMap f ((resFunctor ρ).obj M) n :=
    (homologyMap_comp _ _ n).symm.trans ((congrArg (homologyMap · n)
      ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.naturality f)).trans
      (homologyMap_comp _ _ n))
  dsimp only [ssetHomologyRestrictScalarsIso, Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom]
  exact ((Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm

private lemma ιHomology₀_ssetHomologyRestrictScalarsIso {K : SSet.{w}}
    (y : K.obj (Opposite.op (SimplexCategory.mk 0))) :
    (resFunctor ρ).map (SSet.ιHomology₀ M y) ≫ (ssetHomologyRestrictScalarsIso ρ M K 0).hom =
      SSet.ιHomology₀ ((resFunctor ρ).obj M) y := by
  dsimp only [ssetHomologyRestrictScalarsIso, Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom]
  rw [SSet.ιHomology₀_def, SSet.ιHomology₀_def,
    (resFunctor ρ).map_comp]
  have hπ := congrArg (fun f ↦ (((K.chainComplex M).sc 0).mapCyclesIso (resFunctor ρ)).inv ≫ f ≫
      (((K.chainComplex M).sc 0).mapHomologyIso (resFunctor ρ)).inv)
    (((K.chainComplex M).sc 0).homologyπ_comp_mapHomologyIso_hom (resFunctor ρ))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at hπ
  have hπ' : (resFunctor ρ).map ((K.chainComplex M).homologyπ 0) ≫
      ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).inv.app
        (K.chainComplex M) =
      (((K.chainComplex M).sc 0).mapCyclesIso (resFunctor ρ)).inv ≫
        (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).obj (K.chainComplex M)).homologyπ 0 := by
    rw [mapHomologicalComplexCompHomologyFunctorIso_inv_eq ρ (K.chainComplex M) 0]; exact hπ.symm
  have hnat := homologyπ_naturality
    (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app K)) 0
  let lM := (K.chainComplex M).liftCycles (K.ιChainComplex y) 0 (by simp) (by simp)
  have step1 : ((resFunctor ρ).map lM ≫ (resFunctor ρ).map ((K.chainComplex M).homologyπ 0)) ≫
      ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).inv.app _ ≫
      homologyMap (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app K)) 0 =
    ((resFunctor ρ).map lM ≫ (((K.chainComplex M).sc 0).mapCyclesIso (resFunctor ρ)).inv ≫
      cyclesMap (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app K)) 0) ≫
      (K.chainComplex ((resFunctor ρ).obj M)).homologyπ 0 :=
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
      (hπ' =≫ _).trans <| (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) hnat).trans (Category.assoc _ _ _).symm
  refine step1.trans (congrArg (· ≫ (K.chainComplex ((resFunctor ρ).obj M)).homologyπ 0) ?_)
  have hmono : Mono ((K.chainComplex ((resFunctor ρ).obj M)).iCycles 0) := inferInstance
  apply hmono.right_cancellation
  have hc := cyclesMap_i (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app K)) 0
  have hinc := ((K.chainComplex M).sc 0).mapCyclesIso_inv_comp_iCycles (resFunctor ρ)
  have hl1 := liftCycles_i (K.chainComplex M) (K.ιChainComplex y) 0 (by simp) (by simp)
  have hl2 := liftCycles_i (K.chainComplex ((resFunctor ρ).obj M))
    (K.ιChainComplex y) 0 (by simp) (by simp)
  have hmap := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f K
    (resFunctor ρ) (R := M) y
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hc).trans ((Category.assoc _ _ _).symm.trans (hinc =≫ _))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((((resFunctor ρ).map_comp _ _).symm =≫ _).trans
    ((congrArg ((resFunctor ρ).map · ≫ _) hl1).trans (hmap.trans hl2.symm)))

private def topSingularHomologyRestrictScalarsNatIso (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{w} S) n).obj M ⋙ resFunctor ρ ≅
      (singularHomologyFunctor (ModuleCat.{w} R) n).obj ((resFunctor ρ).obj M) :=
  Functor.isoWhiskerLeft ((singularChainComplexFunctor (ModuleCat.{w} S)).obj M)
      ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft TopCat.toSSet
        (SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M))
      (homologyFunctor (ModuleCat.{w} R) (.down ℕ) n)

private lemma singularHomology₀Section_restrictScalars {X : TopCat.{w}} (x : X) :
    (resFunctor ρ).map (singularHomology₀Section M x) ≫
        (topSingularHomologyRestrictScalarsNatIso ρ M 0).hom.app X =
      singularHomology₀Section ((resFunctor ρ).obj M) x := by
  rw [singularHomology₀Section_def, singularHomology₀Section_def]
  exact ιHomology₀_ssetHomologyRestrictScalarsIso ρ M (TopCat.toSSetObj₀Equiv.symm x)

private lemma singularHomology₀ε_restrictScalars (X : TopCat.{w}) :
    (topSingularHomologyRestrictScalarsNatIso ρ M 0).inv.app X ≫
        (resFunctor ρ).map (X.singularHomology₀ε M) =
      X.singularHomology₀ε ((resFunctor ρ).obj M) := by
  apply singularHomology₀_hom_ext ((resFunctor ρ).obj M); intro x
  have hsec : singularHomology₀Section ((resFunctor ρ).obj M) x ≫
      (topSingularHomologyRestrictScalarsNatIso ρ M 0).inv.app X =
      (resFunctor ρ).map (singularHomology₀Section M x) := by
    rw [← cancel_mono ((topSingularHomologyRestrictScalarsNatIso ρ M 0).hom.app X),
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      singularHomology₀Section_restrictScalars]
  rw [← Category.assoc, hsec, ← (resFunctor ρ).map_comp,
    singularHomology₀Section_singularHomology₀ε, (resFunctor ρ).map_id,
    singularHomology₀Section_singularHomology₀ε]

private def reducedSingularHomologyRestrictScalarsIso (X : TopCat.{w}) :
    (k : ℕ) → (resFunctor ρ).obj ((reducedSingularHomologyFunctor M k).obj X) ≅
      (reducedSingularHomologyFunctor ((resFunctor ρ).obj M) k).obj X
  | 0 =>
    let e₀ := topSingularHomologyRestrictScalarsNatIso ρ M 0
    have hcF := KernelFork.mapIsLimit _ (kernelIsKernel (X.singularHomology₀ε M)) (resFunctor ρ)
    let hom0 := kernel.lift (X.singularHomology₀ε ((resFunctor ρ).obj M))
      ((resFunctor ρ).map (kernel.ι (X.singularHomology₀ε M)) ≫ e₀.hom.app X) <| by
        rw [Category.assoc, ← singularHomology₀ε_restrictScalars ρ M X,
          ← Category.assoc (e₀.hom.app X), e₀.hom_inv_id_app, Category.id_comp,
          ← (resFunctor ρ).map_comp, kernel.condition, (resFunctor ρ).map_zero]
    let inv0 := hcF.lift (KernelFork.ofι (kernel.ι _ ≫ e₀.inv.app X) <| by
      rw [Category.assoc, singularHomology₀ε_restrictScalars ρ M X, kernel.condition])
    have hfac : inv0 ≫ (resFunctor ρ).map (kernel.ι (X.singularHomology₀ε M)) =
        kernel.ι _ ≫ e₀.inv.app X := hcF.fac _ WalkingParallelPair.zero
    (resFunctor ρ).mapIso (eqToIso (reducedSingularHomologyFunctor_zero_obj M X)) ≪≫
      { hom := hom0, inv := inv0
        hom_inv_id := by
          have : Mono ((resFunctor ρ).map (kernel.ι (X.singularHomology₀ε M))) := inferInstance
          rw [← cancel_mono ((resFunctor ρ).map (kernel.ι (X.singularHomology₀ε M))),
            Category.id_comp, Category.assoc, hfac, ← Category.assoc, kernel.lift_ι,
            Category.assoc, e₀.hom_inv_id_app]; exact Category.comp_id _
        inv_hom_id := by
          rw [← cancel_mono (kernel.ι (X.singularHomology₀ε ((resFunctor ρ).obj M))),
            Category.id_comp, Category.assoc, kernel.lift_ι, ← Category.assoc, hfac,
            Category.assoc, e₀.inv_hom_id_app]; exact Category.comp_id _ } ≪≫
      eqToIso (reducedSingularHomologyFunctor_zero_obj ((resFunctor ρ).obj M) X).symm
  | k + 1 =>
    (resFunctor ρ).mapIso
        (eqToIso (Functor.congr_obj (reducedSingularHomologyFunctor_succ M k) X)) ≪≫
      (topSingularHomologyRestrictScalarsNatIso ρ M (k + 1)).app X ≪≫
      eqToIso
        (Functor.congr_obj (reducedSingularHomologyFunctor_succ ((resFunctor ρ).obj M) k) X).symm

@[reassoc]
private lemma reducedSingularHomologyRestrictScalarsIso_hom_comp_ι (X : TopCat.{w}) (k : ℕ) :
    (reducedSingularHomologyRestrictScalarsIso ρ M X k).hom ≫
        (reducedSingularHomologyι ((resFunctor ρ).obj M) k).app X =
      (resFunctor ρ).map ((reducedSingularHomologyι M k).app X) ≫
        (topSingularHomologyRestrictScalarsNatIso ρ M k).hom.app X := by
  cases k <;> simp [reducedSingularHomologyRestrictScalarsIso, eqToHom_map]

@[reassoc]
private lemma reducedSingularHomologyRestrictScalarsIso_naturality {X Y : TopCat.{w}} (f : X ⟶ Y)
    (k : ℕ) :
    (resFunctor ρ).map ((reducedSingularHomologyFunctor M k).map f) ≫
        (reducedSingularHomologyRestrictScalarsIso ρ M Y k).hom =
      (reducedSingularHomologyRestrictScalarsIso ρ M X k).hom ≫
        (reducedSingularHomologyFunctor ((resFunctor ρ).obj M) k).map f := by
  rw [← cancel_mono ((reducedSingularHomologyι ((resFunctor ρ).obj M) k).app Y), Category.assoc,
    reducedSingularHomologyRestrictScalarsIso_hom_comp_ι, ← (resFunctor ρ).map_comp_assoc,
    (reducedSingularHomologyι M k).naturality, (resFunctor ρ).map_comp_assoc, Category.assoc,
    (reducedSingularHomologyι ((resFunctor ρ).obj M) k).naturality,
    reducedSingularHomologyRestrictScalarsIso_hom_comp_ι_assoc]
  exact congrArg (_ ≫ ·)
    ((topSingularHomologyRestrictScalarsNatIso ρ M k).hom.naturality f)

private lemma sset_mayerVietorisδ_restrictScalars {X₁ X₂ X₃ X₄ : SSet.{w}}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] (n m : ℕ) (h : m + 1 = n := by lia) :
    (resFunctor ρ).map (SSet.mayerVietorisδ M sq n m h) ≫
        (ssetHomologyRestrictScalarsIso ρ M X₁ m).hom =
      (ssetHomologyRestrictScalarsIso ρ M X₄ n).hom ≫
        SSet.mayerVietorisδ ((resFunctor ρ).obj M) sq n m h := by
  let hSF : (((sq.map ((SSet.chainComplexFunctor (ModuleCat.{w} S)).obj M)).shortComplex).map
      ((resFunctor ρ).mapHomologicalComplex (.down ℕ))).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun k ↦
      ((shortExact_iff_degreewise_shortExact _).1
        (SSet.shortExact_mayerVietorisShortComplex M sq) k).map_of_exact (resFunctor ρ)
  have h1 := restrictScalars_map_shortExact_δ ρ
    (SSet.shortExact_mayerVietorisShortComplex M sq) n m h
  let eIso := SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M
  let F_comp := (resFunctor ρ).mapHomologicalComplex (.down ℕ)
  have : F_comp.Additive := inferInstance
  let π₁ : X₂.chainComplex M ⊞ X₃.chainComplex M ⟶ X₂.chainComplex M := biprod.fst
  let π₂ : X₂.chainComplex M ⊞ X₃.chainComplex M ⟶ X₃.chainComplex M := biprod.snd
  let Φ : ((sq.map ((SSet.chainComplexFunctor (ModuleCat.{w} S)).obj M)).shortComplex).map F_comp ⟶
      (sq.map ((SSet.chainComplexFunctor (ModuleCat.{w} R)).obj
        ((resFunctor ρ).obj M))).shortComplex :=
    { τ₁ := eIso.hom.app X₁
      τ₂ := biprod.lift (F_comp.map π₁ ≫ eIso.hom.app X₂) (F_comp.map π₂ ≫ eIso.hom.app X₃)
      τ₃ := eIso.hom.app X₄
      comm₁₂ := by
        change eIso.hom.app X₁ ≫
            biprod.lift (SSet.chainComplexMap t ((resFunctor ρ).obj M))
              (-SSet.chainComplexMap l ((resFunctor ρ).obj M)) =
          F_comp.map (biprod.lift (SSet.chainComplexMap t M) (-SSet.chainComplexMap l M)) ≫
            biprod.lift (F_comp.map π₁ ≫ eIso.hom.app X₂) (F_comp.map π₂ ≫ eIso.hom.app X₃)
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.lift_fst,
            ← F_comp.map_comp_assoc, biprod.lift_fst]
          exact (eIso.hom.naturality t).symm
        · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.lift_snd,
            ← F_comp.map_comp_assoc, biprod.lift_snd, F_comp.map_neg, Preadditive.neg_comp]
          exact congrArg Neg.neg (eIso.hom.naturality l).symm
      comm₂₃ := by
        change biprod.lift (F_comp.map π₁ ≫ eIso.hom.app X₂) (F_comp.map π₂ ≫ eIso.hom.app X₃) ≫
            biprod.desc (SSet.chainComplexMap r ((resFunctor ρ).obj M))
              (SSet.chainComplexMap b ((resFunctor ρ).obj M)) =
          F_comp.map (biprod.desc (SSet.chainComplexMap r M) (SSet.chainComplexMap b M)) ≫
            eIso.hom.app X₄
        have hid : F_comp.map π₁ ≫ F_comp.map biprod.inl +
            F_comp.map π₂ ≫ F_comp.map biprod.inr =
            𝟙 (F_comp.obj (X₂.chainComplex M ⊞ X₃.chainComplex M)) := by
          rw [← F_comp.map_comp, ← F_comp.map_comp, ← F_comp.map_add, biprod.total, F_comp.map_id]
        have hr : eIso.hom.app X₂ ≫ SSet.chainComplexMap r ((resFunctor ρ).obj M) =
            F_comp.map (SSet.chainComplexMap r M) ≫ eIso.hom.app X₄ :=
          (eIso.hom.naturality r).symm
        have hb : eIso.hom.app X₃ ≫ SSet.chainComplexMap b ((resFunctor ρ).obj M) =
            F_comp.map (SSet.chainComplexMap b M) ≫ eIso.hom.app X₄ :=
          (eIso.hom.naturality b).symm
        rw [biprod.lift_desc, Category.assoc, Category.assoc, hr, hb,
          ← F_comp.map_comp_assoc, ← F_comp.map_comp_assoc]
        conv_rhs => rw [← Category.id_comp (F_comp.map _), ← hid]
        simp only [Preadditive.add_comp, Category.assoc, ← F_comp.map_comp_assoc,
          biprod.inl_desc, biprod.inr_desc] }
  have h2 := HomologySequence.δ_naturality Φ hSF
    (SSet.shortExact_mayerVietorisShortComplex ((resFunctor ρ).obj M) sq) n m h
  dsimp only [ssetHomologyRestrictScalarsIso, Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom]
  rw [SSet.mayerVietorisδ_def M sq n m h, SSet.mayerVietorisδ_def ((resFunctor ρ).obj M) sq n m h]
  exact ((Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm

private lemma topCat_reducedMayerVietorisδ_restrictScalars {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    (resFunctor ρ).map (TopCat.reducedMayerVietorisδ M hU hV hUV k) ≫
        (reducedSingularHomologyRestrictScalarsIso ρ M (TopCat.of ↥(U ∩ V)) k).hom =
      (topSingularHomologyRestrictScalarsNatIso ρ M (k + 1)).hom.app X ≫
        TopCat.reducedMayerVietorisδ ((resFunctor ρ).obj M) hU hV hUV k := by
  have hmv : (resFunctor ρ).map (TopCat.mayerVietorisδ M hU hV hUV (k + 1) k rfl) ≫
      (ssetHomologyRestrictScalarsIso ρ M (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))) k).hom =
      (ssetHomologyRestrictScalarsIso ρ M (TopCat.toSSet.obj X) (k + 1)).hom ≫
        TopCat.mayerVietorisδ ((resFunctor ρ).obj M) hU hV hUV (k + 1) k rfl := by
    have := isIso_homologyMap_smallSingularChainι M ![U, V] (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV) (k + 1)
    have hepi : Epi ((resFunctor ρ).map
        (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι M (k + 1))) := inferInstance
    apply hepi.left_cancellation
    rw [← Category.assoc, ← (resFunctor ρ).map_comp,
      TopCat.homologyMap_ι_comp_mayerVietorisδ M hU hV hUV (k + 1) k rfl,
      sset_mayerVietorisδ_restrictScalars ρ M
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) (k + 1) k rfl,
      ← Category.assoc, ssetHomologyRestrictScalarsIso_naturality ρ M
        (X.smallSingularSubcomplex ![U, V]).ι (k + 1), Category.assoc,
      TopCat.homologyMap_ι_comp_mayerVietorisδ ((resFunctor ρ).obj M) hU hV hUV (k + 1) k rfl]
  have hmono : Mono ((reducedSingularHomologyι ((resFunctor ρ).obj M) k).app
      (TopCat.of ↥(U ∩ V))) := inferInstance
  apply hmono.right_cancellation
  have lhs := Category.assoc ((resFunctor ρ).map (TopCat.reducedMayerVietorisδ M hU hV hUV k))
    (reducedSingularHomologyRestrictScalarsIso ρ M (TopCat.of ↥(U ∩ V)) k).hom
    ((reducedSingularHomologyι ((resFunctor ρ).obj M) k).app (TopCat.of ↥(U ∩ V)))
  rw [reducedSingularHomologyRestrictScalarsIso_hom_comp_ι, ← Category.assoc,
    ← (resFunctor ρ).map_comp, TopCat.reducedMayerVietorisδ_comp_ι] at lhs
  have rhs := Category.assoc
    (ssetHomologyRestrictScalarsIso ρ M (TopCat.toSSet.obj X) (k + 1)).hom
    (TopCat.reducedMayerVietorisδ ((resFunctor ρ).obj M) hU hV hUV k)
    ((reducedSingularHomologyι ((resFunctor ρ).obj M) k).app (TopCat.of ↥(U ∩ V)))
  rw [TopCat.reducedMayerVietorisδ_comp_ι] at rhs
  exact lhs.trans (hmv.trans rhs.symm)

private lemma reducedSingularHomologySphereIso_hom_restrictScalars
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologyRestrictScalarsIso ρ M (TopCat.of (sphere (0 : E) 1)) n).hom ≫
        (reducedSingularHomologySphereIso ((resFunctor ρ).obj M) b).hom =
      (resFunctor ρ).map (reducedSingularHomologySphereIso M b).hom := by
  induction n generalizing E with
  | zero =>
    have hE : finrank ℝ E = 1 := by simp [finrank_eq_card_basis b.toBasis]
    have hzero : (resFunctor ρ).map (reducedSingularHomologySphereZeroIso M hE ⟨b 0, by simp⟩).inv ≫
        (reducedSingularHomologyRestrictScalarsIso ρ M (TopCat.of (sphere (0 : E) 1)) 0).hom =
        (reducedSingularHomologySphereZeroIso ((resFunctor ρ).obj M) hE ⟨b 0, by simp⟩).inv := by
      rw [← cancel_mono ((reducedSingularHomologyι ((resFunctor ρ).obj M) 0).app
          (TopCat.of (sphere (0 : E) 1))), Category.assoc,
        reducedSingularHomologyRestrictScalarsIso_hom_comp_ι, ← (resFunctor ρ).map_comp_assoc,
        reducedSingularHomologySphereZeroIso_inv_ι, (resFunctor ρ).map_sub, Preadditive.sub_comp,
        singularHomology₀Section_restrictScalars, singularHomology₀Section_restrictScalars,
        reducedSingularHomologySphereZeroIso_inv_ι]
    rw [reducedSingularHomologySphereIso_zero, reducedSingularHomologySphereIso_zero,
      ← cancel_epi ((resFunctor ρ).map
        (reducedSingularHomologySphereZeroIso M hE ⟨b 0, by simp⟩).inv),
      ← (resFunctor ρ).map_comp, Iso.inv_hom_id, (resFunctor ρ).map_id, reassoc_of% hzero,
      Iso.inv_hom_id]
  | succ n ih =>
    let p : sphere (0 : E) 1 := ⟨b (Fin.last (n + 1)), by simp⟩
    have hsucc : (reducedSingularHomologyRestrictScalarsIso ρ M
          (TopCat.of (sphere (0 : E) 1)) (n + 1)).hom ≫
        (reducedSingularHomologySphereSuccIso ((resFunctor ρ).obj M) p n).hom =
        (resFunctor ρ).map (reducedSingularHomologySphereSuccIso M p n).hom ≫
          (reducedSingularHomologyRestrictScalarsIso ρ M
            (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) n).hom := by
      let S_E := TopCat.of (sphere (0 : E) 1)
      let U_p : Set S_E := {p}ᶜ
      let V_p : Set S_E := {-p}ᶜ
      have hUV_p : U_p ∪ V_p = Set.univ :=
        compl_singleton_union_compl_singleton_neg one_ne_zero p
      let fEq : TopCat.of ↥(U_p ∩ V_p) ⟶ TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) :=
        TopCat.ofHom (equatorHomotopyEquiv p).toFun
      have h1 := reducedSingularHomologyRestrictScalarsIso_hom_comp_ι ρ M S_E (n + 1)
      have h2 := topCat_reducedMayerVietorisδ_restrictScalars ρ M
        (X := S_E) (U := U_p) (V := V_p) isOpen_compl_singleton isOpen_compl_singleton hUV_p n
      have h3 := reducedSingularHomologyRestrictScalarsIso_naturality ρ M fEq n
      have hm1 := (resFunctor ρ).map_comp
        ((reducedSingularHomologyι M (n + 1)).app S_E)
        (TopCat.reducedMayerVietorisδ M isOpen_compl_singleton isOpen_compl_singleton hUV_p n ≫
          (reducedSingularHomologyFunctor M n).map fEq)
      have hm2 := (resFunctor ρ).map_comp
        (TopCat.reducedMayerVietorisδ M isOpen_compl_singleton isOpen_compl_singleton hUV_p n)
        ((reducedSingularHomologyFunctor M n).map fEq)
      rw [reducedSingularHomologySphereSuccIso_hom, reducedSingularHomologySphereSuccIso_hom]
      have rhs_eq := hm1.trans (congrArg (_ ≫ ·) hm2)
      let tailR := TopCat.reducedMayerVietorisδ ((resFunctor ρ).obj M)
        isOpen_compl_singleton isOpen_compl_singleton hUV_p n ≫
        (reducedSingularHomologyFunctor ((resFunctor ρ).obj M) n).map fEq
      let ιM := (resFunctor ρ).map ((reducedSingularHomologyι M (n + 1)).app S_E)
      let δM := (resFunctor ρ).map (TopCat.reducedMayerVietorisδ M isOpen_compl_singleton
        isOpen_compl_singleton hUV_p n)
      let eEq := (reducedSingularHomologyRestrictScalarsIso ρ M
        (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) n).hom
      have sa := (Category.assoc (reducedSingularHomologyRestrictScalarsIso ρ M S_E (n + 1)).hom
        ((reducedSingularHomologyι ((resFunctor ρ).obj M) (n + 1)).app S_E) tailR).symm.trans
        ((h1 =≫ tailR).trans (Category.assoc _ _ _))
      have sb := congrArg (ιM ≫ ·) ((Category.assoc
        ((topSingularHomologyRestrictScalarsNatIso ρ M (n + 1)).hom.app S_E) _
        ((reducedSingularHomologyFunctor ((resFunctor ρ).obj M) n).map fEq)).symm.trans
        ((h2.symm =≫ _).trans (Category.assoc _ _ _)))
      have sc := congrArg (ιM ≫ ·) (congrArg (δM ≫ ·) h3.symm)
      have sd := (congrArg (ιM ≫ ·)
        (Category.assoc δM ((resFunctor ρ).map ((reducedSingularHomologyFunctor M n).map fEq))
          eEq).symm).trans (Category.assoc ιM _ eEq).symm
      exact (sa.trans (sb.trans (sc.trans sd))).trans (congrArg (· ≫ _) rhs_eq.symm)
    rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_succ,
      Iso.trans_hom, Iso.trans_hom, (resFunctor ρ).map_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((hsucc =≫ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ih _))))

private lemma topPair_reducedSingularHomologyδ_restrictScalars (P : TopPair.{w}) (k : ℕ) :
    (resFunctor ρ).map (P.reducedSingularHomologyδ M k) ≫
        (reducedSingularHomologyRestrictScalarsIso ρ M P.snd k).hom =
      (topPairSingularHomologyRestrictScalarsIso ρ M P (k + 1)).hom ≫
        P.reducedSingularHomologyδ ((resFunctor ρ).obj M) k := by
  rw [← cancel_mono ((reducedSingularHomologyι ((resFunctor ρ).obj M) k).app P.snd),
    Category.assoc, reducedSingularHomologyRestrictScalarsIso_hom_comp_ι,
    ← (resFunctor ρ).map_comp_assoc, TopPair.reducedSingularHomologyδ_comp_ι,
    Category.assoc, TopPair.reducedSingularHomologyδ_comp_ι]
  change (resFunctor ρ).map (P.singularHomologyδ M (k + 1) k rfl) ≫
      (ssetHomologyRestrictScalarsIso ρ M (TopCat.toSSet.obj P.snd) k).hom =
    (topPairSingularHomologyRestrictScalarsIso ρ M P (k + 1)).hom ≫
      P.singularHomologyδ ((resFunctor ρ).obj M) (k + 1) k rfl
  dsimp only [ssetHomologyRestrictScalarsIso, topPairSingularHomologyRestrictScalarsIso,
    Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom]
  let Q := TopPair.toSSetPair.obj P
  let hSF : ((Q.chainComplexShortComplex M).map
      ((resFunctor ρ).mapHomologicalComplex (.down ℕ))).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun j ↦
      ((shortExact_iff_degreewise_shortExact _).1
        (Q.shortExact_chainComplexShortComplex M) j).map_of_exact (resFunctor ρ)
  have ha := restrictScalars_map_shortExact_δ ρ
    (Q.shortExact_chainComplexShortComplex M) (k + 1) k (by simp)
  have hb := HomologySequence.δ_naturality
    { τ₁ := (SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app Q.left
      τ₂ := (SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app Q.right
      τ₃ := (ssetPairChainComplexMapIso ρ M Q).hom
      comm₁₂ := ((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.naturality Q.hom).symm
      comm₂₃ := (map_chainComplexπ_comp_ssetPairChainComplexMapIso_hom ρ M Q).symm } hSF
    (Q.shortExact_chainComplexShortComplex ((resFunctor ρ).obj M)) (k + 1) k (by simp)
  exact ((Category.assoc _ _ _).symm.trans ((ha =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hb)))).trans (Category.assoc _ _ _).symm

@[reassoc]
private lemma singularHomologyDiskBoundaryPairIso_inv_restrictScalars (n : ℕ) :
    (resFunctor ρ).map (singularHomologyDiskBoundaryPairIso M n).inv ≫
        (topPairSingularHomologyRestrictScalarsIso ρ M (diskBoundaryPair.{w} n) n).hom =
      (singularHomologyDiskBoundaryPairIso ((resFunctor ρ).obj M) n).inv := by
  rw [← cancel_mono (singularHomologyDiskBoundaryPairIso ((resFunctor ρ).obj M) n).hom,
    Category.assoc, Iso.inv_hom_id]
  suffices hhom : (topPairSingularHomologyRestrictScalarsIso ρ M (diskBoundaryPair.{w} n) n).hom ≫
      (singularHomologyDiskBoundaryPairIso ((resFunctor ρ).obj M) n).hom =
      (resFunctor ρ).map (singularHomologyDiskBoundaryPairIso M n).hom by
    rw [hhom, ← (resFunctor ρ).map_comp, Iso.inv_hom_id, (resFunctor ρ).map_id]
  cases n with
  | zero =>
    let εM : (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right.homology M 0 ⟶ M :=
      (TopCat.disk.{w} 0).singularHomology₀ε M
    let εM' : (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right.homology
        ((resFunctor ρ).obj M) 0 ⟶ (resFunctor ρ).obj M :=
      (TopCat.disk.{w} 0).singularHomology₀ε ((resFunctor ρ).obj M)
    have hmc := (resFunctor ρ).map_comp (inv ((diskBoundaryPair.{w} 0).singularHomologyπ M 0)) εM
    rw [singularHomologyDiskBoundaryPairIso_zero_hom, singularHomologyDiskBoundaryPairIso_zero_hom,
      hmc]
    have hepi : Epi ((resFunctor ρ).map ((diskBoundaryPair.{w} 0).singularHomologyπ M 0)) :=
      inferInstance
    apply hepi.left_cancellation
    have hπ : (resFunctor ρ).map ((diskBoundaryPair.{w} 0).singularHomologyπ M 0) ≫
        (topPairSingularHomologyRestrictScalarsIso ρ M (diskBoundaryPair.{w} 0) 0).hom =
        (ssetHomologyRestrictScalarsIso ρ M
          (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right 0).hom ≫
          (diskBoundaryPair.{w} 0).singularHomologyπ ((resFunctor ρ).obj M) 0 := by
      have h1 : (resFunctor ρ).map ((diskBoundaryPair.{w} 0).singularHomologyπ M 0) ≫ _ = _ ≫
          homologyMap (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map
            ((TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).chainComplexπ M)) 0 :=
        ((resFunctor ρ).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) 0).inv.naturality _
      have h2 : homologyMap (((resFunctor ρ).mapHomologicalComplex (.down ℕ)).map
            ((TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).chainComplexπ M)) 0 ≫
          homologyMap (ssetPairChainComplexMapIso ρ M _).hom 0 =
          homologyMap (((SSet.chainComplexFunctorObjCompMapIso (resFunctor ρ) M).hom.app _)) 0 ≫
            (diskBoundaryPair.{w} 0).singularHomologyπ ((resFunctor ρ).obj M) 0 :=
        (homologyMap_comp _ _ 0).symm.trans ((congrArg (homologyMap · 0)
          (map_chainComplexπ_comp_ssetPairChainComplexMapIso_hom ρ M _)).trans
          (homologyMap_comp _ _ 0))
      dsimp only [topPairSingularHomologyRestrictScalarsIso, ssetHomologyRestrictScalarsIso,
        Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom]
      exact ((Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm
    have hε : (ssetHomologyRestrictScalarsIso ρ M
          (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)).right 0).hom ≫ εM' =
        (resFunctor ρ).map εM :=
      (Iso.eq_inv_comp ((topSingularHomologyRestrictScalarsNatIso ρ M 0).app
        (TopCat.disk.{w} 0))).1 (singularHomology₀ε_restrictScalars ρ M (TopCat.disk.{w} 0)).symm
    have lhs := (Category.assoc _ _ _).symm.trans
      ((hπ =≫ (inv ((diskBoundaryPair.{w} 0).singularHomologyπ ((resFunctor ρ).obj M) 0) ≫
        εM')).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc
          ((diskBoundaryPair.{w} 0).singularHomologyπ ((resFunctor ρ).obj M) 0) εM'))))
    have rhs : (resFunctor ρ).map ((diskBoundaryPair.{w} 0).singularHomologyπ M 0) ≫
        ((resFunctor ρ).map (inv ((diskBoundaryPair.{w} 0).singularHomologyπ M 0)) ≫
          (resFunctor ρ).map εM) = (resFunctor ρ).map εM := by
      rw [← Category.assoc, ← (resFunctor ρ).map_comp, IsIso.hom_inv_id,
        (resFunctor ρ).map_id, Category.id_comp]
    exact lhs.trans (hε.trans rhs.symm)
  | succ m =>
    have hmc := (resFunctor ρ).map_comp
      ((diskBoundaryPair.{w} (m + 1)).reducedSingularHomologyδ M m)
      (reducedSingularHomologyTopCatSphereIso M m).hom
    rw [singularHomologyDiskBoundaryPairIso_succ_hom, singularHomologyDiskBoundaryPairIso_succ_hom,
      hmc]
    have h1 := topPair_reducedSingularHomologyδ_restrictScalars ρ M
      (diskBoundaryPair.{w} (m + 1)) m
    have h2 : (reducedSingularHomologyRestrictScalarsIso ρ M (TopCat.sphere.{w} m) m).hom ≫
        (reducedSingularHomologyTopCatSphereIso ((resFunctor ρ).obj M) m).hom =
        (resFunctor ρ).map (reducedSingularHomologyTopCatSphereIso M m).hom := by
      have ha := reducedSingularHomologyRestrictScalarsIso_naturality ρ M
        (TopCat.ofHom (diskBoundaryHomeomorph (m + 1)).toHomotopyEquiv.toFun) m
      have hb := reducedSingularHomologySphereIso_hom_restrictScalars ρ M
        ((EuclideanSpace.basisFun (ULift.{w} (Fin (m + 1))) ℝ).reindex Equiv.ulift)
      have hms := (resFunctor ρ).map_comp
        ((reducedSingularHomologyFunctor M m).map
          (TopCat.ofHom (diskBoundaryHomeomorph (m + 1)).toHomotopyEquiv.toFun))
        (reducedSingularHomologySphereIso M
          ((EuclideanSpace.basisFun (ULift.{w} (Fin (m + 1))) ℝ).reindex Equiv.ulift)).hom
      rw [reducedSingularHomologyTopCatSphereIso_hom, reducedSingularHomologyTopCatSphereIso_hom]
      exact (((Category.assoc _ _ _).symm.trans ((ha.symm =≫ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hb))))).trans hms.symm
    exact ((Category.assoc _ _ _).symm.trans ((h1.symm =≫ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))))

end RestrictScalarsHelpers

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

private def ringHomToRestrictScalars {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S) :
    ModuleCat.of R R ⟶ (ModuleCat.restrictScalars.{w} ρ).obj (ModuleCat.of S S) :=
  ConcreteCategory.ofHom
    { toFun := fun r : R ↦
        (show (ModuleCat.restrictScalars.{w} ρ).obj (ModuleCat.of S S) from ρ r)
      map_add' := ρ.map_add
      map_smul' := fun r₁ r₂ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ρ.map_mul, ModuleCat.restrictScalars.smul_def]
        exact (smul_eq_mul (ρ r₁) (ρ r₂)).symm }

private def cellularChainGroupRingHomModuleMap {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S)
    (n : ℕ) :
    cellularChainGroup C (ModuleCat.of R R) n ⟶
      (ModuleCat.restrictScalars.{w} ρ).obj (cellularChainGroup C (ModuleCat.of S S) n) :=
  cellularChainGroupCoeffMap C (ringHomToRestrictScalars ρ) n ≫
    (topPairSingularHomologyRestrictScalarsIso ρ (ModuleCat.of S S) (skeletonPair C n) n).inv

private lemma cellularChainGroupRingHomModuleMap_basis {R S : Type w} [Ring R] [Ring S]
    (ρ : R →+* S) (n : ℕ) (i : cell C n) :
    ρ.restrictScalarsSemilinearMap (cellularChainGroup C (ModuleCat.of S S) n)
      ((cellularChainGroupRingHomModuleMap C ρ n).hom (cellularChainBasis C R n i)) =
      cellularChainBasis C S n i := by
  have hsummand : Sigma.ι (fun _ : cell C n ↦ ModuleCat.of R R) i ≫
      (cellularChainGroupIso C (ModuleCat.of R R) n).inv ≫
        cellularChainGroupRingHomModuleMap C ρ n =
      ringHomToRestrictScalars ρ ≫
        (resFunctor ρ).map (Sigma.ι (fun _ : cell C n ↦ ModuleCat.of S S) i ≫
          (cellularChainGroupIso C (ModuleCat.of S S) n).inv) := by
    dsimp only [cellularChainGroupRingHomModuleMap]
    rw [ι_cellularChainGroupIso_inv_comp_cellularChainGroupCoeffMap_assoc]
    congr 1
    rw [← cancel_mono
      (topPairSingularHomologyRestrictScalarsIso ρ (ModuleCat.of S S) (skeletonPair C n) n).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ι_cellularChainGroupIso_inv C ((ModuleCat.restrictScalars.{w} ρ).obj (ModuleCat.of S S)) n i,
      ι_cellularChainGroupIso_inv C (ModuleCat.of S S) n i,
      (resFunctor ρ).map_comp, Category.assoc,
      topPairSingularHomologyRestrictScalarsIso_hom_naturality,
      singularHomologyDiskBoundaryPairIso_inv_restrictScalars_assoc]
  rw [cellularChainBasis_apply, cellularChainBasis_apply]
  have h1 := ConcreteCategory.congr_hom hsummand (1 : R)
  have h1' : (cellularChainGroupRingHomModuleMap C ρ n).hom
      ((cellularChainGroupIso C (ModuleCat.of R R) n).inv
        (Sigma.ι (fun _ : cell C n ↦ ModuleCat.of R R) i (1 : R))) =
      ((resFunctor ρ).map (Sigma.ι (fun _ : cell C n ↦ ModuleCat.of S S) i ≫
        (cellularChainGroupIso C (ModuleCat.of S S) n).inv)).hom
        ((ringHomToRestrictScalars ρ).hom (1 : R)) := h1
  have h1_rho : (ringHomToRestrictScalars ρ).hom (1 : R) =
      (show (resFunctor ρ).obj (ModuleCat.of S S) from (1 : S)) := ρ.map_one
  rw [h1', h1_rho, RingHom.restrictScalarsSemilinearMap_apply]
  rfl

/-- The canonical additive homomorphism `ρ_{*, n} : C_n^{\mathrm{cell}}(C, D; R) →+
C_n^{\mathrm{cell}}(C, D; S)` induced in degree `n` by any unital ring homomorphism
`ρ : R →+* S`. -/
def cellularChainGroupRingHom {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S) (n : ℕ) :
    (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) →+
      (cellularChainGroup C (ModuleCat.of S S) n : ModuleCat S) :=
  ((Finsupp.linearCombination S (cellularChainBasis C S n)).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom)).comp
    (cellularChainBasis C R n).repr.toAddMonoidHom

/-- Definitional unfolding of `TauCeti.cellularChainGroupRingHom`. -/
lemma cellularChainGroupRingHom_def {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S) (n : ℕ) :
    cellularChainGroupRingHom C ρ n =
      ((Finsupp.linearCombination S (cellularChainBasis C S n)).toAddMonoidHom.comp
        (Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom)).comp
        (cellularChainBasis C R n).repr.toAddMonoidHom :=
  rfl

private lemma cellularChainGroupRingHom_eq_moduleMap {R S : Type w} [Ring R] [Ring S]
    (ρ : R →+* S) (n : ℕ) (x : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R)) :
    cellularChainGroupRingHom C ρ n x =
      ρ.restrictScalarsSemilinearMap (cellularChainGroup C (ModuleCat.of S S) n)
        ((cellularChainGroupRingHomModuleMap C ρ n).hom x) := by
  conv_lhs => rw [← (cellularChainBasis C R n).linearCombination_repr x]
  conv_rhs => rw [← (cellularChainBasis C R n).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs_i : ρ.restrictScalarsSemilinearMap (cellularChainGroup C (ModuleCat.of S S) n)
      ((cellularChainGroupRingHomModuleMap C ρ n).hom
        (((cellularChainBasis C R n).repr x) i • cellularChainBasis C R n i)) =
      ρ (((cellularChainBasis C R n).repr x) i) • cellularChainBasis C S n i := by
    rw [map_smul, map_smulₛₗ, cellularChainGroupRingHomModuleMap_basis]
  have hlhs_i : cellularChainGroupRingHom C ρ n
      (((cellularChainBasis C R n).repr x) i • cellularChainBasis C R n i) =
      ρ (((cellularChainBasis C R n).repr x) i) • cellularChainBasis C S n i := by
    dsimp [cellularChainGroupRingHom]
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      Finsupp.linearCombination_single]
    rfl
  exact hlhs_i.trans hrhs_i.symm

/-- `cellularChainGroupRingHom C ρ n` is `ρ`-semilinear: `ρ_{*, n}(r • x) = ρ(r) • ρ_{*, n}(x)`. -/
theorem cellularChainGroupRingHom_smul {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S) (n : ℕ)
    (r : R) (x : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R)) :
    cellularChainGroupRingHom C ρ n (r • x) =
      ρ r • cellularChainGroupRingHom C ρ n x := by
  rw [cellularChainGroupRingHom_eq_moduleMap, cellularChainGroupRingHom_eq_moduleMap,
    map_smul, map_smulₛₗ]

/-- `cellularChainGroupRingHom C ρ n` sends the `i`-th cellular basis vector over `R` to the
`i`-th cellular basis vector over `S`. -/
theorem cellularChainGroupRingHom_cellularChainBasis {R S : Type w} [Ring R] [Ring S]
    (ρ : R →+* S) (n : ℕ) (i : cell C n) :
    cellularChainGroupRingHom C ρ n (cellularChainBasis C R n i) = cellularChainBasis C S n i := by
  rw [cellularChainGroupRingHom_eq_moduleMap, cellularChainGroupRingHomModuleMap_basis]

/-- `cellularChainGroupRingHom C ρ n` sends the `i`-th cellular summand generator of `1` over `R`
to that over `S`. -/
@[simp]
theorem cellularChainGroupRingHom_cellularChainGroupIso_inv_ι_one {R S : Type w} [Ring R] [Ring S]
    (ρ : R →+* S) (n : ℕ) (i : cell C n) :
    cellularChainGroupRingHom C ρ n
        ((cellularChainGroupIso C (ModuleCat.of R R) n).inv
          (Sigma.ι (fun _ : cell C n ↦ ModuleCat.of R R) i 1)) =
      (cellularChainGroupIso C (ModuleCat.of S S) n).inv
        (Sigma.ι (fun _ : cell C n ↦ ModuleCat.of S S) i 1) := by
  simpa only [cellularChainBasis_apply] using cellularChainGroupRingHom_cellularChainBasis C ρ n i

/-- `cellularChainGroupRingHom C ρ` commutes with the cellular differentials. -/
theorem cellularChainGroupRingHom_cellularDifferential {R S : Type w} [Ring R] [Ring S]
    (ρ : R →+* S) (n : ℕ)
    (x : (cellularChainGroup C (ModuleCat.of R R) (n + 1) : ModuleCat R)) :
    cellularChainGroupRingHom C ρ n
        (cellularDifferential C (ModuleCat.of R R) n x) =
      cellularDifferential C (ModuleCat.of S S) n
        (cellularChainGroupRingHom C ρ (n + 1) x) := by
  have hcomm : cellularChainGroupRingHomModuleMap C ρ (n + 1) ≫
      (resFunctor ρ).map (cellularDifferential C (ModuleCat.of S S) n) =
      cellularDifferential C (ModuleCat.of R R) n ≫
        cellularChainGroupRingHomModuleMap C ρ n := by
    dsimp only [cellularChainGroupRingHomModuleMap]
    rw [← cancel_mono
      (topPairSingularHomologyRestrictScalarsIso ρ (ModuleCat.of S S) (skeletonPair C n) n).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hδ := topTriple_singularHomologyδ_restrictScalarsIso ρ (ModuleCat.of S S)
      (skeletonTriple C n) (n + 1) n rfl
    have hδ' : (resFunctor ρ).map (cellularDifferential C (ModuleCat.of S S) n) ≫
        (topPairSingularHomologyRestrictScalarsIso ρ (ModuleCat.of S S) (skeletonPair C n) n).hom =
        (topPairSingularHomologyRestrictScalarsIso ρ (ModuleCat.of S S)
          (skeletonPair C (n + 1)) (n + 1)).hom ≫
          cellularDifferential C ((resFunctor ρ).obj (ModuleCat.of S S)) n := by
      rw [cellularDifferential_eq_singularHomologyδ C (ModuleCat.of S S) n,
        cellularDifferential_eq_singularHomologyδ C ((resFunctor ρ).obj (ModuleCat.of S S)) n]
      exact hδ
    rw [hδ', Iso.inv_hom_id_assoc, cellularChainGroupCoeffMap_comp_cellularDifferential]
  rw [cellularChainGroupRingHom_eq_moduleMap, cellularChainGroupRingHom_eq_moduleMap,
    RingHom.restrictScalarsSemilinearMap_apply, RingHom.restrictScalarsSemilinearMap_apply]
  exact (ConcreteCategory.congr_hom hcomm x).symm

/-- Applying a unital ring homomorphism `ρ : R →+* S` coefficientwise sends the boundary column of
an `(n + 1)`-cell over `R` to its boundary column over `S`. -/
@[simp]
theorem mapRange_cellularBoundaryColumn {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S)
    (n : ℕ) (j : cell C (n + 1)) :
    (cellularBoundaryColumn C R n j).mapRange ρ ρ.map_zero =
      cellularBoundaryColumn C S n j := by
  apply (cellularChainBasis C S n).repr.symm.injective
  rw [Module.Basis.repr_symm_apply, Module.Basis.repr_symm_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  have hmap := congrArg (cellularChainGroupRingHom C ρ n) (cellularDifferential_basis C R n j)
  rw [cellularChainGroupRingHom_cellularDifferential,
    cellularChainGroupRingHom_cellularChainBasis, Finsupp.sum, map_sum] at hmap
  simp only [cellularChainGroupRingHom_smul, cellularChainGroupRingHom_cellularChainBasis] at hmap
  have hsum : ∑ x ∈ (cellularBoundaryColumn C R n j).support,
      ρ ((cellularBoundaryColumn C R n j) x) • cellularChainBasis C S n x =
      (cellularBoundaryColumn C R n j).sum (fun i a ↦ ρ a • cellularChainBasis C S n i) := rfl
  exact hsum.symm.trans (hmap.symm.trans (cellularDifferential_basis C S n j))

/-- **Ring-homomorphism invariance of cellular incidence numbers**: for every unital ring
homomorphism `ρ : R →+* S`, `ρ([j : i]_R) = [j : i]_S`. -/
@[simp, grind =]
theorem map_cellularIncidence {R S : Type w} [Ring R] [Ring S] (ρ : R →+* S)
    (n : ℕ) (i : cell C n) (j : cell C (n + 1)) :
    ρ (cellularIncidence C R n i j) = cellularIncidence C S n i j := by
  rw [← cellularBoundaryColumn_apply C S n i j, ← mapRange_cellularBoundaryColumn C ρ n j,
    Finsupp.mapRange_apply, cellularBoundaryColumn_apply]

/-- The **universal integral cellular incidence number** `[j : i]_ℤ ∈ ℤ` of an `n`-cell `i` and an
`(n + 1)`-cell `j`, defined via universe-lifted integer coefficients `ULift.{w} ℤ`. -/
def universalCellularIncidence (n : ℕ) (i : cell C n) (j : cell C (n + 1)) : ℤ :=
  (cellularIncidence C (ULift.{w} ℤ) n i j).down

/-- Definitional unfolding of `TauCeti.universalCellularIncidence`. -/
lemma universalCellularIncidence_def (n : ℕ) (i : cell C n) (j : cell C (n + 1)) :
    universalCellularIncidence C n i j =
      (cellularIncidence C (ULift.{w} ℤ) n i j).down :=
  rfl

/-- **Universal integrality of cellular incidence numbers**: in every unital ring `R : Type w`,
every cellular incidence coefficient `[j : i]_R` is the canonical integer cast of
`universalCellularIncidence C n i j`. -/
theorem cellularIncidence_eq_intCast (R : Type w) [Ring R] (n : ℕ) (i : cell C n)
    (j : cell C (n + 1)) :
    cellularIncidence C R n i j = (universalCellularIncidence C n i j : R) := by
  let eUL : ULift.{w} ℤ ≃+* ℤ := ULift.ringEquiv
  let ρ : ULift.{w} ℤ →+* R := (Int.castRingHom R).comp eUL.toRingHom
  exact (map_cellularIncidence C ρ n i j).symm

/-- For a relative CW complex in `Type 0`, `universalCellularIncidence` agrees with
`cellularIncidence C ℤ`. -/
@[simp, grind =]
theorem universalCellularIncidence_eq_int {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀]
    {D₀ : Set X₀} (C₀ : Set X₀) [RelCWComplex C₀ D₀] (n : ℕ) (i : cell C₀ n)
    (j : cell C₀ (n + 1)) :
    universalCellularIncidence C₀ n i j = cellularIncidence C₀ ℤ n i j := by
  let eUL : ULift.{0} ℤ ≃+* ℤ := ULift.ringEquiv
  exact map_cellularIncidence C₀ eUL.toRingHom n i j

/-- For a relative CW complex in `Type 0` and any unital ring `R : Type`, `[j : i]_R` is the
integer cast of `[j : i]_ℤ`. -/
theorem cellularIncidence_eq_intCast_zero {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀]
    {D₀ : Set X₀} (C₀ : Set X₀) [RelCWComplex C₀ D₀] (R : Type) [Ring R]
    (n : ℕ) (i : cell C₀ n) (j : cell C₀ (n + 1)) :
    cellularIncidence C₀ R n i j = (cellularIncidence C₀ ℤ n i j : R) := by
  rw [cellularIncidence_eq_intCast C₀ R n i j, universalCellularIncidence_eq_int]

end IncidenceIntegrality
end TauCeti
