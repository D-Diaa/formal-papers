module

public import Mathlib.RepresentationTheory.Rep.Basic
public import PaperLib.AlgebraicTopology.ConfigurationSpace.ConfigThomFiber
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic

import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.Algebra.Homology.Bifunctor.Support
import TauCeti.Algebra.Homology.HomotopyCofiber
import TauCeti.Algebra.Homology.Split
import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
import TauCeti.AlgebraicTopology.Singular.Twisted.GroupHomology

/-!
# Equivariant Relative Eilenberg–Zilber and the Thom Isomorphism for Labeled Configurations

Proves `labeledConfigSubquotient_thom_twistedHomology_iso_of_iso` for `LabeledConfigSubquotient`:
$\widetilde{H}_m(\mathrm{D}_k\mathrm{C}(M; S^n); R) = 0$ ($m < kn$) and
$\widetilde{H}_m(\mathrm{D}_k\mathrm{C}(M; S^n); R) \simeq_R
H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathcal{F}_k(n))$ ($m \ge kn$) via an equivariant
lift of `TopCat.shuffleRel`, coinvariant descent, fiber truncation to `signPowerRep`, and
`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex ZeroObject
open TauCeti TauCeti.LocalCoefficientSystem PaperLib.Topology
open scoped Simplicial

namespace PaperLib.AlgebraicTopology.LabeledConfigThom

/-! ### 1. Equivariant Relative Singular Chains and Quotient Covers -/

section RelChainsRep

variable (R : Type) [CommRing R] (G : Type) [Group G]
  (Y : TopCat.{0}) [MulAction G Y] [ContinuousConstSMul G Y]
  (B : Set Y) (hB : ∀ (g : G) (y : Y), y ∈ B → g • y ∈ B)

private def smulTopHom (g : G) : Y ⟶ Y :=
  TopCat.ofHom ⟨(g • · : Y → Y), continuous_const_smul g⟩

private lemma smulTopHom_one : smulTopHom G Y (1 : G) = 𝟙 Y :=
  ConcreteCategory.hom_ext _ _ fun y ↦ one_smul G y

private lemma smulTopHom_mul (g h : G) :
    smulTopHom G Y (g * h) = smulTopHom G Y h ≫ smulTopHom G Y g :=
  ConcreteCategory.hom_ext _ _ fun y ↦ mul_smul g h y

private def smulPairHom (g : G) : TopPair.ofSubset B ⟶ TopPair.ofSubset B :=
  TopPair.ofSubsetMap (smulTopHom G Y g) fun y hy ↦ hB g y hy

private lemma smulPairHom_one : smulPairHom G Y B hB (1 : G) = 𝟙 (TopPair.ofSubset B) :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_id]
    exact (TopPair.ofSubsetMap_fst _ _).trans (smulTopHom_one G Y))

private lemma smulPairHom_mul (g h : G) :
    smulPairHom G Y B hB (g * h) = smulPairHom G Y B hB h ≫ smulPairHom G Y B hB g :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp]
    refine (TopPair.ofSubsetMap_fst _ _).trans ((smulTopHom_mul G Y g h).trans ?_)
    exact (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _)
      (TopPair.ofSubsetMap_fst _ _)).symm)

private def relChainsRepresentation (m : ℕ) :
    Representation R G (((TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R)).X m) where
  toFun g :=
    ((TopPair.singularChainComplexMap (smulPairHom G Y B hB g) (ModuleCat.of R R)).f m).hom
  map_one' := by
    rw [smulPairHom_one, TopPair.singularChainComplexMap_id, HomologicalComplex.id_f,
      ModuleCat.hom_id, Module.End.one_eq_id]
  map_mul' g h := by
    rw [smulPairHom_mul, TopPair.singularChainComplexMap_comp, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, Module.End.mul_eq_comp]

private def relChainsRepDifferential (m : ℕ) :
    Rep.of (relChainsRepresentation R G Y B hB (m + 1)) ⟶
      Rep.of (relChainsRepresentation R G Y B hB m) :=
  Rep.ofHom
    { toLinearMap :=
        (((TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R)).d (m + 1) m).hom
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ ConcreteCategory.congr_hom
        ((TopPair.singularChainComplexMap (smulPairHom G Y B hB g) (ModuleCat.of R R)).comm
          (m + 1) m) x }

private def relChainsRep : ChainComplex (Rep.{0} R G) ℕ :=
  ChainComplex.of (fun m ↦ Rep.of (relChainsRepresentation R G Y B hB m))
    (relChainsRepDifferential R G Y B hB) fun m ↦ by
      ext x
      exact ConcreteCategory.congr_hom
        (((TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R)).d_comp_d (m + 2) (m + 1) m)
        x

private lemma relChainsRep_d (j : ℕ) :
    (relChainsRep R G Y B hB).d (j + 1) j = relChainsRepDifferential R G Y B hB j :=
  ChainComplex.of_d (fun m ↦ Rep.of (relChainsRepresentation R G Y B hB m))
    (relChainsRepDifferential R G Y B hB) j

private lemma singularChainsRep_d_hom (E : TopCat.{0}) [MulAction G E] [ContinuousConstSMul G E]
    (j : ℕ) :
    ((TauCeti.singularChainsRep R E G).d (j + 1) j).hom.toLinearMap =
      (((TauCeti.singularChains R).obj E).d (j + 1) j).hom := by
  have hc := congrArg ModuleCat.Hom.hom
    ((TauCeti.singularChainsRepForget₂Iso R E G).hom.comm (j + 1) j)
  rw [Functor.mapHomologicalComplex_obj_d, TauCeti.singularChainsRepForget₂Iso_hom_f,
    TauCeti.singularChainsRepForget₂Iso_hom_f] at hc
  exact LinearMap.ext fun x ↦ (LinearMap.congr_fun hc x).symm

private def relChainsRepForget₂Iso :
    ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).mapHomologicalComplex _).obj
        (relChainsRep R G Y B hB) ≅
      (TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j (h : j + 1 = i) ↦ by
    subst h
    rw [Functor.mapHomologicalComplex_obj_d, relChainsRep_d]
    rfl

private def relChainsRepπ :
    TauCeti.singularChainsRep R Y G ⟶ relChainsRep R G Y B hB where
  f m := Rep.ofHom
    { toLinearMap := (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f m).hom
      isIntertwining' := fun g ↦ LinearMap.ext fun c ↦ by
        have hnat := TopPair.singularChainComplexπ_pair_naturality
          (smulPairHom G Y B hB g) (ModuleCat.of R R)
        have hfst : TopPair.Hom.fst (smulPairHom G Y B hB g) = smulTopHom G Y g :=
          TopPair.ofSubsetMap_fst _ _
        rw [hfst] at hnat
        have hnat_m := congrArg (fun φ ↦ (φ.f m).hom c) hnat
        simp only [HomologicalComplex.comp_f] at hnat_m
        simp only [TauCeti.singularChainsRepresentation_apply]
        exact hnat_m }
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c ↦ ?_))
    change (((relChainsRep R G Y B hB).d (j + 1) j).hom.toLinearMap
        ((((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f (j + 1)).hom c)) =
      (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f j).hom
        (((TauCeti.singularChainsRep R Y G).d (j + 1) j).hom.toLinearMap c)
    rw [relChainsRep_d, singularChainsRep_d_hom]
    exact ConcreteCategory.congr_hom
      (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).comm (j + 1) j) c

@[instance_reducible]
private def subspaceMulAction : MulAction G B where
  smul g x := ⟨g • x.1, hB g x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

private lemma subspaceContinuousConstSMul :
    @ContinuousConstSMul G B _ (subspaceMulAction G Y B hB).toSMul :=
  @ContinuousConstSMul.mk G B _ (subspaceMulAction G Y B hB).toSMul
    fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _

private def relChainsRepIncl :
    @TauCeti.singularChainsRep R _ (TopCat.of B) G _
        (subspaceMulAction G Y B hB) (subspaceContinuousConstSMul G Y B hB) ⟶
      TauCeti.singularChainsRep R Y G := by
  let _ : MulAction G B := subspaceMulAction G Y B hB
  let _ : ContinuousConstSMul G B := subspaceContinuousConstSMul G Y B hB
  let incl : TopCat.of B ⟶ Y := (TopPair.ofSubset B).map
  exact
    { f := fun m ↦ Rep.ofHom
        { toLinearMap := (((TauCeti.singularChains R).map incl).f m).hom
          isIntertwining' := fun g ↦ LinearMap.ext fun c ↦ by
            have hmap : TopCat.ofHom ⟨(g • · : B → B), continuous_const_smul g⟩ ≫ incl =
                incl ≫ smulTopHom G Y g :=
              ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
            have hch := congrArg (fun φ ↦ (((TauCeti.singularChains R).map φ).f m).hom c) hmap
            simp only [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
              LinearMap.comp_apply] at hch
            simp only [LinearMap.comp_apply, TauCeti.singularChainsRepresentation_apply]
            exact hch }
      comm' := fun i j hij ↦ by
        obtain rfl : j + 1 = i := hij
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c ↦ ?_))
        change ((TauCeti.singularChainsRep R Y G).d (j + 1) j).hom.toLinearMap
            ((((TauCeti.singularChains R).map incl).f (j + 1)).hom c) =
          (((TauCeti.singularChains R).map incl).f j).hom
            (((TauCeti.singularChainsRep R (TopCat.of B) G).d (j + 1) j).hom.toLinearMap c)
        rw [singularChainsRep_d_hom, singularChainsRep_d_hom]
        exact ConcreteCategory.congr_hom (((TauCeti.singularChains R).map incl).comm (j + 1) j) c }

private def relChainsRepShortComplex : ShortComplex (ChainComplex (Rep.{0} R G) ℕ) :=
  ShortComplex.mk (relChainsRepIncl R G Y B hB) (relChainsRepπ R G Y B hB) (by
    refine HomologicalComplex.hom_ext _ _ fun m ↦
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c ↦ ?_))
    have hz := congrArg (fun φ ↦ (φ.f m).hom c)
      (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset B) (ModuleCat.of R R))
    exact hz)

private lemma shortExact_relChainsRepShortComplex :
    (relChainsRepShortComplex R G Y B hB).ShortExact := by
  let _ : MulAction G B := subspaceMulAction G Y B hB
  let _ : ContinuousConstSMul G B := subspaceContinuousConstSMul G Y B hB
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun m ↦ ?_
  have hMod : ((TopPair.ofSubset B).singularChainComplexShortComplex
      (ModuleCat.of R R)).ShortExact :=
    (TopPair.ofSubset B).shortExact_singularChainComplexShortComplex (ModuleCat.of R R)
  have hForget : ((relChainsRepShortComplex R G Y B hB).map
      (HomologicalComplex.eval _ _ m ⋙ forget₂ (Rep.{0} R G) (ModuleCat.{0} R))).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hMod m
  exact ShortComplex.ShortExact.mk'
    ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).reflects_exact_of_faithful _ hForget.exact)
    ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).mono_of_mono_map hForget.mono_f)
    ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).epi_of_epi_map hForget.epi_g)

private def coinvariantsFunctorIsoCoinvariantsTensorTrivial :
    Rep.coinvariantsFunctor.{0} R G ≅ (Rep.coinvariantsTensor.{0} R G).obj (Rep.trivial R G R) :=
  NatIso.ofComponents
    (fun A ↦ (Rep.coinvariantsFunctor R G).mapIso (λ_ A).symm)
    fun {X₁ X₂} f ↦ by
      change (Rep.coinvariantsFunctor R G).map f ≫
          (Rep.coinvariantsFunctor R G).map (λ_ X₂).inv =
        (Rep.coinvariantsFunctor R G).map (λ_ X₁).inv ≫
          (Rep.coinvariantsFunctor R G).map (𝟙_ (Rep.{0} R G) ◁ f)
      rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_inv_naturality]

private def coinvariantsRelChainsIso {Q : TopCat.{0}} (pY : Y ⟶ Q)
    (hCovY : IsQuotientCoveringMap pY G) (Qsub : Set Q) (hpre : B = pY ⁻¹' Qsub)
    (hCovB : @IsQuotientCoveringMap (TopCat.of B) (TopCat.of Qsub) _ _
      (TopCat.ofHom ⟨fun x ↦ ⟨pY x.1, by simpa [hpre] using x.2⟩,
        (pY.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      G _ (subspaceMulAction G Y B hB)) :
    ((Rep.coinvariantsFunctor.{0} R G).mapHomologicalComplex _).obj (relChainsRep R G Y B hB) ≅
      (TopPair.ofSubset Qsub).singularChainComplex (ModuleCat.of R R) := by
  let _ : MulAction G B := subspaceMulAction G Y B hB
  let _ : ContinuousConstSMul G B := subspaceContinuousConstSMul G Y B hB
  let inclB : TopCat.of B ⟶ Y := (TopPair.ofSubset B).map
  let inclQ : TopCat.of Qsub ⟶ Q := (TopPair.ofSubset Qsub).map
  let F := (Rep.coinvariantsFunctor.{0} R G).mapHomologicalComplex (ComplexShape.down ℕ)
  let eTriv := NatIso.mapHomologicalComplex
    (coinvariantsFunctorIsoCoinvariantsTensorTrivial R G) (ComplexShape.down ℕ)
  let eY : F.obj (TauCeti.singularChainsRep R Y G) ≅
      (TopPair.toSSetPair.obj (TopPair.ofSubset Qsub)).right.chainComplex (ModuleCat.of R R) :=
    (eTriv.app _) ≪≫ hCovY.singularChainsRepCoinvariantsTensorIso R
  let eB : F.obj (TauCeti.singularChainsRep R (TopCat.of B) G) ≅
      (TopPair.toSSetPair.obj (TopPair.ofSubset Qsub)).left.chainComplex (ModuleCat.of R R) :=
    (eTriv.app _) ≪≫ hCovB.singularChainsRepCoinvariantsTensorIso R
  let fQ := SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Qsub)).hom
    (ModuleCat.of R R)
  have hsq : F.map (relChainsRepIncl R G Y B hB) ≫ eY.hom = eB.hom ≫ fQ := by
    have hnat1 := hCovB.singularChainsRepCoinvariantsTensorIso_naturality R hCovY
      (φ := MonoidHom.id G) inclB (fun _ _ ↦ rfl) inclQ
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    have hEqMap :
        (((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).mapHomologicalComplex _).map
            (relChainsRepIncl R G Y B hB) =
          TauCeti.singularChainsCoinvariantsMap R (φ := MonoidHom.id G) inclB
            (fun _ _ ↦ rfl) :=
      HomologicalComplex.hom_ext _ _ fun m ↦
        Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a c ↦
          (TauCeti.singularChainsCoinvariantsMap_f_mk R (φ := MonoidHom.id G) inclB
            (fun _ _ ↦ rfl) m a c).symm)
    have hnat0 := eTriv.hom.naturality (relChainsRepIncl R G Y B hB)
    change F.map (relChainsRepIncl R G Y B hB) ≫ (eTriv.hom.app _) ≫
        (hCovY.singularChainsRepCoinvariantsTensorIso R).hom =
      ((eTriv.hom.app _) ≫ (hCovB.singularChainsRepCoinvariantsTensorIso R).hom) ≫
        (TauCeti.singularChains R).map inclQ
    dsimp only [F] at hnat0 ⊢
    rw [← Category.assoc, hnat0, Category.assoc, hEqMap, hnat1, Category.assoc]
  have hEx := shortExact_relChainsRepShortComplex R G Y B hB
  have : Epi (relChainsRepShortComplex R G Y B hB).g := hEx.epi_g
  have h0 : relChainsRepIncl R G Y B hB ≫ relChainsRepπ R G Y B hB = 0 :=
    (relChainsRepShortComplex R G Y B hB).zero
  have hcomp0 : F.map (relChainsRepIncl R G Y B hB) ≫ F.map (relChainsRepπ R G Y B hB) = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  have hCok1 : IsColimit (CokernelCofork.ofπ (f := F.map (relChainsRepIncl R G Y B hB))
      (F.map (relChainsRepπ R G Y B hB)) hcomp0) := by
    have : PreservesColimitsOfShape WalkingParallelPair F := inferInstance
    let hc := CokernelCofork.mapIsColimit _ hEx.exact.gIsCokernel F
    refine IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun j ↦ ?_)
    cases j with
    | zero => simp [CokernelCofork.ofπ, relChainsRepShortComplex, hcomp0]
    | one => simp [CokernelCofork.ofπ, relChainsRepShortComplex]
  have hCok2 : IsColimit ((TopPair.ofSubset Qsub).cokernelCoforkSingularChainComplex
      (ModuleCat.of R R)) :=
    (TopPair.ofSubset Qsub).isColimitCokernelCoforkSingularChainComplex (ModuleCat.of R R)
  have hsq' : fQ ≫ eY.inv = eB.inv ≫ F.map (relChainsRepIncl R G Y B hB) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hsq]
  let c1 := CokernelCofork.ofπ (f := F.map (relChainsRepIncl R G Y B hB))
    (eY.hom ≫ (TopPair.ofSubset Qsub).singularChainComplexπ (ModuleCat.of R R)) (by
      rw [← Category.assoc, hsq, Category.assoc]
      exact (congrArg (_ ≫ ·)
        (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset Qsub)
          (ModuleCat.of R R))).trans comp_zero)
  let c2 := CokernelCofork.ofπ (f := fQ) (eY.inv ≫ F.map (relChainsRepπ R G Y B hB)) (by
    rw [← Category.assoc, hsq', Category.assoc, hcomp0, comp_zero])
  have h1 : F.map (relChainsRepπ R G Y B hB) ≫ hCok1.desc c1 =
      eY.hom ≫ (TopPair.ofSubset Qsub).singularChainComplexπ (ModuleCat.of R R) :=
    hCok1.fac c1 WalkingParallelPair.one
  have h2 : (TopPair.ofSubset Qsub).singularChainComplexπ (ModuleCat.of R R) ≫
      hCok2.desc c2 = eY.inv ≫ F.map (relChainsRepπ R G Y B hB) :=
    hCok2.fac c2 WalkingParallelPair.one
  refine
    { hom := hCok1.desc c1
      inv := hCok2.desc c2
      hom_inv_id := Cofork.IsColimit.hom_ext hCok1
        (((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ hCok2.desc c2) h1).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (eY.hom ≫ ·) h2).trans (Iso.hom_inv_id_assoc _ _))))).trans
          (Category.comp_id _).symm)
      inv_hom_id := Cofork.IsColimit.hom_ext hCok2
        (((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ hCok1.desc c1) h2).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (eY.inv ≫ ·) h1).trans (Iso.inv_hom_id_assoc _ _))))).trans
          (Category.comp_id _).symm) }

end RelChainsRep

/-! ### 2. Equivariant Splitting and Projectivity -/

section Projectivity

variable (R : Type) [CommRing R] (G : Type) [Group G]

private lemma smul_simplex_range_subset_iff
    (Y : TopCat.{0}) [MulAction G Y] [ContinuousConstSMul G Y]
    (B : Set Y) (hB : ∀ (g : G) (y : Y), y ∈ B → g • y ∈ B)
    {m : ℕ} (g : G) (σ : (TopCat.toSSet.obj Y) _⦋m⦌) :
    Set.range (Y.toSSetObjEquiv _ (g • σ)) ⊆ B ↔
      Set.range (Y.toSSetObjEquiv _ σ) ⊆ B := by
  have hpt : ∀ t, Y.toSSetObjEquiv _ (g • σ) t = g • Y.toSSetObjEquiv _ σ t := fun _ ↦ rfl
  constructor
  · intro h y hy
    obtain ⟨t, rfl⟩ := hy
    have := hB g⁻¹ _ (h ⟨t, (hpt t).symm⟩)
    rw [hpt t, inv_smul_smul] at this
    exact this
  · intro h y hy
    obtain ⟨t, rfl⟩ := hy
    rw [hpt t]
    exact hB g _ (h ⟨t, rfl⟩)

private def retract_relChainsRep_X
    (Y : TopCat.{0}) [MulAction G Y] [ContinuousConstSMul G Y]
    (B : Set Y) (hB : ∀ (g : G) (y : Y), y ∈ B → g • y ∈ B) (m : ℕ) :
    Retract ((relChainsRep R G Y B hB).X m) ((TauCeti.singularChainsRep R Y G).X m) := by
  classical
  let _ : MulAction G B := subspaceMulAction G Y B hB
  let _ : ContinuousConstSMul G B := subspaceContinuousConstSMul G Y B hB
  let inclB : TopCat.of B ⟶ Y := (TopPair.ofSubset B).map
  let raw : ((TauCeti.singularChains R).obj Y).X m →ₗ[R]
      ((TauCeti.singularChains R).obj Y).X m :=
    TauCeti.chainsDesc fun σ ↦
      if Set.range (Y.toSSetObjEquiv _ σ) ⊆ B then 0 else TauCeti.simplexChain σ (1 : R)
  have hraw_inter : ∀ g : G,
      raw.comp (TauCeti.singularChainsRepresentation R Y G m g) =
        (TauCeti.singularChainsRepresentation R Y G m g).comp raw := fun g ↦
    TauCeti.singularChains_linearMap_ext fun σ ↦ by
      simp only [LinearMap.comp_apply, TauCeti.singularChainsRepresentation_simplexChain, raw,
        TauCeti.chainsDesc_simplexChain_one]
      rw [smul_simplex_range_subset_iff G Y B hB g σ]
      split_ifs <;> simp
  let rawRep : (TauCeti.singularChainsRep R Y G).X m ⟶ (TauCeti.singularChainsRep R Y G).X m :=
    Rep.ofHom ⟨raw, hraw_inter⟩
  have hkill : (relChainsRepIncl R G Y B hB).f m ≫ rawRep = 0 := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TauCeti.singularChains_linearMap_ext
      fun τ ↦ ?_))
    change raw (((TauCeti.singularChains R).map inclB).f m (TauCeti.simplexChain τ 1)) = 0
    rw [TauCeti.singularChains_map_f_simplexChain]
    dsimp only [raw]
    rw [TauCeti.chainsDesc_simplexChain_one]
    have hsub : Set.range (Y.toSSetObjEquiv _ ((TopCat.toSSet.map inclB).app _ τ)) ⊆ B := by
      rintro y ⟨t, rfl⟩; exact ((TopCat.of B).toSSetObjEquiv _ τ t).2
    simp only [hsub, ↓reduceIte]
  have hEx_m := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (shortExact_relChainsRepShortComplex R G Y B hB) m
  have : Epi ((relChainsRepShortComplex R G Y B hB).map
      (HomologicalComplex.eval (Rep.{0} R G) (ComplexShape.down ℕ) m)).g := hEx_m.epi_g
  let s : (relChainsRep R G Y B hB).X m ⟶ (TauCeti.singularChainsRep R Y G).X m :=
    hEx_m.exact.gIsCokernel.desc (CokernelCofork.ofπ rawRep hkill)
  have hπs : (relChainsRepπ R G Y B hB).f m ≫ s = rawRep :=
    hEx_m.exact.gIsCokernel.fac _ WalkingParallelPair.one
  have hsπ : s ≫ (relChainsRepπ R G Y B hB).f m = 𝟙 _ := by
    have : Epi ((relChainsRepπ R G Y B hB).f m) := hEx_m.epi_g
    refine (cancel_epi ((relChainsRepπ R G Y B hB).f m)).1 ?_
    rw [Category.comp_id, ← Category.assoc, hπs]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TauCeti.singularChains_linearMap_ext
      fun σ ↦ ?_))
    change (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f m)
        (raw (TauCeti.simplexChain σ 1)) =
      (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f m)
        (TauCeti.simplexChain σ 1)
    dsimp only [raw]
    rw [TauCeti.chainsDesc_simplexChain_one]
    split_ifs with hsub
    · change (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f m).hom 0 = _
      rw [map_zero]
      have hmem : σ ∈ Set.range ((TopCat.toSSet.map inclB).app _) :=
        (TopPair.ofSubset B).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ σ |>.mpr
          fun _ hy ↦ ⟨⟨_, hsub hy⟩, rfl⟩
      obtain ⟨τ, rfl⟩ := hmem
      have hz := congrArg (fun φ ↦ (φ.f m).hom (TauCeti.simplexChain τ 1))
        (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset B)
          (ModuleCat.of R R))
      change (((TopPair.ofSubset B).singularChainComplexπ (ModuleCat.of R R)).f m).hom
          ((((TauCeti.singularChains R).map inclB).f m).hom (TauCeti.simplexChain τ 1)) = 0 at hz
      rw [TauCeti.singularChains_map_f_simplexChain] at hz
      exact hz.symm
    · rfl
  exact ⟨s, (relChainsRepπ R G Y B hB).f m, hsπ⟩

private lemma projective_relChainsRep_X
    (Y : TopCat.{0}) [MulAction G Y] [ContinuousConstSMul G Y] [IsCancelSMul G Y]
    (B : Set Y) (hB : ∀ (g : G) (y : Y), y ∈ B → g • y ∈ B) (m : ℕ) :
    Projective ((relChainsRep R G Y B hB).X m) :=
  Retract.projective (retract_relChainsRep_X R G Y B hB m)

private def ofMulActionTensorIso (S U : Type) [MulAction G S] [MulAction G U] :
    Rep.ofMulAction R G S ⊗ Rep.ofMulAction R G U ≅ Rep.ofMulAction R G (S × U) :=
  Rep.mkIso <|
    .mk
      ((TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv R)
          (MonoidAlgebra.coeffLinearEquiv R)).trans
        ((finsuppTensorFinsupp R R R R S U).trans
          ((Finsupp.lcongr (Equiv.refl (S × U)) (TensorProduct.lid R R)).trans
            (MonoidAlgebra.coeffLinearEquiv R).symm)))
      fun g ↦ TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun s ↦ LinearMap.ext_ring <|
        MonoidAlgebra.lhom_ext' fun u ↦ LinearMap.ext_ring <| by
          simp [Representation.ofMulAction_single, finsuppTensorFinsupp_single]

private instance isCancelSMul_prod_right {S U : Type} [MulAction G S] [MulAction G U]
    [IsCancelSMul G U] : IsCancelSMul G (S × U) where
  left_cancel' g p q h := by
    have := congrArg (g⁻¹ • ·) h
    simpa [inv_smul_smul] using this
  right_cancel' _ _ p h := IsCancelSMul.right_cancel _ _ p.2 (congrArg Prod.snd h)

private lemma projective_relChainsRep_tensor_singularChainsRep
    (X E : TopCat.{0}) [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E]
    (A : Set X) (hA : ∀ (g : G) (x : X), x ∈ A → g • x ∈ A) (p q : ℕ) :
    Projective ((relChainsRep R G X A hA).X p ⊗ (TauCeti.singularChainsRep R E G).X q) := by
  let r := retract_relChainsRep_X R G X A hA p
  let rTensor : Retract ((relChainsRep R G X A hA).X p ⊗ (TauCeti.singularChainsRep R E G).X q)
      ((TauCeti.singularChainsRep R X G).X p ⊗ (TauCeti.singularChainsRep R E G).X q) :=
    { i := r.i ▷ _
      r := r.r ▷ _
      retract := by rw [← comp_whiskerRight, r.retract, id_whiskerRight] }
  let ePerm : (TauCeti.singularChainsRep R X G).X p ⊗ (TauCeti.singularChainsRep R E G).X q ≅
      Rep.ofMulAction R G ((TopCat.toSSet.obj X) _⦋p⦌ × (TopCat.toSSet.obj E) _⦋q⦌) :=
    tensorIso (Rep.mkIso (TauCeti.singularChainsEquivOfMulAction R X G p))
      (Rep.mkIso (TauCeti.singularChainsEquivOfMulAction R E G q)) ≪≫
      ofMulActionTensorIso R G _ _
  have : Projective (Rep.ofMulAction R G
      ((TopCat.toSSet.obj X) _⦋p⦌ × (TopCat.toSSet.obj E) _⦋q⦌)) :=
    TauCeti.projective_ofMulAction R _
  have : Projective ((TauCeti.singularChainsRep R X G).X p ⊗
      (TauCeti.singularChainsRep R E G).X q) :=
    Projective.of_iso ePerm.symm inferInstance
  exact Retract.projective rTensor

private lemma projective_mapBifunctor_X
    (X E : TopCat.{0}) [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E]
    (A : Set X) (hA : ∀ (g : G) (x : X), x ∈ A → g • x ∈ A) (m : ℕ) :
    Projective ((HomologicalComplex.mapBifunctor (relChainsRep R G X A hA)
      (TauCeti.singularChainsRep R E G) (curriedTensor (Rep.{0} R G))
        (ComplexShape.down ℕ)).X m) := by
  let B := ((curriedTensor (Rep.{0} R G)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj (relChainsRep R G X A hA) |>.obj
      (TauCeti.singularChainsRep R E G)
  have : ∀ pq : (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) ⁻¹' {m},
      Projective (B.toGradedObject.mapObjFun (ComplexShape.π (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) (ComplexShape.down ℕ)) m pq) :=
    fun pq ↦ projective_relChainsRep_tensor_singularChainsRep R G X E A hA pq.1.1 pq.1.2
  change Projective (∐ B.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) m)
  infer_instance

end Projectivity

/-! ### 3. Additive Functors Preserve Quasi-Isomorphisms Between Projective Chain Complexes -/

section AdditivePreservesQuasiIso

private lemma coneShortComplex_map_shortExact
    {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [Category* ℬ] [Abelian ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {P Q : ChainComplex 𝒜 ℕ} (φ : P ⟶ Q) :
    ((HomologicalComplex.homotopyCofiber.coneShortComplex φ (fun j ↦ ⟨j + 1, rfl⟩)).map
      (F.mapHomologicalComplex _)).ShortExact := by
  let hc : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j := fun j ↦ ⟨j + 1, rfl⟩
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have h₀ : IsZero ((0 : ChainComplex 𝒜 ℕ).X i) :=
    (HomologicalComplex.eval 𝒜 _ i).map_isZero (Limits.isZero_zero _)
  have hsplit : ((HomologicalComplex.homotopyCofiber.coneShortComplex φ hc).map
      (HomologicalComplex.eval 𝒜 _ i)).Splitting := by
    by_cases hi : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
    · exact
        { r := HomologicalComplex.homotopyCofiber.sndX φ i
          s := HomologicalComplex.homotopyCofiber.fstX (0 : P ⟶ 0) i _ hi ≫
            HomologicalComplex.homotopyCofiber.inlX φ _ i hi
          f_r := by simp
          s_g := HomologicalComplex.homotopyCofiber.ext_from_X (0 : P ⟶ 0) _ i hi (by simp)
            (h₀.eq_of_src _ _)
          id := HomologicalComplex.homotopyCofiber.ext_from_X φ _ i hi (by simp) (by simp) }
    · have hz : IsZero ((HomologicalComplex.homotopyCofiber (0 : P ⟶ 0)).X i) :=
        HomologicalComplex.homotopyCofiber.isZero_X (0 : P ⟶ 0) i h₀ fun j hij ↦
          absurd ((ComplexShape.down ℕ).next_eq' hij ▸ hij) hi
      exact
        { r := HomologicalComplex.homotopyCofiber.sndX φ i
          s := 0
          f_r := by simp
          s_g := hz.eq_of_src _ _
          id := by simpa using HomologicalComplex.homotopyCofiber.sndX_inrX φ i hi }
  exact (hsplit.map F).shortExact

private lemma quasiIso_map_of_projective
    {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [Category* ℬ] [Abelian ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive]
    {P Q : ChainComplex 𝒜 ℕ} [∀ m, Projective (P.X m)] [∀ m, Projective (Q.X m)]
    (φ : P ⟶ Q) [QuasiIso φ] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) := by
  let hc : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j := fun j ↦ ⟨j + 1, rfl⟩
  let α : Arrow.mk (𝟙 P) ⟶ Arrow.mk φ := Arrow.homMk (𝟙 P) φ (by simp)
  have : QuasiIso α.left := by change QuasiIso (𝟙 P); infer_instance
  have : QuasiIso α.right := by change QuasiIso φ; infer_instance
  let hMap : HomologicalComplex.homotopyCofiber (𝟙 P) ⟶
      HomologicalComplex.homotopyCofiber φ :=
    HomologicalComplex.homotopyCofiber.mapArrowHom (𝟙 P) φ hc α
  have : QuasiIso hMap := HomologicalComplex.homotopyCofiber.quasiIso_mapArrowHom (𝟙 P) φ hc α
  have hAcycId : (HomologicalComplex.homotopyCofiber (𝟙 P)).Acyclic :=
    HomologicalComplex.homotopyCofiber.acyclic_id P hc
  have hAcycφ : (HomologicalComplex.homotopyCofiber φ).Acyclic := fun i ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hAcycId i).isZero_homology.of_iso (asIso (HomologicalComplex.homologyMap hMap i)).symm
  have hProjCone (i : ℕ) : Projective ((HomologicalComplex.homotopyCofiber φ).X i) := by
    cases i with
    | zero =>
      have h0 : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by simp
      let e0 : Q.X 0 ≅ (HomologicalComplex.homotopyCofiber φ).X 0 :=
        { hom := HomologicalComplex.homotopyCofiber.inrX φ 0
          inv := HomologicalComplex.homotopyCofiber.sndX φ 0
          hom_inv_id := HomologicalComplex.homotopyCofiber.inrX_sndX φ 0
          inv_hom_id := HomologicalComplex.homotopyCofiber.sndX_inrX φ 0 h0 }
      exact Projective.of_iso e0 inferInstance
    | succ i =>
      exact Projective.of_iso
        (HomologicalComplex.homotopyCofiber.XIsoBiprod φ (i + 1) i rfl).symm inferInstance
  have hProjHom (i : ℕ) : Projective ((HomologicalComplex.homotopyCofiber φ).homology i) :=
    Projective.of_iso ((hAcycφ i).isZero_homology.isoZero).symm inferInstance
  have hProjCyc (i : ℕ) : Projective ((HomologicalComplex.homotopyCofiber φ).cycles i) :=
    ChainComplex.projective_cycles_of_projective_homology _ i
  obtain ⟨hContrφ⟩ := hAcycφ.nonempty_homotopy_id_zero_of_projective_cycles hProjCyc
  let hContrId : Homotopy (𝟙 (HomologicalComplex.homotopyCofiber (𝟙 P))) 0 :=
    HomologicalComplex.homotopyCofiber.homotopyToZeroOfId P hc
  have hFAcycId : ((F.mapHomologicalComplex _).obj
      (HomologicalComplex.homotopyCofiber (𝟙 P))).Acyclic :=
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans (F.mapHomotopy hContrId)).trans
      (Homotopy.ofEq (Functor.map_zero _ _ _))).acyclic
  have hFAcycφ : ((F.mapHomologicalComplex _).obj
      (HomologicalComplex.homotopyCofiber φ)).Acyclic :=
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans (F.mapHomotopy hContrφ)).trans
      (Homotopy.ofEq (Functor.map_zero _ _ _))).acyclic
  have hQuasi2 : QuasiIso ((F.mapHomologicalComplex _).map hMap) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (hFAcycId i).isZero_homology.isIso (hFAcycφ i).isZero_homology _
  let fSC : (HomologicalComplex.homotopyCofiber.coneShortComplex (𝟙 P) hc).map
      (F.mapHomologicalComplex _) ⟶
      (HomologicalComplex.homotopyCofiber.coneShortComplex φ hc).map
      (F.mapHomologicalComplex _) :=
    { τ₁ := (F.mapHomologicalComplex _).map φ
      τ₂ := (F.mapHomologicalComplex _).map hMap
      τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp only [ShortComplex.map_f]
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        simp [hMap, α]
      comm₂₃ := by
        dsimp only [ShortComplex.map_g]
        rw [Category.comp_id, ← Functor.map_comp]
        congr 1
        simp only [hMap, ← HomologicalComplex.homotopyCofiber.mapArrowHom_comp]
        congr 1
        ext <;> simp [α] }
  exact HomologySequence.quasiIso_τ₁ fSC
    (coneShortComplex_map_shortExact F (𝟙 P)) (coneShortComplex_map_shortExact F φ)
    hQuasi2 inferInstance

end AdditivePreservesQuasiIso

/-! ### 4. Equivariant Relative Eilenberg–Zilber and Coinvariants -/

section EquivariantShuffle

variable (R : Type) [CommRing R] (G : Type) [Group G]

@[instance_reducible]
private def prodTensorMulAction (X E : TopCat.{0}) [MulAction G X] [MulAction G E] :
    MulAction G ↑(X ⊗ E) :=
  inferInstanceAs (MulAction G (X × E))

private lemma prodTensorContinuousConstSMul (X E : TopCat.{0}) [MulAction G X]
    [ContinuousConstSMul G X] [MulAction G E] [ContinuousConstSMul G E] :
    @ContinuousConstSMul G ↑(X ⊗ E) _ (prodTensorMulAction G X E).toSMul :=
  inferInstanceAs (ContinuousConstSMul G (X × E))

private def mapBicomplexTotalIso
    {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [Category* ℬ] [Abelian ℬ]
    (H : 𝒜 ⥤ ℬ) [H.Additive]
    (B₁ : HomologicalComplex₂ 𝒜 (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (B₂ : HomologicalComplex₂ ℬ (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    [∀ m, PreservesColimit (Discrete.functor (B₁.toGradedObject.mapObjFun
      (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ)) m)) H]
    (ePQ : ∀ p q, H.obj ((B₁.X p).X q) ≅ (B₂.X p).X q)
    (hd1 : ∀ p q, H.map ((B₁.d (p + 1) p).f q) ≫ (ePQ p q).hom =
      (ePQ (p + 1) q).hom ≫ (B₂.d (p + 1) p).f q)
    (hd2 : ∀ p q, H.map ((B₁.X p).d (q + 1) q) ≫ (ePQ p q).hom =
      (ePQ p (q + 1)).hom ≫ (B₂.X p).d (q + 1) q) :
    ((H.mapHomologicalComplex (ComplexShape.down ℕ)).obj (B₁.total (ComplexShape.down ℕ))) ≅
      B₂.total (ComplexShape.down ℕ) := by
  let π := ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
  let hcomp (m : ℕ) : H.obj ((B₁.total (ComplexShape.down ℕ)).X m) ≅
      (B₂.total (ComplexShape.down ℕ)).X m := by
    let hc1 : IsColimit (H.mapCocone (B₁.toGradedObject.cofanMapObj π m)) :=
      isColimitOfPreserves H (B₁.toGradedObject.isColimitCofanMapObj π m)
    let tgt : Cocone (Discrete.functor (B₁.toGradedObject.mapObjFun π m) ⋙ H) :=
      { pt := (B₂.total (ComplexShape.down ℕ)).X m
        ι :=
          { app := fun j ↦ (ePQ j.as.1.1 j.as.1.2).hom ≫
              B₂.ιTotal (ComplexShape.down ℕ) j.as.1.1 j.as.1.2 m j.as.2
            naturality := fun {x y} f ↦ by
              cases x; cases y; obtain rfl := Discrete.eq_of_hom f
              have : f = 𝟙 _ := Subsingleton.elim _ _; subst this; simp } }
    let hom_m : H.obj ((B₁.total (ComplexShape.down ℕ)).X m) ⟶
        (B₂.total (ComplexShape.down ℕ)).X m := hc1.desc tgt
    let inv_m : (B₂.total (ComplexShape.down ℕ)).X m ⟶
        H.obj ((B₁.total (ComplexShape.down ℕ)).X m) :=
      B₂.totalDesc fun p q h ↦
        (ePQ p q).inv ≫ H.map (B₁.ιTotal (ComplexShape.down ℕ) p q m h)
    refine
      { hom := hom_m
        inv := inv_m
        hom_inv_id := hc1.hom_ext fun pq ↦ by
          rcases pq with ⟨⟨⟨p, q⟩, (h : p + q = m)⟩⟩
          have hfac : H.map (B₁.ιTotal (ComplexShape.down ℕ) p q m h) ≫ hom_m =
              (ePQ p q).hom ≫ B₂.ιTotal (ComplexShape.down ℕ) p q m h :=
            IsColimit.fac hc1 tgt ⟨⟨(p, q), h⟩⟩
          change H.map (B₁.ιTotal (ComplexShape.down ℕ) p q m h) ≫ (hom_m ≫ inv_m) =
            H.map (B₁.ιTotal (ComplexShape.down ℕ) p q m h) ≫ 𝟙 _
          rw [Category.comp_id, ← Category.assoc, hfac, Category.assoc]
          dsimp only [inv_m]
          rw [HomologicalComplex₂.ι_totalDesc, Iso.hom_inv_id_assoc]
        inv_hom_id := HomologicalComplex₂.total.hom_ext _ fun p q h ↦ by
          rw [Category.comp_id, ← Category.assoc]
          dsimp only [inv_m]
          rw [HomologicalComplex₂.ι_totalDesc, Category.assoc]
          have hfac : H.map (B₁.ιTotal (ComplexShape.down ℕ) p q m h) ≫ hom_m =
              (ePQ p q).hom ≫ B₂.ιTotal (ComplexShape.down ℕ) p q m h :=
            IsColimit.fac hc1 tgt ⟨⟨(p, q), h⟩⟩
          rw [hfac, Iso.inv_hom_id_assoc] }
  have hinv_eq (n p' q' : ℕ) (h' : p' + q' = n) :
      B₂.ιTotal (ComplexShape.down ℕ) p' q' n h' ≫ (hcomp n).inv =
        (ePQ p' q').inv ≫ H.map (B₁.ιTotal (ComplexShape.down ℕ) p' q' n h') := by
    dsimp only [hcomp]; exact HomologicalComplex₂.ι_totalDesc _ _ _ _ _
  have hhom_eq (n p' q' : ℕ) (h' : p' + q' = n) :
      H.map (B₁.ιTotal (ComplexShape.down ℕ) p' q' n h') ≫ (hcomp n).hom =
        (ePQ p' q').hom ≫ B₂.ιTotal (ComplexShape.down ℕ) p' q' n h' := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← hinv_eq n p' q' h', Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  refine HomologicalComplex.Hom.isoOfComponents hcomp fun i j (hij : j + 1 = i) ↦ ?_
  subst hij
  rw [← Iso.eq_inv_comp]; symm
  refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
  simp only [Functor.mapHomologicalComplex_obj_d]
  rw [← Category.assoc, hinv_eq (j + 1) p q h, Category.assoc,
    ← Functor.map_comp_assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Functor.map_add,
    Preadditive.add_comp, Preadditive.comp_add, HomologicalComplex₂.total_d,
    Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  congr 1
  · rcases p with _ | p
    · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp),
        HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), Functor.map_zero,
        zero_comp, comp_zero]
    · have h' : p + q = j := by have : p + 1 + q = j + 1 := h; omega
      rw [HomologicalComplex₂.d₁_eq B₁ _ (ComplexShape.down_mk _ _ rfl) q j h',
        HomologicalComplex₂.d₁_eq B₂ _ (ComplexShape.down_mk _ _ rfl) q j h',
        Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul,
        Functor.map_comp, Category.assoc, hhom_eq j p q h',
        ← Category.assoc (H.map _), hd1 p q, Category.assoc, Iso.inv_hom_id_assoc]
  · rcases q with _ | q
    · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp),
        HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), Functor.map_zero,
        zero_comp, comp_zero]
    · have h' : p + q = j := by have : p + (q + 1) = j + 1 := h; omega
      rw [HomologicalComplex₂.d₂_eq B₁ _ p (ComplexShape.down_mk _ _ rfl) j h',
        HomologicalComplex₂.d₂_eq B₂ _ p (ComplexShape.down_mk _ _ rfl) j h',
        Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul,
        Functor.map_comp, Category.assoc, hhom_eq j p q h',
        ← Category.assoc (H.map _), hd2 p q, Category.assoc, Iso.inv_hom_id_assoc]

private def mapBifunctorForget₂Iso (K L : ChainComplex (Rep.{0} R G) ℕ)
    (K' L' : ChainComplex (ModuleCat.{0} R) ℕ)
    (eK : ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).mapHomologicalComplex _).obj K ≅ K')
    (eL : ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).mapHomologicalComplex _).obj L ≅ L') :
    ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).mapHomologicalComplex _).obj
        (HomologicalComplex.mapBifunctor K L (curriedTensor (Rep.{0} R G))
          (ComplexShape.down ℕ)) ≅
      K' ⊗ L' :=
  mapBicomplexTotalIso (forget₂ (Rep.{0} R G) (ModuleCat.{0} R))
    (((curriedTensor (Rep.{0} R G)).mapBifunctorHomologicalComplex _ _).obj K |>.obj L)
    (((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex _ _).obj K' |>.obj L')
    (fun p q ↦ ((HomologicalComplex.eval _ _ p).mapIso eK) ⊗ᵢ
      ((HomologicalComplex.eval _ _ q).mapIso eL))
    (fun p q ↦ by
      change ((forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).map (K.d (p + 1) p) ⊗ₘ 𝟙 _) ≫
          (eK.hom.f p ⊗ₘ eL.hom.f q) =
        (eK.hom.f (p + 1) ⊗ₘ eL.hom.f q) ≫ (K'.d (p + 1) p ⊗ₘ 𝟙 _)
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
      exact congrArg (· ⊗ₘ eL.hom.f q) (eK.hom.comm (p + 1) p).symm)
    (fun p q ↦ by
      change (𝟙 _ ⊗ₘ (forget₂ (Rep.{0} R G) (ModuleCat.{0} R)).map (L.d (q + 1) q)) ≫
          (eK.hom.f p ⊗ₘ eL.hom.f q) =
        (eK.hom.f p ⊗ₘ eL.hom.f (q + 1)) ≫ (𝟙 _ ⊗ₘ L'.d (q + 1) q)
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
      exact congrArg (eK.hom.f p ⊗ₘ ·) (eL.hom.comm (q + 1) q).symm)

private def coinvariantsMapBifunctorIso (K L : ChainComplex (Rep.{0} R G) ℕ) :
    ((Rep.coinvariantsFunctor.{0} R G).mapHomologicalComplex _).obj
        (HomologicalComplex.mapBifunctor K L (curriedTensor (Rep.{0} R G))
          (ComplexShape.down ℕ)) ≅
      HomologicalComplex.mapBifunctor K L (Rep.coinvariantsTensor.{0} R G)
        (ComplexShape.down ℕ) :=
  mapBicomplexTotalIso (Rep.coinvariantsFunctor.{0} R G)
    (((curriedTensor (Rep.{0} R G)).mapBifunctorHomologicalComplex _ _).obj K |>.obj L)
    (((Rep.coinvariantsTensor.{0} R G).mapBifunctorHomologicalComplex _ _).obj K |>.obj L)
    (fun _ _ ↦ Iso.refl _)
    (fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
    (fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

private def equivariantShuffleRel
    (X E : TopCat.{0}) [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G E] [ContinuousConstSMul G E]
    (A : Set X) (hA : ∀ (g : G) (x : X), x ∈ A → g • x ∈ A) :
    HomologicalComplex.mapBifunctor (relChainsRep R G X A hA)
        (TauCeti.singularChainsRep R E G) (curriedTensor (Rep.{0} R G))
        (ComplexShape.down ℕ) ⟶
      @relChainsRep R _ G _ (X ⊗ E) (prodTensorMulAction G X E)
        (prodTensorContinuousConstSMul G X E)
        (CartesianMonoidalCategory.fst X E ⁻¹' A) (fun g p hp ↦ hA g p.1 hp) := by
  let _ : MulAction G ↑(X ⊗ E) := prodTensorMulAction G X E
  let _ : ContinuousConstSMul G ↑(X ⊗ E) := prodTensorContinuousConstSMul G X E
  let U := forget₂ (Rep.{0} R G) (ModuleCat.{0} R)
  let K := relChainsRep R G X A hA
  let L := TauCeti.singularChainsRep R E G
  let K' := (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R)
  let L' := (TopCat.toSSet.obj E).chainComplex (ModuleCat.of R R)
  let eK := relChainsRepForget₂Iso R G X A hA
  let eL := TauCeti.singularChainsRepForget₂Iso R E G
  let eDom := mapBifunctorForget₂Iso R G K L K' L' eK eL
  let B := CartesianMonoidalCategory.fst X E ⁻¹' A
  let hB : ∀ (g' : G) (p : ↑(X ⊗ E)), p ∈ B → g' • p ∈ B :=
    fun g' p hp ↦ hA g' p.1 hp
  let M := HomologicalComplex.mapBifunctor K L (curriedTensor (Rep.{0} R G)) (ComplexShape.down ℕ)
  let luMap : (TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R ⊗ ModuleCat.of R R) ⟶
      (TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R) :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} R)).map (λ_ (ModuleCat.of R R)).hom).app _
  let baseMap : ((U.mapHomologicalComplex _).obj M) ⟶
      (TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R) :=
    eDom.hom ≫ TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R) ≫ luMap
  refine
    { f := fun m ↦ Rep.ofHom
        { toLinearMap := (baseMap.f m).hom
          isIntertwining' := fun g ↦ by
            have hnat := TopCat.shuffleRel_naturality X E A (ModuleCat.of R R) (ModuleCat.of R R)
              (smulTopHom G X g) (fun x hx ↦ hA g x hx) (smulTopHom G E g)
            have hluNat := ((SSetPair.chainComplexFunctor (ModuleCat.{0} R)).map
              (λ_ (ModuleCat.of R R)).hom).naturality
              (TopPair.toSSetPair.map (smulPairHom G (X ⊗ E) B hB g))
            have hpairEq : TopPair.ofSubsetMap (smulTopHom G X g ⊗ₘ smulTopHom G E g)
                (TopCat.mapsTo_tensorHom_preimage_fst (smulTopHom G X g) (smulTopHom G E g)
                  (fun x hx ↦ hA g x hx)) = smulPairHom G (X ⊗ E) B hB g :=
              TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans
                ((ConcreteCategory.hom_ext _ _ fun _ ↦ rfl).trans
                  (TopPair.ofSubsetMap_fst _ _).symm))
            rw [hpairEq] at hnat
            have hEqM : ModuleCat.ofHom ((M.X m).ρ g) ≫ baseMap.f m =
                baseMap.f m ≫ (TopPair.singularChainComplexMap (smulPairHom G (X ⊗ E) B hB g)
                  (ModuleCat.of R R)).f m := by
              refine (cancel_epi (eDom.inv.f m)).1 ?_
              have heDomInv : eDom.inv.f m ≫ ModuleCat.ofHom ((M.X m).ρ g) ≫ eDom.hom.f m =
                  (TopPair.singularChainComplexMap (smulPairHom G X A hA g)
                      (ModuleCat.of R R) ⊗ₘ
                    SSet.chainComplexMap (TopCat.toSSet.map (smulTopHom G E g))
                      (ModuleCat.of R R)).f m := by
                refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
                let ι' := HomologicalComplex.ιMapBifunctor K' L'
                  (curriedTensor (ModuleCat.{0} R)) (ComplexShape.down ℕ) p q m h
                let ι := HomologicalComplex.ιMapBifunctor K L (curriedTensor (Rep.{0} R G))
                  (ComplexShape.down ℕ) p q m h
                have hι : ι' ≫ eDom.inv.f m = (eK.inv.f p ⊗ₘ eL.inv.f q) ≫ U.map ι := by
                  dsimp only [ι', ι, eDom, mapBifunctorForget₂Iso, mapBicomplexTotalIso]
                  exact HomologicalComplex₂.ι_totalDesc
                    (((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex _ _).obj K'
                      |>.obj L') _ p q h
                have hι2 : U.map ι ≫ eDom.hom.f m = (eK.hom.f p ⊗ₘ eL.hom.f q) ≫ ι' := by
                  have hinv : eDom.inv.f m ≫ eDom.hom.f m = 𝟙 _ :=
                    congrArg (fun φ ↦ φ.f m) eDom.inv_hom_id
                  have hcomp : (eK.inv.f p ⊗ₘ eL.inv.f q) ≫ U.map ι ≫ eDom.hom.f m = ι' :=
                    (Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ eDom.hom.f m) hι.symm).trans
                        ((Category.assoc _ _ _).trans
                          ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))))
                  have h1 : (eK.hom.f p ⊗ₘ eL.hom.f q) ≫
                      (eK.inv.f p ⊗ₘ eL.inv.f q) = 𝟙 _ := by
                    rw [MonoidalCategory.tensorHom_comp_tensorHom, ← HomologicalComplex.comp_f,
                      ← HomologicalComplex.comp_f, eK.hom_inv_id, eL.hom_inv_id,
                      HomologicalComplex.id_f, HomologicalComplex.id_f, tensorHom_id,
                      id_whiskerRight]
                  exact ((Category.id_comp _).symm.trans
                    ((congrArg (· ≫ _) h1.symm).trans (Category.assoc _ _ _))).trans
                    (congrArg (_ ≫ ·) hcomp)
                have hnatι : U.map ι ≫ ModuleCat.ofHom ((M.X m).ρ g) =
                    ModuleCat.ofHom (((K.X p ⊗ L.X q)).ρ g) ≫ U.map ι := by
                  ext v; exact (LinearMap.congr_fun (ι.hom.2 g) v).symm
                have hK : eK.inv.f p ≫ ModuleCat.ofHom ((K.X p).ρ g) ≫ eK.hom.f p =
                    (TopPair.singularChainComplexMap (smulPairHom G X A hA g)
                      (ModuleCat.of R R)).f p :=
                  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
                have hL : eL.inv.f q ≫ ModuleCat.ofHom ((L.X q).ρ g) ≫ eL.hom.f q =
                    (SSet.chainComplexMap (TopCat.toSSet.map (smulTopHom G E g))
                      (ModuleCat.of R R)).f q := by
                  have hhom : eL.hom.f q = 𝟙 _ :=
                    TauCeti.singularChainsRepForget₂Iso_hom_f R E G q
                  have hinv_hom : (eL.inv.f q).hom = LinearMap.id := by
                    ext x
                    have hq := ConcreteCategory.congr_hom
                      (congrArg (fun φ ↦ φ.f q) eL.inv_hom_id) x
                    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hhom] at hq
                    exact hq
                  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
                  change (eL.hom.f q).hom ((L.X q).ρ g ((eL.inv.f q).hom x)) = _
                  rw [hhom, hinv_hom]
                  exact congrArg (fun f ↦ f.toFun x)
                    (TauCeti.singularChainsRepresentation_apply (k := R) (E := E) (G := G) q g)
                have hKL : (eK.inv.f p ⊗ₘ eL.inv.f q) ≫
                    ModuleCat.ofHom ((K.X p ⊗ L.X q).ρ g) ≫ (eK.hom.f p ⊗ₘ eL.hom.f q) =
                    (TopPair.singularChainComplexMap (smulPairHom G X A hA g)
                        (ModuleCat.of R R)).f p ⊗ₘ
                      (SSet.chainComplexMap (TopCat.toSSet.map (smulTopHom G E g))
                        (ModuleCat.of R R)).f q := by
                  change (eK.inv.f p ⊗ₘ eL.inv.f q) ≫
                      (ModuleCat.ofHom ((K.X p).ρ g) ⊗ₘ ModuleCat.ofHom ((L.X q).ρ g)) ≫
                      (eK.hom.f p ⊗ₘ eL.hom.f q) = _
                  rw [MonoidalCategory.tensorHom_comp_tensorHom,
                    MonoidalCategory.tensorHom_comp_tensorHom, hK, hL]; rfl
                let φK := TopPair.singularChainComplexMap (smulPairHom G X A hA g)
                  (ModuleCat.of R R)
                let φL := SSet.chainComplexMap (TopCat.toSSet.map (smulTopHom G E g))
                  (ModuleCat.of R R)
                have hRHS : ι' ≫ (φK ⊗ₘ φL).f m = (φK.f p ⊗ₘ φL.f q) ≫ ι' := by
                  have h0 := HomologicalComplex.ι_mapBifunctorMap φK φL
                    (curriedTensor (ModuleCat.{0} R)) (ComplexShape.down ℕ) p q m h
                  change ι' ≫ (φK ⊗ₘ φL).f m =
                    (φK.f p ▷ L'.X q) ≫ (K'.X p ◁ φL.f q) ≫ ι' at h0
                  rwa [← Category.assoc, ← MonoidalCategory.tensorHom_def] at h0
                let ρM := ModuleCat.ofHom ((M.X m).ρ g)
                let ρKL := ModuleCat.ofHom ((K.X p ⊗ L.X q).ρ g)
                let eInv := eK.inv.f p ⊗ₘ eL.inv.f q
                let eHom := eK.hom.f p ⊗ₘ eL.hom.f q
                have h1 : ι' ≫ eDom.inv.f m ≫ ρM ≫ eDom.hom.f m =
                    (eInv ≫ ρKL ≫ eHom) ≫ ι' :=
                  ModuleCat.hom_ext (LinearMap.ext fun v ↦
                    (congrArg (fun x ↦ (eDom.hom.f m).hom (ρM.hom x))
                      (ConcreteCategory.congr_hom hι v)).trans
                    ((congrArg (eDom.hom.f m).hom
                        (ConcreteCategory.congr_hom hnatι (eInv.hom v))).trans
                      (ConcreteCategory.congr_hom hι2 (ρKL.hom (eInv.hom v)))))
                exact (h1.trans (congrArg (· ≫ ι') hKL)).trans hRHS.symm
              have h1 : eDom.inv.f m ≫ ModuleCat.ofHom ((M.X m).ρ g) ≫ baseMap.f m =
                  (TopPair.singularChainComplexMap (smulPairHom G X A hA g)
                      (ModuleCat.of R R) ⊗ₘ
                    SSet.chainComplexMap (TopCat.toSSet.map (smulTopHom G E g))
                      (ModuleCat.of R R)).f m ≫
                  (TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R)).f m ≫
                  luMap.f m := by
                dsimp only [baseMap]
                simp only [HomologicalComplex.comp_f]
                rw [← Category.assoc, ← Category.assoc, Category.assoc (eDom.inv.f m),
                  ← Category.assoc (eDom.inv.f m ≫ _), heDomInv, Category.assoc]
              have h2 : eDom.inv.f m ≫ baseMap.f m ≫
                  (TopPair.singularChainComplexMap (smulPairHom G (X ⊗ E) B hB g)
                    (ModuleCat.of R R)).f m =
                  (TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R)).f m ≫
                  luMap.f m ≫ (TopPair.singularChainComplexMap (smulPairHom G (X ⊗ E) B hB g)
                    (ModuleCat.of R R)).f m := by
                dsimp only [baseMap]
                simp only [HomologicalComplex.comp_f, ← Category.assoc]
                have hinv : eDom.inv.f m ≫ eDom.hom.f m = 𝟙 _ :=
                  congrArg (fun φ ↦ φ.f m) eDom.inv_hom_id
                rw [hinv, Category.id_comp, Category.assoc]
              rw [h1, h2]
              have hnat_m := congrArg (fun φ ↦ φ.f m) hnat
              have hluNat_m := congrArg (fun φ ↦ φ.f m) hluNat
              simp only [HomologicalComplex.comp_f] at hnat_m hluNat_m
              dsimp only [smulPairHom] at hnat_m ⊢
              rw [← Category.assoc, hnat_m, Category.assoc]
              exact congrArg (_ ≫ ·) hluNat_m
            exact congrArg ModuleCat.Hom.hom hEqM }
      comm' := fun i j (hij : j + 1 = i) ↦ by
        subst hij
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
        have hcomm := ConcreteCategory.congr_hom (baseMap.comm (j + 1) j) x
        change ((relChainsRep R G (X ⊗ E) B hB).d (j + 1) j).hom ((baseMap.f (j + 1)).hom x) =
          (baseMap.f j).hom ((M.d (j + 1) j).hom x)
        rw [relChainsRep_d]
        exact hcomm }

private lemma quasiIso_equivariantShuffleRel
    (X E : TopCat.{0}) [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G E] [ContinuousConstSMul G E]
    (A : Set X) (hA : ∀ (g : G) (x : X), x ∈ A → g • x ∈ A) :
    QuasiIso (equivariantShuffleRel R G X E A hA) := by
  let _ : MulAction G ↑(X ⊗ E) := prodTensorMulAction G X E
  let _ : ContinuousConstSMul G ↑(X ⊗ E) := prodTensorContinuousConstSMul G X E
  let U := forget₂ (Rep.{0} R G) (ModuleCat.{0} R)
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U]
  let K := relChainsRep R G X A hA
  let L := TauCeti.singularChainsRep R E G
  let eDom := mapBifunctorForget₂Iso R G K L _ _ (relChainsRepForget₂Iso R G X A hA)
    (TauCeti.singularChainsRepForget₂Iso R E G)
  let luMap : (TopPair.ofSubset (CartesianMonoidalCategory.fst X E ⁻¹' A)).singularChainComplex
      (ModuleCat.of R R ⊗ ModuleCat.of R R) ⟶
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X E ⁻¹' A)).singularChainComplex
        (ModuleCat.of R R) :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} R)).map (λ_ (ModuleCat.of R R)).hom).app _
  have : IsIso luMap := by
    have : IsIso ((SSetPair.chainComplexFunctor (ModuleCat.{0} R)).map
        (λ_ (ModuleCat.of R R)).hom) := Functor.map_isIso _ _
    exact NatIso.isIso_app_of_isIso _ _
  have hEq : (U.mapHomologicalComplex _).map (equivariantShuffleRel R G X E A hA) ≫
      (relChainsRepForget₂Iso R G (X ⊗ E) (CartesianMonoidalCategory.fst X E ⁻¹' A)
        (fun g p hp ↦ hA g p.1 hp)).hom =
      eDom.hom ≫ TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R) ≫ luMap :=
    HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  have h1 : QuasiIso (TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R)) :=
    TopCat.quasiIso_shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R)
  have h2 : QuasiIso (TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R) ≫ luMap) :=
    quasiIso_comp (hφ := h1) (hφ' := quasiIso_of_isIso luMap) _ _
  have h3 : QuasiIso (eDom.hom ≫
      TopCat.shuffleRel X E A (ModuleCat.of R R) (ModuleCat.of R R) ≫ luMap) :=
    quasiIso_comp (hφ := quasiIso_of_isIso eDom.hom) (hφ' := h2) _ _
  rw [← hEq] at h3
  exact quasiIso_of_comp_right (hφφ' := h3) _ _

end EquivariantShuffle

/-! ### 5. Exactness of Coinvariants with Free Chains, Fiber Truncation, and Thom Isomorphism -/

section ThomAssembly

private def finsuppFunctor (R : Type) [CommRing R] (G : Type) [Group G] (α : Type) :
    Rep.{0} R G ⥤ ModuleCat.{0} R where
  obj A := ModuleCat.of R (α →₀ A)
  map f := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom.toLinearMap)
  map_id A := ModuleCat.hom_ext (Finsupp.lhom_ext fun a x ↦ by simp)
  map_comp f g := ModuleCat.hom_ext (Finsupp.lhom_ext fun a x ↦ by simp)

private instance (R : Type) [CommRing R] (G : Type) [Group G] (α : Type) :
    (finsuppFunctor R G α).Additive where
  map_add {X Y f g} := ModuleCat.hom_ext (Finsupp.lhom_ext fun a x ↦ Finsupp.ext fun i ↦ by
    dsimp only [finsuppFunctor]; simp only [ModuleCat.hom_ofHom]; rfl)

private def coinvariantsTensorFreeNatIso (R : Type) [CommRing R] (G : Type) [Group G] (α : Type) :
    (Rep.coinvariantsTensor.{0} R G).flip.obj (Rep.free R G α) ≅ finsuppFunctor R G α :=
  NatIso.ofComponents
    (fun A ↦ (A.coinvariantsTensorFreeLEquiv α).toModuleIso)
    fun {A B} f ↦ Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a v ↦ by
      change B.coinvariantsTensorFreeToFinsupp α
          (Representation.Coinvariants.mk _ (f.hom a ⊗ₜ v)) =
        (Finsupp.mapRange.linearMap f.hom.toLinearMap)
          (A.coinvariantsTensorFreeToFinsupp α (Representation.Coinvariants.mk _ (a ⊗ₜ v)))
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add, map_add,
          map_add, h₁, h₂]
      | single i w =>
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add w₁ w₂ h₁ h₂ =>
          rw [Finsupp.single_add, TensorProduct.tmul_add, map_add, map_add,
            TensorProduct.tmul_add, map_add, map_add, map_add, h₁, h₂]
        | single g r =>
          change B.coinvariantsTensorFreeToFinsupp α
              (Representation.Coinvariants.mk (B.ρ.tprod (Representation.free R G α))
                (f.hom a ⊗ₜ Finsupp.single i (MonoidAlgebra.single g r))) =
            (Finsupp.mapRange.linearMap f.hom.toLinearMap)
              (A.coinvariantsTensorFreeToFinsupp α
                (Representation.Coinvariants.mk (A.ρ.tprod (Representation.free R G α))
                  (a ⊗ₜ Finsupp.single i (MonoidAlgebra.single g r))))
          rw [Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single,
            Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single,
            Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, map_smul]
          exact congrArg (fun z ↦ Finsupp.single i (r • z))
            (Rep.hom_comm_apply f g⁻¹ a).symm)

private lemma finsuppFunctor_preservesExact (R : Type) [CommRing R] (G : Type) [Group G]
    (α : Type) (S : ShortComplex (Rep.{0} R G)) (hS : S.Exact) :
    (S.map (finsuppFunctor R G α)).Exact := by
  have hMod : (S.map (forget₂ (Rep.{0} R G) (ModuleCat.{0} R))).Exact :=
    ShortComplex.Exact.map hS (forget₂ (Rep.{0} R G) (ModuleCat.{0} R))
  rw [ShortComplex.moduleCat_exact_iff] at hMod ⊢
  intro (x : α →₀ S.X₂) hx
  classical
  have hpt : ∀ i : α, ∃ y : S.X₁, S.f.hom y = x i := fun i ↦
    hMod (x i) (by
      have hi := Finsupp.ext_iff.mp hx i
      change S.g.hom (x i) = 0 at hi
      exact hi)
  let yFun : α → S.X₁ := fun i ↦ if h : x i = 0 then 0 else (hpt i).choose
  have hsupp : Set.Finite (Function.support yFun) :=
    x.support.finite_toSet.subset fun i hi ↦ by
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro hx0; exact hi (by simp [yFun, hx0])
  refine ⟨Finsupp.ofSupportFinite yFun hsupp, Finsupp.ext fun i ↦ ?_⟩
  change S.f.hom (yFun i) = x i
  dsimp only [yFun]
  split_ifs with hx0
  · simp [hx0]
  · exact (hpt i).choose_spec

private lemma quasiIso_coinvariantsTensor_singularChainsRep_X
    (R : Type) [CommRing R] (G : Type) [Group G]
    (E : TopCat.{0}) [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E]
    (q : ℕ) {K₁ K₂ : ChainComplex (Rep.{0} R G) ℕ} (φ : K₁ ⟶ K₂) [QuasiIso φ] :
    QuasiIso ((((Rep.coinvariantsTensor.{0} R G).flip.obj
      ((TauCeti.singularChainsRep R E G).X q)).mapHomologicalComplex _).map φ) := by
  let F := (Rep.coinvariantsTensor.{0} R G).flip.obj ((TauCeti.singularChainsRep R E G).X q)
  let eX : (TauCeti.singularChainsRep R E G).X q ≅
      Rep.free R G (MulAction.orbitRel.Quotient G ((TopCat.toSSet.obj E) _⦋q⦌)) :=
    Rep.mkIso (TauCeti.singularChainsEquivOfMulAction R E G q) ≪≫
      TauCeti.ofMulActionIsoFree R ((TopCat.toSSet.obj E) _⦋q⦌)
  let eF : F ≅ finsuppFunctor R G
      (MulAction.orbitRel.Quotient G ((TopCat.toSSet.obj E) _⦋q⦌)) :=
    (Rep.coinvariantsTensor.{0} R G).flip.mapIso eX ≪≫ coinvariantsTensorFreeNatIso R G _
  let _ : F.Additive := Functor.additive_of_iso eF.symm
  have hPres (S : ShortComplex (Rep.{0} R G)) (hS : S.Exact) : (S.map F).Exact :=
    ShortComplex.exact_of_iso (ShortComplex.mapNatIso S eF.symm)
      (finsuppFunctor_preservesExact R G _ S hS)
  let _ : F.PreservesHomology := Functor.preservesHomology_of_map_exact F hPres
  exact HomologicalComplex.quasiIso_map_of_preservesHomology φ F

private lemma quasiIso_mapBifunctor_coinvariantsTensor_left
    (R : Type) [CommRing R] (G : Type) [Group G]
    (E : TopCat.{0}) [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E]
    {K₁ K₂ : ChainComplex (Rep.{0} R G) ℕ} (φ : K₁ ⟶ K₂) [QuasiIso φ] :
    QuasiIso (HomologicalComplex.mapBifunctorMap (F := Rep.coinvariantsTensor.{0} R G)
      (c := ComplexShape.down ℕ) φ (𝟙 (TauCeti.singularChainsRep R E G))) := by
  let L := TauCeti.singularChainsRep R E G
  let Φ := (((Rep.coinvariantsTensor.{0} R G).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).map φ).app L
  have hq := HomologicalComplex₂.quasiIso_total_map_of_rows Φ fun q ↦
    quasiIso_coinvariantsTensor_singularChainsRep_X R G E q φ
  have heq : HomologicalComplex.mapBifunctorMap (F := Rep.coinvariantsTensor.{0} R G)
      (c := ComplexShape.down ℕ) φ (𝟙 L) =
      HomologicalComplex₂.total.map Φ (ComplexShape.down ℕ) := by
    unfold HomologicalComplex.mapBifunctorMap; simp [Φ]
  rwa [heq]

/-- Rank-$1$ sign-power representation of $\mathfrak{S}_k$ on $R$ acting by
$\sigma \cdot x = \mathrm{sgn}(\sigma)^n x$. -/
@[expose]
def signPowerRep (R : Type) [CommRing R] (k n : ℕ) : Rep.{0} R (Equiv.Perm (Fin k)) :=
  Rep.of
    { toFun := fun σ ↦ (((Equiv.Perm.sign σ : ℤ) : R) ^ n) • (LinearMap.id : R →ₗ[R] R)
      map_one' := by ext; simp
      map_mul' := fun σ τ ↦ by
        ext
        simp only [map_mul, Units.val_mul, Int.cast_mul, mul_pow, LinearMap.smul_apply,
          LinearMap.id_apply, smul_eq_mul, mul_one, mul_apply_eq_comp] }

private def fiberPairTopHomologyRepIso (R : Type) [CommRing R] (n k : ℕ) :
    (relChainsRep R (Equiv.Perm (Fin k)) (TopCat.of (SphereFiber n k)) (fatWedge n k)
        (fun g _ hf ↦ (smul_mem_fatWedge_iff g).mpr hf)).homology (k * n) ≅
      signPowerRep R k n := by
  let G := Equiv.Perm (Fin k)
  let hW : ∀ (g : G) (f : SphereFiber n k), f ∈ fatWedge n k → g • f ∈ fatWedge n k :=
    fun g _ hf ↦ (smul_mem_fatWedge_iff g).mpr hf
  let K := relChainsRep R G (TopCat.of (SphereFiber n k)) (fatWedge n k) hW
  let P := TopPair.ofSubset (X := TopCat.of (SphereFiber n k)) (fatWedge n k)
  let U := forget₂ (Rep.{0} R G) (ModuleCat.{0} R)
  let eC := relChainsRepForget₂Iso R G (TopCat.of (SphereFiber n k)) (fatWedge n k) hW
  let eTop := fiberPairTopHomologyIso R n k
  let hl := (K.sc (k * n)).homologyData.left
  let eForget : U.obj hl.H ≅ P.singularHomology (ModuleCat.of R R) (k * n) :=
    (hl.map U).homologyIso.symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ (k * n)).mapIso eC
  let eMod : U.obj hl.H ≅ ModuleCat.of R R := eForget ≪≫ eTop
  refine Rep.mkIso (.mk eMod.toLinearEquiv fun g ↦ LinearMap.ext fun x ↦ ?_)
  have hact := fiberPair_topHomology_perm_action R n k g
  have hHomAction : ModuleCat.ofHom (hl.H.ρ g) ≫ eForget.hom =
      eForget.hom ≫ TopPair.singularHomologyMap (smulPairHom G (TopCat.of (SphereFiber n k))
        (fatWedge n k) hW g) (ModuleCat.of R R) (k * n) := by
    let φg := TopPair.singularChainComplexMap (smulPairHom G (TopCat.of (SphereFiber n k))
      (fatWedge n k) hW g) (ModuleCat.of R R)
    let eCyc : U.obj hl.K ≅ (P.singularChainComplex (ModuleCat.of R R)).cycles (k * n) :=
      (hl.map U).cyclesIso.symm ≪≫ (HomologicalComplex.cyclesFunctor _ _ (k * n)).mapIso eC
    have hπNat : U.map hl.π ≫ eForget.hom =
        eCyc.hom ≫ (P.singularChainComplex (ModuleCat.of R R)).homologyπ (k * n) := by
      dsimp only [eForget, eCyc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        HomologicalComplex.homologyFunctor_map, HomologicalComplex.cyclesFunctor_map]
      change ((hl.map U).π ≫ (hl.map U).homologyIso.inv) ≫ _ = _
      rw [(hl.map U).π_comp_homologyIso_inv, Category.assoc]
      exact congrArg (_ ≫ ·) (HomologicalComplex.homologyπ_naturality eC.hom (k * n))
    have hiNat : eCyc.hom ≫ (P.singularChainComplex (ModuleCat.of R R)).iCycles (k * n) =
        U.map hl.i ≫ eC.hom.f (k * n) := by
      dsimp only [eCyc, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        HomologicalComplex.cyclesFunctor_map]
      rw [Category.assoc, HomologicalComplex.cyclesMap_i]
      have hNat2 :
          (hl.map U).cyclesIso.inv ≫ ((U.mapHomologicalComplex _).obj K).iCycles (k * n) =
          U.map hl.i := by
        rw [Iso.inv_comp_eq]; exact (hl.map U).cyclesIso_hom_comp_i.symm
      rw [← Category.assoc, hNat2]
    have hCycAct : ModuleCat.ofHom (hl.K.ρ g) ≫ eCyc.hom =
        eCyc.hom ≫ HomologicalComplex.cyclesMap φg (k * n) := by
      refine (cancel_mono ((P.singularChainComplex (ModuleCat.of R R)).iCycles (k * n))).1 ?_
      rw [Category.assoc, hiNat, Category.assoc, HomologicalComplex.cyclesMap_i,
        ← Category.assoc eCyc.hom, hiNat, Category.assoc]
      have hInter : ModuleCat.ofHom (hl.K.ρ g) ≫ U.map hl.i =
          U.map hl.i ≫ ModuleCat.ofHom ((K.X (k * n)).ρ g) := by
        ext v; exact LinearMap.congr_fun (hl.i.hom.2 g) v
      rw [← Category.assoc, hInter, Category.assoc]
      exact congrArg (_ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
    have : Epi (U.map hl.π) := inferInstance
    refine (cancel_epi (U.map hl.π)).1 ?_
    have hInterπ : U.map hl.π ≫ ModuleCat.ofHom (hl.H.ρ g) =
        ModuleCat.ofHom (hl.K.ρ g) ≫ U.map hl.π := by
      ext v; exact (LinearMap.congr_fun (hl.π.hom.2 g) v).symm
    rw [← Category.assoc, hInterπ, Category.assoc, hπNat, ← Category.assoc, hCycAct,
      Category.assoc, ← HomologicalComplex.homologyπ_naturality φg (k * n), ← Category.assoc,
      ← hπNat, Category.assoc]
  have hTotal : ModuleCat.ofHom (hl.H.ρ g) ≫ eMod.hom =
      eMod.hom ≫ (((Equiv.Perm.sign g : ℤ) : R) ^ n • 𝟙 (ModuleCat.of R R)) := by
    dsimp only [eMod, Iso.trans_hom]
    rw [← Category.assoc, hHomAction, Category.assoc]
    have hact' : TopPair.singularHomologyMap (smulPairHom G (TopCat.of (SphereFiber n k))
          (fatWedge n k) hW g) (ModuleCat.of R R) (k * n) =
        (((Equiv.Perm.sign g : ℤ) : R) ^ n) • 𝟙 _ := hact
    rw [hact', Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
      Category.comp_id]
  have hx := ConcreteCategory.congr_hom hTotal x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_smul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at hx
  exact hx

private lemma isZero_truncLE_d_from (𝒜 : Type*) [Category* 𝒜] [Abelian 𝒜]
    (K : ChainComplex 𝒜 ℕ) (N : ℕ) :
    (K.truncLE (ComplexShape.embeddingDownNatAdd N)).d N ((ComplexShape.down ℕ).next N) = 0 := by
  let e := ComplexShape.embeddingDownNatAdd N
  let T := K.truncLE e
  cases N with
  | zero => exact T.shape 0 ((ComplexShape.down ℕ).next 0) (by simp)
  | succ N' =>
    have hZ : IsZero (T.X N') := T.isZero_X_of_isStrictlySupported e N' fun i ↦ by simp [e]; omega
    have hnext : (ComplexShape.down ℕ).next (N' + 1) = N' :=
      (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (N' + 1) N' from rfl)
    rw [hnext]; exact hZ.eq_of_tgt _ _

private def truncLEToSingle (𝒜 : Type*) [Category* 𝒜] [Abelian 𝒜]
    (K : ChainComplex 𝒜 ℕ) (N : ℕ) :
    K.truncLE (ComplexShape.embeddingDownNatAdd N) ⟶
      (HomologicalComplex.single 𝒜 (ComplexShape.down ℕ) N).obj
        ((K.truncLE (ComplexShape.embeddingDownNatAdd N)).homology N) := by
  let T := K.truncLE (ComplexShape.embeddingDownNatAdd N)
  have : IsIso (T.iCycles N) :=
    T.isIso_iCycles N ((ComplexShape.down ℕ).next N) rfl (isZero_truncLE_d_from 𝒜 K N)
  refine HomologicalComplex.mkHomToSingle (inv (T.iCycles N) ≫ T.homologyπ N) fun i hi ↦ ?_
  rw [← T.toCycles_i i N, Category.assoc, IsIso.hom_inv_id_assoc, T.toCycles_comp_homologyπ]

private lemma quasiIso_truncLEToSingle (𝒜 : Type*) [Category* 𝒜] [Abelian 𝒜]
    (K : ChainComplex 𝒜 ℕ) (N : ℕ) (hzero : ∀ j ≠ N, IsZero (K.homology j)) :
    QuasiIso (truncLEToSingle 𝒜 K N) := by
  let e := ComplexShape.embeddingDownNatAdd N
  let T := K.truncLE e
  have hSupp : K.IsSupported e := ⟨fun j hj ↦
    (K.exactAt_iff_isZero_homology j).mpr (hzero j fun h ↦ hj 0 (by simpa [e] using h.symm))⟩
  have hQisι : QuasiIso (K.ιTruncLE e) := (K.quasiIso_ιTruncLE_iff_isSupported e).mpr hSupp
  have hTzero : ∀ j ≠ N, IsZero (T.homology j) := fun j hj ↦
    (hzero j hj).of_iso (asIso (HomologicalComplex.homologyMap (K.ιTruncLE e) j))
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hm : m = N
  · subst hm
    have : IsIso (T.iCycles m) :=
      T.isIso_iCycles m ((ComplexShape.down ℕ).next m) rfl (isZero_truncLE_d_from 𝒜 K m)
    have hcomp : HomologicalComplex.homologyMap (truncLEToSingle 𝒜 K m) m ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) m (T.homology m)).hom =
        𝟙 (T.homology m) := by
      refine (cancel_epi (T.homologyπ m)).1 ?_
      rw [Category.comp_id, HomologicalComplex.homologyπ_naturality_assoc,
        HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
      have hCyc : HomologicalComplex.cyclesMap (truncLEToSingle 𝒜 K m) m ≫
          (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.down ℕ) m (T.homology m)).hom =
          T.iCycles m ≫ (truncLEToSingle 𝒜 K m).f m ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) m (T.homology m)).hom := by
        rw [← HomologicalComplex.cyclesMap_i_assoc]; rfl
      rw [hCyc]
      dsimp only [truncLEToSingle]
      rw [HomologicalComplex.mkHomToSingle_f, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, IsIso.hom_inv_id_assoc]
    have : IsIso (HomologicalComplex.homologyMap (truncLEToSingle 𝒜 K m) m ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) m
          (T.homology m)).hom) := by
      rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap (truncLEToSingle 𝒜 K m) m)
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) m (T.homology m)).hom
  · have hZ2 : IsZero (((HomologicalComplex.single 𝒜 (ComplexShape.down ℕ) N).obj
        (T.homology N)).homology m) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) _ _ _ hm)
    exact (hTzero m hm).isIso hZ2 _

private lemma isZero_mapBifunctor_single_lt (R : Type) [CommRing R] (G : Type) [Group G]
    (A : Rep.{0} R G) (L : ChainComplex (Rep.{0} R G) ℕ) (N m : ℕ) (hm : m < N) :
    IsZero ((HomologicalComplex.mapBifunctor
      ((HomologicalComplex.single (Rep.{0} R G) (ComplexShape.down ℕ) N).obj A) L
      (Rep.coinvariantsTensor.{0} R G) (ComplexShape.down ℕ)).X m) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  have hp : p ≠ N := by have hpq : p + q = m := h; omega
  exact (((Rep.coinvariantsTensor.{0} R G).flip.obj (L.X q)).map_isZero
    (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)).eq_of_src _ _

private def mapBifunctorSingleIsoExtend (R : Type) [CommRing R] (G : Type) [Group G]
    (A : Rep.{0} R G) (L : ChainComplex (Rep.{0} R G) ℕ) (N : ℕ) :
    HomologicalComplex.mapBifunctor
        ((HomologicalComplex.single (Rep.{0} R G) (ComplexShape.down ℕ) N).obj A) L
        (Rep.coinvariantsTensor.{0} R G) (ComplexShape.down ℕ) ≅
      (L.coinvariantsTensorObj A).extend (ComplexShape.embeddingDownNatAdd N) := by
  let S := (HomologicalComplex.single (Rep.{0} R G) (ComplexShape.down ℕ) N).obj A
  let F := Rep.coinvariantsTensor.{0} R G
  let M := HomologicalComplex.mapBifunctor S L F (ComplexShape.down ℕ)
  let T := L.coinvariantsTensorObj A
  let e := ComplexShape.embeddingDownNatAdd N
  have hzero (q : ℕ) : ∀ p' q', ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (p', q') = q + N → ¬ (p' = N ∧ q' = q) →
      IsZero ((F.obj (S.X p')).obj (L.X q')) := fun p' q' hpq hne ↦ by
    have hp : p' ≠ N := fun hp ↦ hne ⟨hp, by have : p' + q' = q + N := hpq; omega⟩
    exact (F.flip.obj (L.X q')).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
  let sgn (q : ℕ) : ℤˣ := ((-1 : ℤˣ) ^ N) ^ q
  have hsgn_sq (q : ℕ) : sgn q * sgn q = 1 := by
    dsimp only [sgn]; rw [← mul_pow, ← pow_add, ← two_mul, pow_mul]; simp
  let sgnIso (q : ℕ) : T.X q ≅ T.X q :=
    { hom := sgn q • 𝟙 (T.X q), inv := sgn q • 𝟙 (T.X q)
      hom_inv_id := by
        rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, ← mul_smul,
          hsgn_sq q, one_smul]
      inv_hom_id := by
        rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, ← mul_smul,
          hsgn_sq q, one_smul] }
  let compIsoAt (q m : ℕ) (hqm : q + N = m) : M.X m ≅ (T.extend e).X m :=
    (M.XIsoOfEq hqm.symm) ≪≫
      HomologicalComplex.mapBifunctorSingleSummandIso S L F (ComplexShape.down ℕ) N q (q + N)
        (Nat.add_comm N q) (hzero q) ≪≫
      ((F.mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) N A)).app
        (L.X q)) ≪≫ sgnIso q ≪≫
      (T.extendXIso e ((ComplexShape.embeddingDownNatAdd_f N q).trans hqm)).symm
  let compIso (m : ℕ) : M.X m ≅ (T.extend e).X m :=
    if h : N ≤ m then compIsoAt (m - N) m (Nat.sub_add_cancel h)
    else
      (isZero_mapBifunctor_single_lt R G A L N m (Nat.not_le.mp h)).iso
        (T.isZero_extend_X e m fun i hi ↦ by rw [ComplexShape.embeddingDownNatAdd_f] at hi; omega)
  refine HomologicalComplex.Hom.isoOfComponents compIso fun i j (hij : j + 1 = i) ↦ ?_
  subst hij
  by_cases hj : N ≤ j
  · have hi : N ≤ j + 1 := by omega
    let q := j - N
    have hqj : q + N = j := Nat.sub_add_cancel hj
    have hqi : (q + 1) + N = j + 1 := by omega
    refine HomologicalComplex.mapBifunctor.hom_ext fun p' q' h' ↦ ?_
    by_cases hp' : p' = N
    · subst p'
      have hq' : q' = q + 1 := by have : N + q' = j + 1 := h'; omega
      subst q'
      have hιM (q₀ m' : ℕ) (hm' : N ≤ m') (hq₀ : q₀ + N = m') :
          HomologicalComplex.ιMapBifunctor S L F (ComplexShape.down ℕ) N q₀ m'
              (by simpa using (Nat.add_comm N q₀).trans hq₀) ≫ (compIso m').hom =
          ((F.map (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) N A).hom).app
              (L.X q₀)) ≫ (sgn q₀ • 𝟙 (T.X q₀)) ≫
            (T.extendXIso e ((ComplexShape.embeddingDownNatAdd_f N q₀).trans hq₀)).inv := by
        have hEq : compIso m' = compIsoAt q₀ m' hq₀ := by
          have hsub : m' - N = q₀ := by omega
          dsimp only [compIso]
          rw [dite_eq_left_of_eq_true (eq_true hm')]
          subst hsub; rfl
        rw [hEq]; subst hq₀
        simp only [compIsoAt, Iso.trans_hom, Iso.symm_hom, sgnIso, HomologicalComplex.XIsoOfEq_rfl,
          Iso.refl_hom, Category.id_comp]
        rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorSingleSummandIso_hom,
          Category.id_comp]; rfl
      rw [← Category.assoc, HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp,
        Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁_assoc,
        HomologicalComplex.mapBifunctor.ι_D₂_assoc]
      have hd1 :
          HomologicalComplex.mapBifunctor.d₁ S L F (ComplexShape.down ℕ) N (q + 1) j = 0 := by
        cases N with
        | zero => exact HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)
        | succ N' =>
          rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (ComplexShape.down_mk _ _ rfl)]
          have : S.d (N' + 1) N' = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
          simp [this]
      rw [hd1, zero_comp, zero_add,
        HomologicalComplex.mapBifunctor.d₂_eq S L F (ComplexShape.down ℕ) N
          (ComplexShape.down_mk _ _ rfl) j (by simpa using (Nat.add_comm N q).trans hqj)]
      rw [Linear.units_smul_comp, Category.assoc ((F.obj (S.X N)).map _), hιM q j hj hqj,
        ← Category.assoc, hιM (q + 1) (j + 1) hi hqi, Category.assoc, Category.assoc]
      rw [T.extend_d_eq e
        ((ComplexShape.embeddingDownNatAdd_f N (q + 1)).trans hqi)
        ((ComplexShape.embeddingDownNatAdd_f N q).trans hqj)]
      simp only [Iso.inv_hom_id_assoc]
      have hε : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (N, q + 1) = (-1 : ℤˣ) ^ N := rfl
      rw [hε]
      have hnat :=
        (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) N A).hom).naturality
          (L.d (q + 1) q)
      have hTd : T.d (q + 1) q = (F.obj A).map (L.d (q + 1) q) := rfl
      have hTX (k : ℕ) : 𝟙 (T.X k) = 𝟙 ((F.obj A).obj (L.X k)) := rfl
      rw [hTd, hnat]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, smul_smul]
      have hsgn : (-1 : ℤˣ) ^ N * sgn q = sgn (q + 1) := by dsimp only [sgn]; rw [pow_succ']
      rw [hsgn, hTX (q + 1), hTX q, Category.id_comp, Category.id_comp]
    · exact ((F.flip.obj (L.X q')).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp')).eq_of_src _ _
  · have hZ : IsZero ((T.extend e).X j) :=
      T.isZero_extend_X e j fun m' hm' ↦ by rw [ComplexShape.embeddingDownNatAdd_f] at hm'; omega
    exact hZ.eq_of_tgt _ _

/-- **Thom Vanishing and Twisted Homology Isomorphism for `LabeledConfigSubquotient`**:
for every commutative ring $R$, every Hausdorff space $M$ with nonempty ordered configuration
space $\mathrm{F}(M, k)$, every $n \in \mathbb{N}$, every $k \ge 1$, and any representation $A$
of $\mathfrak{S}_k$ isomorphic to `signPowerRep R k n`:
1. $\widetilde{H}_m(\mathrm{D}_k \mathrm{C}(M; S^n); R) = 0$ for all $m < kn$;
2. $\widetilde{H}_m(\mathrm{D}_k \mathrm{C}(M; S^n); R) \simeq_R
   H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; L_A)$ for all $m \ge kn$. -/
theorem labeledConfigSubquotient_thom_twistedHomology_iso_of_iso
    (R : Type) [CommRing R] (M : Type) [TopologicalSpace M] [T2Space M]
    {n k : ℕ} [Nonempty (OrderedConfigurationSpace M (Fin k))]
    (hk : 1 ≤ k)
    (A : Rep.{0} R (Equiv.Perm (Fin k))) (eA : A ≅ signPowerRep R k n) :
    let Sn := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let x₀ := PaperLib.AlgebraicTopology.unitSpherePointed n
    let pTop : TopCat.of (OrderedConfigurationSpace M (Fin k)) ⟶
        TopCat.of (UnorderedConfigurationSpace M (Fin k)) :=
      TopCat.ofHom ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩
    let hCovE : IsQuotientCoveringMap pTop (Equiv.Perm (Fin k)) :=
      UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := M) (I := Fin k)
    (∀ m : ℕ, m < k * n →
      IsZero (PaperLib.AlgebraicTopology.reducedSingularHomologyMod R
        (TopCat.of (PaperLib.AlgebraicTopology.LabeledConfigSubquotient M Sn x₀ k)) m)) ∧
    (∀ m : ℕ, k * n ≤ m →
      Nonempty
        (PaperLib.AlgebraicTopology.reducedSingularHomologyMod R
          (TopCat.of (PaperLib.AlgebraicTopology.LabeledConfigSubquotient M Sn x₀ k)) m ≃ₗ[R]
          twistedHomology (hCovE.associatedLocalSystem R A) (m - k * n))) := by
  intro Sn x₀ pTop hCovE
  let G := Equiv.Perm (Fin k)
  let X := TopCat.of (SphereFiber n k)
  let E := TopCat.of (OrderedConfigurationSpace M (Fin k))
  let Q := TopCat.of (BalancedTotal M n k)
  let _ : ContinuousConstSMul G E := hCovE.toContinuousConstSMul
  let _ : IsCancelSMul G E := hCovE.isCancelSMul
  let _ : MulAction G ↑(X ⊗ E) := prodTensorMulAction G X E
  let _ : ContinuousConstSMul G ↑(X ⊗ E) := prodTensorContinuousConstSMul G X E
  let _ : IsCancelSMul G ↑(X ⊗ E) := inferInstanceAs (IsCancelSMul G (SphereFiber n k ×
    OrderedConfigurationSpace M (Fin k)))
  let hW : ∀ (g : G) (f : SphereFiber n k), f ∈ fatWedge n k → g • f ∈ fatWedge n k :=
    fun g _ hf ↦ (smul_mem_fatWedge_iff g).mpr hf
  let hWprod : ∀ (g : G) (p : ↑(X ⊗ E)),
      p ∈ CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k →
      g • p ∈ CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k :=
    fun g p hp ↦ hW g p.1 hp
  let K := relChainsRep R G X (fatWedge n k) hW
  let L := TauCeti.singularChainsRep R E G
  let Pprod := relChainsRep R G (X ⊗ E)
    (CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k) hWprod
  have hProjDom (m : ℕ) : Projective ((HomologicalComplex.mapBifunctor K L
      (curriedTensor (Rep.{0} R G)) (ComplexShape.down ℕ)).X m) :=
    projective_mapBifunctor_X R G X E (fatWedge n k) hW m
  have hProjCod (m : ℕ) : Projective (Pprod.X m) :=
    projective_relChainsRep_X R G (X ⊗ E) (CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k)
      hWprod m
  have hQisShuf : QuasiIso (equivariantShuffleRel R G X E (fatWedge n k) hW) :=
    quasiIso_equivariantShuffleRel R G X E (fatWedge n k) hW
  have hQisCoinvShuf : QuasiIso (((Rep.coinvariantsFunctor.{0} R G).mapHomologicalComplex _).map
      (equivariantShuffleRel R G X E (fatWedge n k) hW)) :=
    quasiIso_map_of_projective (Rep.coinvariantsFunctor.{0} R G)
      (equivariantShuffleRel R G X E (fatWedge n k) hW)
  let pTot : (X ⊗ E) ⟶ Q := TopCat.ofHom ⟨balancedTotalMk M n k, continuous_quot_mk⟩
  have hCovTot : IsQuotientCoveringMap pTot G := isQuotientCoveringMap_balancedTotal M n k
  have hpre :
      CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k = pTot ⁻¹' balancedSub M n k := by
    ext p; exact (balancedTotalMk_mem_balancedSub_iff p).symm
  have hCovSub : @IsQuotientCoveringMap
      (TopCat.of ↑(CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k))
      (TopCat.of ↑(balancedSub M n k)) _ _
      (TopCat.ofHom ⟨fun x ↦ ⟨pTot x.1, by simpa [hpre] using x.2⟩,
        (pTot.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      G _ (subspaceMulAction G (X ⊗ E) (CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k)
        hWprod) :=
    isQuotientCoveringMap_balancedSub M n k
  let eCoinvRel : ((Rep.coinvariantsFunctor.{0} R G).mapHomologicalComplex _).obj Pprod ≅
      (TopPair.ofSubset (X := Q) (balancedSub M n k)).singularChainComplex (ModuleCat.of R R) :=
    coinvariantsRelChainsIso R G (X ⊗ E) (CartesianMonoidalCategory.fst X E ⁻¹' fatWedge n k)
      hWprod pTot hCovTot (balancedSub M n k) hpre hCovSub
  let eCoinvBif := coinvariantsMapBifunctorIso R G K L
  let N := k * n
  have hKzero : ∀ j ≠ N, IsZero (K.homology j) := fun j hj ↦ by
    let U := forget₂ (Rep.{0} R G) (ModuleCat.{0} R)
    have hZmod : IsZero (U.obj (K.homology j)) :=
      (isZero_fiberPair_homology_of_ne R hj).of_iso (((K.sc j).mapHomologyIso U).symm ≪≫
        (HomologicalComplex.homologyFunctor _ _ j).mapIso
          (relChainsRepForget₂Iso R G X (fatWedge n k) hW))
    rw [IsZero.iff_id_eq_zero] at hZmod ⊢
    exact U.map_injective (by simpa using hZmod)
  let eEmb := ComplexShape.embeddingDownNatAdd N
  let τK := K.truncLE eEmb
  have hSuppK : K.IsSupported eEmb := ⟨fun j hj ↦
    (K.exactAt_iff_isZero_homology j).mpr
      (hKzero j fun h ↦ hj 0 (by simpa [eEmb] using h.symm))⟩
  have hQisι : QuasiIso (K.ιTruncLE eEmb) :=
    (K.quasiIso_ιTruncLE_iff_isSupported eEmb).mpr hSuppK
  have hQisπ : QuasiIso (truncLEToSingle (Rep.{0} R G) K N) :=
    quasiIso_truncLEToSingle (Rep.{0} R G) K N hKzero
  let eTopRep : τK.homology N ≅ A :=
    asIso (HomologicalComplex.homologyMap (K.ιTruncLE eEmb) N) ≪≫
      fiberPairTopHomologyRepIso R n k ≪≫ eA.symm
  let S := (HomologicalComplex.single (Rep.{0} R G) (ComplexShape.down ℕ) N).obj A
  let F := Rep.coinvariantsTensor.{0} R G
  let πA : τK ⟶ S :=
    truncLEToSingle (Rep.{0} R G) K N ≫
      (HomologicalComplex.single (Rep.{0} R G) (ComplexShape.down ℕ) N).map eTopRep.hom
  have : QuasiIso πA := inferInstance
  have hQisLeft := quasiIso_mapBifunctor_coinvariantsTensor_left R G E (K.ιTruncLE eEmb)
  have hQisRight := quasiIso_mapBifunctor_coinvariantsTensor_left R G E πA
  let eSubHom (m : ℕ) :
      PaperLib.AlgebraicTopology.reducedSingularHomologyMod R
          (TopCat.of (PaperLib.AlgebraicTopology.LabeledConfigSubquotient M Sn x₀ k)) m ≅
        (HomologicalComplex.mapBifunctor S L F (ComplexShape.down ℕ)).homology m :=
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) m).mapIso
        (TopCat.isoOfHomeo (labeledConfigSubquotientHomeomorphBalanced M n k hk)) ≪≫
      reducedSingularHomologyBalancedSubquotientIsoRelative R M n k m hk ≪≫
      ((HomologicalComplex.homologyFunctor _ _ m).mapIso eCoinvRel).symm ≪≫
      (asIso (HomologicalComplex.homologyMap
        (((Rep.coinvariantsFunctor.{0} R G).mapHomologicalComplex _).map
          (equivariantShuffleRel R G X E (fatWedge n k) hW)) m)).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ m).mapIso eCoinvBif ≪≫
      (asIso (HomologicalComplex.homologyMap
        (HomologicalComplex.mapBifunctorMap (F := F) (c := ComplexShape.down ℕ)
          (K.ιTruncLE eEmb) (𝟙 L)) m)).symm ≪≫
      asIso (HomologicalComplex.homologyMap
        (HomologicalComplex.mapBifunctorMap (F := F) (c := ComplexShape.down ℕ) πA (𝟙 L)) m)
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · exact (ShortComplex.isZero_homology_of_isZero_X₂ _
      (isZero_mapBifunctor_single_lt R G A L N m hm)).of_iso (eSubHom m)
  · let eShift : (HomologicalComplex.mapBifunctor S L F (ComplexShape.down ℕ)).homology m ≅
        (L.coinvariantsTensorObj A).homology (m - N) :=
      (HomologicalComplex.homologyFunctor _ _ m).mapIso
          (mapBifunctorSingleIsoExtend R G A L N) ≪≫
        (L.coinvariantsTensorObj A).extendHomologyIso eEmb
          ((ComplexShape.embeddingDownNatAdd_f N (m - N)).trans (Nat.sub_add_cancel hm))
    let eTwist : (L.coinvariantsTensorObj A).homology (m - N) ≅
        twistedHomology (hCovE.associatedLocalSystem R A) (m - N) :=
      (HomologicalComplex.homologyFunctor _ _ (m - N)).mapIso
        (hCovE.coinvariantsTensorSingularChainsRepIsoTwisted R A)
    exact ⟨(eSubHom m ≪≫ eShift ≪≫ eTwist).toLinearEquiv⟩

end ThomAssembly

end PaperLib.AlgebraicTopology.LabeledConfigThom
