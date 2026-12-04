module

public import PaperLib.AlgebraicGeometry.AdicSpace.RingedSpace.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid

import PaperLib.AlgebraicGeometry.AdicSpace.Specialization
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Sheaves.PUnit
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Empty
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Continuous.Valued

/-!
# Affinoid Scheme Support Morphisms

For a complete Hausdorff sheafy Huber pair `S = (A, A⁺)`, this module constructs the affinoid
scheme support morphisms from the locally ringed spaces underlying the presentation-dependent and
canonical affinoid adic spaces (`TauCeti.AdicSpace.ofPresentation` and
`TauCeti.AdicSpace.ofPair`) to `Spec A`, proves their universal global-sections adjunction
identities and contravariant naturality in Huber-pair morphisms `φ : Pair.Hom S T`, and shows that
on underlying topological spaces they agree with the valuation support map `suppFun`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AdicSpace.ofPresentationGlobalSectionsIso`,
  `PaperLib.AdicSpace.ofPresentationToSpec`: canonical global-sections isomorphism and affinoid
  scheme support morphism `(ofPresentation S P hP hsheaf).toLocallyRingedSpace ⟶ Spec A` for an
  explicit compatible pair of definition `P`.
* `PaperLib.AdicSpace.ofPairGlobalSectionsIso`, `PaperLib.AdicSpace.ofPairToSpec`: canonical
  global-sections isomorphism and affinoid scheme support morphism
  `Spa(A, A⁺)^{\mathrm{LRS}} ⟶ Spec A` independent of a chosen pair of definition.

## Main results

* `PaperLib.AdicSpace.toSpecHomEquiv_ofPresentationToSpec`,
  `PaperLib.AdicSpace.ofPresentationGlobalSectionsIso_inv_comp_germ`,
  `PaperLib.AdicSpace.ofPresentationToSpec_base_apply`,
  `PaperLib.AdicSpace.ofPresentationToSpec_base_eq`,
  `PaperLib.AdicSpace.comapOfPresentation_ofPresentationGlobalSectionsIso_inv`,
  `PaperLib.AdicSpace.comapOfPresentation_ofPresentationToSpec`,
  `PaperLib.AdicSpace.ofPresentationPairChangeIso_comp_ofPresentationToSpec`: global-sections
  adjunction characterization, germ compatibility, pointwise and function-level support formulas,
  and contravariant and pair-change naturality at the presentation level.
* `PaperLib.AdicSpace.toSpecHomEquiv_ofPairToSpec`,
  `PaperLib.AdicSpace.ofPresentationGlobalSectionsIso_inv_comp_ofPairIsoOfPresentation`,
  `PaperLib.AdicSpace.ofPairToSpec_eq_ofPairIsoOfPresentation_comp`,
  `PaperLib.AdicSpace.ofPairToSpec_base_apply`, `PaperLib.AdicSpace.ofPairToSpec_base_eq`,
  `PaperLib.AdicSpace.comapOfPair_ofPairGlobalSectionsIso_inv`,
  `PaperLib.AdicSpace.comapOfPair_ofPairToSpec`: global-sections adjunction characterization,
  presentation comparison, identification with `suppFun` under `ofPairHomeomorph`, and
  contravariant naturality for `ofPairToSpec`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Mathematische
  Zeitschrift **217** (1994), §2, Proposition 2.1(i).
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics **E30** (1996), §1.1.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (2019), arXiv:1910.05934, §§7–8, Theorem 8.12 and
  Definition 8.22.
* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020),
  Annals of Mathematics Studies **207**, Princeton University Press, ISBN 978-0-691-20209-9,
  MR4446467.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, ISBN 0-387-90244-9, MR0463157.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open scoped Valued

universe u

namespace PaperLib.AdicSpace

open TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum

section AffinoidSupport

private theorem isSheafyForEveryPresentation_of_subsingleton_spa {B : Type u} [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] (T : Pair B)
    [Subsingleton ↥(spa T.plus)] : IsSheafyForEveryPresentation T.plus where
  isRingOfIntegralElements := T.isRingOfIntegralElements
  isSheaf P' _ := by
    have hind : (TopCat.of ↥(spa T.plus)).str = ⊤ := Subsingleton.elim _ _
    have hbot : Subsingleton ((presentationLimitPresheaf P' T.plus).obj (op ⊥)).obj := by
      rw [presentationLimitPresheaf_obj]
      exact subsingleton_presentationLimit_bot P' T.isRingOfIntegralElements.isPowerBounded_of_mem
    refine TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete hind _ ?_
    refine IsTerminal.ofUniqueHom (fun _ ↦ ObjectProperty.homMk
      ⟨{ toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _,
         map_mul' := fun _ _ ↦ Subsingleton.elim _ _, map_zero' := rfl,
         map_add' := fun _ _ ↦ Subsingleton.elim _ _ }, continuous_const⟩) fun _ _ ↦ ?_
    ext; exact Subsingleton.elim _ _

private noncomputable def ofPairComparisonHomeomorph {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) : spa S.plus ≃ₜ spa S.plus where
  toFun v := (ofPairIsoOfPresentation S hS P hP).hom.hom.base ((ofPairHomeomorph S hS).symm v)
  invFun w := ofPairHomeomorph S hS ((ofPairIsoOfPresentation S hS P hP).inv.hom.base w)
  left_inv v := by
    have h := congrArg (fun f ↦ f.hom.base ((ofPairHomeomorph S hS).symm v))
      (ofPairIsoOfPresentation S hS P hP).hom_inv_id
    exact (congrArg (ofPairHomeomorph S hS) h).trans ((ofPairHomeomorph S hS).apply_symm_apply v)
  right_inv w := by
    have h := congrArg (fun f ↦ f.hom.base w) (ofPairIsoOfPresentation S hS P hP).inv_hom_id
    dsimp only; rw [(ofPairHomeomorph S hS).symm_apply_apply]; exact h
  continuous_toFun :=
    ((ofPairIsoOfPresentation S hS P hP).hom.hom.base.hom.continuous).comp
      (ofPairHomeomorph S hS).symm.continuous
  continuous_invFun :=
    (ofPairHomeomorph S hS).continuous.comp
      ((ofPairIsoOfPresentation S hS P hP).inv.hom.base.hom.continuous)

private theorem ofPairComparisonHomeomorph_spaComap_of_subsingleton {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (T : Pair B) [hsubT : Subsingleton ↥(spa T.plus)] (φ : Pair.Hom S T) (w : spa T.plus) :
    ofPairComparisonHomeomorph S hS P hP (φ.spaComap w) = φ.spaComap w := by
  have hT := isSheafyForEveryPresentation_of_subsingleton_spa T
  obtain ⟨P', hP', -⟩ := hT.exists_compatible_isSheaf
  have hnat : ((comapOfPresentation S P hP (hS.isSheaf P hP) T P' hP' (hT.isSheaf P' hP')
      φ).hom.base ((ofPairIsoOfPresentation T hT P' hP').hom.hom.base
        ((ofPairHomeomorph T hT).symm w)) : spa S.plus) =
    (ofPairIsoOfPresentation S hS P hP).hom.hom.base
      ((comapOfPair hS hT φ).hom.base ((ofPairHomeomorph T hT).symm w)) :=
    congrArg (fun f ↦ f.hom.base ((ofPairHomeomorph T hT).symm w))
      (ofPairIsoOfPresentation_hom_comapOfPresentation hS hT P hP P' hP' φ)
  rw [comapOfPair_base_ofPairHomeomorph_symm] at hnat
  exact hnat.symm.trans ((comapOfPresentation_base_apply S P hP (hS.isSheaf P hP) T P' hP'
    (hT.isSheaf P' hP') φ _).trans (congrArg φ.spaComap (hsubT.elim _ _)))

private theorem ofPairComparisonHomeomorph_trivialSection {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (q : PrimeSpectrum A) (hq : IsOpen (q.asIdeal : Set A)) :
    ofPairComparisonHomeomorph S hS P hP
        ⟨trivialSection q, (trivialSection_mem_spa_iff S.plus q).mpr hq⟩ =
      ⟨trivialSection q, (trivialSection_mem_spa_iff S.plus q).mpr hq⟩ := by
  let K := q.asIdeal.ResidueField
  let instTop : TopologicalSpace K := ⊥
  have instDisc : DiscreteTopology K := ⟨rfl⟩
  have instRing : IsTopologicalRing K := DiscreteTopology.topologicalRing
  have instHuber : IsHuberRing K := IsHuberRing.of_discreteTopology K
  let T : Pair K := Pair.discrete K
  have instSub : Subsingleton ↥(spa T.plus) := ⟨fun x y ↦ Subtype.ext <|
    (eq_trivialSection_of_supp_eq (Pair.discrete_plus (A := K) ▸ x.2) ⊥ Ideal.bot_isMaximal
      (Ideal.eq_bot_of_prime x.1.supp)).trans
      (eq_trivialSection_of_supp_eq (Pair.discrete_plus (A := K) ▸ y.2) ⊥ Ideal.bot_isMaximal
        (Ideal.eq_bot_of_prime y.1.supp)).symm⟩
  have hker : RingHom.ker (algebraMap A K) = q.asIdeal := Ideal.ker_algebraMap_residueField _
  have hcont : Continuous (algebraMap A K) := continuous_of_continuousAt_zero _ <| by
    rw [ContinuousAt, map_zero, nhds_discrete K, Filter.tendsto_pure]
    refine Filter.mem_of_superset (hq.mem_nhds q.asIdeal.zero_mem) fun a ha ↦ ?_
    rwa [SetLike.mem_coe, ← hker, RingHom.mem_ker] at ha
  let φ : Pair.Hom S T :=
    { toRingHom := algebraMap A K, continuous_toRingHom := hcont,
      map_mem_plus := fun a _ ↦ Pair.discrete_plus (A := K).symm ▸ Subring.mem_top _ }
  let w : spa T.plus :=
    ⟨trivialSection ⊥, (trivialSection_mem_spa_iff T.plus ⊥).mpr (isOpen_discrete _)⟩
  have hw : φ.spaComap w = ⟨trivialSection q, (trivialSection_mem_spa_iff S.plus q).mpr hq⟩ := by
    apply Subtype.ext; rw [Pair.Hom.spaComap_val]; refine ext' fun a b ↦ ?_
    simp only [φ, comap_vle, trivialSection_vle_iff, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot,
      ← RingHom.mem_ker, hker]
  rw [← hw]
  exact ofPairComparisonHomeomorph_spaComap_of_subsingleton S hS P hP T φ w

private theorem ofPairComparisonHomeomorph_rankOneAnalytic {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (u : spa S.plus) (huana : IsAnalyticPoint u.1)
    (huarch : MulArchimedean (@ValuativeRel.ValueGroupWithZero A _ u.1.toValuativeRel)) :
    ofPairComparisonHomeomorph S hS P hP u = u := by
  have instArch : MulArchimedean (@ValuativeRel.ValueGroupWithZero A _ u.1.toValuativeRel) :=
    huarch
  obtain ⟨b, hbI, hbu⟩ := huana.exists_mem_idealOfDefinition_notMem_supp P
  have hub0 : u.1.valuation (b : A) ≠ 0 := by
    rwa [ne_eq, ← Valuation.mem_supp_iff, ← u.1.supp_eq_valuation_supp]
  have hub1 : u.1.valuation (b : A) < 1 :=
    ((isContinuous_def u.1).mp ((mem_spa_iff S.plus u.1).mp
      u.2).1).lt_one_of_isTopologicallyNilpotent
      (P.isTopologicallyNilpotent_of_mem_idealOfDefinition hbI)
  let L := WithVal (residueFieldValuation u.1)
  have harchL : MulArchimedean (Valued.v : Valuation L _).ValueGroup₀ :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  have instNontriv : (Valued.v : Valuation L _).IsNontrivial :=
    ⟨algebraMap A L (b : A), by rwa [valued_algebraMap_residueFieldValuation],
      by rw [valued_algebraMap_residueFieldValuation]; exact hub1.ne⟩
  let instRankOne : (Valued.v : Valuation L _).RankOne :=
    Classical.choice ((Valued.v : Valuation L _).nonempty_rankOne_iff_mulArchimedean.mpr harchL)
  let T : Pair L := Pair.powerBounded L
  have instSub : Subsingleton ↥(spa T.plus) := ⟨fun x y ↦ Subtype.ext (ext' fun r s ↦ by
    rw [vle_iff_norm_le_of_mem_spa (Pair.powerBounded_plus (A := L) ▸ x.2),
      vle_iff_norm_le_of_mem_spa (Pair.powerBounded_plus (A := L) ▸ y.2)])⟩
  let φ : Pair.Hom S T :=
    { toRingHom := algebraMap A L
      continuous_toRingHom :=
        continuous_algebraMap_residueFieldValuation ((mem_spa_iff S.plus u.1).mp u.2).1
      map_mem_plus := fun a ha ↦ by
        rw [Pair.powerBounded_plus, mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one,
          Valued.toNormedField.norm_le_one_iff, valued_algebraMap_residueFieldValuation]
        exact valuation_le_one_of_mem_spa u.2 ha }
  let w : spa T.plus := ⟨ofValuation (Valued.v : Valuation L _),
    (mem_spa_iff T.plus _).mpr ⟨(isContinuous_ofValuation_iff _).mpr Valued.isContinuous_v,
      fun x hx ↦ by
        rw [Pair.powerBounded_plus, mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one,
          Valued.toNormedField.norm_le_one_iff] at hx
        rwa [vle_ofValuation, map_one]⟩⟩
  have hw : φ.spaComap w = u := by
    apply Subtype.ext; rw [Pair.Hom.spaComap_val]; refine ext' fun x y ↦ ?_
    rw [comap_vle, vle_ofValuation, ← valuation_le_iff]
    change Valued.v (algebraMap A L x) ≤ Valued.v (algebraMap A L y) ↔ _
    rw [valued_algebraMap_residueFieldValuation, valued_algebraMap_residueFieldValuation]
  rw [← hw]
  exact ofPairComparisonHomeomorph_spaComap_of_subsingleton S hS P hP T φ w

private theorem isOpen_supp_and_le_of_homeomorph {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] {Aplus : Subring A} (h : spa Aplus ≃ₜ spa Aplus)
    (htriv : ∀ (q : PrimeSpectrum A) (hq : IsOpen (q.asIdeal : Set A)),
      h ⟨trivialSection q, (trivialSection_mem_spa_iff Aplus q).mpr hq⟩ =
        ⟨trivialSection q, (trivialSection_mem_spa_iff Aplus q).mpr hq⟩)
    (x : spa Aplus) (hx : IsOpen (x.1.supp : Set A)) :
    IsOpen ((h x).1.supp : Set A) ∧ x.1.supp ≤ (h x).1.supp := by
  have hx' : IsOpen ((suppFun x.1).asIdeal : Set A) := by rwa [suppFun_asIdeal]
  let t : spa Aplus :=
    ⟨trivialSection (suppFun x.1), (trivialSection_mem_spa_iff Aplus (suppFun x.1)).mpr hx'⟩
  have htx : t ⤳ x := Topology.IsInducing.subtypeVal.specializes_iff.mp <|
    specializes_of_forall_mem_basicOpen fun f s hs ↦ by
      rw [mem_basicOpen_iff, ← mem_supp_iff] at hs
      rw [mem_basicOpen_iff, trivialSection_vle_iff, trivialSection_vle_iff, suppFun_asIdeal]
      exact ⟨Or.inr hs.2, fun h0 ↦ hs.2 (h0.resolve_right fun h1 ↦ h1 x.1.supp.zero_mem)⟩
  have hthx : t.1 ⤳ (h x).1 :=
    (htriv (suppFun x.1) hx' ▸ htx.map h.continuous).map continuous_subtype_val
  have hle : x.1.supp ≤ (h x).1.supp := by
    have ht_supp : t.1.supp = x.1.supp := by
      rw [← suppFun_asIdeal, suppFun_trivialSection, suppFun_asIdeal]
    exact ht_supp ▸ TauCeti.ValuationSpectrum.supp_le_of_specializes hthx
  exact ⟨AddSubgroup.isOpen_mono (H₁ := x.1.supp.toAddSubgroup)
    (H₂ := (h x).1.supp.toAddSubgroup) hle hx, hle⟩

private theorem supp_ofPairComparisonHomeomorph_apply {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (v : spa S.plus) :
    (ofPairComparisonHomeomorph S hS P hP v).1.supp = v.1.supp := by
  let g := ofPairComparisonHomeomorph S hS P hP
  have htriv := ofPairComparisonHomeomorph_trivialSection S hS P hP
  have htriv_symm : ∀ (q : PrimeSpectrum A) (hq : IsOpen (q.asIdeal : Set A)),
      g.symm ⟨trivialSection q, (trivialSection_mem_spa_iff S.plus q).mpr hq⟩ =
        ⟨trivialSection q, (trivialSection_mem_spa_iff S.plus q).mpr hq⟩ := fun q hq ↦
    g.injective ((g.apply_symm_apply _).trans (htriv q hq).symm)
  by_cases hv : IsOpen (v.1.supp : Set A)
  -- Step 1: When `v.supp` is open, `g` and `g⁻¹` fix trivial valuations and preserve `≤` on `supp`.
  · have h1 := isOpen_supp_and_le_of_homeomorph g htriv v hv
    have h2 := isOpen_supp_and_le_of_homeomorph g.symm htriv_symm (g v) h1.1
    rw [g.symm_apply_apply] at h2
    exact le_antisymm h2.2 h1.2
  -- Step 2: When `v` is analytic, its rank-≤-1 generization `u ⤳ v` is fixed by `g`, preserving
  -- the support ideal along `u ⤳ g v`.
  · have hv_ana_mem : v.1 ∈ spaAnalytic S.plus :=
      (mem_spaAnalytic_iff S.plus v.1).mpr ⟨v.2, (isAnalyticPoint_def v.1).mpr hv⟩
    have hgv_ana : IsAnalyticPoint (g v).1 := (isAnalyticPoint_def (g v).1).mpr fun hopen ↦ by
      have h2 := isOpen_supp_and_le_of_homeomorph g.symm htriv_symm (g v) hopen
      rw [g.symm_apply_apply] at h2; exact hv h2.1
    have hle := S.isRingOfIntegralElements.le_powerBoundedSubring
    let u : spa S.plus :=
      ⟨rankLeOneGenerization hle hv_ana_mem, rankLeOneGenerization_mem_spa hle hv_ana_mem⟩
    have huv : u ⤳ v :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp
        (rankLeOneGenerization_specializes hle hv_ana_mem)
    have hu_arch : MulArchimedean (@ValuativeRel.ValueGroupWithZero A _ u.1.toValuativeRel) :=
      let instVal := u.1.toValuativeRel
      ValuativeRel.isRankLeOne_iff_mulArchimedean.mp
        (isRankLeOne_rankLeOneGenerization hle hv_ana_mem)
    have hu_ana : IsAnalyticPoint u.1 :=
      ((mem_spaAnalytic_iff S.plus u.1).mp
        (rankLeOneGenerization_mem_spaAnalytic hle hv_ana_mem)).2
    have hgu : g u = u := ofPairComparisonHomeomorph_rankOneAnalytic S hS P hP u hu_ana hu_arch
    have hugv : u.1 ⤳ (g v).1 := (hgu ▸ huv.map g.continuous).map continuous_subtype_val
    exact (TauCeti.ValuationSpectrum.supp_eq_of_specializes_of_isAnalyticPoint
      ((mem_spa_iff S.plus u.1).mp u.2).1 hgv_ana hugv).symm.trans
      (supp_rankLeOneGenerization hle hv_ana_mem)

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]

/-- Canonical ring-category isomorphism identifying the global sections of
`(ofPresentation S P hP hsheaf).toLocallyRingedSpace` with `CommRingCat.of A`. -/
noncomputable def ofPresentationGlobalSectionsIso (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    LocallyRingedSpace.Γ.obj (op (ofPresentation S P hP hsheaf).toLocallyRingedSpace) ≅
      CommRingCat.of A :=
  (forget₂ TopCommRingCat CommRingCat).mapIso
    (presentationLimitPreAdicSpaceTopIso P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)

/-- The affinoid scheme support morphism
`(ofPresentation S P hP hsheaf).toLocallyRingedSpace ⟶ Spec A` for an explicit compatible pair of
definition `P`. -/
noncomputable def ofPresentationToSpec (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    (ofPresentation S P hP hsheaf).toLocallyRingedSpace ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of A) :=
  (ofPresentation S P hP hsheaf).toSpecΓ ≫
    Spec.locallyRingedSpaceMap (ofPresentationGlobalSectionsIso S P hP hsheaf).inv

/-- Under the global-sections/spectrum adjunction `toSpecHomEquiv`, `ofPresentationToSpec`
corresponds to `(ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom`. -/
@[grind =]
theorem toSpecHomEquiv_ofPresentationToSpec (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    (ofPresentation S P hP hsheaf).toSpecHomEquiv A (ofPresentationToSpec S P hP hsheaf) =
      (ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom :=
  ((ofPresentation S P hP hsheaf).toSpecHomEquiv A).apply_symm_apply
    (ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom

/-- Composing the inverse global-sections isomorphism `(ofPresentationGlobalSectionsIso ...).inv`
with the stalk germ map at `x` recovers `presentationLimitGlobalGerm P S.plus x`. -/
theorem ofPresentationGlobalSectionsIso_inv_comp_germ (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (x : (ofPresentation S P hP hsheaf).obj) :
    ((ofPresentationGlobalSectionsIso S P hP hsheaf).inv ≫
        (ofPresentation S P hP hsheaf).obj.toRingPresheafedSpace.presheaf.germ ⊤ x
          (Opens.mem_top x)).hom =
      presentationLimitGlobalGerm P S.plus x := by
  let X := (ofPresentation S P hP hsheaf).obj
  have hg := presentationLimitAppTop_comp_germ P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP (𝟙 X) x
  have hid : ((𝟙 X : X ⟶ X).stalkMap x).hom.comp
      (presentationLimitGlobalGerm P S.plus ((𝟙 X : X ⟶ X).base x)) =
      presentationLimitGlobalGerm P S.plus x := by rw [TauCeti.PreAdicSpace.stalkMap_id]; rfl
  have h1 : (TauCeti.PreAdicSpace.forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
      TauCeti.TopCommRingCat.isCompleteSeparated.ι).map (𝟙 (op X)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have happ : presentationLimitAppTop P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP
      (𝟙 X) = (ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom := by
    rw [ofPresentationGlobalSectionsIso, Functor.mapIso_inv, presentationLimitAppTop_def]
    exact congrArg
      (fun k ↦ CommRingCat.Hom.hom ((forget₂ TopCommRingCat CommRingCat).map k))
      ((congrArg (fun k ↦ (presentationLimitPreAdicSpaceTopIso P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP).inv ≫ k) h1).trans
        (Category.comp_id _))
  rw [hid, happ] at hg
  exact hg

/-- On points, `ofPresentationToSpec S P hP hsheaf` coincides with the valuation support map
`suppFun : Spv A → PrimeSpectrum A`. -/
@[simp, grind =]
theorem ofPresentationToSpec_base_apply (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (x : (ofPresentation S P hP hsheaf).obj) :
    ((ofPresentationToSpec S P hP hsheaf).base x : PrimeSpectrum A) =
      suppFun (x : spa S.plus).1 := by
  apply PrimeSpectrum.ext; ext a
  have hmem : a ∈ (((ofPresentationToSpec S P hP hsheaf).base x : PrimeSpectrum A)).asIdeal ↔
      ((ofPresentation S P hP hsheaf).obj.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)
        ((ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom a)) ∈
        ((ofPresentation S P hP hsheaf).obj.stalkValuation x).supp :=
    mem_toSpecΓ_base_asIdeal_iff_stalkValuation (ofPresentation S P hP hsheaf) x
      ((ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom a)
  rw [hmem, suppFun_asIdeal]
  let x' : spa S.plus := x
  have hg : ((ofPresentation S P hP hsheaf).obj.toRingPresheafedSpace.presheaf.germ ⊤ x
      (Opens.mem_top x)) ((ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom a) =
      presentationLimitGlobalGerm P S.plus x' a :=
    RingHom.congr_fun (ofPresentationGlobalSectionsIso_inv_comp_germ S P hP hsheaf x) a
  have hval : (ofPresentation S P hP hsheaf).obj.stalkValuation x =
      presentationLimitStalkValuation S.isRingOfIntegralElements.isPowerBounded_of_mem hP x' :=
    presentationLimitPreAdicSpace_stalkValuation P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP x
  have hcomap := comap_presentationLimitGlobalGerm P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP x'
  have hiff : ((ofPresentation S P hP hsheaf).obj.toRingPresheafedSpace.presheaf.germ ⊤ x
      (Opens.mem_top x)) ((ofPresentationGlobalSectionsIso S P hP hsheaf).inv.hom a) ∈
      ((ofPresentation S P hP hsheaf).obj.stalkValuation x).supp ↔
      presentationLimitGlobalGerm P S.plus x' a ∈
        (presentationLimitStalkValuation
          S.isRingOfIntegralElements.isPowerBounded_of_mem hP x').supp := by
    rw [hval, hg]; rfl
  rw [hiff, ← Ideal.mem_comap, ← supp_comap, hcomap]

/-- Function-level formula identifying `(ofPresentationToSpec S P hP hsheaf).base` with
`fun x ↦ suppFun (x : spa S.plus).1`. -/
theorem ofPresentationToSpec_base_eq (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    ((ofPresentationToSpec S P hP hsheaf).base :
        (ofPresentation S P hP hsheaf).obj → PrimeSpectrum A) =
      fun x ↦ suppFun (x : spa S.plus).1 :=
  funext (ofPresentationToSpec_base_apply S P hP hsheaf)

/-- Contravariant naturality of `ofPresentationGlobalSectionsIso.inv` with respect to morphisms of
complete Hausdorff Huber pairs. -/
@[reassoc]
theorem comapOfPresentation_ofPresentationGlobalSectionsIso_inv
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    (S : Pair A) (P : PairOfDefinition A) (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    (ofPresentationGlobalSectionsIso S P hS hsheafS).inv ≫
        LocallyRingedSpace.Γ.map
          (forgetToLocallyRingedSpace.map
            (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ)).op =
      CommRingCat.ofHom φ.toRingHom ≫
        (ofPresentationGlobalSectionsIso T P' hT hsheafT).inv := by
  refine (Iso.eq_comp_inv (ofPresentationGlobalSectionsIso T P' hT hsheafT)).mpr ?_
  have hrec := presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap
    P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hS
    P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem hT
    φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus hsheafT
  rw [presentationLimitHomRingHom_def, Iso.homCongr_apply] at hrec
  have hmap : LocallyRingedSpace.Γ.map
        (forgetToLocallyRingedSpace.map
          (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ)).op =
      (forget₂ TopCommRingCat CommRingCat).map
        (TauCeti.TopCommRingCat.isCompleteSeparated.ι.map
          (PresheafedSpace.Γ.map
            (TauCeti.PreAdicSpace.forgetToPresheafedSpace.map
              (presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
                φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
                T.isRingOfIntegralElements.isPowerBounded_of_mem hS hT hsheafT)).op)) := by
    rw [comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap]; rfl
  rw [hmap, ofPresentationGlobalSectionsIso, ofPresentationGlobalSectionsIso,
    Functor.mapIso_inv, Functor.mapIso_hom]
  exact CommRingCat.hom_ext hrec

/-- Contravariant naturality of `ofPresentationToSpec` with respect to morphisms of complete
Hausdorff Huber pairs. -/
@[reassoc]
theorem comapOfPresentation_ofPresentationToSpec
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    (S : Pair A) (P : PairOfDefinition A) (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    forgetToLocallyRingedSpace.map (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ) ≫
        ofPresentationToSpec S P hS hsheafS =
      ofPresentationToSpec T P' hT hsheafT ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.toRingHom) := by
  rw [ofPresentationToSpec, ofPresentationToSpec, toSpecΓ_naturality_assoc,
    ← Spec.locallyRingedSpaceMap_comp, comapOfPresentation_ofPresentationGlobalSectionsIso_inv,
    Spec.locallyRingedSpaceMap_comp, Category.assoc]

/-- Compatibility of `ofPresentationToSpec` with `ofPresentationPairChangeIso` between any two
compatible pairs of definition `P` and `P'`. -/
@[reassoc]
theorem ofPresentationPairChangeIso_comp_ofPresentationToSpec (S : Pair A)
    (P P' : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (hP' : P'.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (hsheaf' : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P' S.plus)) :
    forgetToLocallyRingedSpace.map
        (ofPresentationPairChangeIso S P P' hP hP' hsheaf hsheaf').hom ≫
      ofPresentationToSpec S P' hP' hsheaf' =
      ofPresentationToSpec S P hP hsheaf := by
  rw [ofPresentationPairChangeIso_hom]
  have hchange := comapOfPresentation_ofPresentationToSpec S P' hP' hsheaf' S P hP hsheaf
    (Pair.Hom.id S)
  rw [Pair.Hom.toRingHom_id,
    show Spec.locallyRingedSpaceMap (CommRingCat.ofHom (RingHom.id A)) = 𝟙 _ from
      Spec.locallyRingedSpaceMap_id (CommRingCat.of A),
    Category.comp_id] at hchange
  exact hchange

/-- Canonical ring-category isomorphism identifying the global sections of
`(ofPair S hS).toLocallyRingedSpace` with `CommRingCat.of A`. -/
noncomputable def ofPairGlobalSectionsIso (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) :
    LocallyRingedSpace.Γ.obj (op (ofPair S hS).toLocallyRingedSpace) ≅ CommRingCat.of A :=
  let P := hS.exists_compatible_isSheaf.choose
  let hP := hS.exists_compatible_isSheaf.choose_spec.1
  (LocallyRingedSpace.Γ.mapIso
    (forgetToLocallyRingedSpace.mapIso (ofPairIsoOfPresentation S hS P hP)).op).symm ≪≫
    ofPresentationGlobalSectionsIso S P hP (hS.isSheaf P hP)

/-- The canonical affinoid support morphism `(ofPair S hS).toLocallyRingedSpace ⟶ Spec A` of a
complete Hausdorff sheafy Huber pair `S = (A, A⁺)`. -/
noncomputable def ofPairToSpec (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    (ofPair S hS).toLocallyRingedSpace ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of A) :=
  (ofPair S hS).toSpecΓ ≫ Spec.locallyRingedSpaceMap (ofPairGlobalSectionsIso S hS).inv

/-- Under the global-sections/spectrum adjunction `toSpecHomEquiv`, `ofPairToSpec S hS` corresponds
to the inverse global-sections isomorphism `(ofPairGlobalSectionsIso S hS).inv`. -/
@[grind =]
theorem toSpecHomEquiv_ofPairToSpec (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    (ofPair S hS).toSpecHomEquiv A (ofPairToSpec S hS) =
      (ofPairGlobalSectionsIso S hS).inv.hom :=
  ((ofPair S hS).toSpecHomEquiv A).apply_symm_apply (ofPairGlobalSectionsIso S hS).inv.hom

/-- For every compatible pair of definition `P`, `(ofPairGlobalSectionsIso S hS).inv` is compatible
with `(ofPresentationGlobalSectionsIso S P hP _).inv` along `ofPairIsoOfPresentation S hS P hP`. -/
@[reassoc]
theorem ofPresentationGlobalSectionsIso_inv_comp_ofPairIsoOfPresentation (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) :
    (ofPresentationGlobalSectionsIso S P hP (hS.isSheaf P hP)).inv ≫
        LocallyRingedSpace.Γ.map
          (forgetToLocallyRingedSpace.map (ofPairIsoOfPresentation S hS P hP).hom).op =
      (ofPairGlobalSectionsIso S hS).inv := by
  let P₀ := hS.exists_compatible_isSheaf.choose
  let hP₀ := hS.exists_compatible_isSheaf.choose_spec.1
  have hchange := comapOfPresentation_ofPresentationGlobalSectionsIso_inv S P hP
    (hS.isSheaf P hP) S P₀ hP₀ (hS.isSheaf P₀ hP₀) (Pair.Hom.id S)
  rw [Pair.Hom.toRingHom_id,
    show CommRingCat.ofHom (RingHom.id A) = 𝟙 (CommRingCat.of A) from rfl,
    Category.id_comp] at hchange
  have hcomp := congrArg
    (fun k ↦ k ≫ LocallyRingedSpace.Γ.map
      (forgetToLocallyRingedSpace.map (ofPairIsoOfPresentation S hS P₀ hP₀).hom).op)
    hchange
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, ← Functor.map_comp,
    ofPairIsoOfPresentation_hom_comapOfPresentation, comapOfPair_id, Category.id_comp] at hcomp
  refine hcomp.trans ?_
  rw [ofPairGlobalSectionsIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.op_hom,
    Functor.mapIso_hom]

/-- For every compatible pair of definition `P`, `ofPairToSpec S hS` agrees with
`ofPresentationToSpec` along `ofPairIsoOfPresentation S hS P hP`. -/
@[reassoc]
theorem ofPairToSpec_eq_ofPairIsoOfPresentation_comp (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) :
    ofPairToSpec S hS =
      forgetToLocallyRingedSpace.map (ofPairIsoOfPresentation S hS P hP).hom ≫
        ofPresentationToSpec S P hP (hS.isSheaf P hP) := by
  rw [ofPresentationToSpec, toSpecΓ_naturality_assoc, ofPairToSpec,
    ← Spec.locallyRingedSpaceMap_comp,
    ofPresentationGlobalSectionsIso_inv_comp_ofPairIsoOfPresentation]

/-- Under `ofPairHomeomorph S hS : (ofPair S hS).obj ≃ₜ spa S.plus`, the underlying continuous map
of `ofPairToSpec S hS` evaluates on each point `x` as `suppFun`. -/
@[simp, grind =]
theorem ofPairToSpec_base_apply (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus)
    (x : (ofPair S hS).obj) :
    ((ofPairToSpec S hS).base x : PrimeSpectrum A) =
      suppFun (ofPairHomeomorph S hS x : spa S.plus).1 := by
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  have heq : ((ofPairToSpec S hS).base x : PrimeSpectrum A) =
      ((ofPresentationToSpec S P hP (hS.isSheaf P hP)).base
        ((ofPairIsoOfPresentation S hS P hP).hom.hom.base x) : PrimeSpectrum A) :=
    congrArg (fun f ↦ (f.base x : PrimeSpectrum A))
      (ofPairToSpec_eq_ofPairIsoOfPresentation_comp S hS P hP)
  rw [heq, ofPresentationToSpec_base_apply]
  apply PrimeSpectrum.ext
  rw [suppFun_asIdeal, suppFun_asIdeal]
  have hcomp : ((ofPairIsoOfPresentation S hS P hP).hom.hom.base x : spa S.plus) =
      ofPairComparisonHomeomorph S hS P hP (ofPairHomeomorph S hS x) := by
    change _ = (ofPairIsoOfPresentation S hS P hP).hom.hom.base
      ((ofPairHomeomorph S hS).symm (ofPairHomeomorph S hS x))
    rw [(ofPairHomeomorph S hS).symm_apply_apply]
  rw [hcomp]
  exact supp_ofPairComparisonHomeomorph_apply S hS P hP (ofPairHomeomorph S hS x)

/-- Function-level formula identifying `(ofPairToSpec S hS).base` with
`fun x ↦ suppFun ((ofPairHomeomorph S hS x : spa S.plus) : Spv A)`. -/
theorem ofPairToSpec_base_eq (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    ((ofPairToSpec S hS).base : (ofPair S hS).obj → PrimeSpectrum A) =
      fun x ↦ suppFun (ofPairHomeomorph S hS x : spa S.plus).1 :=
  funext (ofPairToSpec_base_apply S hS)

/-- Contravariant naturality of `(ofPairGlobalSectionsIso _ _).inv` with respect to morphisms
`φ : Pair.Hom S T` of complete Hausdorff sheafy Huber pairs. -/
@[reassoc]
theorem comapOfPair_ofPairGlobalSectionsIso_inv
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    (ofPairGlobalSectionsIso S hS).inv ≫
        LocallyRingedSpace.Γ.map
          (forgetToLocallyRingedSpace.map (comapOfPair hS hT φ)).op =
      CommRingCat.ofHom φ.toRingHom ≫ (ofPairGlobalSectionsIso T hT).inv := by
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  obtain ⟨P', hP', -⟩ := hT.exists_compatible_isSheaf
  rw [← ofPresentationGlobalSectionsIso_inv_comp_ofPairIsoOfPresentation S hS P hP,
    ← ofPresentationGlobalSectionsIso_inv_comp_ofPairIsoOfPresentation T hT P' hP',
    Category.assoc, ← Functor.map_comp, ← op_comp, ← Functor.map_comp,
    ← ofPairIsoOfPresentation_hom_comapOfPresentation hS hT P hP P' hP' φ,
    Functor.map_comp, op_comp, Functor.map_comp,
    comapOfPresentation_ofPresentationGlobalSectionsIso_inv_assoc]

/-- Contravariant naturality of `ofPairToSpec` with respect to morphisms `φ : Pair.Hom S T` of
complete Hausdorff sheafy Huber pairs. -/
@[reassoc]
theorem comapOfPair_ofPairToSpec
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    forgetToLocallyRingedSpace.map (comapOfPair hS hT φ) ≫ ofPairToSpec S hS =
      ofPairToSpec T hT ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.toRingHom) := by
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  obtain ⟨P', hP', -⟩ := hT.exists_compatible_isSheaf
  rw [ofPairToSpec_eq_ofPairIsoOfPresentation_comp S hS P hP,
    ofPairToSpec_eq_ofPairIsoOfPresentation_comp T hT P' hP',
    ← Category.assoc, ← Functor.map_comp,
    ← ofPairIsoOfPresentation_hom_comapOfPresentation hS hT P hP P' hP' φ,
    Functor.map_comp, Category.assoc,
    comapOfPresentation_ofPresentationToSpec S P hP (hS.isSheaf P hP) T P' hP' (hT.isSheaf P' hP')
      φ,
    Category.assoc]

end AffinoidSupport

-- Non-vacuity witness on the complete Hausdorff non-discrete sheafy Huber pair `(ℚ_[p], ℤ_[p])`.
noncomputable example (p : ℕ) [Fact p.Prime] :
    ∃ (hS : IsSheafyForEveryPresentation (Pair.powerBounded ℚ_[p]).plus),
      Nonempty (ofPair (Pair.powerBounded ℚ_[p]) hS).obj ∧
        ∀ x : (ofPair (Pair.powerBounded ℚ_[p]) hS).obj,
          ((ofPairToSpec (Pair.powerBounded ℚ_[p]) hS).base x : PrimeSpectrum ℚ_[p]) =
            (⊥ : PrimeSpectrum ℚ_[p]) := by
  have instSub : Subsingleton ↥(spa (Pair.powerBounded ℚ_[p]).plus) := ⟨fun x y ↦
    Subtype.ext (ext' fun r s ↦ by
      rw [vle_iff_norm_le_of_mem_spa (Pair.powerBounded_plus (A := ℚ_[p]) ▸ x.2),
        vle_iff_norm_le_of_mem_spa (Pair.powerBounded_plus (A := ℚ_[p]) ▸ y.2)])⟩
  have hS : IsSheafyForEveryPresentation (Pair.powerBounded ℚ_[p]).plus :=
    isSheafyForEveryPresentation_of_subsingleton_spa (Pair.powerBounded ℚ_[p])
  have hneSpa : (spa (Pair.powerBounded ℚ_[p]).plus).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, spa_eq_empty_iff_subsingleton _
      (Pair.powerBounded ℚ_[p]).isRingOfIntegralElements, not_subsingleton_iff_nontrivial]
    infer_instance
  refine ⟨hS, ⟨(ofPairHomeomorph _ hS).symm ⟨hneSpa.some, hneSpa.some_mem⟩⟩, fun x ↦ ?_⟩
  rw [ofPairToSpec_base_apply]
  exact PrimeSpectrum.ext (Ideal.eq_bot_of_prime _)

end PaperLib.AdicSpace
