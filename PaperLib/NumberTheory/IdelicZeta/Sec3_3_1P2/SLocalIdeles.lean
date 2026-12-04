module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.ArchimedeanAsymp
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.LocalRho
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Places.Connected

import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# $S$-Local Idele Group $J_{F,S}$, Global Bridges, $S$-Local Norm, and Quasi-Characters

Defines the $S$-local idele group $J_{F,S} = \mathbb{A}_{F,S}^\times \simeq
(\mathbb{A}_{F,\infty})^\times \times \prod_{v \in S_f} F_v^\times$ for a number field $F$ and
finite place set $S_f$, establishes its modulated locally compact abelian structure (local
compactness, second countability, open-quotient idelic norm `sLocalIdeleNorm` with continuous
homomorphic section `sLocalIdeleNormSection`), bridges to global `IdeleGroup` and
`TauCeti.GlobalNumberFields.sIdeles`, and develops the $S$-local quasi-character operations
(`sLocalNormCpow`, `dualSLocalChar`, `conjSLocalChar`, `twistSLocalChar`, `IsUnitarySLocalChar`)
together with their placewise decomposition API.

## Main declarations

* `NumberField.IdelicZeta.SLocalIdeles`, `NumberField.IdelicZeta.locallyCompactSpace_sLocalIdeles`,
  `NumberField.IdelicZeta.secondCountableTopology_sLocalIdeles`: the $S$-local idele group and its
  locally compact second-countable topology.
* `NumberField.IdelicZeta.sLocalToIdeleGroup`, `NumberField.IdelicZeta.ideleGroupToSLocal`,
  `NumberField.IdelicZeta.sLocalToIdeleGroup_mem_sIdeles`: embedding/projection bridges to global
  ideles and `sIdeles`.
* `NumberField.IdelicZeta.inlInfinite`, `NumberField.IdelicZeta.inlReal`,
  `NumberField.IdelicZeta.inlComplex`, `NumberField.IdelicZeta.inrFinite`,
  `NumberField.IdelicZeta.sLocalIdeles_eq_prod`, `NumberField.IdelicZeta.negOneSLocalIdele`:
  local coordinate embeddings and placewise factorization.
* `NumberField.IdelicZeta.sLocalIdeleNorm`, `NumberField.IdelicZeta.sLocalIdeleNormSection`,
  `NumberField.IdelicZeta.isOpenQuotientMap_sLocalIdeleNorm`: the $S$-local idelic norm and its
  continuous section.
* `NumberField.IdelicZeta.sLocalNormCpow`, `NumberField.IdelicZeta.sLocalRealComp`,
  `NumberField.IdelicZeta.sLocalComplexComp`, `NumberField.IdelicZeta.sLocalFiniteComp`,
  `NumberField.IdelicZeta.dualSLocalChar`, `NumberField.IdelicZeta.conjSLocalChar`,
  `NumberField.IdelicZeta.twistSLocalChar`, `NumberField.IdelicZeta.IsUnitarySLocalChar`:
  $S$-local quasi-character operations and unitarity predicate.
-/

public section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion Set TauCeti TauCeti.GlobalNumberFields Topology ValuativeRel
open scoped BigOperators NNReal NumberField

namespace NumberField.IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### Part 1: The $S$-Local Idele Group $J_{F,S}$, Global Bridges, and $S$-Local Norm -/

section SLocalIdeles

variable (F : Type*) [Field F] [NumberField F] (S_f : Finset (HeightOneSpectrum (𝓞 F)))

private local instance (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

/-- The $S$-local idele group $J_{F,S} = \mathbb{A}_{F,S}^\times \simeq
(\mathbb{A}_{F,\infty})^\times \times \prod_{v \in S_f} F_v^\times$ for a number field $F$ and a
finite set $S_f$ of finite places of $F$. -/
abbrev SLocalIdeles : Type _ :=
  (InfiniteAdeleRing F)ˣ × (∀ v : S_f, (v.1.adicCompletion F)ˣ)

/-- `SLocalIdeles F S_f` is a locally compact topological space. -/
theorem locallyCompactSpace_sLocalIdeles : LocallyCompactSpace (SLocalIdeles F S_f) := by
  have hinf : ∀ w : InfinitePlace F, LocallyCompactSpace w.Completionˣ := fun w ↦ by
    rcases w.isReal_or_isComplex with hw | hw
    · exact (Units.mapContinuousMulEquiv
        (continuousMulEquivRealOfIsReal hw)).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
    · exact (Units.mapContinuousMulEquiv
        (continuousMulEquivComplexOfIsComplex hw)).toHomeomorph.locallyCompactSpace_iff.mpr
          inferInstance
  have : LocallyCompactSpace (InfiniteAdeleRing F)ˣ :=
    ContinuousMulEquiv.piUnits.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  exact inferInstance

/-- `SLocalIdeles F S_f` has a second-countable topology. -/
theorem secondCountableTopology_sLocalIdeles : SecondCountableTopology (SLocalIdeles F S_f) := by
  have : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  have hinf : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ := fun w ↦ by
    rcases w.isReal_or_isComplex with hw | hw
    · exact (Units.mapContinuousMulEquiv
        (continuousMulEquivRealOfIsReal hw)).toHomeomorph.secondCountableTopology
    · exact (Units.mapContinuousMulEquiv
        (continuousMulEquivComplexOfIsComplex hw)).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology (InfiniteAdeleRing F)ˣ :=
    ContinuousMulEquiv.piUnits.toHomeomorph.secondCountableTopology
  exact inferInstance

private lemma continuous_ofInfiniteIdele :
    Continuous (IdeleGroup.ofInfiniteIdele (𝓞 F) F) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · change Continuous fun a : (InfiniteAdeleRing F)ˣ ↦
      ((IdeleGroup.ofInfiniteIdele (𝓞 F) F a : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)
    have h : (fun a : (InfiniteAdeleRing F)ˣ ↦
        ((IdeleGroup.ofInfiniteIdele (𝓞 F) F a : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) =
        fun a : (InfiniteAdeleRing F)ˣ ↦
          ((a.val, (1 : FiniteAdeleRing (𝓞 F) F)) : AdeleRing (𝓞 F) F) :=
      funext fun a ↦ IdeleGroup.coe_ofInfiniteIdele (𝓞 F) F a
    rw [h]
    exact Units.continuous_val.prodMk continuous_const
  · change Continuous fun a : (InfiniteAdeleRing F)ˣ ↦
      (((IdeleGroup.ofInfiniteIdele (𝓞 F) F a)⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)
    have h : (fun a : (InfiniteAdeleRing F)ˣ ↦
        (((IdeleGroup.ofInfiniteIdele (𝓞 F) F a)⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) =
        fun a : (InfiniteAdeleRing F)ˣ ↦
          (((a⁻¹ : (InfiniteAdeleRing F)ˣ).val, (1 : FiniteAdeleRing (𝓞 F) F)) :
            AdeleRing (𝓞 F) F) :=
      funext fun a ↦ by
        rw [← map_inv, IdeleGroup.coe_ofInfiniteIdele (𝓞 F) F a⁻¹]
    rw [h]
    exact Units.continuous_coe_inv.prodMk continuous_const

/-- Continuous group embedding of `SLocalIdeles F S_f` into the global idele group
`IdeleGroup (𝓞 F) F`, setting all finite coordinates outside `S_f` to `1`. -/
noncomputable def sLocalToIdeleGroup : SLocalIdeles F S_f →ₜ* IdeleGroup (𝓞 F) F where
  toFun x :=
    IdeleGroup.ofInfiniteIdele (𝓞 F) F x.1 *
      ∏ v : S_f, IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 (x.2 v)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    ((continuous_ofInfiniteIdele F).comp continuous_fst).mul <|
      continuous_finsetProd (Finset.univ : Finset S_f) fun v _ ↦
        (IdeleGroup.continuous_ofAdicCompletion (𝓞 F) F v.1).comp
          ((continuous_apply v).comp continuous_snd)

/-- Continuous group projection from `IdeleGroup (𝓞 F) F` onto `SLocalIdeles F S_f`, reading the
infinite component and the finite coordinates at `S_f`. -/
noncomputable def ideleGroupToSLocal : IdeleGroup (𝓞 F) F →ₜ* SLocalIdeles F S_f where
  toMonoidHom :=
    (Units.map (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))).prod
      (MonoidHom.pi fun v : S_f ↦ v.1.ideleFiniteCoord)
  continuous_toFun :=
    (Continuous.units_map _ continuous_fst).prodMk <|
      continuous_pi fun v ↦
        Units.continuous_iff.mpr
          ⟨by
            have h : (fun z : IdeleGroup (𝓞 F) F ↦
                ((v.1.ideleFiniteCoord z : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F)) =
                fun z : IdeleGroup (𝓞 F) F ↦ (z.val : AdeleRing (𝓞 F) F).2 v.1 :=
              funext fun z ↦ HeightOneSpectrum.coe_ideleFiniteCoord v.1 z
            change Continuous fun z : IdeleGroup (𝓞 F) F ↦
              ((v.1.ideleFiniteCoord z : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F)
            rw [h]
            exact (RestrictedProduct.continuous_eval v.1).comp
              (continuous_snd.comp (Units.continuous_val (M := AdeleRing (𝓞 F) F))),
          by
            have h : (fun z : IdeleGroup (𝓞 F) F ↦
                (((v.1.ideleFiniteCoord z)⁻¹ : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F)) =
                fun z : IdeleGroup (𝓞 F) F ↦ ((z⁻¹ : IdeleGroup (𝓞 F) F).val).2 v.1 :=
              funext fun z ↦ by
                rw [← map_inv, HeightOneSpectrum.coe_ideleFiniteCoord v.1 z⁻¹]
            change Continuous fun z : IdeleGroup (𝓞 F) F ↦
              (((v.1.ideleFiniteCoord z)⁻¹ : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F)
            rw [h]
            exact (RestrictedProduct.continuous_eval v.1).comp
              (continuous_snd.comp (Units.continuous_coe_inv (M := AdeleRing (𝓞 F) F)))⟩

variable {F S_f}

private lemma ideleInfiniteCoord_ofInfiniteIdele (a : (InfiniteAdeleRing F)ˣ)
    (w : InfinitePlace F) :
    w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 F) F a) =
      Units.map (Pi.evalMonoidHom _ w) a := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
  rfl

private lemma ideleFiniteCoord_ofInfiniteIdele (a : (InfiniteAdeleRing F)ˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 F) F a) = 1 := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
  rfl

/-- Reading an infinite-place coordinate from `(ideleGroupToSLocal F S_f z).1` recovers
`w.ideleInfiniteCoord z`. -/
theorem ideleInfiniteCoord_eq_fst_ideleGroupToSLocal (z : IdeleGroup (𝓞 F) F)
    (w : InfinitePlace F) :
    Units.map (Pi.evalMonoidHom _ w) (ideleGroupToSLocal F S_f z).1 = w.ideleInfiniteCoord z := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord]
  rfl

/-- Reading a finite-place coordinate at `v ∈ S_f` from `(ideleGroupToSLocal F S_f z).2` recovers
`v.1.ideleFiniteCoord z`. -/
@[simp]
theorem ideleGroupToSLocal_snd (z : IdeleGroup (𝓞 F) F) (v : S_f) :
    (ideleGroupToSLocal F S_f z).2 v = v.1.ideleFiniteCoord z := by rfl

private lemma sLocalToIdeleGroup_apply (x : SLocalIdeles F S_f) :
    sLocalToIdeleGroup F S_f x =
      IdeleGroup.ofInfiniteIdele (𝓞 F) F x.1 *
        ∏ v : S_f, IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 (x.2 v) := rfl

/-- Infinite-place coordinate of `sLocalToIdeleGroup F S_f x`. -/
@[simp]
theorem ideleInfiniteCoord_sLocalToIdeleGroup (x : SLocalIdeles F S_f) (w : InfinitePlace F) :
    w.ideleInfiniteCoord (sLocalToIdeleGroup F S_f x) =
      Units.map (Pi.evalMonoidHom _ w) x.1 := by
  rw [sLocalToIdeleGroup_apply, map_mul, map_prod, ideleInfiniteCoord_ofInfiniteIdele]
  simp only [ideleInfiniteCoord_ofAdicCompletion, Finset.prod_const_one, mul_one]

/-- Finite-place coordinate of `sLocalToIdeleGroup F S_f x` at `v ∈ S_f`. -/
@[simp]
theorem ideleFiniteCoord_sLocalToIdeleGroup_mem (x : SLocalIdeles F S_f) (v : S_f) :
    v.1.ideleFiniteCoord (sLocalToIdeleGroup F S_f x) = x.2 v := by
  rw [sLocalToIdeleGroup_apply, map_mul, map_prod, ideleFiniteCoord_ofInfiniteIdele, one_mul,
    Finset.prod_eq_single v
      (fun v' _ hv' ↦ v.1.ideleFiniteCoord_ofAdicCompletion_of_ne
        (Subtype.val_injective.ne hv'.symm) _)
      (fun hv ↦ (hv (Finset.mem_univ v)).elim),
    v.1.ideleFiniteCoord_ofAdicCompletion_self]

/-- Finite-place coordinate of `sLocalToIdeleGroup F S_f x` outside `S_f` is `1`. -/
theorem ideleFiniteCoord_sLocalToIdeleGroup_of_notMem (x : SLocalIdeles F S_f)
    {u : HeightOneSpectrum (𝓞 F)} (hu : u ∉ S_f) :
    u.ideleFiniteCoord (sLocalToIdeleGroup F S_f x) = 1 := by
  rw [sLocalToIdeleGroup_apply, map_mul, map_prod, ideleFiniteCoord_ofInfiniteIdele, one_mul]
  exact Finset.prod_eq_one fun v _ ↦
    u.ideleFiniteCoord_ofAdicCompletion_of_ne (ne_of_mem_of_not_mem v.2 hu).symm _

/-- `ideleGroupToSLocal` is a left inverse to `sLocalToIdeleGroup`. -/
@[simp]
theorem ideleGroupToSLocal_sLocalToIdeleGroup (x : SLocalIdeles F S_f) :
    ideleGroupToSLocal F S_f (sLocalToIdeleGroup F S_f x) = x := by
  refine Prod.ext (Units.ext (funext fun w ↦ ?_)) (funext fun v ↦ ?_)
  · exact congrArg Units.val
      ((ideleInfiniteCoord_eq_fst_ideleGroupToSLocal (S_f := S_f)
        (sLocalToIdeleGroup F S_f x) w).trans (ideleInfiniteCoord_sLocalToIdeleGroup x w))
  · rw [ideleGroupToSLocal_snd, ideleFiniteCoord_sLocalToIdeleGroup_mem]

/-- `sLocalToIdeleGroup F S_f` is injective. -/
theorem sLocalToIdeleGroup_injective : Function.Injective (sLocalToIdeleGroup F S_f) :=
  Function.LeftInverse.injective ideleGroupToSLocal_sLocalToIdeleGroup

/-- `ideleGroupToSLocal F S_f` is surjective. -/
theorem ideleGroupToSLocal_surjective : Function.Surjective (ideleGroupToSLocal F S_f) :=
  Function.RightInverse.surjective ideleGroupToSLocal_sLocalToIdeleGroup

/-- Every embedded $S$-local idele belongs to `TauCeti.GlobalNumberFields.sIdeles F S_f`. -/
theorem sLocalToIdeleGroup_mem_sIdeles (x : SLocalIdeles F S_f) :
    sLocalToIdeleGroup F S_f x ∈ sIdeles (K := F) F (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
  rw [mem_sIdeles_iff]
  intro w hw
  have hunder : w.under (𝓞 F) = w := HeightOneSpectrum.ext (Ideal.comap_id w.asIdeal)
  have hw' : w ∉ S_f := fun h ↦ hw (hunder.symm ▸ Finset.mem_coe.mpr h)
  rw [ideleFiniteCoord_sLocalToIdeleGroup_of_notMem x hw', Units.val_one, map_one]

/-! #### Local coordinate embeddings and decomposition -/

/-- Embedding of `w.Completionˣ` at an infinite place `w` into `SLocalIdeles F S_f`. -/
noncomputable def inlInfinite (w : InfinitePlace F) : w.Completionˣ →ₜ* SLocalIdeles F S_f :=
  (ideleGroupToSLocal F S_f).comp
    ⟨IdeleGroup.ofCompletion (𝓞 F) F w, IdeleGroup.continuous_ofCompletion (𝓞 F) F w⟩

/-- Embedding of `ℝˣ` at a real place `w` into `SLocalIdeles F S_f`. -/
noncomputable def inlReal (w : {w : InfinitePlace F // w.IsReal}) :
    ℝˣ →ₜ* SLocalIdeles F S_f :=
  (inlInfinite (S_f := S_f) w.1).comp
    (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm

/-- Embedding of `ℂˣ` at a complex place `w` into `SLocalIdeles F S_f`. -/
noncomputable def inlComplex (w : {w : InfinitePlace F // w.IsComplex}) :
    ℂˣ →ₜ* SLocalIdeles F S_f :=
  (inlInfinite (S_f := S_f) w.1).comp
    (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)).symm

/-- Embedding of `(v.1.adicCompletion F)ˣ` at `v ∈ S_f` into `SLocalIdeles F S_f`. -/
noncomputable def inrFinite (v : S_f) : (v.1.adicCompletion F)ˣ →ₜ* SLocalIdeles F S_f :=
  (ideleGroupToSLocal F S_f).comp
    ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F v.1, IdeleGroup.continuous_ofAdicCompletion (𝓞 F) F v.1⟩

@[simp]
theorem sLocalToIdeleGroup_inlInfinite (w : InfinitePlace F) (u : w.Completionˣ) :
    sLocalToIdeleGroup F S_f (inlInfinite w u) = IdeleGroup.ofCompletion (𝓞 F) F w u := by
  refine IdeleGroup.ext (fun w' ↦ ?_) (fun v ↦ ?_)
  · rw [ideleInfiniteCoord_sLocalToIdeleGroup]
    exact ideleInfiniteCoord_eq_fst_ideleGroupToSLocal (IdeleGroup.ofCompletion (𝓞 F) F w u) w'
  · by_cases hv : v ∈ S_f
    · exact (ideleFiniteCoord_sLocalToIdeleGroup_mem _ ⟨v, hv⟩).trans
        (ideleGroupToSLocal_snd (IdeleGroup.ofCompletion (𝓞 F) F w u) ⟨v, hv⟩)
    · exact (ideleFiniteCoord_sLocalToIdeleGroup_of_notMem _ hv).trans
        (HeightOneSpectrum.ideleFiniteCoord_ofCompletion v w u).symm

@[simp]
theorem sLocalToIdeleGroup_inlReal (w : {w : InfinitePlace F // w.IsReal}) (x : ℝˣ) :
    sLocalToIdeleGroup F S_f (inlReal w x) =
      IdeleGroup.ofCompletion (𝓞 F) F w.1
        ((Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm x) :=
  sLocalToIdeleGroup_inlInfinite w.1 _

@[simp]
theorem sLocalToIdeleGroup_inlComplex (w : {w : InfinitePlace F // w.IsComplex}) (z : ℂˣ) :
    sLocalToIdeleGroup F S_f (inlComplex w z) =
      IdeleGroup.ofCompletion (𝓞 F) F w.1
        ((Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)).symm z) :=
  sLocalToIdeleGroup_inlInfinite w.1 _

@[simp]
theorem sLocalToIdeleGroup_inrFinite (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    sLocalToIdeleGroup F S_f (inrFinite v u) = IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u := by
  refine IdeleGroup.ext (fun w ↦ ?_) (fun v' ↦ ?_)
  · rw [ideleInfiniteCoord_sLocalToIdeleGroup]
    exact ideleInfiniteCoord_eq_fst_ideleGroupToSLocal (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u) w
  · by_cases hv' : v' ∈ S_f
    · exact (ideleFiniteCoord_sLocalToIdeleGroup_mem _ ⟨v', hv'⟩).trans
        (ideleGroupToSLocal_snd (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u) ⟨v', hv'⟩)
    · rw [ideleFiniteCoord_sLocalToIdeleGroup_of_notMem _ hv',
        v'.ideleFiniteCoord_ofAdicCompletion_of_ne (ne_of_mem_of_not_mem v.2 hv').symm]

/-- Placewise factorization of any element `x : SLocalIdeles F S_f` into its real, complex, and
`S_f`-nonarchimedean components. -/
theorem sLocalIdeles_eq_prod (x : SLocalIdeles F S_f) :
    x = (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, inlReal w
          (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)
            (Units.map (Pi.evalMonoidHom _ w.1) x.1))) *
        (∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, inlComplex w
          (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)
            (Units.map (Pi.evalMonoidHom _ w.1) x.1))) *
        ∏ v : S_f, inrFinite v (x.2 v) := by
  apply sLocalToIdeleGroup_injective
  have hreal_cplx :
      (∏ w : InfinitePlace F, inlInfinite (S_f := S_f) w
        (Units.map (Pi.evalMonoidHom _ w) x.1)) =
      (∏ w : {w : InfinitePlace F // w.IsReal}, inlReal w
        (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)
          (Units.map (Pi.evalMonoidHom _ w.1) x.1))) *
      (∏ w : {w : InfinitePlace F // w.IsComplex}, inlComplex w
        (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)
          (Units.map (Pi.evalMonoidHom _ w.1) x.1))) := by
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    congr 1 <;> refine Finset.prod_congr rfl fun w _ ↦ ?_
    · change inlInfinite w.1 _ = inlInfinite w.1
        ((Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm
          ((Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)) _))
      rw [ContinuousMulEquiv.symm_apply_apply]
    · change inlInfinite w.1 _ = inlInfinite w.1
        ((Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)).symm
          ((Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)) _))
      rw [ContinuousMulEquiv.symm_apply_apply]
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ← hreal_cplx,
    map_mul, map_prod, map_prod]
  simp only [sLocalToIdeleGroup_inlInfinite, sLocalToIdeleGroup_inrFinite]
  refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
  · rw [ideleInfiniteCoord_sLocalToIdeleGroup, map_mul, map_prod, map_prod]
    simp only [ideleInfiniteCoord_ofAdicCompletion, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single w
      (fun w' _ hw' ↦ w.ideleInfiniteCoord_ofCompletion_of_ne hw'.symm _)
      (fun hw ↦ (hw (Finset.mem_univ w)).elim), w.ideleInfiniteCoord_ofCompletion_self]
  · rw [map_mul, map_prod, map_prod]
    simp only [HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Finset.prod_const_one, one_mul]
    by_cases hv : v ∈ S_f
    · rw [ideleFiniteCoord_sLocalToIdeleGroup_mem x ⟨v, hv⟩,
        Finset.prod_eq_single (⟨v, hv⟩ : S_f)
          (fun v' _ hv' ↦ v.ideleFiniteCoord_ofAdicCompletion_of_ne
            (Subtype.val_injective.ne hv'.symm) _)
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        v.ideleFiniteCoord_ofAdicCompletion_self]
    · rw [ideleFiniteCoord_sLocalToIdeleGroup_of_notMem x hv]
      exact (Finset.prod_eq_one fun v' _ ↦
        v.ideleFiniteCoord_ofAdicCompletion_of_ne (ne_of_mem_of_not_mem v'.2 hv).symm _).symm

variable (F S_f) in
/-- The diagonal sign element `-1` in `SLocalIdeles F S_f`, image of `-1 : Fˣ`. -/
noncomputable def negOneSLocalIdele : SLocalIdeles F S_f :=
  ideleGroupToSLocal F S_f (IdeleGroup.unitEmbedding (𝓞 F) F (-1))

theorem negOneSLocalIdele_def :
    negOneSLocalIdele F S_f = ideleGroupToSLocal F S_f (IdeleGroup.unitEmbedding (𝓞 F) F (-1)) :=
  by rfl

/-- Placewise factorization of `negOneSLocalIdele F S_f` into `-1` at every place in $S$. -/
theorem negOneSLocalIdele_eq_prod :
    negOneSLocalIdele F S_f =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, inlReal (S_f := S_f) w (-1)) *
        (∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, inlComplex (S_f := S_f) w (-1)) *
        ∏ v : S_f, inrFinite v (-1) := by
  conv_lhs => rw [sLocalIdeles_eq_prod (negOneSLocalIdele F S_f)]
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      have h1 : Units.map (Pi.evalMonoidHom _ w.1) (negOneSLocalIdele F S_f).1 = -1 := by
        rw [negOneSLocalIdele, ideleInfiniteCoord_eq_fst_ideleGroupToSLocal,
          InfinitePlace.ideleInfiniteCoord_unitEmbedding]
        exact Units.ext (by simp)
      have h2 : Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2) (-1) = -1 :=
        Units.ext <| by
          change continuousMulEquivRealOfIsReal w.2 (-1) = -1
          rw [continuousMulEquivRealOfIsReal_apply, map_neg, map_one]
      rw [h1, h2]
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      have h1 : Units.map (Pi.evalMonoidHom _ w.1) (negOneSLocalIdele F S_f).1 = -1 := by
        rw [negOneSLocalIdele, ideleInfiniteCoord_eq_fst_ideleGroupToSLocal,
          InfinitePlace.ideleInfiniteCoord_unitEmbedding]
        exact Units.ext (by simp)
      have h2 : Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2) (-1) = -1 :=
        Units.ext <| by
          change continuousMulEquivComplexOfIsComplex w.2 (-1) = -1
          rw [continuousMulEquivComplexOfIsComplex_apply, map_neg, map_one]
      rw [h1, h2]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv : (negOneSLocalIdele F S_f).2 v = -1 := by
      rw [negOneSLocalIdele, ideleGroupToSLocal_snd,
        HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
      exact Units.ext (by simp)
    rw [hv]

/-! #### The $S$-local norm and its continuous section -/

variable (F S_f) in
/-- The $S$-local idelic norm $|\cdot|_{F,S} : J_{F,S} \to \mathbb{R}_{>0}$, defined by pulling back
`TauCeti.GlobalNumberFields.ideleNorm` along `sLocalToIdeleGroup F S_f`. -/
noncomputable def sLocalIdeleNorm : SLocalIdeles F S_f →ₜ* ℝ≥0ˣ where
  toMonoidHom := ideleNorm.comp (sLocalToIdeleGroup F S_f).toMonoidHom
  continuous_toFun := continuous_ideleNorm.comp (sLocalToIdeleGroup F S_f).continuous

variable (F S_f) in
/-- Continuous homomorphic section of `sLocalIdeleNorm F S_f` concentrated at an infinite place
`w`. -/
noncomputable def sLocalIdeleNormSection (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* SLocalIdeles F S_f :=
  (inlInfinite (S_f := S_f) w).comp (completionNormSection w)

/-- `sLocalIdeleNormSection F S_f w` is a right inverse to `sLocalIdeleNorm F S_f`. -/
@[simp]
theorem sLocalIdeleNorm_section (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sLocalIdeleNorm F S_f (sLocalIdeleNormSection F S_f w t) = t := by
  change ideleNorm (sLocalToIdeleGroup F S_f (inlInfinite w (completionNormSection w t))) = t
  rw [sLocalToIdeleGroup_inlInfinite, ← ideleNormSection_apply]
  exact ideleNorm_ideleNormSection w t

/-- `sLocalIdeleNorm F S_f` is surjective onto `ℝ≥0ˣ`. -/
theorem sLocalIdeleNorm_surjective : Function.Surjective (sLocalIdeleNorm F S_f) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact Function.RightInverse.surjective (sLocalIdeleNorm_section (S_f := S_f) w)

/-- `sLocalIdeleNorm F S_f` is an open quotient map onto `ℝ≥0ˣ`. -/
theorem isOpenQuotientMap_sLocalIdeleNorm : IsOpenQuotientMap (sLocalIdeleNorm F S_f) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := sLocalIdeleNorm F S_f) <|
    .of_inverse (sLocalIdeleNormSection F S_f w).continuous (sLocalIdeleNorm F S_f).continuous
      (sLocalIdeleNorm_section w)

/-- On any global $S$-idele `z ∈ sIdeles F S_f`, `sLocalIdeleNorm` of its projection agrees with
`TauCeti.GlobalNumberFields.ideleNorm z`. -/
theorem sLocalIdeleNorm_ideleGroupToSLocal_of_mem_sIdeles {z : IdeleGroup (𝓞 F) F}
    (hz : z ∈ sIdeles (K := F) F (S_f : Set (HeightOneSpectrum (𝓞 F)))) :
    sLocalIdeleNorm F S_f (ideleGroupToSLocal F S_f z) = ideleNorm z := by
  set y := sLocalToIdeleGroup F S_f (ideleGroupToSLocal F S_f z)
  change ideleNorm y = ideleNorm z
  apply Units.ext; apply NNReal.eq
  rw [coe_ideleNorm, coe_ideleNorm]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hw : w.ideleInfiniteCoord y = w.ideleInfiniteCoord z :=
      (ideleInfiniteCoord_sLocalToIdeleGroup _ w).trans
        (ideleInfiniteCoord_eq_fst_ideleGroupToSLocal z w)
    rw [hw]
  · refine finprod_congr fun v ↦ ?_
    by_cases hv : v ∈ S_f
    · have hvy : v.ideleFiniteCoord y = v.ideleFiniteCoord z :=
        (ideleFiniteCoord_sLocalToIdeleGroup_mem (ideleGroupToSLocal F S_f z) ⟨v, hv⟩).trans
          (ideleGroupToSLocal_snd z ⟨v, hv⟩)
      rw [hvy]
    · have hvy : v.ideleFiniteCoord y = 1 :=
        ideleFiniteCoord_sLocalToIdeleGroup_of_notMem (ideleGroupToSLocal F S_f z) hv
      have hunder : v.under (𝓞 F) = v := HeightOneSpectrum.ext (Ideal.comap_id v.asIdeal)
      have hvz : Valued.v (v.ideleFiniteCoord z : v.adicCompletion F) = 1 :=
        mem_sIdeles_iff.mp hz v (hunder.symm ▸ hv)
      rw [hvy, Units.val_one, norm_one,
        FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (v.ideleFiniteCoord z).ne_zero,
        hvz, WithZero.log_one, zpow_zero]

private lemma norm_adicCompletion_eq_normalizedAbsoluteValue (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    ‖(u : v.adicCompletion F)‖ =
      (normalizedAbsoluteValue (v.adicCompletion F) (u : v.adicCompletion F) : ℝ) := by
  rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero, normalizedAbsoluteValue_coe,
    NNRat.cast_zpow, NNRat.cast_natCast, v.natCard_residueField_adicCompletion_eq_absNorm]
  congr 1
  have hval := HeightOneSpectrum.normalizedValuationWithZero_adicCompletion (R := 𝓞 F) (K := F) v
    (u : v.adicCompletion F)
  rw [normalizedValuationWithZero_coe,
    ← ofAdd_toAdd (normalizedValuation (v.adicCompletion F) u),
    ← WithZero.exp_eq_coe_ofAdd] at hval
  have hlog := congrArg WithZero.log hval
  rw [WithZero.log_exp, WithZero.log_inv] at hlog
  omega

/-- Local evaluation of `sLocalIdeleNorm` at a real place `w`: $|x|_w = |x|$. -/
@[simp]
theorem coe_sLocalIdeleNorm_inlReal (w : {w : InfinitePlace F // w.IsReal}) (x : ℝˣ) :
    ((sLocalIdeleNorm F S_f (inlReal w x) : ℝ≥0) : ℝ) = |(x : ℝ)| := by
  change ((ideleNorm (sLocalToIdeleGroup F S_f (inlReal w x)) : ℝ≥0) : ℝ) = _
  rw [sLocalToIdeleGroup_inlReal, coe_ideleNorm_ofCompletion,
    completionNormalizedAbsValue_of_isReal w.1 w.2]
  exact norm_continuousMulEquivRealOfIsReal_symm w.2 (x : ℝ)

/-- Local evaluation of `sLocalIdeleNorm` at a complex place `w`: $|z|_w = \lVert z \rVert^2$. -/
@[simp]
theorem coe_sLocalIdeleNorm_inlComplex (w : {w : InfinitePlace F // w.IsComplex}) (z : ℂˣ) :
    ((sLocalIdeleNorm F S_f (inlComplex w z) : ℝ≥0) : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  change ((ideleNorm (sLocalToIdeleGroup F S_f (inlComplex w z)) : ℝ≥0) : ℝ) = _
  rw [sLocalToIdeleGroup_inlComplex, coe_ideleNorm_ofCompletion,
    completionNormalizedAbsValue_of_isComplex w.1 w.2]
  exact congrArg (· ^ 2) (norm_continuousMulEquivComplexOfIsComplex_symm w.2 (z : ℂ))

/-- Local evaluation of `sLocalIdeleNorm` at a finite place `v ∈ S_f`. -/
@[simp]
theorem coe_sLocalIdeleNorm_inrFinite (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    ((sLocalIdeleNorm F S_f (inrFinite v u) : ℝ≥0) : ℝ) =
      (normalizedAbsoluteValue (v.1.adicCompletion F) (u : v.1.adicCompletion F) : ℝ) := by
  change ((ideleNorm (sLocalToIdeleGroup F S_f (inrFinite v u)) : ℝ≥0) : ℝ) = _
  rw [sLocalToIdeleGroup_inrFinite, coe_ideleNorm_ofAdicCompletion]
  exact norm_adicCompletion_eq_normalizedAbsoluteValue v.1 u

end SLocalIdeles

/-! ### Part 2: $S$-Local Quasi-Characters $\Omega(J_{F,S})$ and Unitary Characters -/

section SLocalQuasiCharacters

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

private local instance (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

variable (F S_f) in
/-- The complex-power norm quasi-character $x \mapsto \lvert x \rvert_{F,S}^s$ on
`SLocalIdeles F S_f`. -/
noncomputable def sLocalNormCpow (s : ℂ) : SLocalIdeles F S_f →ₜ* ℂˣ :=
  (sLocalIdeleNorm F S_f).toMonoidHom.cpowCharacter (sLocalIdeleNorm F S_f).continuous s

@[simp]
theorem coe_sLocalNormCpow_apply (s : ℂ) (x : SLocalIdeles F S_f) :
    ((sLocalNormCpow F S_f s x : ℂˣ) : ℂ) = (((sLocalIdeleNorm F S_f x : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply _ _ s x

@[simp]
theorem sLocalNormCpow_zero : sLocalNormCpow F S_f 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

theorem sLocalNormCpow_add (s t : ℂ) :
    sLocalNormCpow F S_f (s + t) = sLocalNormCpow F S_f s * sLocalNormCpow F S_f t :=
  MonoidHom.cpowCharacter_add _ _ s t

/-- On `negOneSLocalIdele F S_f`, $|\cdot|_{F,S} = 1$ by the global product formula, hence
$|\cdot|_{F,S}^s(-1) = 1$. -/
@[simp]
theorem sLocalIdeleNorm_negOne : sLocalIdeleNorm F S_f (negOneSLocalIdele F S_f) = 1 := by
  have hmem : IdeleGroup.unitEmbedding (𝓞 F) F (-1) ∈
      sIdeles (K := F) F (S_f : Set (HeightOneSpectrum (𝓞 F))) := by
    rw [mem_sIdeles_iff]; intro w _
    rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map]
    simp
  rw [negOneSLocalIdele, sLocalIdeleNorm_ideleGroupToSLocal_of_mem_sIdeles hmem,
    ideleNorm_unitEmbedding]

@[simp]
theorem sLocalNormCpow_negOne (s : ℂ) :
    sLocalNormCpow F S_f s (negOneSLocalIdele F S_f) = 1 := by
  apply Units.ext
  rw [coe_sLocalNormCpow_apply, sLocalIdeleNorm_negOne]
  simp

/-- Restriction $\psi_w(c)$ of `c : SLocalIdeles F S_f →ₜ* ℂˣ` to a real place `w`. -/
noncomputable def sLocalRealComp (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) : ℝˣ →ₜ* ℂˣ :=
  c.comp (inlReal w)

/-- Restriction $\psi_w(c)$ of `c : SLocalIdeles F S_f →ₜ* ℂˣ` to a complex place `w`. -/
noncomputable def sLocalComplexComp (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) : ℂˣ →ₜ* ℂˣ :=
  c.comp (inlComplex w)

/-- Restriction $\psi_v(c)$ of `c : SLocalIdeles F S_f →ₜ* ℂˣ` to a finite place `v ∈ S_f`. -/
noncomputable def sLocalFiniteComp (c : SLocalIdeles F S_f →ₜ* ℂˣ) (v : S_f) :
    (v.1.adicCompletion F)ˣ →ₜ* ℂˣ :=
  c.comp (inrFinite v)

@[simp] theorem sLocalRealComp_apply (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) (x : ℝˣ) :
    sLocalRealComp c w x = c (inlReal w x) := by rfl

@[simp] theorem sLocalComplexComp_apply (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) (z : ℂˣ) :
    sLocalComplexComp c w z = c (inlComplex w z) := by rfl

@[simp] theorem sLocalFiniteComp_apply (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    sLocalFiniteComp c v u = c (inrFinite v u) := by rfl

@[simp] theorem sLocalRealComp_one (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (1 : SLocalIdeles F S_f →ₜ* ℂˣ) w = 1 := by rfl

@[simp] theorem sLocalComplexComp_one (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (1 : SLocalIdeles F S_f →ₜ* ℂˣ) w = 1 := by rfl

@[simp] theorem sLocalFiniteComp_one (v : S_f) :
    sLocalFiniteComp (1 : SLocalIdeles F S_f →ₜ* ℂˣ) v = 1 := by rfl

@[simp] theorem sLocalRealComp_mul (c₁ c₂ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (c₁ * c₂) w = sLocalRealComp c₁ w * sLocalRealComp c₂ w := by rfl

@[simp] theorem sLocalComplexComp_mul (c₁ c₂ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (c₁ * c₂) w = sLocalComplexComp c₁ w * sLocalComplexComp c₂ w := by rfl

@[simp] theorem sLocalFiniteComp_mul (c₁ c₂ : SLocalIdeles F S_f →ₜ* ℂˣ) (v : S_f) :
    sLocalFiniteComp (c₁ * c₂) v = sLocalFiniteComp c₁ v * sLocalFiniteComp c₂ v := by rfl

@[simp] theorem sLocalRealComp_inv (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp c⁻¹ w = (sLocalRealComp c w)⁻¹ := by rfl

@[simp] theorem sLocalComplexComp_inv (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp c⁻¹ w = (sLocalComplexComp c w)⁻¹ := by rfl

@[simp] theorem sLocalFiniteComp_inv (c : SLocalIdeles F S_f →ₜ* ℂˣ) (v : S_f) :
    sLocalFiniteComp c⁻¹ v = (sLocalFiniteComp c v)⁻¹ := by rfl

/-- Evaluation of any $S$-local quasi-character `c` as the product of its local components. -/
theorem sLocalChar_apply_eq_prod (c : SLocalIdeles F S_f →ₜ* ℂˣ) (x : SLocalIdeles F S_f) :
    c x =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, sLocalRealComp c w
        (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)
          (Units.map (Pi.evalMonoidHom _ w.1) x.1))) *
      (∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, sLocalComplexComp c w
        (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)
          (Units.map (Pi.evalMonoidHom _ w.1) x.1))) *
      ∏ v : S_f, sLocalFiniteComp c v (x.2 v) := by
  conv_lhs => rw [sLocalIdeles_eq_prod x]
  simp only [finprod_eq_prod_of_fintype, map_mul, map_prod, sLocalRealComp_apply,
    sLocalComplexComp_apply, sLocalFiniteComp_apply]

/-- Two continuous quasi-characters of `SLocalIdeles F S_f` are equal iff all their real, complex,
and `S_f`-finite components coincide. -/
theorem sLocalChar_ext {c₁ c₂ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hreal : ∀ w, sLocalRealComp c₁ w = sLocalRealComp c₂ w)
    (hcplx : ∀ w, sLocalComplexComp c₁ w = sLocalComplexComp c₂ w)
    (hfin : ∀ v, sLocalFiniteComp c₁ v = sLocalFiniteComp c₂ v) : c₁ = c₂ :=
  ContinuousMonoidHom.ext fun x ↦ by
    rw [sLocalChar_apply_eq_prod c₁ x, sLocalChar_apply_eq_prod c₂ x]
    simp only [hreal, hcplx, hfin]

/-- Product-over-places factorization of `c (negOneSLocalIdele F S_f)`. -/
theorem apply_negOneSLocalIdele (c : SLocalIdeles F S_f →ₜ* ℂˣ) :
    (c (negOneSLocalIdele F S_f) : ℂ) =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, (sLocalRealComp c w (-1) : ℂ)) *
        (∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, (sLocalComplexComp c w (-1) : ℂ)) *
        ∏ v : S_f, (sLocalFiniteComp c v (-1) : ℂ) := by
  rw [negOneSLocalIdele_eq_prod]
  simp only [finprod_eq_prod_of_fintype, map_mul, map_prod, Units.val_mul, Units.coe_prod,
    sLocalRealComp_apply, sLocalComplexComp_apply, sLocalFiniteComp_apply]

/-- Restricting `sLocalNormCpow F S_f s` to a real place yields `normCpowCharacter ℝ s`. -/
@[simp]
theorem sLocalRealComp_sLocalNormCpow (s : ℂ) (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (sLocalNormCpow F S_f s) w = normCpowCharacter ℝ s :=
  ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    rw [sLocalRealComp_apply, coe_sLocalNormCpow_apply, coe_sLocalIdeleNorm_inlReal,
      coe_normCpowCharacter_apply, Real.norm_eq_abs]

/-- Restricting `sLocalNormCpow F S_f s` to a complex place yields `normCpowCharacter ℂ (2 * s)`. -/
@[simp]
theorem sLocalComplexComp_sLocalNormCpow (s : ℂ) (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (sLocalNormCpow F S_f s) w = normCpowCharacter ℂ (2 * s) :=
  ContinuousMonoidHom.ext fun z ↦ Units.ext <| by
    rw [sLocalComplexComp_apply, coe_sLocalNormCpow_apply, coe_sLocalIdeleNorm_inlComplex,
      coe_normCpowCharacter_apply]
    have hpos : (0 : ℝ) < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    rw [ofReal_pow, ← cpow_natCast, Nat.cast_ofNat,
      ← cpow_mul (x := (‖(z : ℂ)‖ : ℂ)) (y := (2 : ℂ)) (z := s)
        (by simp [log_im, arg_ofReal_of_nonneg hpos.le, Real.pi_pos])
        (by simp [log_im, arg_ofReal_of_nonneg hpos.le, Real.pi_pos.le])]

/-- Restricting `sLocalNormCpow F S_f s` to `v ∈ S_f` yields `nonarchNormCpow F_v s`. -/
@[simp]
theorem sLocalFiniteComp_sLocalNormCpow (s : ℂ) (v : S_f) :
    sLocalFiniteComp (sLocalNormCpow F S_f s) v = nonarchNormCpow (v.1.adicCompletion F) s :=
  ContinuousMonoidHom.ext fun u ↦ Units.ext <| by
    rw [sLocalFiniteComp_apply, coe_sLocalNormCpow_apply, coe_sLocalIdeleNorm_inrFinite,
      coe_nonarchNormCpow_apply]

/-- Functional-equation dual $\hat{c} = \lvert \cdot \rvert_{F,S}^1 \cdot c^{-1}$ of an $S$-local
quasi-character. -/
noncomputable def dualSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ) :
    SLocalIdeles F S_f →ₜ* ℂˣ :=
  sLocalNormCpow F S_f 1 * c⁻¹

/-- Pointwise complex-conjugate quasi-character $\bar{c}$ on `SLocalIdeles F S_f`. -/
noncomputable def conjSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ) :
    SLocalIdeles F S_f →ₜ* ℂˣ :=
  complexUnitsConj.comp c

/-- Norm-power twist $\chi \lvert \cdot \rvert_{F,S}^s$ on `SLocalIdeles F S_f`. -/
noncomputable def twistSLocalChar (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) :
    SLocalIdeles F S_f →ₜ* ℂˣ :=
  χ * sLocalNormCpow F S_f s

@[simp]
theorem coe_conjSLocalChar_apply (c : SLocalIdeles F S_f →ₜ* ℂˣ) (x : SLocalIdeles F S_f) :
    (conjSLocalChar c x : ℂ) = star (c x : ℂ) := by
  exact coe_complexUnitsConj_apply (c x)

@[simp]
theorem twistSLocalChar_apply (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) (x : SLocalIdeles F S_f) :
    twistSLocalChar χ s x = χ x * sLocalNormCpow F S_f s x := by rfl

/-- Norm-power twisting leaves the value at `negOneSLocalIdele F S_f` unchanged. -/
theorem twistSLocalChar_negOne (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) :
    twistSLocalChar χ s (negOneSLocalIdele F S_f) = χ (negOneSLocalIdele F S_f) := by
  rw [twistSLocalChar_apply, sLocalNormCpow_negOne, mul_one]

@[simp]
theorem sLocalRealComp_dualSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (dualSLocalChar c) w = dualRealChar (sLocalRealComp c w) := by
  rw [dualSLocalChar, sLocalRealComp_mul, sLocalRealComp_sLocalNormCpow, sLocalRealComp_inv,
    dualRealChar_def]

@[simp]
theorem sLocalComplexComp_dualSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (dualSLocalChar c) w = dualComplexChar (sLocalComplexComp c w) := by
  rw [dualSLocalChar, sLocalComplexComp_mul, sLocalComplexComp_sLocalNormCpow, mul_one,
    sLocalComplexComp_inv, dualComplexChar_def]

@[simp]
theorem sLocalFiniteComp_dualSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ) (v : S_f) :
    sLocalFiniteComp (dualSLocalChar c) v = dualNonarchChar (sLocalFiniteComp c v) := by
  rw [dualSLocalChar, sLocalFiniteComp_mul, sLocalFiniteComp_sLocalNormCpow, sLocalFiniteComp_inv,
    dualNonarchChar_def]

@[simp]
theorem sLocalRealComp_conjSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (conjSLocalChar c) w = conjRealChar (sLocalRealComp c w) :=
  ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    rw [sLocalRealComp_apply, coe_conjSLocalChar_apply, coe_conjRealChar_apply,
      sLocalRealComp_apply, Complex.star_def]

@[simp]
theorem sLocalComplexComp_conjSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (conjSLocalChar c) w = conjComplexChar (sLocalComplexComp c w) :=
  ContinuousMonoidHom.ext fun z ↦ Units.ext <| by
    rw [sLocalComplexComp_apply, coe_conjSLocalChar_apply, coe_conjComplexChar_apply,
      sLocalComplexComp_apply, Complex.star_def]

@[simp]
theorem sLocalFiniteComp_conjSLocalChar (c : SLocalIdeles F S_f →ₜ* ℂˣ) (v : S_f) :
    sLocalFiniteComp (conjSLocalChar c) v = conjNonarchChar (sLocalFiniteComp c v) :=
  ContinuousMonoidHom.ext fun u ↦ Units.ext <| by
    rw [sLocalFiniteComp_apply, coe_conjSLocalChar_apply, coe_conjNonarchChar_apply,
      sLocalFiniteComp_apply]

@[simp]
theorem sLocalRealComp_twistSLocalChar (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    sLocalRealComp (twistSLocalChar χ s) w = twistRealChar (sLocalRealComp χ w) s := by
  rw [twistSLocalChar, sLocalRealComp_mul, sLocalRealComp_sLocalNormCpow, twistRealChar_def]

@[simp]
theorem sLocalComplexComp_twistSLocalChar (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    sLocalComplexComp (twistSLocalChar χ s) w = twistComplexChar (sLocalComplexComp χ w) s := by
  rw [twistSLocalChar, sLocalComplexComp_mul, sLocalComplexComp_sLocalNormCpow,
    twistComplexChar_def]

@[simp]
theorem sLocalFiniteComp_twistSLocalChar (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) (v : S_f) :
    sLocalFiniteComp (twistSLocalChar χ s) v = twistNonarchChar (sLocalFiniteComp χ v) s := by
  rw [twistSLocalChar, sLocalFiniteComp_mul, sLocalFiniteComp_sLocalNormCpow,
    twistNonarchChar_def]

/-- Duality commutes with twisting:
`dualSLocalChar (twistSLocalChar χ s) = twistSLocalChar χ⁻¹ (1 - s)`. -/
@[simp]
theorem dualSLocalChar_twistSLocalChar (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) :
    dualSLocalChar (twistSLocalChar χ s) = twistSLocalChar χ⁻¹ (1 - s) :=
  sLocalChar_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Predicate stating that `χ : SLocalIdeles F S_f →ₜ* ℂˣ` is unitary
($\chi \in \widehat{J_{F,S}}$), taking values in $\mathrm{U}(1) \subset \mathbb{C}^\times$. -/
def IsUnitarySLocalChar (χ : SLocalIdeles F S_f →ₜ* ℂˣ) : Prop :=
  ∀ x : SLocalIdeles F S_f, ‖(χ x : ℂ)‖ = 1

theorem isUnitarySLocalChar_def (χ : SLocalIdeles F S_f →ₜ* ℂˣ) :
    IsUnitarySLocalChar χ = (∀ x : SLocalIdeles F S_f, ‖(χ x : ℂ)‖ = 1) := by rfl

@[simp, grind =]
theorem isUnitarySLocalChar_iff {χ : SLocalIdeles F S_f →ₜ* ℂˣ} :
    IsUnitarySLocalChar χ ↔ ∀ x : SLocalIdeles F S_f, ‖(χ x : ℂ)‖ = 1 := by exact Iff.rfl

/-- The trivial character `1` on `SLocalIdeles F S_f` is unitary. -/
theorem isUnitarySLocalChar_one : IsUnitarySLocalChar (1 : SLocalIdeles F S_f →ₜ* ℂˣ) :=
  fun _ ↦ by simp

/-- Unitary $S$-local characters are closed under inversion. -/
theorem IsUnitarySLocalChar.inv {χ : SLocalIdeles F S_f →ₜ* ℂˣ} (hχ : IsUnitarySLocalChar χ) :
    IsUnitarySLocalChar χ⁻¹ := fun x ↦ by
  have hinv : (χ⁻¹ x : ℂˣ) = (χ x)⁻¹ := rfl
  rw [hinv, Units.val_inv_eq_inv_val, norm_inv, hχ x, inv_one]

/-- Unitary $S$-local characters are closed under pointwise multiplication. -/
theorem IsUnitarySLocalChar.mul {χ₁ χ₂ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (h₁ : IsUnitarySLocalChar χ₁) (h₂ : IsUnitarySLocalChar χ₂) :
    IsUnitarySLocalChar (χ₁ * χ₂) := fun x ↦ by
  change ‖(χ₁ x * χ₂ x : ℂˣ).val‖ = 1
  rw [Units.val_mul, norm_mul, h₁ x, h₂ x, mul_one]

/-- Every real component of a unitary $S$-local character is unitary. -/
theorem IsUnitarySLocalChar.norm_realComp {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (w : {w : InfinitePlace F // w.IsReal}) (x : ℝˣ) :
    ‖(sLocalRealComp χ w x : ℂ)‖ = 1 :=
  hχ (inlReal w x)

/-- Every complex component of a unitary $S$-local character is unitary. -/
theorem IsUnitarySLocalChar.norm_complexComp {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (w : {w : InfinitePlace F // w.IsComplex}) (z : ℂˣ) :
    ‖(sLocalComplexComp χ w z : ℂ)‖ = 1 :=
  hχ (inlComplex w z)

/-- Every finite component at `v ∈ S_f` of a unitary $S$-local character is unitary. -/
theorem IsUnitarySLocalChar.norm_finiteComp {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (v : S_f) (u : (v.1.adicCompletion F)ˣ) :
    ‖(sLocalFiniteComp χ v u : ℂ)‖ = 1 :=
  hχ (inrFinite v u)

/-- Characterization of unitary $S$-local characters via unitarity of all local components. -/
theorem isUnitarySLocalChar_iff_components {χ : SLocalIdeles F S_f →ₜ* ℂˣ} :
    IsUnitarySLocalChar χ ↔
      (∀ w x, ‖(sLocalRealComp χ w x : ℂ)‖ = 1) ∧
        (∀ w z, ‖(sLocalComplexComp χ w z : ℂ)‖ = 1) ∧
        (∀ v u, ‖(sLocalFiniteComp χ v u : ℂ)‖ = 1) :=
  ⟨fun h ↦ ⟨h.norm_realComp, h.norm_complexComp, h.norm_finiteComp⟩,
   fun ⟨hr, hc, hf⟩ x ↦ by
     rw [sLocalChar_apply_eq_prod χ x]
     simp only [finprod_eq_prod_of_fintype, Units.val_mul, Units.coe_prod, norm_mul, norm_prod]
     rw [Finset.prod_eq_one (fun w _ ↦ hr w _), Finset.prod_eq_one (fun w _ ↦ hc w _),
       Finset.prod_eq_one (fun v _ ↦ hf v _), mul_one, mul_one]⟩

/-- Conjugation commutes with twisting on unitary $S$-local characters:
`conjSLocalChar (twistSLocalChar χ s) = twistSLocalChar χ⁻¹ (star s)`. -/
theorem conjSLocalChar_twistSLocalChar {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) :
    conjSLocalChar (twistSLocalChar χ s) = twistSLocalChar χ⁻¹ (star s) :=
  sLocalChar_ext
    (fun w ↦ by simp [conjRealChar_twistRealChar (hχ.norm_realComp w)])
    (fun w ↦ by simp [conjComplexChar_twistComplexChar (hχ.norm_complexComp w)])
    (fun v ↦ by simp [conjNonarchChar_twistNonarchChar (hχ.norm_finiteComp v)])

end SLocalQuasiCharacters

end NumberField.IdelicZeta
