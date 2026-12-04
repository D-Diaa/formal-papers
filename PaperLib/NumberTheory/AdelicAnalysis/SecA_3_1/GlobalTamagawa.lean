module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalTamagawa
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.RestrictedHaar
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Global and $S$-Local Additive Tamagawa Measures on a Number Field

This module establishes the second-countable and Polish topology of the adele ring $\mathbb{A}_F$
and $S$-local adele rings $\mathbb{A}_{F,S}$ of a number field $F$, constructs exact pointwise
fundamental domains for $F \subset \mathbb{A}_F$ and $\mathcal{O}_{F,S} \subset \mathbb{A}_{F,S}$
together with the open-stage quotient isomorphism, defines the covolume-$1$ global and $S$-local
additive Tamagawa measures, and proves the idele scaling law for arbitrary adelic Haar measures.

## Main declarations

* Global and $S$-local topology: `secondCountableTopology_finiteAdeleRing`,
  `secondCountableTopology_infiniteAdeleRing`, `secondCountableTopology_adeleRing`,
  `polishSpace_adeleRing`, `secondCountableTopology_quotient_principalSubgroup`, `sAdeleRing`,
  `sAdeleRingAlgebraMap`, `sIntegerSubgroup`, `mem_sIntegerSubgroup_iff`,
  `countable_sIntegerSubgroup`, `discreteTopology_sIntegerSubgroup`, `isClosed_sIntegerSubgroup`,
  `t3Space_quotient_sIntegerSubgroup`, `compactSpace_quotient_sIntegerSubgroup`.
* Exact fundamental domains and stage quotients: `adeleFundamentalDomain`,
  `adeleFundamentalDomain_def`, `measurableSet_adeleFundamentalDomain`,
  `existsUnique_sub_algebraMap_mem_adeleFundamentalDomain`,
  `isAddFundamentalDomain_adeleFundamentalDomain`, `sAdeleFundamentalDomain`,
  `sAdeleFundamentalDomain_def`, `measurableSet_sAdeleFundamentalDomain`,
  `existsUnique_sub_mem_sAdeleFundamentalDomain`, `isAddFundamentalDomain_sAdeleFundamentalDomain`,
  `adeleStageSubgroup`, `mem_adeleStageSubgroup_iff`, `isOpen_adeleStageSubgroup`,
  `mem_addSubgroupOf_principalSubgroup_adeleStageSubgroup_iff`, `adeleStageQuotientEquiv`.
* Global and $S$-local additive Tamagawa measures: `finiteTamagawaMeasure`,
  `isAddHaarMeasure_finiteTamagawaMeasure`, `finiteTamagawaMeasure_integralAdeles`,
  `finiteTamagawaMeasure_box`, `additiveTamagawaMeasure`, `additiveTamagawaMeasure_def`,
  `isAddHaarMeasure_additiveTamagawaMeasure`,
  `additiveTamagawaMeasure_adeleFundamentalDomain`, `additiveTamagawaMeasure_quotient_univ`,
  `exists_addQuotientMeasure_additiveTamagawaMeasure`, `existsUnique_additiveTamagawaMeasure`,
  `eq_additiveTamagawaMeasure_of_quotient_univ_eq_one`, `sLocalProductTamagawaMeasure`,
  `sLocalProductTamagawaMeasure_def`, `isAddHaarMeasure_sLocalProductTamagawaMeasure`,
  `sLocalProductTamagawaMeasure_fundamentalDomain`, `sAdditiveTamagawaMeasure`,
  `sAdditiveTamagawaMeasure_def`, `isAddHaarMeasure_sAdditiveTamagawaMeasure`,
  `sAdditiveTamagawaMeasure_fundamentalDomain`,
  `existsUnique_sAdditiveTamagawaMeasure`, `eq_sAdditiveTamagawaMeasure_of_quotient_univ_eq_one`,
  `sAdditiveTamagawaMeasure_eq_sLocalProductTamagawaMeasure_iff`,
  `sAdditiveTamagawaMeasure_eq_sLocalProduct_of_contains_ramified`,
  `sAdditiveTamagawaMeasure_rat_eq_sLocalProduct`,
  `sAdditiveTamagawaMeasure_ne_sLocalProduct_empty_of_one_lt_natAbs_discr`.
* Idele scaling: `distribHaarChar_adeleRing_eq_ideleNorm`, `addHaar_idele_smul`,
  `sAddHaar_unit_smul`.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*.
* A. Weil, *Basic Number Theory*.
-/

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure MeasureTheory.RestrictedHaar
  NumberField Set TauCeti TauCeti.GlobalNumberFields TopologicalSpace Topology
open scoped ENNReal NNReal NumberField NumberField.AdeleRing NumberField.AdelicTamagawa
  Pointwise RestrictedProduct

namespace NumberField.AdelicTamagawa

/-! ### Auxiliary Countability, Compactness, and Restricted-Product Helpers -/

section Helpers

private lemma countable_numberField (F : Type*) [Field F] [NumberField F] : Countable F :=
  Countable.of_moduleFinite (R := ℚ)

private lemma countable_principalSubgroup (F : Type*) [Field F] [NumberField F] :
    Countable (AdeleRing.principalSubgroup (𝓞 F) F) := by
  have _ : Countable F := countable_numberField F
  exact Function.Surjective.countable (f := fun x : F ↦
    (⟨algebraMap F 𝔸[F] x, x, rfl⟩ : AdeleRing.principalSubgroup (𝓞 F) F))
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

private lemma countable_heightOneSpectrum (F : Type*) [Field F] [NumberField F] :
    Countable (HeightOneSpectrum (𝓞 F)) := by
  have _ : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)
  have _ : Countable (Multiset (𝓞 F)) :=
    Function.Surjective.countable (f := Quot.mk List.Perm) Quot.exists_rep
  have _ : Countable (Finset (𝓞 F)) := Finset.val_injective.countable
  have hsurj : Function.Surjective (fun s : Finset (𝓞 F) ↦ Ideal.span (s : Set (𝓞 F))) :=
    fun I ↦ IsNoetherian.noetherian I
  have _ : Countable (Ideal (𝓞 F)) := hsurj.countable
  exact Function.Injective.countable (f := HeightOneSpectrum.asIdeal) fun _ _ h ↦
    HeightOneSpectrum.ext h

private lemma secondCountableTopology_infiniteCompletion {F : Type*} [Field F]
    (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).isClosedEmbedding.secondCountableTopology

private lemma isOpen_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    IsOpen ((v.adicCompletionIntegers F).toAddSubgroup : Set (v.adicCompletion F)) :=
  Valued.isOpen_valuationSubring (v.adicCompletion F)

private lemma isCompact_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact ((v.adicCompletionIntegers F).toAddSubgroup : Set (v.adicCompletion F)) :=
  isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (v.adicCompletionIntegers F)))

private lemma valued_algebraMap_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

private noncomputable def finiteAdeleEquivRestricted (F : Type*) [Field F] [NumberField F] :
    FiniteAdeleRing (𝓞 F) F ≃ₜ+
      TauCeti.RestrictedProductAddGroup
        (fun v : HeightOneSpectrum (𝓞 F) ↦ (v.adicCompletionIntegers F).toAddSubgroup) where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := RestrictedProduct.mapAlong_continuous _ _ id tendsto_id (fun _ ↦ id)
    (Eventually.of_forall fun _ _ h ↦ h) (fun _ ↦ continuous_id)
  continuous_invFun := RestrictedProduct.mapAlong_continuous _ _ id tendsto_id (fun _ ↦ id)
    (Eventually.of_forall fun _ _ h ↦ h) (fun _ ↦ continuous_id)

private lemma existsUnique_sub_algebraMap_integer_mem_infiniteFundamentalDomain
    {F : Type*} [Field F] [NumberField F] (z : InfiniteAdeleRing F) :
    ∃! y : 𝓞 F,
      z - algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F y) ∈
        infiniteFundamentalDomain F := by
  classical
  let b := mixedEmbedding.latticeBasis F
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have hlat (y : 𝓞 F) :
      -mixedEmbedding F (algebraMap (𝓞 F) F y) ∈ Submodule.span ℤ (Set.range b) := by
    change -mixedEmbedding F (algebraMap (𝓞 F) F y) ∈
      Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis F))
    rw [mixedEmbedding.span_latticeBasis F]
    exact neg_mem ⟨y, rfl⟩
  have hmem (y : 𝓞 F) :
      z - algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F y) ∈
          infiniteFundamentalDomain F ↔
        (⟨-mixedEmbedding F (algebraMap (𝓞 F) F y), hlat y⟩ :
          Submodule.span ℤ (Set.range b)) +ᵥ e z ∈ ZSpan.fundamentalDomain b := by
    rw [mem_infiniteFundamentalDomain_iff, InfiniteAdeleRing.homeomorphMixedSpace_apply, map_sub]
    change e z - e (algebraMap F F∞ (algebraMap (𝓞 F) F y)) ∈ ZSpan.fundamentalDomain b ↔
      -mixedEmbedding F (algebraMap (𝓞 F) F y) + e z ∈ ZSpan.fundamentalDomain b
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, neg_add_eq_sub]
  obtain ⟨v, hv, hv_uniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (e z)
  have hneg : (-v.1) ∈ mixedEmbedding.integerLattice F := by
    rw [← mixedEmbedding.span_latticeBasis F]; exact neg_mem v.2
  obtain ⟨y, hy⟩ := hneg
  have hy' : mixedEmbedding F (algebraMap (𝓞 F) F y) = -v.1 := hy
  refine ⟨y, (hmem y).mpr (by convert hv using 1; congr 1; apply Subtype.ext; simp [hy']),
    fun y' hy'm ↦ ?_⟩
  have hsub := hv_uniq ⟨-mixedEmbedding F (algebraMap (𝓞 F) F y'), hlat y'⟩ ((hmem y').mp hy'm)
  have heq : mixedEmbedding F (algebraMap (𝓞 F) F y') =
      mixedEmbedding F (algebraMap (𝓞 F) F y) := by
    have := congrArg (fun u : Submodule.span ℤ (Set.range b) ↦ -(u : mixedEmbedding.mixedSpace F))
      hsub
    simpa [hy'] using this
  exact (IsFractionRing.injective (𝓞 F) F) (NumberField.mixedEmbedding_injective F heq)

private lemma isAddFundamentalDomain_op_of_existsUnique_sub {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [MeasurableSpace G] {Γ : AddSubgroup G} {𝓕 : Set G} {μ : Measure G}
    (h𝓕 : MeasurableSet 𝓕) (f : H →+ G) (hf_mem : ∀ x, f x ∈ Γ)
    (hf_surj : ∀ y ∈ Γ, ∃ x, f x = y) (huniq : ∀ a : G, ∃! x : H, a - f x ∈ 𝓕) :
    IsAddFundamentalDomain Γ.op 𝓕 μ := by
  refine IsAddFundamentalDomain.mk' h𝓕.nullMeasurableSet fun a ↦ ?_
  obtain ⟨x, hx, hx_uniq⟩ := huniq a
  refine ⟨⟨AddOpposite.op (f (-x)), hf_mem (-x)⟩, ?_, fun ⟨g, hg⟩ hga ↦ ?_⟩
  · change a + f (-x) ∈ 𝓕
    rwa [map_neg, ← sub_eq_add_neg]
  · obtain ⟨y, hy⟩ := hf_surj g.unop hg
    have hya : a - f (-y) ∈ 𝓕 := by rw [map_neg, sub_neg_eq_add, hy]; exact hga
    have hyx : -y = x := hx_uniq (-y) hya
    refine Subtype.ext (AddOpposite.unop_injective ?_)
    rw [AddOpposite.unop_op, ← hy, ← hyx, neg_neg]

end Helpers

/-! ### Topology of Global and $S$-Local Adeles -/

@[expose] public section

section GlobalAndSLocalTopology

variable (F : Type*) [Field F] [NumberField F]

/-- The finite adele ring of a number field is second-countable. -/
@[scoped instance] theorem secondCountableTopology_finiteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) := by
  have _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have _ := secondCountableTopology_restrictedProductAddGroup
    (fun v : HeightOneSpectrum (𝓞 F) ↦ (v.adicCompletionIntegers F).toAddSubgroup)
    Set.finite_empty (fun v _ ↦ Valued.isOpen_valuationSubring (v.adicCompletion F))
  exact (finiteAdeleEquivRestricted F).toHomeomorph.isInducing.secondCountableTopology

/-- The infinite adele ring of a number field is second-countable. -/
@[scoped instance] theorem secondCountableTopology_infiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology

/-- The adele ring of a number field is second-countable. -/
@[scoped instance] theorem secondCountableTopology_adeleRing :
    SecondCountableTopology 𝔸[F] :=
  inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)

/-- The adele ring of a number field is a Polish space. -/
@[scoped instance] theorem polishSpace_adeleRing : PolishSpace 𝔸[F] :=
  polishSpace_of_locallyCompact_secondCountable

/-- The additive adele class group $\mathbb{A}_F / F$ is second-countable. -/
@[scoped instance] theorem secondCountableTopology_quotient_principalSubgroup :
    SecondCountableTopology (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  inferInstance

/-- The $S$-local adele ring $\mathbb{A}_{F,S} = F_\infty \times \prod_{v \in S} F_v$ for a
finite set $S$ of finite places of $F$. -/
abbrev sAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  InfiniteAdeleRing F × (∀ v : S, v.1.adicCompletion F)

/-- The diagonal ring homomorphism $F \to \mathbb{A}_{F,S}$. -/
noncomputable def sAdeleRingAlgebraMap
    (S : Finset (HeightOneSpectrum (𝓞 F))) : F →+* sAdeleRing F S :=
  RingHom.prod (algebraMap F (InfiniteAdeleRing F))
    (RingHom.pi fun v : S ↦ algebraMap F (v.1.adicCompletion F))

@[simp] theorem sAdeleRingAlgebraMap_fst
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) :
    (sAdeleRingAlgebraMap F S x).1 = algebraMap F (InfiniteAdeleRing F) x := rfl

@[simp] theorem sAdeleRingAlgebraMap_snd
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) (v : S) :
    (sAdeleRingAlgebraMap F S x).2 v = algebraMap F (v.1.adicCompletion F) x := rfl

/-- The diagonal image of the ring of $S$-integers $\mathcal{O}_{F,S}$ as an additive subgroup of
$\mathbb{A}_{F,S}$. -/
noncomputable def sIntegerSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    AddSubgroup (sAdeleRing F S) :=
  ((S : Set (HeightOneSpectrum (𝓞 F))).integer F).toSubring.toAddSubgroup.map
    (sAdeleRingAlgebraMap F S).toAddMonoidHom

@[simp] theorem mem_sIntegerSubgroup_iff
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a : sAdeleRing F S) :
    a ∈ sIntegerSubgroup F S ↔
      ∃ x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F, sAdeleRingAlgebraMap F S x = a :=
  Iff.rfl

/-- The subgroup of $S$-integers in $\mathbb{A}_{F,S}$ is countable. -/
@[instance] theorem countable_sIntegerSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Countable (sIntegerSubgroup F S) := by
  have _ : Countable F := countable_numberField F
  refine Function.Surjective.countable
    (f := fun x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F ↦
      (⟨sAdeleRingAlgebraMap F S x, ⟨x, x.2, rfl⟩⟩ : sIntegerSubgroup F S)) ?_
  rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- The diagonal image of $\mathcal{O}_{F,S}$ is a discrete subgroup of $\mathbb{A}_{F,S}$. -/
@[instance] theorem discreteTopology_sIntegerSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    DiscreteTopology (sIntegerSubgroup F S) := by
  let U : Set (sAdeleRing F S) :=
    (⋂ w : InfinitePlace F, {a | ‖a.1 w‖ < 1}) ∩
      (Set.univ ×ˢ Set.univ.pi
        (fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))))
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite fun w ↦ isOpen_lt
      (continuous_norm.comp ((continuous_apply w).comp continuous_fst)) continuous_const).inter
      (isOpen_univ.prod (isOpen_set_pi Set.finite_univ fun v _ ↦
        Valued.isOpen_valuationSubring (v.1.adicCompletion F)))
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert hU.preimage continuous_subtype_val
  ext ⟨_, x, hxS, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_univ_pi, true_and, U]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : x = 0 := (algebraMap F (InfiniteAdeleRing F)).injective <| by
      simpa using congrArg (fun p : sIntegerSubgroup F S ↦ p.1.1) h
    subst hx0
    exact ⟨fun w ↦ by change ‖algebraMap F w.Completion 0‖ < 1; simp,
      fun v ↦ by change algebraMap F (v.1.adicCompletion F) 0 ∈ _; simp [map_zero]⟩
  · have hfin : (algebraMap F 𝔸[F] x).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
      refine FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_
      by_cases hv : v ∈ S
      · exact h.2 ⟨v, hv⟩
      · rw [AdeleRing.algebraMap_snd_apply, HeightOneSpectrum.mem_adicCompletionIntegers,
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact hxS v hv
    have hx0 : x = 0 := eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles h.1 hfin
    subst hx0; exact Subtype.ext (map_zero _)

/-- The diagonal image of $\mathcal{O}_{F,S}$ is closed in $\mathbb{A}_{F,S}$. -/
theorem isClosed_sIntegerSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (sIntegerSubgroup F S : Set (sAdeleRing F S)) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- The quotient $\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ is regular Hausdorff ($T_3$). -/
@[instance] theorem t3Space_quotient_sIntegerSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    T3Space (sAdeleRing F S ⧸ sIntegerSubgroup F S) :=
  have _ := isClosed_sIntegerSubgroup F S
  inferInstance

end GlobalAndSLocalTopology

/-! ### Exact Pointwise Fundamental Domains and Open-Stage Quotient Isomorphism -/

section MeasurableInstances

/-- The product σ-algebra on $F_\infty$ coincides with its Borel σ-algebra. -/
@[scoped instance] theorem borelSpace_infiniteAdeleRing (F : Type*) [Field F] [NumberField F]
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion] :
    BorelSpace (InfiniteAdeleRing F) :=
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  Pi.borelSpace

/-- The product measurable space on the adele ring $\mathbb{A}_F$. -/
scoped instance instMeasurableSpaceAdeleRing (F : Type*) [Field F] [NumberField F]
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] :
    MeasurableSpace 𝔸[F] := Prod.instMeasurableSpace

/-- The product σ-algebra on $\mathbb{A}_F$ coincides with its Borel σ-algebra. -/
@[scoped instance] theorem borelSpace_adeleRing (F : Type*) [Field F] [NumberField F]
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    BorelSpace 𝔸[F] :=
  inferInstanceAs <| BorelSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)

end MeasurableInstances

section FundamentalDomains

variable (F : Type*) [Field F] [NumberField F]

/-- The canonical product fundamental domain for $F$ in $\mathbb{A}_F$, given by the product of
`infiniteFundamentalDomain F` with the integral finite adeles. -/
noncomputable def adeleFundamentalDomain : Set 𝔸[F] :=
  infiniteFundamentalDomain F ×ˢ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F])

/-- Definitional product formula for `adeleFundamentalDomain F`. -/
theorem adeleFundamentalDomain_def :
    adeleFundamentalDomain F =
      infiniteFundamentalDomain F ×ˢ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F]) := rfl

/-- The fundamental domain `adeleFundamentalDomain F` is measurable in $\mathbb{A}_F$. -/
theorem measurableSet_adeleFundamentalDomain
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    MeasurableSet (adeleFundamentalDomain F) :=
  (measurableSet_infiniteFundamentalDomain F).prod
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).measurableSet

/-- Every global adele can be translated by a unique principal adele $x \in F$ into
`adeleFundamentalDomain F`. -/
theorem existsUnique_sub_algebraMap_mem_adeleFundamentalDomain
    (a : 𝔸[F]) : ∃! x : F, a - algebraMap F 𝔸[F] x ∈ adeleFundamentalDomain F := by
  let a' : F∞ × 𝔸ᶠ[F] := a
  obtain ⟨x₀, hx₀⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a'.2
  have hx₀' : a'.2 - algebraMap F 𝔸ᶠ[F] x₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F :=
    FiniteAdeleRing.mem_integralAdeles.mpr hx₀
  obtain ⟨y, hy, -⟩ :=
    existsUnique_sub_algebraMap_integer_mem_infiniteFundamentalDomain (a'.1 - algebraMap F F∞ x₀)
  refine ⟨x₀ + algebraMap (𝓞 F) F y, ⟨?_, ?_⟩, fun x' hx' ↦ ?_⟩
  · change a'.1 - algebraMap F F∞ (x₀ + algebraMap (𝓞 F) F y) ∈ infiniteFundamentalDomain F
    simpa [map_add, sub_sub] using hy
  · exact FiniteAdeleRing.sub_algebraMap_add_algebraMap_mem_integralAdeles hx₀' y
  · have h1' : a'.1 - algebraMap F F∞ x' ∈ infiniteFundamentalDomain F := hx'.1
    have h2' : a'.2 - algebraMap F 𝔸ᶠ[F] x' ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := hx'.2
    have hdiff : algebraMap F 𝔸ᶠ[F] (x' - (x₀ + algebraMap (𝓞 F) F y)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 F) F := by
      have hsub := sub_mem
        (FiniteAdeleRing.sub_algebraMap_add_algebraMap_mem_integralAdeles hx₀' y) h2'
      simpa [map_sub, sub_sub_sub_cancel_left] using hsub
    obtain ⟨z, hz⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 F) _).mp hdiff
    have hx'eq : x' = x₀ + algebraMap (𝓞 F) F (y + z) := by rw [map_add, ← add_assoc, hz]; abel
    have hyz : (a'.1 - algebraMap F F∞ x₀) - algebraMap F F∞ (algebraMap (𝓞 F) F (y + z)) ∈
        infiniteFundamentalDomain F := by simpa [hx'eq, map_add, sub_sub] using h1'
    have hy_eq : y + z = y :=
      (existsUnique_sub_algebraMap_integer_mem_infiniteFundamentalDomain
        (a'.1 - algebraMap F F∞ x₀)).unique hyz hy
    have hz0 : z = 0 := add_left_cancel (hy_eq.trans (add_zero y).symm)
    simp [hx'eq, hz0]

/-- `adeleFundamentalDomain F` is an exact additive fundamental domain for the diagonal copy of $F$
in $\mathbb{A}_F$ with respect to any measure on $\mathbb{A}_F$. -/
theorem isAddFundamentalDomain_adeleFundamentalDomain
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    (μ : Measure 𝔸[F]) :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op
      (adeleFundamentalDomain F) μ :=
  isAddFundamentalDomain_op_of_existsUnique_sub (measurableSet_adeleFundamentalDomain F)
    (algebraMap F 𝔸[F]).toAddMonoidHom (fun x ↦ ⟨x, rfl⟩) (fun _ ⟨x, hx⟩ ↦ ⟨x, hx⟩)
    (existsUnique_sub_algebraMap_mem_adeleFundamentalDomain F)

/-- The canonical product fundamental domain for $\mathcal{O}_{F,S}$ in $\mathbb{A}_{F,S}$. -/
noncomputable def sAdeleFundamentalDomain (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Set (sAdeleRing F S) :=
  infiniteFundamentalDomain F ×ˢ
    Set.univ.pi (fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))

/-- Definitional product formula for `sAdeleFundamentalDomain F S`. -/
theorem sAdeleFundamentalDomain_def (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sAdeleFundamentalDomain F S =
      infiniteFundamentalDomain F ×ˢ
        Set.univ.pi (fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) := rfl

/-- The fundamental domain `sAdeleFundamentalDomain F S` is measurable in $\mathbb{A}_{F,S}$. -/
theorem measurableSet_sAdeleFundamentalDomain (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    MeasurableSet (sAdeleFundamentalDomain F S) :=
  (measurableSet_infiniteFundamentalDomain F).prod
    (MeasurableSet.univ_pi fun v ↦
      (Valued.isOpen_valuationSubring (v.1.adicCompletion F)).measurableSet)

/-- Every $S$-local adele can be translated by a unique $S$-integer $x \in \mathcal{O}_{F,S}$ into
`sAdeleFundamentalDomain F S`. -/
theorem existsUnique_sub_mem_sAdeleFundamentalDomain
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a : sAdeleRing F S) :
    ∃! x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F,
      a - sAdeleRingAlgebraMap F S x ∈ sAdeleFundamentalDomain F S := by
  classical
  let aFin : 𝔸ᶠ[F] :=
    ⟨fun v ↦ if hv : v ∈ S then a.2 ⟨v, hv⟩ else 0,
      Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun v hv ↦ by
        by_contra hnot
        have hnot' : v ∉ S := hnot
        exact hv (by simp [hnot']))⟩
  have haFin (v : HeightOneSpectrum (𝓞 F)) :
      aFin v = if hv : v ∈ S then a.2 ⟨v, hv⟩ else 0 := rfl
  let aFull : 𝔸[F] := (a.1, aFin)
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_sub_algebraMap_mem_adeleFundamentalDomain F aFull
  have hxS : x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F := by
    intro v hv
    have hv' : aFin v - algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F :=
      FiniteAdeleRing.mem_integralAdeles.mp hx.2 v
    have h0 : aFin v = 0 := (haFin v).trans (dite_eq_right_iff.mpr fun h ↦ absurd h hv)
    rw [h0, zero_sub, neg_mem_iff, HeightOneSpectrum.mem_adicCompletionIntegers,
      valued_algebraMap_adicCompletion] at hv'
    exact hv'
  refine ⟨⟨x, hxS⟩, ⟨hx.1, fun v _ ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hv' : aFin v.1 - algebraMap F (v.1.adicCompletion F) x ∈ v.1.adicCompletionIntegers F :=
      FiniteAdeleRing.mem_integralAdeles.mp hx.2 v.1
    rw [haFin v.1] at hv'
    simp only [v.2, ↓reduceDIte] at hv'
    exact hv'
  · apply Subtype.ext
    refine hx_uniq y.1 ⟨hy.1, FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩
    change aFin v - algebraMap F (v.adicCompletion F) y.1 ∈ v.adicCompletionIntegers F
    rw [haFin v]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceDIte]
      exact hy.2 ⟨v, hv⟩ trivial
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hv, zero_sub, neg_mem_iff,
        HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_adicCompletion]
      exact y.2 v hv

/-- `sAdeleFundamentalDomain F S` is an exact additive fundamental domain for $\mathcal{O}_{F,S}$
in $\mathbb{A}_{F,S}$ with respect to any measure on $\mathbb{A}_{F,S}$. -/
theorem isAddFundamentalDomain_sAdeleFundamentalDomain (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    (μ : Measure (sAdeleRing F S)) :
    IsAddFundamentalDomain (sIntegerSubgroup F S).op (sAdeleFundamentalDomain F S) μ :=
  isAddFundamentalDomain_op_of_existsUnique_sub (measurableSet_sAdeleFundamentalDomain F S)
    ((sAdeleRingAlgebraMap F S).toAddMonoidHom.comp
      ((S : Set (HeightOneSpectrum (𝓞 F))).integer F).toSubring.toAddSubgroup.subtype)
    (fun x ↦ ⟨x.1, x.2, rfl⟩) (fun _ ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩)
    (existsUnique_sub_mem_sAdeleFundamentalDomain F S)

/-- The quotient $\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ is compact. -/
@[instance] theorem compactSpace_quotient_sIntegerSubgroup
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    CompactSpace (sAdeleRing F S ⧸ sIntegerSubgroup F S) := by
  classical
  let b := mixedEmbedding.latticeBasis F
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let D : Set (sAdeleRing F S) :=
    (e.symm '' parallelepiped b) ×ˢ
      Set.univ.pi (fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))
  have hD : IsCompact D :=
    (b.parallelepiped.isCompact.image
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F)).prod
      (isCompact_univ_pi fun v ↦ isCompact_adicCompletionIntegers v.1)
  have himage :
      (QuotientAddGroup.mk : sAdeleRing F S → sAdeleRing F S ⧸ sIntegerSubgroup F S) '' D =
        Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨x, hx, -⟩ := existsUnique_sub_mem_sAdeleFundamentalDomain F S a
    refine ⟨a - sAdeleRingAlgebraMap F S x, ⟨?_, hx.2⟩, ?_⟩
    · refine ⟨e (a.1 - algebraMap F F∞ x), ?_, e.symm_apply_apply _⟩
      exact ZSpan.fundamentalDomain_subset_parallelepiped b (by
        have hinf : InfiniteAdeleRing.homeomorphMixedSpace F (a.1 - algebraMap F F∞ x) ∈
            ZSpan.fundamentalDomain b := hx.1
        simpa [e] using hinf)
    · rw [QuotientAddGroup.mk_sub,
        (QuotientAddGroup.eq_zero_iff (sAdeleRingAlgebraMap F S x.1)).mpr
          ((mem_sIntegerSubgroup_iff F S _).mpr ⟨x.1, x.2, rfl⟩), sub_zero]
  exact ⟨himage ▸ hD.image continuous_quot_mk⟩

/-- The open stage subgroup $U_S \subseteq \mathbb{A}_F$ of adeles that are integral at all finite
places outside $S$. -/
def adeleStageSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) : AddSubgroup 𝔸[F] where
  carrier := {a | ∀ v ∉ S, a.2 v ∈ v.adicCompletionIntegers F}
  zero_mem' _ _ := zero_mem _
  add_mem' ha hb v hv := add_mem (ha v hv) (hb v hv)
  neg_mem' ha v hv := neg_mem (ha v hv)

@[simp] theorem mem_adeleStageSubgroup_iff
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a : 𝔸[F]) :
    a ∈ adeleStageSubgroup F S ↔ ∀ v ∉ S, a.2 v ∈ v.adicCompletionIntegers F := Iff.rfl

/-- The stage subgroup `adeleStageSubgroup F S` is open in $\mathbb{A}_F$. -/
theorem isOpen_adeleStageSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsOpen (adeleStageSubgroup F S : Set 𝔸[F]) := by
  have h : (adeleStageSubgroup F S : Set 𝔸[F]) =
      Prod.snd ⁻¹' (FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) :
        Set 𝔸ᶠ[F]) := by ext a; simp [FiniteAdeleRing.mem_sIntegralAdeles]
  rw [h]
  exact (FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 F) F _).preimage continuous_snd

/-- Elements of the principal subgroup lying in `adeleStageSubgroup F S` are precisely the diagonal
images of $S$-integers. -/
theorem mem_addSubgroupOf_principalSubgroup_adeleStageSubgroup_iff
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a : adeleStageSubgroup F S) :
    a ∈ (AdeleRing.principalSubgroup (𝓞 F) F).addSubgroupOf (adeleStageSubgroup F S) ↔
      ∃ x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F, algebraMap F 𝔸[F] x = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_, hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [← FiniteAdeleRing.algebraMap_mem_sIntegralAdeles_iff (R := 𝓞 F)]
  exact FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v hv ↦ by
    have hx2 : algebraMap F 𝔸ᶠ[F] x = (a : 𝔸[F]).2 := congrArg Prod.snd hx
    rw [hx2]; exact a.2 v hv

end FundamentalDomains

end

/-! ### Open-Stage Quotient Isomorphism and Global / $S$-Local Tamagawa Measures -/

public section

section StageQuotient

variable (F : Type*) [Field F] [NumberField F]

private lemma bijective_adeleStageQuotientMap (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Bijective
      (QuotientAddGroup.map
        ((AdeleRing.principalSubgroup (𝓞 F) F).addSubgroupOf (adeleStageSubgroup F S))
        (AdeleRing.principalSubgroup (𝓞 F) F) (adeleStageSubgroup F S).subtype le_rfl) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (QuotientAddGroup.eq_zero_iff u).mpr ((QuotientAddGroup.eq_zero_iff (u : 𝔸[F])).mp hq)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx, -⟩ := existsUnique_sub_algebraMap_mem_adeleFundamentalDomain F a
    have hu : a - algebraMap F 𝔸[F] x ∈ adeleStageSubgroup F S :=
      fun v _ ↦ FiniteAdeleRing.mem_integralAdeles.mp hx.2 v
    refine ⟨QuotientAddGroup.mk ⟨a - algebraMap F 𝔸[F] x, hu⟩, ?_⟩
    change (QuotientAddGroup.mk (a - algebraMap F 𝔸[F] x) :
      𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq]; exact ⟨x, by simp⟩

/-- Canonical topological additive group isomorphism
$U_S / (F \cap U_S) \simeq \mathbb{A}_F / F$ for every finite set $S$ of finite places. -/
noncomputable def adeleStageQuotientEquiv (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (adeleStageSubgroup F S ⧸
      (AdeleRing.principalSubgroup (𝓞 F) F).addSubgroupOf (adeleStageSubgroup F S)) ≃ₜ+
    (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) where
  toAddEquiv := AddEquiv.ofBijective _ (bijective_adeleStageQuotientMap F S)
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (continuous_quot_mk.comp continuous_subtype_val)
  continuous_invFun := by
    let e := AddEquiv.ofBijective _ (bijective_adeleStageQuotientMap F S)
    refine continuous_def.mpr fun V hV ↦ ?_
    change IsOpen (e.toEquiv.symm ⁻¹' V)
    rw [← Equiv.image_eq_preimage_symm]
    have hpre : IsOpen ((QuotientAddGroup.mk : adeleStageSubgroup F S → _) ⁻¹' V) :=
      hV.preimage continuous_quot_mk
    have himg : e.toEquiv '' V = (QuotientAddGroup.mk : 𝔸[F] → _) ''
        ((adeleStageSubgroup F S).subtype ''
          ((QuotientAddGroup.mk : adeleStageSubgroup F S → _) ⁻¹' V)) := by
      ext q; constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective v
        exact ⟨u, ⟨u, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨QuotientAddGroup.mk u, hu, rfl⟩
    rw [himg]
    exact QuotientAddGroup.isOpenMap_coe _
      ((isOpen_adeleStageSubgroup F S).isOpenMap_subtype_val _ hpre)

@[simp] theorem adeleStageQuotientEquiv_mk
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a : adeleStageSubgroup F S) :
    adeleStageQuotientEquiv F S (QuotientAddGroup.mk a) = QuotientAddGroup.mk (a : 𝔸[F]) := by
  rfl

end StageQuotient

section FiniteTamagawaMeasure

private noncomputable abbrev finiteIntegersSubgroups (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : AddSubgroup (v.adicCompletion F) :=
  (v.adicCompletionIntegers F).toAddSubgroup

private noncomputable def finiteRestrictedTamagawaMeasure (F : Type*) [Field F] [NumberField F]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F))]
    [BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F))] :
    Measure (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
  let _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  restrictedAddHaar (finiteIntegersSubgroups F) Set.finite_empty
    (fun v _ ↦ isOpen_adicCompletionIntegers v)
    (fun v _ ↦ isCompact_adicCompletionIntegers v)
    (fun v ↦ localFiniteTamagawaMeasure v)
    (eventually_localFiniteTamagawaMeasure_integers_eq_one F)

variable (F : Type*) [Field F] [NumberField F]
  [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
  [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]

private noncomputable def finiteAdeleEquivRestrictedTarget :
    FiniteAdeleRing (𝓞 F) F ≃ₜ+
      TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F) :=
  finiteAdeleEquivRestricted F

/-- The canonical additive Tamagawa measure on the finite adele ring $\mathbb{A}_F^{\mathrm{f}}$,
constructed as the restricted-product Haar measure of `localFiniteTamagawaMeasure`. -/
noncomputable def finiteTamagawaMeasure : Measure (FiniteAdeleRing (𝓞 F) F) :=
  let _ : MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
    borel _
  have _ : BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) := ⟨rfl⟩
  (finiteRestrictedTamagawaMeasure F).comap (finiteAdeleEquivRestrictedTarget F)

/-- `finiteTamagawaMeasure F` is an additive Haar measure on $\mathbb{A}_F^{\mathrm{f}}$. -/
@[instance] theorem isAddHaarMeasure_finiteTamagawaMeasure :
    (finiteTamagawaMeasure F).IsAddHaarMeasure := by
  let _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  let _ : MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
    borel _
  have _ : BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) := ⟨rfl⟩
  have _ := isTopologicalAddGroup_restrictedProductAddGroup (finiteIntegersSubgroups F)
    Set.finite_empty (fun v _ ↦ isOpen_adicCompletionIntegers v)
  have _ := locallyCompactSpace_restrictedProductAddGroup (finiteIntegersSubgroups F)
    Set.finite_empty (fun v _ ↦ isOpen_adicCompletionIntegers v)
    (fun v _ ↦ isCompact_adicCompletionIntegers v)
  have _ := secondCountableTopology_restrictedProductAddGroup (finiteIntegersSubgroups F)
    Set.finite_empty (fun v _ ↦ isOpen_adicCompletionIntegers v)
  have _ : (finiteRestrictedTamagawaMeasure F).IsAddHaarMeasure :=
    isAddHaarMeasure_restrictedAddHaar (finiteIntegersSubgroups F) Set.finite_empty
      (fun v _ ↦ isOpen_adicCompletionIntegers v)
      (fun v _ ↦ isCompact_adicCompletionIntegers v)
      (fun v ↦ localFiniteTamagawaMeasure v)
      (eventually_localFiniteTamagawaMeasure_integers_eq_one F)
  exact Measure.IsAddHaarMeasure.comap (mH := inferInstance) _
    (f := (finiteAdeleEquivRestrictedTarget F).toAddMonoidHom)
    (finiteAdeleEquivRestrictedTarget F).toHomeomorph.isOpenEmbedding

private lemma finiteTamagawaMeasure_apply_image (S : Set 𝔸ᶠ[F]) :
    let _ : MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
      borel _
    have _ : BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) := ⟨rfl⟩
    finiteTamagawaMeasure F S =
      finiteRestrictedTamagawaMeasure F (finiteAdeleEquivRestrictedTarget F '' S) := by
  let _ : MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
    borel _
  have _ : BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) := ⟨rfl⟩
  exact (finiteAdeleEquivRestrictedTarget F).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    |>.comap_apply _ _

/-- The volume of the integral finite adeles under `finiteTamagawaMeasure F` is
$\lvert D_F \rvert^{-1/2}$. -/
theorem finiteTamagawaMeasure_integralAdeles :
    finiteTamagawaMeasure F (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F]) =
      ENNReal.ofReal ((Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹) := by
  let _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  let _ : MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
    borel _
  have _ : BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) := ⟨rfl⟩
  let e := finiteAdeleEquivRestrictedTarget F
  have himg : e '' (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F]) =
      (TauCeti.integralAddSubgroup (finiteIntegersSubgroups F) :
        Set (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F))) := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (TauCeti.mem_integralAddSubgroup _ _).mpr
        (fun v ↦ FiniteAdeleRing.mem_integralAdeles.mp hx v),
      fun hy ↦ ⟨e.symm y, FiniteAdeleRing.mem_integralAdeles.mpr
        (fun v ↦ (TauCeti.mem_integralAddSubgroup _ _).mp hy v), rfl⟩⟩
  rw [finiteTamagawaMeasure_apply_image, himg, finiteRestrictedTamagawaMeasure,
    restrictedAddHaar_integralAddSubgroup (finiteIntegersSubgroups F)
      (fun v ↦ isOpen_adicCompletionIntegers v)
      (fun v ↦ isCompact_adicCompletionIntegers v)
      (fun v ↦ localFiniteTamagawaMeasure v)
      (eventually_localFiniteTamagawaMeasure_integers_eq_one F)]
  exact finprod_localFiniteTamagawaMeasure_integers F

/-- Box volume formula for `finiteTamagawaMeasure F` on any finite stage $J$ of finite places. -/
theorem finiteTamagawaMeasure_box {J : Set (HeightOneSpectrum (𝓞 F))} (hJ : J.Finite)
    [Fintype J] (A : ∀ v : J, Set (v.1.adicCompletion F)) (hA : ∀ v, MeasurableSet (A v)) :
    finiteTamagawaMeasure F
        {x : 𝔸ᶠ[F] | (∀ v : J, x v.1 ∈ A v) ∧ ∀ v ∉ J, x v ∈ v.adicCompletionIntegers F} =
      (∏ v : J, localFiniteTamagawaMeasure v.1 (A v)) *
        (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ J},
          localFiniteTamagawaMeasure v.1
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) := by
  let _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  let _ : MeasurableSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) :=
    borel _
  have _ : BorelSpace (TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F)) := ⟨rfl⟩
  let e := finiteAdeleEquivRestrictedTarget F
  have himg :
      e '' {x : 𝔸ᶠ[F] | (∀ v : J, x v.1 ∈ A v) ∧ ∀ v ∉ J, x v ∈ v.adicCompletionIntegers F} =
        {y : TauCeti.RestrictedProductAddGroup (finiteIntegersSubgroups F) |
          (∀ v : J, y v.1 ∈ A v) ∧ ∀ v ∉ J, y v ∈ finiteIntegersSubgroups F v} := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, hy, rfl⟩⟩
  rw [finiteTamagawaMeasure_apply_image, himg, finiteRestrictedTamagawaMeasure,
    restrictedAddHaar_box (finiteIntegersSubgroups F) Set.finite_empty
      (fun v _ ↦ isOpen_adicCompletionIntegers v)
      (fun v _ ↦ isCompact_adicCompletionIntegers v)
      (fun v ↦ localFiniteTamagawaMeasure v)
      (eventually_localFiniteTamagawaMeasure_integers_eq_one F) hJ (Set.empty_subset J) A hA]
  rfl

end FiniteTamagawaMeasure

section GlobalTamagawaMeasure

variable (F : Type*) [Field F] [NumberField F]
  [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
  [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
  [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]

/-- The global additive Tamagawa measure on $\mathbb{A}_F = F_\infty \times
\mathbb{A}_F^{\mathrm{f}}$, normalized so that $\mathbb{A}_F / F$ has total volume $1$. -/
@[expose] noncomputable def additiveTamagawaMeasure : Measure 𝔸[F] :=
  (infiniteTamagawaMeasure F).prod (finiteTamagawaMeasure F)

/-- Definitional product formula for `additiveTamagawaMeasure F`. -/
theorem additiveTamagawaMeasure_def :
    additiveTamagawaMeasure F =
      (infiniteTamagawaMeasure F).prod (finiteTamagawaMeasure F) := rfl

variable [∀ w : InfinitePlace F, BorelSpace w.Completion]
  [BorelSpace (FiniteAdeleRing (𝓞 F) F)]

/-- `additiveTamagawaMeasure F` is an additive Haar measure on $\mathbb{A}_F$. -/
@[instance] theorem isAddHaarMeasure_additiveTamagawaMeasure :
    (additiveTamagawaMeasure F).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (infiniteTamagawaMeasure F) (finiteTamagawaMeasure F)

/-- The volume of `adeleFundamentalDomain F` under `additiveTamagawaMeasure F` is $1$. -/
theorem additiveTamagawaMeasure_adeleFundamentalDomain :
    additiveTamagawaMeasure F (adeleFundamentalDomain F) = 1 := by
  have hsqrt : Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  rw [additiveTamagawaMeasure, adeleFundamentalDomain, Measure.prod_prod,
    infiniteTamagawaMeasure_infiniteFundamentalDomain F, finiteTamagawaMeasure_integralAdeles F,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_inv_cancel₀ hsqrt, ENNReal.ofReal_one]

/-- Every quotient measure on $\mathbb{A}_F / F$ induced by `additiveTamagawaMeasure F` has total
mass $1$. -/
theorem additiveTamagawaMeasure_quotient_univ
    (νq : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F))
    [AddQuotientMeasureEqMeasurePreimage (additiveTamagawaMeasure F) νq] :
    νq Set.univ = 1 :=
  (addQuotientMeasureEqMeasurePreimage_univ
    (isAddFundamentalDomain_adeleFundamentalDomain F (additiveTamagawaMeasure F)) νq).trans
    (additiveTamagawaMeasure_adeleFundamentalDomain F)

/-- There exists an induced quotient measure on $\mathbb{A}_F / F$ associated to
`additiveTamagawaMeasure F`, and it has total mass $1$. -/
theorem exists_addQuotientMeasure_additiveTamagawaMeasure :
    ∃ νq : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F),
      AddQuotientMeasureEqMeasurePreimage (additiveTamagawaMeasure F) νq ∧ νq Set.univ = 1 :=
  have _ := countable_principalSubgroup F
  ⟨addQuotientHaarMeasure (AdeleRing.principalSubgroup (𝓞 F) F)
      (additiveTamagawaMeasure F) (adeleFundamentalDomain F),
    addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure
      (isAddFundamentalDomain_adeleFundamentalDomain F (additiveTamagawaMeasure F)),
    (addQuotientHaarMeasure_univ _ _ _).trans
      (additiveTamagawaMeasure_adeleFundamentalDomain F)⟩

/-- **Existence and uniqueness of the global additive Tamagawa measure:** there is a unique additive
Haar measure on $\mathbb{A}_F$ whose induced quotient measure on $\mathbb{A}_F / F$ has total
volume $1$. -/
theorem existsUnique_additiveTamagawaMeasure :
    ∃! ν : Measure 𝔸[F], ν.IsAddHaarMeasure ∧
      ∃ νq : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F),
        AddQuotientMeasureEqMeasurePreimage ν νq ∧ νq Set.univ = 1 := by
  have _ := countable_principalSubgroup F
  have h1 := additiveTamagawaMeasure_adeleFundamentalDomain F
  exact existsUnique_normalized_addHaar_of_isAddFundamentalDomain
    (additiveTamagawaMeasure F)
    (fun μ _ ↦ isAddFundamentalDomain_adeleFundamentalDomain F μ)
    (h1 ▸ one_ne_zero) (h1 ▸ ENNReal.one_ne_top)

/-- Any additive Haar measure on $\mathbb{A}_F$ whose induced quotient measure on $\mathbb{A}_F / F$
has total volume $1$ coincides with `additiveTamagawaMeasure F`. -/
theorem eq_additiveTamagawaMeasure_of_quotient_univ_eq_one
    (ν : Measure 𝔸[F]) [ν.IsAddHaarMeasure]
    (νq : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F))
    [AddQuotientMeasureEqMeasurePreimage ν νq] (hνq : νq Set.univ = 1) :
    ν = additiveTamagawaMeasure F :=
  (existsUnique_additiveTamagawaMeasure F).unique
    ⟨inferInstance, νq, inferInstance, hνq⟩
    ⟨inferInstance, exists_addQuotientMeasure_additiveTamagawaMeasure F⟩

end GlobalTamagawaMeasure

section SLocalTailHelpers

variable (F : Type*) [Field F] [NumberField F]

private lemma finprod_outside_localDifferentNorm_pos (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, localDifferentNorm v.1 := by
  classical
  have hfin : (Function.mulSupport fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      localDifferentNorm v.1).Finite :=
    (Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one F)).preimage
      Subtype.val_injective.injOn
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
    fun _ hv ↦ hfin.mem_toFinset.mpr hv]
  exact Finset.prod_pos fun v _ ↦ localDifferentNorm_pos v.1

variable [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
  [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]

private lemma finprod_outside_localFiniteTamagawaMeasure_eq_ofReal
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) =
      ENNReal.ofReal ((Real.sqrt
        ((∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, localDifferentNorm v.1 : ℕ) : ℝ))⁻¹) := by
  let φ : ℕ →* ℝ≥0∞ :=
    { toFun := fun n ↦ ENNReal.ofReal ((Real.sqrt (n : ℝ))⁻¹)
      map_one' := by simp
      map_mul' := fun m n ↦ by
        simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_inv]
        exact ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)) }
  have hfin : (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      localDifferentNorm v.1).HasFiniteMulSupport :=
    (Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one F)).preimage
      Subtype.val_injective.injOn
  calc
    ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) =
      ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, φ (localDifferentNorm v.1) :=
        finprod_congr fun v ↦ localFiniteTamagawaMeasure_adicCompletionIntegers v.1
    _ = φ (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, localDifferentNorm v.1) :=
        (φ.map_finprod hfin).symm
    _ = _ := rfl

private lemma finprod_outside_localFiniteTamagawaMeasure_ne_zero_ne_top
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) ≠ 0 ∧
      (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) ≠ ∞ := by
  rw [finprod_outside_localFiniteTamagawaMeasure_eq_ofReal F S]
  exact ⟨(ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (finprod_outside_localDifferentNorm_pos F S))))).ne', ENNReal.ofReal_ne_top⟩

private lemma prod_in_mul_finprod_out_localFiniteTamagawaMeasure
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (∏ v : S, localFiniteTamagawaMeasure v.1
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) *
      (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) =
      ENNReal.ofReal ((Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹) := by
  classical
  let f : HeightOneSpectrum (𝓞 F) → ℝ≥0∞ :=
    fun v ↦ localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  have hsupp : (Function.mulSupport f).Finite :=
    Filter.eventually_cofinite.mp (eventually_localFiniteTamagawaMeasure_integers_eq_one F)
  let A : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ hsupp.toFinset
  rw [← finprod_localFiniteTamagawaMeasure_integers F]
  change (∏ v : S, f v.1) * (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, f v.1) =
    ∏ᶠ v : HeightOneSpectrum (𝓞 F), f v
  have hdisj : Disjoint S (A.filter (· ∉ S)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 h1
  rw [finprod_eq_prod_of_mulSupport_subset f (s := A)
      (fun v hv ↦ Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hv)),
    finprod_eq_prod_of_mulSupport_subset (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ f v.1)
      (s := A.subtype (· ∉ S))
      (fun v hv ↦ Finset.mem_subtype.mpr (Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hv))),
    Finset.prod_subtype_eq_prod_filter, Finset.prod_coe_sort S f, ← Finset.prod_union hdisj]
  congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, A]; tauto

end SLocalTailHelpers

section SLocalTamagawaMeasure

variable (F : Type*) [Field F] [NumberField F]
  [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
  [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
  [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]

/-- The raw product of local Tamagawa measures on $\mathbb{A}_{F,S}$. -/
@[expose] noncomputable def sLocalProductTamagawaMeasure
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Measure (sAdeleRing F S) :=
  (infiniteTamagawaMeasure F).prod (Measure.pi fun v : S ↦ localFiniteTamagawaMeasure v.1)

/-- Definitional product formula for `sLocalProductTamagawaMeasure F S`. -/
theorem sLocalProductTamagawaMeasure_def (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sLocalProductTamagawaMeasure F S =
      (infiniteTamagawaMeasure F).prod (Measure.pi fun v : S ↦ localFiniteTamagawaMeasure v.1) :=
  rfl

/-- The covolume-$1$ additive Tamagawa measure on $\mathbb{A}_{F,S}$, obtained by scaling
`sLocalProductTamagawaMeasure F S` by the tail product of local integer volumes outside $S$. -/
@[expose] noncomputable def sAdditiveTamagawaMeasure (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Measure (sAdeleRing F S) :=
  (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localFiniteTamagawaMeasure v.1
      (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) •
    sLocalProductTamagawaMeasure F S

/-- Definitional formula for `sAdditiveTamagawaMeasure F S`. -/
theorem sAdditiveTamagawaMeasure_def (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sAdditiveTamagawaMeasure F S =
      (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) •
        sLocalProductTamagawaMeasure F S := rfl

variable [∀ w : InfinitePlace F, BorelSpace w.Completion]

/-- `sLocalProductTamagawaMeasure F S` is an additive Haar measure on $\mathbb{A}_{F,S}$. -/
@[instance] theorem isAddHaarMeasure_sLocalProductTamagawaMeasure
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (sLocalProductTamagawaMeasure F S).IsAddHaarMeasure :=
  have _ : (Measure.pi fun v : S ↦ localFiniteTamagawaMeasure v.1).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  Measure.prod.instIsAddHaarMeasure _ _

/-- The volume of `sAdeleFundamentalDomain F S` under the raw product measure equals the reciprocal
of the product of local integer volumes outside $S$. -/
theorem sLocalProductTamagawaMeasure_fundamentalDomain (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sLocalProductTamagawaMeasure F S (sAdeleFundamentalDomain F S) =
      (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))⁻¹ := by
  set D : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt |(NumberField.discr F : ℝ)|)
  set P_S : ℝ≥0∞ := ∏ v : S, localFiniteTamagawaMeasure v.1
    (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  set P_out : ℝ≥0∞ := ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localFiniteTamagawaMeasure v.1 (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  have hsqrt : Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  have ⟨hP0, hPtop⟩ := finprod_outside_localFiniteTamagawaMeasure_ne_zero_ne_top F S
  have hmul : (D * P_S) * P_out = 1 := by
    rw [mul_assoc, prod_in_mul_finprod_out_localFiniteTamagawaMeasure F S,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_inv_cancel₀ hsqrt, ENNReal.ofReal_one]
  calc
    sLocalProductTamagawaMeasure F S (sAdeleFundamentalDomain F S) = D * P_S := by
      rw [sLocalProductTamagawaMeasure, sAdeleFundamentalDomain, Measure.prod_prod,
        infiniteTamagawaMeasure_infiniteFundamentalDomain F, Measure.pi_pi]
    _ = (D * P_S) * (P_out * P_out⁻¹) := by rw [ENNReal.mul_inv_cancel hP0 hPtop, mul_one]
    _ = ((D * P_S) * P_out) * P_out⁻¹ := by rw [← mul_assoc]
    _ = P_out⁻¹ := by rw [hmul, one_mul]

/-- `sAdditiveTamagawaMeasure F S` is an additive Haar measure on $\mathbb{A}_{F,S}$. -/
@[instance] theorem isAddHaarMeasure_sAdditiveTamagawaMeasure
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (sAdditiveTamagawaMeasure F S).IsAddHaarMeasure :=
  have ⟨h0, htop⟩ := finprod_outside_localFiniteTamagawaMeasure_ne_zero_ne_top F S
  Measure.IsAddHaarMeasure.smul _ h0 htop

/-- The volume of `sAdeleFundamentalDomain F S` under `sAdditiveTamagawaMeasure F S` is $1$. -/
theorem sAdditiveTamagawaMeasure_fundamentalDomain (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sAdditiveTamagawaMeasure F S (sAdeleFundamentalDomain F S) = 1 := by
  have ⟨h0, htop⟩ := finprod_outside_localFiniteTamagawaMeasure_ne_zero_ne_top F S
  rw [sAdditiveTamagawaMeasure, smul_apply, smul_eq_mul,
    sLocalProductTamagawaMeasure_fundamentalDomain F S, ENNReal.mul_inv_cancel h0 htop]

/-- **Existence and uniqueness of the $S$-local additive Tamagawa measure:** there is a unique
additive Haar measure on $\mathbb{A}_{F,S}$ whose induced quotient measure on
$\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ has total volume $1$. -/
theorem existsUnique_sAdditiveTamagawaMeasure (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃! ν : Measure (sAdeleRing F S), ν.IsAddHaarMeasure ∧
      ∃ νq : Measure (sAdeleRing F S ⧸ sIntegerSubgroup F S),
        AddQuotientMeasureEqMeasurePreimage ν νq ∧ νq Set.univ = 1 := by
  have h1 := sAdditiveTamagawaMeasure_fundamentalDomain F S
  exact existsUnique_normalized_addHaar_of_isAddFundamentalDomain
    (sAdditiveTamagawaMeasure F S)
    (fun μ _ ↦ isAddFundamentalDomain_sAdeleFundamentalDomain F S μ)
    (h1 ▸ one_ne_zero) (h1 ▸ ENNReal.one_ne_top)

/-- Any additive Haar measure on $\mathbb{A}_{F,S}$ whose induced quotient measure on
$\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ has total volume $1$ coincides with
`sAdditiveTamagawaMeasure F S`. -/
theorem eq_sAdditiveTamagawaMeasure_of_quotient_univ_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 F))) (ν : Measure (sAdeleRing F S)) [ν.IsAddHaarMeasure]
    (νq : Measure (sAdeleRing F S ⧸ sIntegerSubgroup F S))
    [AddQuotientMeasureEqMeasurePreimage ν νq] (hνq : νq Set.univ = 1) :
    ν = sAdditiveTamagawaMeasure F S :=
  (existsUnique_sAdditiveTamagawaMeasure F S).unique
    ⟨inferInstance, νq, inferInstance, hνq⟩
    ⟨inferInstance,
      addQuotientHaarMeasure (sIntegerSubgroup F S) (sAdditiveTamagawaMeasure F S)
        (sAdeleFundamentalDomain F S),
      addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure
        (isAddFundamentalDomain_sAdeleFundamentalDomain F S (sAdditiveTamagawaMeasure F S)),
      (addQuotientHaarMeasure_univ _ _ _).trans
        (sAdditiveTamagawaMeasure_fundamentalDomain F S)⟩

/-- `sAdditiveTamagawaMeasure F S` coincides with the raw local product measure
`sLocalProductTamagawaMeasure F S` if and only if no finite place outside $S$ divides the absolute
different ideal $\mathfrak{D}_{F/\mathbb{Q}}$. -/
theorem sAdditiveTamagawaMeasure_eq_sLocalProductTamagawaMeasure_iff
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sAdditiveTamagawaMeasure F S = sLocalProductTamagawaMeasure F S ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
  classical
  let N : ℕ := ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, localDifferentNorm v.1
  have hfin : (Function.mulSupport fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      localDifferentNorm v.1).Finite :=
    (Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one F)).preimage
      Subtype.val_injective.injOn
  have hNeq1 : N = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
    rw [show N = ∏ v ∈ hfin.toFinset, localDifferentNorm v.1 from
      finprod_eq_prod_of_mulSupport_subset _ fun _ hv ↦ hfin.mem_toFinset.mpr hv,
      Finset.prod_eq_one_iff]
    refine ⟨fun h v hv ↦ ?_, fun h v _ ↦ (localDifferentNorm_eq_one_iff v.1).mpr (h v.1 v.2)⟩
    by_cases hmem : (⟨v, hv⟩ : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) ∈ hfin.toFinset
    · exact (localDifferentNorm_eq_one_iff v).mp (h ⟨v, hv⟩ hmem)
    · rw [hfin.mem_toFinset, Function.mem_mulSupport, not_not] at hmem
      exact (localDifferentNorm_eq_one_iff v).mp hmem
  have hPeq1 : (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      localFiniteTamagawaMeasure v.1
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) = 1 ↔ N = 1 := by
    rw [finprod_outside_localFiniteTamagawaMeasure_eq_ofReal F S, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.mpr (Real.sqrt_nonneg _)) zero_le_one,
      inv_eq_one, Real.sqrt_eq_one, Nat.cast_eq_one]
  rw [← hNeq1, ← hPeq1]
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by rw [sAdditiveTamagawaMeasure, h1, one_smul]⟩
  have hval := congrArg (fun μ : Measure (sAdeleRing F S) ↦ μ (sAdeleFundamentalDomain F S)) heq
  rw [sAdditiveTamagawaMeasure_fundamentalDomain F S,
    sLocalProductTamagawaMeasure_fundamentalDomain F S] at hval
  simpa using (congrArg Inv.inv hval).symm

/-- When $S$ contains every finite place ramified over $\mathbb{Z}$, the $S$-local additive Tamagawa
measure coincides with the raw local product measure. -/
theorem sAdditiveTamagawaMeasure_eq_sLocalProduct_of_contains_ramified
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), ¬ Algebra.IsUnramifiedAt ℤ v.asIdeal → v ∈ S) :
    sAdditiveTamagawaMeasure F S = sLocalProductTamagawaMeasure F S := by
  refine (sAdditiveTamagawaMeasure_eq_sLocalProductTamagawaMeasure_iff F S).mpr fun v hv ↦ ?_
  have hunram : Algebra.IsUnramifiedAt ℤ v.asIdeal := by by_contra hram; exact hv (hS v hram)
  exact multiplicity_eq_zero_of_not_dvd
    ((not_dvd_differentIdeal_iff (A := ℤ) (B := 𝓞 F) (P := v.asIdeal)).mpr hunram)

/-- For any number field with $\lvert D_F \rvert > 1$, the empty-set Tamagawa measure differs
strictly from the raw infinite-place product measure. -/
theorem sAdditiveTamagawaMeasure_ne_sLocalProduct_empty_of_one_lt_natAbs_discr
    (hD : 1 < (NumberField.discr F).natAbs) :
    sAdditiveTamagawaMeasure F ∅ ≠ sLocalProductTamagawaMeasure F ∅ := by
  intro heq
  have hall := (sAdditiveTamagawaMeasure_eq_sLocalProductTamagawaMeasure_iff F ∅).mp heq
  have h1 : ∏ᶠ v : HeightOneSpectrum (𝓞 F), localDifferentNorm v = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦
      (localDifferentNorm_eq_one_iff v).mpr (hall v (Finset.notMem_empty v))
  rw [finprod_localDifferentNorm_eq_natAbs_discr F] at h1
  omega

end SLocalTamagawaMeasure

/-- Over $\mathbb{Q}$, the $S$-local additive Tamagawa measure equals the raw local product measure
for every finite set $S$ of finite places. -/
theorem sAdditiveTamagawaMeasure_rat_eq_sLocalProduct
    (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    {m_inf : ∀ w : InfinitePlace ℚ, MeasurableSpace w.Completion}
    [∀ w : InfinitePlace ℚ, @BorelSpace w.Completion _ (m_inf w)]
    {m_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)}
    [∀ v : HeightOneSpectrum (𝓞 ℚ), @BorelSpace (v.adicCompletion ℚ) _ (m_fin v)] :
    let _ := m_inf
    let _ := m_fin
    sAdditiveTamagawaMeasure ℚ S = sLocalProductTamagawaMeasure ℚ S := by
  classical
  let _ := m_inf
  let _ := m_fin
  refine (sAdditiveTamagawaMeasure_eq_sLocalProductTamagawaMeasure_iff ℚ S).mpr fun v _ ↦ ?_
  have hfin : (Function.mulSupport (localDifferentNorm (F := ℚ))).Finite :=
    Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one ℚ)
  have hprod : ∏ w ∈ hfin.toFinset, localDifferentNorm w = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ fun _ hw ↦ hfin.mem_toFinset.mpr hw,
      finprod_localDifferentNorm_eq_natAbs_discr ℚ, NumberField.discr_rat]
    rfl
  by_cases hv : v ∈ hfin.toFinset
  · exact (localDifferentNorm_eq_one_iff v).mp ((Finset.prod_eq_one_iff.mp hprod) v hv)
  · rw [hfin.mem_toFinset, Function.mem_mulSupport, not_not] at hv
    exact (localDifferentNorm_eq_one_iff v).mp hv

/-! ### Idele Scaling of Arbitrary Adelic Haar Measures -/

section IdeleScaling

private lemma smul_univ_pi {ι : Type*} {G : ι → Type*} [∀ i, GroupWithZero (G i)]
    (g : ∀ i, G i) (hg : ∀ i, g i ≠ 0) (A : ∀ i, Set (G i)) :
    g • Set.univ.pi A = Set.univ.pi (fun i ↦ g i • A i) := by
  ext x
  refine ⟨fun ⟨y, hy, hx⟩ i _ ↦ hx ▸ ⟨y i, hy i trivial, rfl⟩, fun hx ↦
    ⟨fun i ↦ (g i)⁻¹ * x i, fun i _ ↦ ?_, funext fun i ↦ mul_inv_cancel_left₀ (hg i) _⟩⟩
  rcases hx i trivial with ⟨y, hy, hgy⟩
  simpa [← hgy, inv_mul_cancel_left₀ (hg i)] using hy

private lemma smul_adicCompletionIntegers_of_norm_eq_one {F : Type*} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {a : v.adicCompletion F} (ha : ‖a‖ = 1) :
    a • (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hval : Valued.v a = 1 := by
    have h1 := NumberField.FinitePlace.norm_adicCompletion_eq_absNorm_zpow v ha0
    have hlog : WithZero.log (Valued.v a) = 0 := by
      by_contra hne
      have habs : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) :=
        Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [zpow_lt_one_of_neg₀ habs hlt]
      · linarith [one_lt_zpow₀ habs hgt]
    rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr ha0), hlog, WithZero.exp_zero]
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨a⁻¹ * x, ?_, by simp [ha0]⟩⟩
  · subst hxy
    change Valued.v (a * y) ≤ 1
    rw [Valuation.map_mul, hval, one_mul]; exact hy
  · rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul,
      map_inv₀, hval, inv_one, one_mul]; exact hx

private lemma exists_infiniteBox_smul (F : Type*) [Field F] [NumberField F]
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion] :
    ∃ E : Set (InfiniteAdeleRing F),
      infiniteTamagawaMeasure F E ≠ 0 ∧ infiniteTamagawaMeasure F E ≠ ∞ ∧
      ∀ (g : InfiniteAdeleRing F), (∀ w, g w ≠ 0) →
        infiniteTamagawaMeasure F (g • E) =
          ENNReal.ofReal (∏ w : InfinitePlace F,
              InfinitePlace.completionNormalizedAbsValue w (g w)) *
            infiniteTamagawaMeasure F E := by
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  let K : ∀ w : InfinitePlace F, PositiveCompacts w.Completion := fun _ ↦ Classical.arbitrary _
  refine ⟨Set.univ.pi fun w ↦ (K w : Set w.Completion), ?_, ?_, fun g hg ↦ ?_⟩
  · rw [infiniteTamagawaMeasure_pi]
    exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
      (measure_pos_of_nonempty_interior _ (K w).interior_nonempty).ne'
  · rw [infiniteTamagawaMeasure_pi]
    exact ENNReal.prod_ne_top fun w _ ↦ (K w).isCompact.measure_lt_top.ne
  · rw [smul_univ_pi g hg, infiniteTamagawaMeasure_pi, infiniteTamagawaMeasure_pi]
    simp_rw [localInfiniteTamagawaMeasure_smul]
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun w _ ↦ by
      simp [InfinitePlace.completionNormalizedAbsValue_apply]]

/-- The distributive Haar character of the idele group acting on the additive adele ring
$\mathbb{A}_F$ coincides with the idele norm. -/
theorem distribHaarChar_adeleRing_eq_ideleNorm (F : Type*) [Field F] [NumberField F]
    (g : IdeleGroup (𝓞 F) F) :
    distribHaarChar 𝔸[F] g = (ideleNorm g : ℝ≥0) := by
  classical
  let _ (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  have _ (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let _ (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  have _ (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _
  have _ : BorelSpace (FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  obtain ⟨E_inf, hE_inf_0, hE_inf_top, hE_inf_smul⟩ := exists_infiniteBox_smul F
  let E_fin : Set 𝔸ᶠ[F] := (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F])
  let E : Set 𝔸[F] := E_inf ×ˢ E_fin
  have hE_fin_0 : finiteTamagawaMeasure F E_fin ≠ 0 := by
    rw [finiteTamagawaMeasure_integralAdeles F]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr
      (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))))).ne'
  have hE_fin_top : finiteTamagawaMeasure F E_fin ≠ ∞ := by
    rw [finiteTamagawaMeasure_integralAdeles F]; exact ENNReal.ofReal_ne_top
  have hE0 : additiveTamagawaMeasure F E ≠ 0 := by
    rw [additiveTamagawaMeasure, Measure.prod_prod]; exact mul_ne_zero hE_inf_0 hE_fin_0
  have hEtop : additiveTamagawaMeasure F E ≠ ∞ := by
    rw [additiveTamagawaMeasure, Measure.prod_prod]; exact ENNReal.mul_ne_top hE_inf_top hE_fin_top
  have hg_inf_ne : ∀ w : InfinitePlace F, (g : 𝔸[F]).1 w ≠ 0 :=
    (AdeleRing.isUnit_iff.mp g.isUnit).1
  have hg_fin_ne : ∀ v : HeightOneSpectrum (𝓞 F), (g : 𝔸[F]).2 v ≠ 0 :=
    (AdeleRing.isUnit_iff.mp g.isUnit).2.1
  let T : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ‖(v.ideleFiniteCoord g : v.adicCompletion F)‖ ≠ 1}
  have hT : T.Finite := Filter.eventually_cofinite.mp (eventually_norm_ideleFiniteCoord_eq_one g)
  let _ : Fintype T := hT.fintype
  have h_fin_scale : finiteTamagawaMeasure F ((g : 𝔸[F]).2 • E_fin) =
      ENNReal.ofReal (∏ᶠ v : HeightOneSpectrum (𝓞 F),
          ‖(v.ideleFiniteCoord g : v.adicCompletion F)‖) *
        finiteTamagawaMeasure F E_fin := by
    have hbox_E : E_fin = {x : 𝔸ᶠ[F] |
        (∀ v : T, x v.1 ∈ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) ∧
          ∀ v ∉ T, x v ∈ v.adicCompletionIntegers F} := by
      ext x
      simp only [E_fin, SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun v ↦ h v.1, fun v _ ↦ h v⟩,
        fun ⟨h1, h2⟩ v ↦ if hv : v ∈ T then h1 ⟨v, hv⟩ else h2 v hv⟩
    have hbox_gE : (g : 𝔸[F]).2 • E_fin = {x : 𝔸ᶠ[F] |
        (∀ v : T, x v.1 ∈ (g : 𝔸[F]).2 v.1 •
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) ∧
          ∀ v ∉ T, x v ∈ v.adicCompletionIntegers F} := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' := FiniteAdeleRing.mem_integralAdeles.mp hy
        refine ⟨fun v ↦ ⟨y v.1, hy' v.1, rfl⟩, fun v hv ↦ ?_⟩
        have hnorm1 : ‖(g : 𝔸[F]).2 v‖ = 1 := by
          simpa [T, HeightOneSpectrum.coe_ideleFiniteCoord] using hv
        have hmem : (g : 𝔸[F]).2 v • y v ∈
            (g : 𝔸[F]).2 v • (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
          ⟨y v, hy' v, rfl⟩
        rwa [smul_adicCompletionIntegers_of_norm_eq_one hnorm1] at hmem
      · rintro ⟨h1, h2⟩
        refine ⟨((g⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]).2 * x,
          FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_, ?_⟩
        · have hinv : ((g⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]).2 v * (g : 𝔸[F]).2 v = 1 :=
            congrArg (fun a : 𝔸[F] ↦ a.2 v) g.inv_mul
          by_cases hv : v ∈ T
          · rcases h1 ⟨v, hv⟩ with ⟨y, hy, hgy⟩
            have hgy' : (g : 𝔸[F]).2 v * y = x v := hgy
            have : ((g⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]).2 v * x v = y := by
              rw [← hgy', ← mul_assoc, hinv, one_mul]
            simpa [this] using hy
          · have hnorm1 : ‖(g : 𝔸[F]).2 v‖ = 1 := by
              simpa [T, HeightOneSpectrum.coe_ideleFiniteCoord] using hv
            have hxmem : x v ∈
                (g : 𝔸[F]).2 v • (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
              rw [smul_adicCompletionIntegers_of_norm_eq_one hnorm1]; exact h2 v hv
            rcases hxmem with ⟨y, hy, hgy⟩
            have hgy' : (g : 𝔸[F]).2 v * y = x v := hgy
            have : ((g⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]).2 v * x v = y := by
              rw [← hgy', ← mul_assoc, hinv, one_mul]
            simpa [this] using hy
        · change (g : 𝔸[F]).2 * (((g⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]).2 * x) = x
          rw [← mul_assoc]
          have hmul : (g : 𝔸[F]).2 * ((g⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]).2 = 1 :=
            congrArg Prod.snd g.mul_inv
          rw [hmul, one_mul]
    have hmeas_g : ∀ v : T, MeasurableSet
        ((g : 𝔸[F]).2 v.1 • (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) :=
      fun v ↦ ((isOpen_adicCompletionIntegers v.1).smul₀ (hg_fin_ne v.1)).measurableSet
    have hmeas_1 : ∀ v : T, MeasurableSet
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) :=
      fun v ↦ (isOpen_adicCompletionIntegers v.1).measurableSet
    rw [hbox_gE, finiteTamagawaMeasure_box F hT _ hmeas_g,
      hbox_E, finiteTamagawaMeasure_box F hT _ hmeas_1]
    simp_rw [localFiniteTamagawaMeasure_smul]
    rw [Finset.prod_mul_distrib, mul_assoc,
      ← ENNReal.ofReal_prod_of_nonneg fun v _ ↦ norm_nonneg _]
    congr 2
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hT.toFinset)
      fun v hv ↦ hT.mem_toFinset.mpr hv]
    exact Finset.prod_bij (fun (v : T) _ ↦ v.1) (fun v _ ↦ hT.mem_toFinset.mpr v.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hT.mem_toFinset.mp hv⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ by rw [HeightOneSpectrum.coe_ideleFiniteCoord])
  have hsmul_prod : g • E = ((g : 𝔸[F]).1 • E_inf) ×ˢ ((g : 𝔸[F]).2 • E_fin) := by
    ext a
    refine ⟨fun ⟨a', ha', ha⟩ ↦ ?_, fun ⟨⟨a₁, ha₁, h₁⟩, ⟨a₂, ha₂, h₂⟩⟩ ↦ ?_⟩
    · refine ⟨⟨a'.1, ha'.1, congrArg Prod.fst ha⟩, ⟨a'.2, ha'.2, congrArg Prod.snd ha⟩⟩
    · refine ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, Prod.ext h₁ h₂⟩
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := additiveTamagawaMeasure F) hE0 hEtop ?_
  rw [hsmul_prod, additiveTamagawaMeasure, Measure.prod_prod, Measure.prod_prod,
    hE_inf_smul (g : 𝔸[F]).1 hg_inf_ne, h_fin_scale, mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ by
      simp [InfinitePlace.completionNormalizedAbsValue_apply])]
  simp_rw [← InfinitePlace.coe_ideleInfiniteCoord]
  rw [← coe_ideleNorm g, ENNReal.ofReal_coe_nnreal]

/-- **Idele scaling of arbitrary adelic Haar measures:** multiplying a subset of $\mathbb{A}_F$ by
an idele $g$ scales any additive Haar measure on $\mathbb{A}_F$ by the idele norm $\lvert g \rvert$.
-/
theorem addHaar_idele_smul (F : Type*) [Field F] [NumberField F]
    [MeasurableSpace 𝔸[F]] [BorelSpace 𝔸[F]]
    (μ : Measure 𝔸[F]) [μ.IsAddHaarMeasure] (g : IdeleGroup (𝓞 F) F) (B : Set 𝔸[F]) :
    μ ((g : 𝔸[F]) • B) = ENNReal.ofReal ((ideleNorm g : ℝ≥0) : ℝ) * μ B := by
  have hsmul : (g : 𝔸[F]) • B = g • B := by ext x; simp [Set.mem_smul_set, Units.smul_def]
  rw [hsmul, ← distribHaarChar_mul μ g B, distribHaarChar_adeleRing_eq_ideleNorm F g,
    ENNReal.ofReal_coe_nnreal]

private lemma distribHaarChar_sAdeleRing (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (g : (sAdeleRing F S)ˣ) :
    distribHaarChar (sAdeleRing F S) g =
      ((∏ w : InfinitePlace F,
          InfinitePlace.completionNormalizedAbsValue w ((g : sAdeleRing F S).1 w)) *
        ∏ v : S, ‖(g : sAdeleRing F S).2 v‖).toNNReal := by
  classical
  have _ : PolishSpace (sAdeleRing F S) := polishSpace_of_locallyCompact_secondCountable
  let _ (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  have _ (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let _ (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  have _ (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  have _ : BorelSpace (sAdeleRing F S) := Prod.borelSpace
  have _ : Measure.Regular (sLocalProductTamagawaMeasure F S) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨E_inf, hE_inf_0, hE_inf_top, hE_inf_smul⟩ := exists_infiniteBox_smul F
  let E_S : Set (∀ v : S, v.1.adicCompletion F) :=
    Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  let E : Set (sAdeleRing F S) := E_inf ×ˢ E_S
  have hE_S_0 : (Measure.pi fun v : S ↦ localFiniteTamagawaMeasure v.1) E_S ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
      rw [localFiniteTamagawaMeasure_adicCompletionIntegers]
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (localDifferentNorm_pos v.1))))).ne'
  have hE_S_top : (Measure.pi fun v : S ↦ localFiniteTamagawaMeasure v.1) E_S ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun v _ ↦ by
      rw [localFiniteTamagawaMeasure_adicCompletionIntegers]; exact ENNReal.ofReal_ne_top
  have hE0 : sLocalProductTamagawaMeasure F S E ≠ 0 := by
    rw [sLocalProductTamagawaMeasure, Measure.prod_prod]; exact mul_ne_zero hE_inf_0 hE_S_0
  have hEtop : sLocalProductTamagawaMeasure F S E ≠ ∞ := by
    rw [sLocalProductTamagawaMeasure, Measure.prod_prod]
    exact ENNReal.mul_ne_top hE_inf_top hE_S_top
  have hg_inf_ne : ∀ w : InfinitePlace F, (g : sAdeleRing F S).1 w ≠ 0 :=
    fun w ↦ (Pi.isUnit_iff.mp (Prod.isUnit_iff.mp g.isUnit).1 w).ne_zero
  have hg_fin_ne : ∀ v : S, (g : sAdeleRing F S).2 v ≠ 0 :=
    fun v ↦ (Pi.isUnit_iff.mp (Prod.isUnit_iff.mp g.isUnit).2 v).ne_zero
  have hsmul_prod : g • E =
      ((g : sAdeleRing F S).1 • E_inf) ×ˢ ((g : sAdeleRing F S).2 • E_S) := by
    ext a
    refine ⟨fun ⟨a', ha', ha⟩ ↦
        ⟨⟨a'.1, ha'.1, congrArg Prod.fst ha⟩, ⟨a'.2, ha'.2, congrArg Prod.snd ha⟩⟩,
      fun ⟨⟨a₁, ha₁, h₁⟩, ⟨a₂, ha₂, h₂⟩⟩ ↦ ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, Prod.ext h₁ h₂⟩⟩
  refine distribHaarChar_eq_of_measure_smul_eq_mul
    (μ := sLocalProductTamagawaMeasure F S) hE0 hEtop ?_
  rw [hsmul_prod, sLocalProductTamagawaMeasure, Measure.prod_prod, Measure.prod_prod,
    hE_inf_smul (g : sAdeleRing F S).1 hg_inf_ne, smul_univ_pi _ hg_fin_ne,
    Measure.pi_pi, Measure.pi_pi]
  simp_rw [localFiniteTamagawaMeasure_smul]
  rw [Finset.prod_mul_distrib, mul_mul_mul_comm,
    ← ENNReal.ofReal_prod_of_nonneg fun v _ ↦ norm_nonneg _,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ by
      simp [InfinitePlace.completionNormalizedAbsValue_apply])]
  rfl

/-- **Unit scaling of arbitrary $S$-local adelic Haar measures:** multiplying a subset of
$\mathbb{A}_{F,S}$ by a unit $g \in \mathbb{A}_{F,S}^\times$ scales any additive Haar measure on
$\mathbb{A}_{F,S}$ by the product of normalized local absolute values over all places in
$S \cup \{\infty\}$. -/
theorem sAddHaar_unit_smul (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (sAdeleRing F S)] [BorelSpace (sAdeleRing F S)]
    (μ : Measure (sAdeleRing F S)) [μ.IsAddHaarMeasure]
    (g : (sAdeleRing F S)ˣ) (B : Set (sAdeleRing F S)) :
    μ ((g : sAdeleRing F S) • B) =
      ENNReal.ofReal
        ((∏ w : InfinitePlace F,
            InfinitePlace.completionNormalizedAbsValue w ((g : sAdeleRing F S).1 w)) *
          ∏ v : S, ‖(g : sAdeleRing F S).2 v‖) * μ B := by
  have _ : PolishSpace (sAdeleRing F S) := polishSpace_of_locallyCompact_secondCountable
  have hsmul : (g : sAdeleRing F S) • B = g • B := by ext x; simp [Set.mem_smul_set, Units.smul_def]
  rw [hsmul, ← distribHaarChar_mul μ g B, distribHaarChar_sAdeleRing F S g]
  rfl

end IdeleScaling

end

end NumberField.AdelicTamagawa
