module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Urysohn
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition
public import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Polish Topology and Haar Measures on Restricted Products and Quotients

Point-set topology, principal-stage decompositions, restricted-product Haar measures, and
quotient covolume normalization for countable restricted products of locally compact
second-countable abelian groups.

## Main declarations

* `MeasureTheory.RestrictedHaar.polishSpace_of_locallyCompact_secondCountable`,
  `MeasureTheory.RestrictedHaar.integralAddSubgroupHomeomorph`.
* `MeasureTheory.RestrictedHaar.isTopologicalAddGroup_restrictedProductAddGroup`,
  `MeasureTheory.RestrictedHaar.secondCountableTopology_restrictedProductAddGroup`,
  `MeasureTheory.RestrictedHaar.locallyCompactSpace_restrictedProductAddGroup`,
  `MeasureTheory.RestrictedHaar.sigmaCompactSpace_restrictedProductAddGroup`,
  `MeasureTheory.RestrictedHaar.polishSpace_restrictedProductAddGroup`.
* `MeasureTheory.RestrictedHaar.restrictedAddStageSubgroup`,
  `MeasureTheory.RestrictedHaar.mem_restrictedAddStageSubgroup`,
  `MeasureTheory.RestrictedHaar.isOpen_restrictedAddStageSubgroup`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEquiv`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEquiv_apply`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEquiv_apply_fst`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEquiv_apply_snd`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEquiv_symm_apply_of_mem`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEquiv_symm_apply_of_notMem`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEmbed`,
  `MeasureTheory.RestrictedHaar.restrictedAddStageEmbed_apply`,
  `MeasureTheory.RestrictedHaar.range_restrictedAddStageEmbed`,
  `MeasureTheory.RestrictedHaar.isOpenEmbedding_restrictedAddStageEmbed`,
  `MeasureTheory.RestrictedHaar.measurableEmbedding_restrictedAddStageEmbed`.
* `MeasureTheory.RestrictedHaar.restrictedAddHaar`,
  `MeasureTheory.RestrictedHaar.isAddHaarMeasure_restrictedAddHaar`,
  `MeasureTheory.RestrictedHaar.restrictedAddHaar_comap_stage`,
  `MeasureTheory.RestrictedHaar.restrictedAddHaar_comap_stage_of_eq_one`,
  `MeasureTheory.RestrictedHaar.restrictedAddHaar_box`,
  `MeasureTheory.RestrictedHaar.restrictedAddHaar_integralAddSubgroup`,
  `MeasureTheory.RestrictedHaar.restrictedAddHaar_unique`.
* `MeasureTheory.RestrictedHaar.addQuotientHaarMeasure`,
  `MeasureTheory.RestrictedHaar.addQuotientHaarMeasure_def`,
  `MeasureTheory.RestrictedHaar.addQuotientHaarMeasure_univ`,
  `MeasureTheory.RestrictedHaar.addQuotientMeasureEqMeasurePreimage_univ`,
  `MeasureTheory.RestrictedHaar.addQuotientMeasureEqMeasurePreimage_unique`,
  `MeasureTheory.RestrictedHaar.addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure`,
  `MeasureTheory.RestrictedHaar.isAddHaarMeasure_addQuotientHaarMeasure`,
  `MeasureTheory.RestrictedHaar.existsUnique_normalized_addHaar_of_isAddFundamentalDomain`.

## References

* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*.
* A. Weil, *Basic Number Theory*.
-/

open Filter MeasureTheory MeasureTheory.Measure Set TauCeti TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise RestrictedProduct

namespace MeasureTheory.RestrictedHaar

@[expose] public section

section PolishTopology

/-- Every locally compact, Hausdorff, second-countable space is Polish, via Urysohn metrization
of its one-point compactification. -/
theorem polishSpace_of_locallyCompact_secondCountable {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] : PolishSpace X := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨B, hB_count, -, hB⟩ := exists_countable_basis X
  let B' : Set (Set (OnePoint X)) :=
    (Set.image ((↑) : X → OnePoint X) '' B) ∪
      Set.range fun n : ℕ ↦ ((↑) '' K n : Set (OnePoint X))ᶜ
  have hB'_open : ∀ u ∈ B', IsOpen u := by
    rintro u (⟨s, hsB, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr (hB.isOpen hsB)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  have hB'_basis : IsTopologicalBasis B' := by
    refine isTopologicalBasis_of_isOpen_of_nhds hB'_open fun x u hxu hu_open ↦ ?_
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
        ((OnePoint.isOpen_iff_of_mem hxu).mp hu_open).2
      refine ⟨((↑) '' K n : Set (OnePoint X))ᶜ, Or.inr ⟨n, rfl⟩,
        Set.mem_compl OnePoint.infty_notMem_image_coe, fun z hz ↦ ?_⟩
      induction z using OnePoint.rec with
      | infty => exact hxu
      | coe y => by_contra hyu; exact hz ⟨y, hn hyu, rfl⟩
    | coe y =>
      obtain ⟨s, hsB, hys, hsu⟩ := hB.exists_subset_of_mem_open hxu
        (hu_open.preimage OnePoint.continuous_coe)
      exact ⟨((↑) : X → OnePoint X) '' s, Or.inl ⟨s, hsB, rfl⟩, ⟨y, hys, rfl⟩,
        fun _ ⟨_, hw, hz⟩ ↦ hz ▸ hsu hw⟩
  have _ : SecondCountableTopology (OnePoint X) :=
    hB'_basis.secondCountableTopology ((hB_count.image _).union (Set.countable_range _))
  let _ : MetricSpace (OnePoint X) := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
  have _ : PolishSpace (Set.range ((↑) : X → OnePoint X)) := OnePoint.isOpen_range_coe.polishSpace
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

end PolishTopology

section RestrictedProductTopology

variable {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]

/-- The everywhere-integral subgroup of a restricted product of additive groups is homeomorphic
to the full product of the reference subgroups. -/
def integralAddSubgroupHomeomorph (U : ∀ i, AddSubgroup (G i)) :
    integralAddSubgroup U ≃ₜ (Π i, U i) :=
  have h_emb : IsEmbedding
      (fun x : integralAddSubgroup U ↦ ((x : RestrictedProductAddGroup U) : ∀ i, G i)) :=
    isEmbedding_restrictedProduct_coe_comp (T := Set.univ) (principal_univ.symm ▸ le_top)
      IsEmbedding.subtypeVal fun x i _ ↦ (mem_integralAddSubgroup U _).mp x.2 i
  { toFun := fun x i ↦ ⟨(x : RestrictedProductAddGroup U) i,
      (mem_integralAddSubgroup U _).mp x.2 i⟩
    invFun := fun x ↦ ⟨⟨fun i ↦ x i, Eventually.of_forall fun i ↦ (x i).2⟩,
      (mem_integralAddSubgroup U _).mpr fun i ↦ (x i).2⟩
    left_inv := fun _ ↦ Subtype.ext (by ext _; rfl)
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_pi fun i ↦
      ((continuous_apply i).comp h_emb.continuous).subtype_mk _
    continuous_invFun := h_emb.continuous_iff.mpr <|
      continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i) }

private lemma countable_finset {α : Type*} [Countable α] : Countable (Finset α) := by
  have _ : Countable (Multiset α) :=
    Function.Surjective.countable (f := Quot.mk List.Perm) Quot.exists_rep
  exact Finset.val_injective.countable

private lemma countable_quotient_open_subgroup {H : Type*} [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [SecondCountableTopology H]
    (K : AddSubgroup H) (hK : IsOpen (K : Set H)) : Countable (H ⧸ K) := by
  classical
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense H
  refine Set.countable_univ_iff.mp ((hD_count.image QuotientAddGroup.mk).mono fun q _ ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨d, ⟨k, hk, hxk⟩, hdD⟩ :=
    hD_dense.inter_open_nonempty _ (hK.vadd x) ⟨x, ⟨0, K.zero_mem, by simp⟩⟩
  dsimp only at hxk; rw [vadd_eq_add] at hxk
  refine ⟨d, hdD, QuotientAddGroup.eq.mpr ?_⟩
  rw [← hxk]; simpa [neg_add_rev, add_comm, add_left_comm] using K.neg_mem hk

variable [∀ i, IsTopologicalAddGroup (G i)]

private noncomputable def addAwayHomeomorph (U : ∀ i, AddSubgroup (G i))
    {I₀ : Set ι} (hI₀ : I₀.Finite) (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) :
    RestrictedProductAddGroup U ≃ₜ+
      (∀ i : I₀, G i) × RestrictedProductAddGroupAway I₀ U where
  toAddEquiv := addAwayDecomposition I₀ hI₀ U
  continuous_toFun := continuous_addAwayDecomposition I₀ hI₀ U
  continuous_invFun := continuous_addAwayDecomposition_symm I₀ hI₀ U hUo

/-- A restricted product of topological additive abelian groups whose reference subgroups are open
outside a finite set `I₀` is a topological additive group. -/
theorem isTopologicalAddGroup_restrictedProductAddGroup (U : ∀ i, AddSubgroup (G i))
    {I₀ : Set ι} (hI₀ : I₀.Finite) (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) :
    IsTopologicalAddGroup (RestrictedProductAddGroup U) := by
  have _ : Fact (∀ j : {i // i ∉ I₀}, IsOpen (U j.1 : Set (G j.1))) := ⟨fun j ↦ hUo j.1 j.2⟩
  let e := addAwayHomeomorph U hI₀ hUo
  have _ : ContinuousAdd (RestrictedProductAddGroup U) := ⟨by
    convert e.continuous_invFun.comp
      ((e.continuous_toFun.comp continuous_fst).add (e.continuous_toFun.comp continuous_snd))
      using 1
    funext p; simp⟩
  have _ : ContinuousNeg (RestrictedProductAddGroup U) := ⟨by
    convert e.continuous_invFun.comp e.continuous_toFun.neg using 1
    funext x; simp⟩
  exact {}

private lemma away_secondCountable [Countable ι] [∀ i, SecondCountableTopology (G i)]
    {S : Set ι} (U : ∀ i, AddSubgroup (G i)) (hUo : ∀ i ∉ S, IsOpen (U i : Set (G i))) :
    SecondCountableTopology (RestrictedProductAddGroupAway S U) := by
  classical
  let U' : ∀ j : {i // i ∉ S}, AddSubgroup (G j.1) := fun j ↦ U j.1
  have _ : Fact (∀ j : {i // i ∉ S}, IsOpen (U' j : Set (G j.1))) := ⟨fun j ↦ hUo j.1 j.2⟩
  have _ (j : {i // i ∉ S}) : SecondCountableTopology (U' j) :=
    IsInducing.subtypeVal.secondCountableTopology
  let K := integralAddSubgroup U'
  have hK_open : IsOpen (K : Set (RestrictedProductAddGroupAway S U)) :=
    isOpen_integralAddSubgroup U' fun j ↦ hUo j.1 j.2
  have _ : SecondCountableTopology K := (integralAddSubgroupHomeomorph U').secondCountableTopology
  let toCoset : RestrictedProductAddGroupAway S U → Finset (Σ j : {i // i ∉ S}, G j.1 ⧸ U j.1) :=
    fun x ↦ x.2.toFinset.image fun j ↦ ⟨j, QuotientAddGroup.mk (x j)⟩
  have _ (j : {i // i ∉ S}) : Countable (G j.1 ⧸ U j.1) :=
    countable_quotient_open_subgroup (U j.1) (hUo j.1 j.2)
  have _ : Countable (Finset (Σ j : {i // i ∉ S}, G j.1 ⧸ U j.1)) := countable_finset
  choose rep hrep using fun q : Set.range toCoset ↦ q.2
  let cover (q : Set.range toCoset) : Set (RestrictedProductAddGroupAway S U) :=
    rep q +ᵥ (K : Set (RestrictedProductAddGroupAway S U))
  have hcover_eq : ⋃ q, cover q = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨⟨toCoset x, x, rfl⟩, ?_⟩
    set q : Set.range toCoset := ⟨toCoset x, x, rfl⟩
    have hq : toCoset (rep q) = toCoset x := hrep q
    refine ⟨x - rep q, (mem_integralAddSubgroup U' _).mpr fun j ↦ ?_, by simp⟩
    rw [RestrictedProduct.sub_apply]
    by_cases hxj : x j ∈ U j.1
    · by_cases hrj : rep q j ∈ U j.1
      · exact (U j.1).sub_mem hxj hrj
      · have hmem : (⟨j, QuotientAddGroup.mk (rep q j)⟩ : Σ j : {i // i ∉ S}, G j.1 ⧸ U j.1) ∈
            toCoset x := hq ▸ Finset.mem_image.mpr ⟨j, (Set.Finite.mem_toFinset _).mpr hrj, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨_, hj', hpair⟩
        cases congrArg Sigma.fst hpair
        exact ((Set.Finite.mem_toFinset _).mp hj' hxj).elim
    · have hmem : (⟨j, QuotientAddGroup.mk (x j)⟩ : Σ j : {i // i ∉ S}, G j.1 ⧸ U j.1) ∈
          toCoset (rep q) :=
        hq.symm ▸ Finset.mem_image.mpr ⟨j, (Set.Finite.mem_toFinset _).mpr hxj, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨_, _, hpair⟩
      have hmk : (QuotientAddGroup.mk (rep q j) : G j.1 ⧸ U j.1) = QuotientAddGroup.mk (x j) := by
        rcases Sigma.mk.inj_iff.mp hpair with ⟨rfl, hsnd⟩; exact eq_of_heq hsnd
      simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp hmk
  have _ (q : Set.range toCoset) : SecondCountableTopology (cover q) := by
    let f : cover q → K := fun x ↦ ⟨-rep q + x.1, by
      rcases x.2 with ⟨k, hk, hkx⟩; dsimp only at hkx; rw [vadd_eq_add] at hkx
      simpa [← hkx] using hk⟩
    exact (IsInducing.subtypeVal.of_comp_iff.mp
      ((Homeomorph.addLeft (-rep q)).isInducing.comp IsInducing.subtypeVal) :
        IsInducing f).secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun q ↦ hK_open.vadd (rep q)) hcover_eq

/-- A countable restricted product of second-countable topological additive abelian groups whose
reference subgroups are open outside a finite set `I₀` is second-countable. -/
theorem secondCountableTopology_restrictedProductAddGroup [Countable ι]
    [∀ i, SecondCountableTopology (G i)] (U : ∀ i, AddSubgroup (G i))
    {I₀ : Set ι} (hI₀ : I₀.Finite) (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) :
    SecondCountableTopology (RestrictedProductAddGroup U) := by
  have _ := away_secondCountable U hUo
  exact (addAwayHomeomorph U hI₀ hUo).toHomeomorph.isInducing.secondCountableTopology

/-- A restricted product of locally compact topological additive abelian groups whose reference
subgroups are compact and open outside a finite set `I₀` is locally compact. -/
theorem locallyCompactSpace_restrictedProductAddGroup [∀ i, LocallyCompactSpace (G i)]
    (U : ∀ i, AddSubgroup (G i)) {I₀ : Set ι} (hI₀ : I₀.Finite)
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i))) :
    LocallyCompactSpace (RestrictedProductAddGroup U) := by
  have _ : Finite I₀ := hI₀.to_subtype
  have _ : Fact (∀ j : {i // i ∉ I₀}, IsOpen (U j.1 : Set (G j.1))) := ⟨fun j ↦ hUo j.1 j.2⟩
  have _ : LocallyCompactSpace (RestrictedProductAddGroupAway I₀ U) :=
    RestrictedProduct.locallyCompactSpace_of_addGroup (fun j : {i // i ∉ I₀} ↦ G j.1)
      (B := fun j : {i // i ∉ I₀} ↦ U j.1) (Eventually.of_forall fun j ↦ hUc j.1 j.2)
  exact (addAwayHomeomorph U hI₀ hUo).toHomeomorph.isClosedEmbedding.locallyCompactSpace

/-- A countable restricted product of locally compact second-countable topological additive abelian
groups whose reference subgroups are compact and open outside a finite set `I₀` is σ-compact. -/
theorem sigmaCompactSpace_restrictedProductAddGroup [Countable ι]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    (U : ∀ i, AddSubgroup (G i)) {I₀ : Set ι} (hI₀ : I₀.Finite)
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i))) :
    SigmaCompactSpace (RestrictedProductAddGroup U) := by
  have _ := locallyCompactSpace_restrictedProductAddGroup U hI₀ hUo hUc
  have _ := secondCountableTopology_restrictedProductAddGroup U hI₀ hUo
  infer_instance

/-- A countable restricted product of locally compact, Hausdorff, second-countable topological
additive abelian groups whose reference subgroups are compact and open outside a finite set `I₀`
is Polish. -/
theorem polishSpace_restrictedProductAddGroup [Countable ι]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
    (U : ∀ i, AddSubgroup (G i)) {I₀ : Set ι} (hI₀ : I₀.Finite)
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i))) :
    PolishSpace (RestrictedProductAddGroup U) := by
  have _ := locallyCompactSpace_restrictedProductAddGroup U hI₀ hUo hUc
  have _ := secondCountableTopology_restrictedProductAddGroup U hI₀ hUo
  exact polishSpace_of_locallyCompact_secondCountable

end RestrictedProductTopology

section PrincipalStages

variable {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]

/-- The principal-stage subgroup consisting of elements whose coordinates outside `J` lie in
`U i`. -/
def restrictedAddStageSubgroup (J : Set ι) (U : ∀ i, AddSubgroup (G i)) :
    AddSubgroup (RestrictedProductAddGroup U) where
  carrier := {x | ∀ i ∉ J, x i ∈ U i}
  zero_mem' i _ := (U i).zero_mem
  add_mem' hx hy i hi := (U i).add_mem (hx i hi) (hy i hi)
  neg_mem' hx i hi := (U i).neg_mem (hx i hi)

@[simp] theorem mem_restrictedAddStageSubgroup (J : Set ι) (U : ∀ i, AddSubgroup (G i))
    (x : RestrictedProductAddGroup U) :
    x ∈ restrictedAddStageSubgroup J U ↔ ∀ i ∉ J, x i ∈ U i := Iff.rfl

variable [∀ i, TopologicalSpace (G i)]

/-- For any finite set `J` outside which `U i` is open, `restrictedAddStageSubgroup J U` is open
in `RestrictedProductAddGroup U`. -/
theorem isOpen_restrictedAddStageSubgroup {J : Set ι} (hJ : J.Finite)
    (U : ∀ i, AddSubgroup (G i)) (hUo : ∀ i ∉ J, IsOpen (U i : Set (G i))) :
    IsOpen (restrictedAddStageSubgroup J U : Set (RestrictedProductAddGroup U)) := by
  let U' : ∀ j : {i // i ∉ J}, AddSubgroup (G j.1) := fun j ↦ U j.1
  have h_pre : (addAwayDecomposition J hJ U) ⁻¹'
      ((Set.univ : Set (∀ i : J, G i)) ×ˢ
        (integralAddSubgroup U' : Set (RestrictedProductAddGroupAway J U))) =
      (restrictedAddStageSubgroup J U : Set (RestrictedProductAddGroup U)) := by
    ext x; simp [Set.mem_prod, mem_integralAddSubgroup, U']
  rw [← h_pre]
  exact (isOpen_univ.prod (isOpen_integralAddSubgroup U' fun j ↦ hUo j.1 j.2)).preimage
    (continuous_addAwayDecomposition J hJ U)

section StageEquiv

variable (J : Set ι) (hJ : J.Finite) (U : ∀ i, AddSubgroup (G i))

/-- Topological additive group isomorphism between the principal-stage subgroup for a finite set
`J` and `(∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)`. -/
noncomputable def restrictedAddStageEquiv :
    restrictedAddStageSubgroup J U ≃ₜ+ (∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1) :=
  let _ : DecidablePred (· ∈ J) := Classical.decPred _
  have h_emb : IsEmbedding (fun x : restrictedAddStageSubgroup J U ↦
      ((x : RestrictedProductAddGroup U) : ∀ i, G i)) :=
    isEmbedding_restrictedProduct_coe_comp (le_principal_iff.mpr hJ.compl_mem_cofinite)
      IsEmbedding.subtypeVal fun x i hi ↦ x.2 i hi
  let inv : (∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1) → restrictedAddStageSubgroup J U :=
    fun p ↦
      ⟨⟨fun i ↦ if hi : i ∈ J then p.1 ⟨i, hi⟩ else (p.2 ⟨i, hi⟩ : G i),
        Filter.eventually_cofinite.mpr (hJ.subset fun i hi ↦ by
          by_contra hnot; exact hi (by simp [hnot]))⟩,
        fun i hi ↦ by simp [hi]⟩
  { toFun := fun x ↦
      (fun i : J ↦ (x : RestrictedProductAddGroup U) i.1,
        fun j : {i // i ∉ J} ↦ ⟨(x : RestrictedProductAddGroup U) j.1, x.2 j.1 j.2⟩)
    invFun := inv
    left_inv := fun _ ↦ Subtype.ext (by ext i; by_cases hi : i ∈ J <;> simp [inv])
    right_inv := fun _ ↦ by
      ext i
      · simp [inv]
      · simp [inv, i.2]
    map_add' := fun _ _ ↦ rfl
    continuous_toFun :=
      (continuous_pi fun i ↦ (continuous_apply i.1).comp h_emb.continuous).prodMk
        (continuous_pi fun j ↦ ((continuous_apply j.1).comp h_emb.continuous).subtype_mk _)
    continuous_invFun := h_emb.continuous_iff.mpr <| continuous_pi fun i ↦ by
      by_cases hi : i ∈ J
      · convert (continuous_apply (⟨i, hi⟩ : J)).comp continuous_fst using 1
        ext p; simp [inv, hi]
      · have h2 : Continuous (fun p : (∀ k : J, G k) × (∀ j : {k // k ∉ J}, U j.1) ↦
            (p.2 ⟨i, hi⟩ : G i)) :=
          continuous_subtype_val.comp
            ((continuous_apply (⟨i, hi⟩ : {k // k ∉ J})).comp continuous_snd)
        convert h2 using 1
        ext p; simp [inv, hi] }

/-- Explicit formula for `restrictedAddStageEquiv J hJ U`. -/
theorem restrictedAddStageEquiv_apply (x : restrictedAddStageSubgroup J U) :
    restrictedAddStageEquiv J hJ U x =
      (fun i : J ↦ (x : RestrictedProductAddGroup U) i.1,
        fun j : {i // i ∉ J} ↦ ⟨(x : RestrictedProductAddGroup U) j.1, x.2 j.1 j.2⟩) := rfl

@[simp] theorem restrictedAddStageEquiv_apply_fst (x : restrictedAddStageSubgroup J U) (i : J) :
    (restrictedAddStageEquiv J hJ U x).1 i = (x : RestrictedProductAddGroup U) i.1 := rfl

@[simp] theorem restrictedAddStageEquiv_apply_snd (x : restrictedAddStageSubgroup J U)
    (j : {i // i ∉ J}) :
    ((restrictedAddStageEquiv J hJ U x).2 j : G j.1) = (x : RestrictedProductAddGroup U) j.1 := rfl

@[simp] theorem restrictedAddStageEquiv_symm_apply_of_mem
    (p : (∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)) {i : ι} (hi : i ∈ J) :
    (((restrictedAddStageEquiv J hJ U).symm p : restrictedAddStageSubgroup J U) :
      RestrictedProductAddGroup U) i = p.1 ⟨i, hi⟩ :=
  congrFun (congrArg Prod.fst ((restrictedAddStageEquiv J hJ U).apply_symm_apply p)) ⟨i, hi⟩

@[simp] theorem restrictedAddStageEquiv_symm_apply_of_notMem
    (p : (∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)) {i : ι} (hi : i ∉ J) :
    (((restrictedAddStageEquiv J hJ U).symm p : restrictedAddStageSubgroup J U) :
      RestrictedProductAddGroup U) i = (p.2 ⟨i, hi⟩ : G i) :=
  congrArg Subtype.val
    (congrFun (congrArg Prod.snd ((restrictedAddStageEquiv J hJ U).apply_symm_apply p)) ⟨i, hi⟩)

/-- Canonical additive homomorphism embedding `(∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)` into
`RestrictedProductAddGroup U`. -/
noncomputable def restrictedAddStageEmbed :
    ((∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)) →+ RestrictedProductAddGroup U :=
  (restrictedAddStageSubgroup J U).subtype.comp
    (restrictedAddStageEquiv J hJ U).symm.toAddEquiv.toAddMonoidHom

@[simp] theorem restrictedAddStageEmbed_apply (p : (∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)) :
    restrictedAddStageEmbed J hJ U p =
      ((restrictedAddStageEquiv J hJ U).symm p : RestrictedProductAddGroup U) := rfl

/-- The range of `restrictedAddStageEmbed J hJ U` is `restrictedAddStageSubgroup J U`. -/
theorem range_restrictedAddStageEmbed :
    Set.range (restrictedAddStageEmbed J hJ U) =
      (restrictedAddStageSubgroup J U : Set (RestrictedProductAddGroup U)) := by
  ext x
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ ((restrictedAddStageEquiv J hJ U).symm p).2, fun hx ↦
    ⟨restrictedAddStageEquiv J hJ U ⟨x, hx⟩, ?_⟩⟩
  rw [restrictedAddStageEmbed_apply, ContinuousAddEquiv.symm_apply_apply]

end StageEquiv

/-- When `U i` is open outside a finite set `J`, `restrictedAddStageEmbed J hJ U` is an open
embedding. -/
theorem isOpenEmbedding_restrictedAddStageEmbed {J : Set ι} (hJ : J.Finite)
    (U : ∀ i, AddSubgroup (G i)) (hUo : ∀ i ∉ J, IsOpen (U i : Set (G i))) :
    IsOpenEmbedding (restrictedAddStageEmbed J hJ U) :=
  (isOpen_restrictedAddStageSubgroup hJ U hUo).isOpenEmbedding_subtypeVal.comp
    (restrictedAddStageEquiv J hJ U).symm.toHomeomorph.isOpenEmbedding

/-- Under Borel σ-algebras and countable second-countable factors, `restrictedAddStageEmbed J hJ U`
is a measurable embedding whenever `U i` is open outside `J`. -/
theorem measurableEmbedding_restrictedAddStageEmbed [Countable ι]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {J : Set ι} (hJ : J.Finite) (U : ∀ i, AddSubgroup (G i))
    [MeasurableSpace (RestrictedProductAddGroup U)] [BorelSpace (RestrictedProductAddGroup U)]
    (hUo : ∀ i ∉ J, IsOpen (U i : Set (G i))) :
    MeasurableEmbedding (restrictedAddStageEmbed J hJ U) := by
  have _ (j : {i // i ∉ J}) : SecondCountableTopology (U j.1) :=
    IsInducing.subtypeVal.secondCountableTopology
  exact (isOpenEmbedding_restrictedAddStageEmbed hJ U hUo).measurableEmbedding

end PrincipalStages

end

public section

section RestrictedProductHaar

private lemma isAddHaarMeasure_infinitePi {κ : Type*} [Countable κ] {K : κ → Type*}
    [∀ k, AddCommGroup (K k)] [∀ k, TopologicalSpace (K k)] [∀ k, IsTopologicalAddGroup (K k)]
    [∀ k, CompactSpace (K k)] [∀ k, SecondCountableTopology (K k)]
    [∀ k, MeasurableSpace (K k)] [∀ k, BorelSpace (K k)]
    (ρ : ∀ k, Measure (K k)) [∀ k, (ρ k).IsAddLeftInvariant]
    [∀ k, IsProbabilityMeasure (ρ k)] : (Measure.infinitePi ρ).IsAddHaarMeasure := by
  have _ : (Measure.infinitePi ρ).IsAddLeftInvariant := ⟨fun a ↦ by
    have hfun : (fun x : ∀ k, K k ↦ a + x) = fun x k ↦ a k + x k := rfl
    rw [hfun, Measure.infinitePi_map_pi ρ fun k ↦ measurable_const_add (a k)]
    exact congrArg Measure.infinitePi
      (funext fun k ↦ IsAddLeftInvariant.map_add_left_eq_self (μ := ρ k) (a k))⟩
  exact isAddHaarMeasure_of_isCompact_nonempty_interior (Measure.infinitePi ρ) Set.univ
    isCompact_univ (by simp) (by simp) (by simp)

private lemma finprod_tail_split {ι : Type*} (f : ι → ℝ≥0∞) {J M : Set ι} [DecidablePred (· ∈ J)]
    (hM : M.Finite) (hJM : J ⊆ M) [Fintype M] (hf : (Function.mulSupport f).Finite) :
    (∏ m ∈ Finset.univ.filter (fun m : M ↦ m.1 ∉ J), f m.1) * (∏ᶠ k : {i // i ∉ M}, f k.1) =
      ∏ᶠ j : {i // i ∉ J}, f j.1 := by
  classical
  let A : Finset ι := (hM.union hf).toFinset
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := A.subtype (· ∉ J))
      (fun _ hj ↦ Finset.mem_subtype.mpr ((Set.Finite.mem_toFinset _).mpr (Or.inr hj))),
    finprod_eq_prod_of_mulSupport_subset _ (s := A.subtype (· ∉ M))
      (fun _ hk ↦ Finset.mem_subtype.mpr ((Set.Finite.mem_toFinset _).mpr (Or.inr hk))),
    Finset.prod_subtype_eq_prod_filter, Finset.prod_subtype_eq_prod_filter]
  have hprod_diff : ∏ m ∈ Finset.univ.filter (fun m : M ↦ m.1 ∉ J), f m.1 =
      ∏ i ∈ A.filter (fun i ↦ i ∈ M ∧ i ∉ J), f i :=
    Finset.prod_bij (fun m _ ↦ m.1)
      (fun m hm ↦ Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Or.inl m.2), m.2, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_diff, ← Finset.prod_union]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.2⟩) (fun h2 ↦ ⟨h2.1, fun hiJ ↦ h2.2 (hJM hiJ)⟩),
      fun ⟨hiA, hiJ⟩ ↦ if hiM : i ∈ M then Or.inl ⟨hiA, hiM, hiJ⟩ else Or.inr ⟨hiA, hiM⟩⟩
  · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1

private lemma restrictedAddStageEmbed_image_box {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    {J : Set ι} (hJ : J.Finite) (U : ∀ i, AddSubgroup (G i)) (A : ∀ i : J, Set (G i.1)) :
    restrictedAddStageEmbed J hJ U '' ((Set.univ.pi A) ×ˢ Set.univ) =
      {x : RestrictedProductAddGroup U | (∀ i : J, x i.1 ∈ A i) ∧ ∀ i ∉ J, x i ∈ U i} := by
  ext x
  refine ⟨fun ⟨⟨a, b⟩, ⟨ha, _⟩, hx⟩ ↦ hx ▸ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hAx, hUx⟩ ↦
    ⟨restrictedAddStageEquiv J hJ U ⟨x, hUx⟩, ⟨fun i _ ↦ hAx i, trivial⟩, ?_⟩⟩
  · rw [restrictedAddStageEmbed_apply, restrictedAddStageEquiv_symm_apply_of_mem _ _ _ _ i.2]
    exact ha i trivial
  · rw [restrictedAddStageEmbed_apply, restrictedAddStageEquiv_symm_apply_of_notMem _ _ _ _ hi]
    exact (b ⟨i, hi⟩).2
  · rw [restrictedAddStageEmbed_apply, ContinuousAddEquiv.symm_apply_apply]

section StageMeasures

variable {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, MeasurableSpace (G i)]

private lemma measure_subgroup_ne_zero_ne_top {U : ∀ i, AddSubgroup (G i)} {I₀ : Set ι}
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure] {i : ι} (hi : i ∉ I₀) :
    μ i (U i : Set (G i)) ≠ 0 ∧ μ i (U i : Set (G i)) ≠ ⊤ :=
  ⟨((hUo i hi).measure_pos (μ i) ⟨0, (U i).zero_mem⟩).ne', (hUc i hi).measure_lt_top.ne⟩

private lemma tailFactor_ne_zero_ne_top {U : ∀ i, AddSubgroup (G i)} {I₀ J : Set ι}
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
    (hI₀J : I₀ ⊆ J) (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure]
    (hμ_ev : ∀ᶠ i in Filter.cofinite, μ i (U i : Set (G i)) = 1) :
    (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) ≠ 0 ∧
      (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) ≠ ⊤ := by
  classical
  have hsupp_fin : ({j : {i // i ∉ J} | μ j.1 (U j.1 : Set (G j.1)) ≠ 1}).Finite :=
    (Filter.mem_cofinite.mp hμ_ev).preimage Subtype.val_injective.injOn
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hsupp_fin.toFinset)
    fun j hj ↦ hsupp_fin.mem_toFinset.mpr hj]
  exact ⟨Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (measure_subgroup_ne_zero_ne_top hUo hUc μ fun h ↦ j.2 (hI₀J h)).1,
    ENNReal.prod_ne_top fun j _ ↦
      (measure_subgroup_ne_zero_ne_top hUo hUc μ fun h ↦ j.2 (hI₀J h)).2⟩

private lemma isProbabilityMeasure_unitSubgroup [∀ i, BorelSpace (G i)]
    {U : ∀ i, AddSubgroup (G i)} {I₀ : Set ι}
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure] {i : ι} (hi : i ∉ I₀) :
    IsProbabilityMeasure
      ((μ i (U i : Set (G i)))⁻¹ • (μ i).comap (Subtype.val : U i → G i)) := by
  have hemb : MeasurableEmbedding (Subtype.val : U i → G i) :=
    (hUo i hi).isOpenEmbedding_subtypeVal.measurableEmbedding
  have ⟨h0, htop⟩ := measure_subgroup_ne_zero_ne_top hUo hUc μ hi
  exact ⟨by rw [smul_apply, smul_eq_mul, Measure.comap_apply _ hemb.injective
      (fun _ ↦ hemb.measurableSet_image.mpr) _ .univ, Set.image_univ, Subtype.range_coe,
      ENNReal.inv_mul_cancel h0 htop]⟩

private noncomputable def stageMeasure (U : ∀ i, AddSubgroup (G i)) (μ : ∀ i, Measure (G i))
    (J : Set ι) [Fintype J] : Measure ((∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)) :=
  (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) •
    ((Measure.pi fun i : J ↦ μ i.1).prod
      (Measure.infinitePi fun j : {i // i ∉ J} ↦
        (μ j.1 (U j.1 : Set (G j.1)))⁻¹ • (μ j.1).comap Subtype.val))

private lemma stageMeasure_box [∀ i, BorelSpace (G i)] {U : ∀ i, AddSubgroup (G i)} {I₀ J : Set ι}
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
    (hI₀J : I₀ ⊆ J) [Fintype J] (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure]
    [∀ i, SigmaFinite (μ i)] (A : ∀ i : J, Set (G i.1)) :
    stageMeasure U μ J ((Set.univ.pi A) ×ˢ Set.univ) =
      (∏ i : J, μ i.1 (A i)) * (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) := by
  have _ (j : {i // i ∉ J}) : IsProbabilityMeasure
      ((μ j.1 (U j.1 : Set (G j.1)))⁻¹ • (μ j.1).comap (Subtype.val : U j.1 → G j.1)) :=
    isProbabilityMeasure_unitSubgroup hUo hUc μ fun h ↦ j.2 (hI₀J h)
  rw [stageMeasure, smul_apply, smul_eq_mul, Measure.prod_prod, Measure.pi_pi, measure_univ,
    mul_one, mul_comm]

end StageMeasures

variable {ι : Type*} {G : ι → Type*} [Countable ι]
  [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalAddGroup (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

private lemma isAddHaarMeasure_stageMeasure {U : ∀ i, AddSubgroup (G i)} {I₀ J : Set ι}
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
    (hI₀J : I₀ ⊆ J) [Fintype J] (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure]
    (hμ_ev : ∀ᶠ i in Filter.cofinite, μ i (U i : Set (G i)) = 1) :
    (stageMeasure U μ J).IsAddHaarMeasure := by
  have _ (j : {i // i ∉ J}) : SecondCountableTopology (U j.1) :=
    IsInducing.subtypeVal.secondCountableTopology
  have _ (j : {i // i ∉ J}) : CompactSpace (U j.1) :=
    isCompact_iff_compactSpace.mp (hUc j.1 fun h ↦ j.2 (hI₀J h))
  have _ (j : {i // i ∉ J}) :
      ((μ j.1 (U j.1 : Set (G j.1)))⁻¹ •
        (μ j.1).comap (Subtype.val : U j.1 → G j.1)).IsAddHaarMeasure := by
    have hj : j.1 ∉ I₀ := fun h ↦ j.2 (hI₀J h)
    have _ : ((μ j.1).comap (Subtype.val : U j.1 → G j.1)).IsAddHaarMeasure :=
      IsAddHaarMeasure.comap (mH := inferInstance) (μ j.1) (f := (U j.1).subtype)
        (hUo j.1 hj).isOpenEmbedding_subtypeVal
    have ⟨h0, htop⟩ := measure_subgroup_ne_zero_ne_top hUo hUc μ hj
    exact IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0)
  have _ (j : {i // i ∉ J}) : IsProbabilityMeasure
      ((μ j.1 (U j.1 : Set (G j.1)))⁻¹ • (μ j.1).comap (Subtype.val : U j.1 → G j.1)) :=
    isProbabilityMeasure_unitSubgroup hUo hUc μ fun h ↦ j.2 (hI₀J h)
  have _ : (Measure.infinitePi fun j : {i // i ∉ J} ↦ (μ j.1 (U j.1 : Set (G j.1)))⁻¹ •
      (μ j.1).comap (Subtype.val : U j.1 → G j.1)).IsAddHaarMeasure :=
    isAddHaarMeasure_infinitePi _
  have ⟨h0, htop⟩ := tailFactor_ne_zero_ne_top hUo hUc hI₀J μ hμ_ev
  exact IsAddHaarMeasure.smul _ h0 htop

private lemma restrictedAddHaar_exists (U : ∀ i, AddSubgroup (G i))
    [MeasurableSpace (RestrictedProductAddGroup U)] [BorelSpace (RestrictedProductAddGroup U)]
    {I₀ : Set ι} (hI₀ : I₀.Finite)
    (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure]
    (hμ_ev : ∀ᶠ i in Filter.cofinite, μ i (U i : Set (G i)) = 1) :
    let _ : Fintype I₀ := hI₀.fintype
    ∃ ν : Measure (RestrictedProductAddGroup U), ν.IsAddHaarMeasure ∧
      ν.comap (restrictedAddStageEmbed I₀ hI₀ U) = stageMeasure U μ I₀ := by
  let _ : Fintype I₀ := hI₀.fintype
  have _ := isTopologicalAddGroup_restrictedProductAddGroup U hI₀ hUo
  have _ := locallyCompactSpace_restrictedProductAddGroup U hI₀ hUo hUc
  have _ := secondCountableTopology_restrictedProductAddGroup U hI₀ hUo
  have _ (j : {i // i ∉ I₀}) : SecondCountableTopology (U j.1) :=
    IsInducing.subtypeVal.secondCountableTopology
  have _ (j : {i // i ∉ I₀}) : CompactSpace (U j.1) := isCompact_iff_compactSpace.mp (hUc j.1 j.2)
  let μ₀ : Measure (RestrictedProductAddGroup U) := Measure.addHaar
  have _ : (μ₀.comap (restrictedAddStageEmbed I₀ hI₀ U)).IsAddHaarMeasure :=
    IsAddHaarMeasure.comap (mH := inferInstance) μ₀ (f := restrictedAddStageEmbed I₀ hI₀ U)
      (isOpenEmbedding_restrictedAddStageEmbed hI₀ U hUo)
  have _ := isAddHaarMeasure_stageMeasure hUo hUc Subset.rfl μ hμ_ev
  set c : ℝ≥0 :=
    Measure.addHaarScalarFactor (stageMeasure U μ I₀) (μ₀.comap (restrictedAddStageEmbed I₀ hI₀ U))
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hsmul : stageMeasure U μ I₀ = (c : ℝ≥0∞) • μ₀.comap (restrictedAddStageEmbed I₀ hI₀ U) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  exact ⟨(c : ℝ≥0∞) • μ₀, IsAddHaarMeasure.nnreal_smul μ₀ hc_pos.ne',
    by rw [Measure.comap_smul, ← hsmul]⟩

section WithBaseSet

variable (U : ∀ i, AddSubgroup (G i))
  [MeasurableSpace (RestrictedProductAddGroup U)] [BorelSpace (RestrictedProductAddGroup U)]
  {I₀ : Set ι} (hI₀ : I₀.Finite)
  (hUo : ∀ i ∉ I₀, IsOpen (U i : Set (G i))) (hUc : ∀ i ∉ I₀, IsCompact (U i : Set (G i)))
  (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure]
  (hμ_ev : ∀ᶠ i in Filter.cofinite, μ i (U i : Set (G i)) = 1)

/-- Canonical restricted-product additive Haar measure on `RestrictedProductAddGroup U` associated
to local additive Haar measures `μ i` with `μ i (U i) = 1` for all but finitely many `i`. -/
noncomputable def restrictedAddHaar : Measure (RestrictedProductAddGroup U) :=
  (restrictedAddHaar_exists U hI₀ hUo hUc μ hμ_ev).choose

/-- The restricted-product measure `restrictedAddHaar` is an additive Haar measure. -/
theorem isAddHaarMeasure_restrictedAddHaar :
    (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).IsAddHaarMeasure :=
  (restrictedAddHaar_exists U hI₀ hUo hUc μ hμ_ev).choose_spec.1

/-- On every finite stage `J ⊇ I₀`, pulling back `restrictedAddHaar` along the open stage
embedding yields the product of the finite-stage Haar measure and the infinite probability product
measure on the tail, scaled by `∏ᶠ j ∉ J, μ j (U j)`. -/
theorem restrictedAddHaar_comap_stage {J : Set ι} (hJ : J.Finite) (hI₀J : I₀ ⊆ J) [Fintype J] :
    (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap (restrictedAddStageEmbed J hJ U) =
      (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) •
        ((Measure.pi fun i : J ↦ μ i.1).prod
          (Measure.infinitePi fun j : {i // i ∉ J} ↦
            (μ j.1 (U j.1 : Set (G j.1)))⁻¹ • (μ j.1).comap Subtype.val)) := by
  classical
  let _ : Fintype I₀ := hI₀.fintype
  have _ := isTopologicalAddGroup_restrictedProductAddGroup U hI₀ hUo
  have _ := secondCountableTopology_restrictedProductAddGroup U hI₀ hUo
  have _ (j : {i // i ∉ J}) : SecondCountableTopology (U j.1) :=
    IsInducing.subtypeVal.secondCountableTopology
  have _ (j : {i // i ∉ J}) : CompactSpace (U j.1) :=
    isCompact_iff_compactSpace.mp (hUc j.1 fun h ↦ j.2 (hI₀J h))
  have _ := isAddHaarMeasure_restrictedAddHaar U hI₀ hUo hUc μ hμ_ev
  have hUoJ : ∀ i ∉ J, IsOpen (U i : Set (G i)) := fun i hi ↦ hUo i fun h ↦ hi (hI₀J h)
  have _ : ((restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap
      (restrictedAddStageEmbed J hJ U)).IsAddHaarMeasure :=
    IsAddHaarMeasure.comap (mH := inferInstance) _ (f := restrictedAddStageEmbed J hJ U)
      (isOpenEmbedding_restrictedAddStageEmbed hJ U hUoJ)
  have _ := isAddHaarMeasure_stageMeasure hUo hUc hI₀J μ hμ_ev
  set c : ℝ≥0 := Measure.addHaarScalarFactor
    ((restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap (restrictedAddStageEmbed J hJ U))
    (stageMeasure U μ J)
  have hJ_smul : (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap
      (restrictedAddStageEmbed J hJ U) = (c : ℝ≥0∞) • stageMeasure U μ J :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let K : ∀ i : ι, PositiveCompacts (G i) := fun i ↦ Classical.arbitrary _
  let A₀ : ∀ i : I₀, Set (G i.1) := fun i ↦ interior (K i.1 : Set (G i.1))
  let AJ : ∀ j : J, Set (G j.1) :=
    fun j ↦ if j.1 ∈ I₀ then interior (K j.1 : Set (G j.1)) else (U j.1 : Set (G j.1))
  have hbox_eq : restrictedAddStageEmbed I₀ hI₀ U '' ((Set.univ.pi A₀) ×ˢ Set.univ) =
      restrictedAddStageEmbed J hJ U '' ((Set.univ.pi AJ) ×ˢ Set.univ) := by
    rw [restrictedAddStageEmbed_image_box, restrictedAddStageEmbed_image_box]
    ext x
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, fun i hi ↦ h2 i fun h ↦ hi (hI₀J h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [AJ, i.2] using h1 ⟨i.1, hI₀J i.2⟩, fun i hi ↦ ?_⟩⟩
    · by_cases hj : j.1 ∈ I₀ <;> [simpa [AJ, hj] using h1 ⟨j.1, hj⟩; simpa [AJ, hj] using h2 j.1 hj]
    · by_cases hiJ : i ∈ J <;> [simpa [AJ, hi] using h1 ⟨i, hiJ⟩; exact h2 i hiJ]
  have hemb₀ := measurableEmbedding_restrictedAddStageEmbed hI₀ U hUo
  have hembJ := measurableEmbedding_restrictedAddStageEmbed hJ U hUoJ
  have hI₀_eq : (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap
      (restrictedAddStageEmbed I₀ hI₀ U) = stageMeasure U μ I₀ :=
    (restrictedAddHaar_exists U hI₀ hUo hUc μ hμ_ev).choose_spec.2
  have hmeasAJ : ∀ j : J, MeasurableSet (AJ j) := fun j ↦ by
    by_cases hj : j.1 ∈ I₀
    · simpa [AJ, hj] using isOpen_interior.measurableSet
    · simpa [AJ, hj] using (hUo j.1 hj).measurableSet
  have hLHS : restrictedAddHaar U hI₀ hUo hUc μ hμ_ev
      (restrictedAddStageEmbed I₀ hI₀ U '' ((Set.univ.pi A₀) ×ˢ Set.univ)) =
      (∏ i : I₀, μ i.1 (A₀ i)) * (∏ᶠ j : {i // i ∉ I₀}, μ j.1 (U j.1 : Set (G j.1))) := by
    rw [← Measure.comap_apply _ hemb₀.injective (fun _ ↦ hemb₀.measurableSet_image.mpr) _
        ((MeasurableSet.univ_pi fun _ ↦ isOpen_interior.measurableSet).prod MeasurableSet.univ),
      hI₀_eq, stageMeasure_box hUo hUc Subset.rfl μ]
  have hRHS : restrictedAddHaar U hI₀ hUo hUc μ hμ_ev
      (restrictedAddStageEmbed J hJ U '' ((Set.univ.pi AJ) ×ˢ Set.univ)) =
      (c : ℝ≥0∞) * ((∏ i : I₀, μ i.1 (A₀ i)) *
        (∏ᶠ j : {i // i ∉ I₀}, μ j.1 (U j.1 : Set (G j.1)))) := by
    rw [← Measure.comap_apply _ hembJ.injective (fun _ ↦ hembJ.measurableSet_image.mpr) _
        ((MeasurableSet.univ_pi hmeasAJ).prod MeasurableSet.univ),
      hJ_smul, smul_apply, smul_eq_mul, stageMeasure_box hUo hUc hI₀J μ,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : J ↦ j.1 ∈ I₀)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : J ↦ j.1 ∈ I₀), μ j.1 (AJ j) =
        ∏ i : I₀, μ i.1 (A₀ i) :=
      Finset.prod_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : I₀ → ι) h))
        (fun i _ ↦ ⟨⟨i.1, hI₀J i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun j hj ↦ by simp [AJ, (Finset.mem_filter.mp hj).2, A₀])
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : J ↦ j.1 ∉ I₀), μ j.1 (AJ j) =
        ∏ j ∈ Finset.univ.filter (fun j : J ↦ j.1 ∉ I₀), μ j.1 (U j.1 : Set (G j.1)) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [AJ, (Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_assoc,
      finprod_tail_split (fun i ↦ μ i (U i : Set (G i))) hJ hI₀J (Filter.mem_cofinite.mp hμ_ev)]
  have hc1 : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun (i : I₀) _ ↦
          (isOpen_interior.measure_pos (μ i.1) (K i.1).interior_nonempty).ne')
        (tailFactor_ne_zero_ne_top hUo hUc Subset.rfl μ hμ_ev).1)
      (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun (i : I₀) _ ↦
          ((measure_mono interior_subset).trans_lt (K i.1).isCompact.measure_lt_top).ne)
        (tailFactor_ne_zero_ne_top hUo hUc Subset.rfl μ hμ_ev).2)).mp
      (by rw [one_mul, ← hRHS, ← hbox_eq, hLHS])
  change (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap (restrictedAddStageEmbed J hJ U) =
    stageMeasure U μ J
  rw [hJ_smul, hc1, one_smul]

/-- Special case of `restrictedAddHaar_comap_stage` when `μ i (U i) = 1` for every `i ∉ J`. -/
theorem restrictedAddHaar_comap_stage_of_eq_one {J : Set ι} (hJ : J.Finite) (hI₀J : I₀ ⊆ J)
    [Fintype J] (hμJ : ∀ i ∉ J, μ i (U i : Set (G i)) = 1) :
    (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev).comap (restrictedAddStageEmbed J hJ U) =
      (Measure.pi fun i : J ↦ μ i.1).prod
        (Measure.infinitePi fun j : {i // i ∉ J} ↦ (μ j.1).comap Subtype.val) := by
  have h1 : (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) = 1 :=
    finprod_eq_one_of_forall_eq_one fun j ↦ hμJ j.1 j.2
  rw [restrictedAddHaar_comap_stage U hI₀ hUo hUc μ hμ_ev hJ hI₀J, h1, one_smul]
  congr 2; ext j; simp [hμJ j.1 j.2]

/-- The restricted-product Haar measure of a measurable finite-stage box
`{x | (∀ i : J, x i ∈ A i) ∧ ∀ i ∉ J, x i ∈ U i}` is `(∏ i : J, μ i (A i)) * ∏ᶠ j ∉ J, μ j (U j)`.
-/
theorem restrictedAddHaar_box {J : Set ι} (hJ : J.Finite) (hI₀J : I₀ ⊆ J) [Fintype J]
    (A : ∀ i : J, Set (G i.1)) (hA : ∀ i, MeasurableSet (A i)) :
    restrictedAddHaar U hI₀ hUo hUc μ hμ_ev
        {x | (∀ i : J, x i.1 ∈ A i) ∧ ∀ i ∉ J, x i ∈ U i} =
      (∏ i : J, μ i.1 (A i)) * (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) := by
  have hemb := measurableEmbedding_restrictedAddStageEmbed hJ U fun i hi ↦ hUo i fun h ↦ hi (hI₀J h)
  rw [← restrictedAddStageEmbed_image_box hJ U A,
    ← Measure.comap_apply _ hemb.injective (fun _ ↦ hemb.measurableSet_image.mpr) _
      ((MeasurableSet.univ_pi hA).prod MeasurableSet.univ),
    restrictedAddHaar_comap_stage U hI₀ hUo hUc μ hμ_ev hJ hI₀J]
  exact stageMeasure_box hUo hUc hI₀J μ A

/-- Uniqueness of the restricted-product Haar measure: any additive Haar measure on
`RestrictedProductAddGroup U` whose pullback along `restrictedAddStageEmbed J hJ U` agrees with
the stage Radon product formula at some finite stage `J ⊇ I₀` coincides with `restrictedAddHaar`.
-/
theorem restrictedAddHaar_unique {ν : Measure (RestrictedProductAddGroup U)} [ν.IsAddHaarMeasure]
    {J : Set ι} (hJ : J.Finite) (hI₀J : I₀ ⊆ J) [Fintype J]
    (hν : ν.comap (restrictedAddStageEmbed J hJ U) =
      (∏ᶠ j : {i // i ∉ J}, μ j.1 (U j.1 : Set (G j.1))) •
        ((Measure.pi fun i : J ↦ μ i.1).prod
          (Measure.infinitePi fun j : {i // i ∉ J} ↦
            (μ j.1 (U j.1 : Set (G j.1)))⁻¹ • (μ j.1).comap Subtype.val))) :
    ν = restrictedAddHaar U hI₀ hUo hUc μ hμ_ev := by
  have _ := isTopologicalAddGroup_restrictedProductAddGroup U hI₀ hUo
  have _ := locallyCompactSpace_restrictedProductAddGroup U hI₀ hUo hUc
  have _ := secondCountableTopology_restrictedProductAddGroup U hI₀ hUo
  have _ := isAddHaarMeasure_restrictedAddHaar U hI₀ hUo hUc μ hμ_ev
  have _ (j : {i // i ∉ J}) : CompactSpace (U j.1) :=
    isCompact_iff_compactSpace.mp (hUc j.1 fun h ↦ j.2 (hI₀J h))
  have _ := isAddHaarMeasure_stageMeasure hUo hUc hI₀J μ hμ_ev
  set c : ℝ≥0 := Measure.addHaarScalarFactor ν (restrictedAddHaar U hI₀ hUo hUc μ hμ_ev)
  have hsmul : ν = (c : ℝ≥0∞) • restrictedAddHaar U hI₀ hUo hUc μ hμ_ev :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let K : PositiveCompacts ((∀ i : J, G i) × (∀ j : {i // i ∉ J}, U j.1)) := Classical.arbitrary _
  have h1 : stageMeasure U μ J K = (c : ℝ≥0∞) * stageMeasure U μ J K := by
    have h := congrArg (fun m : Measure _ ↦ m K)
      (congrArg (Measure.comap (restrictedAddStageEmbed J hJ U)) hsmul)
    rw [Measure.comap_smul, restrictedAddHaar_comap_stage U hI₀ hUo hUc μ hμ_ev hJ hI₀J, hν] at h
    simpa only [stageMeasure, smul_apply, smul_eq_mul] using h
  have hc1 : (c : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj
    (measure_pos_of_nonempty_interior (stageMeasure U μ J) K.interior_nonempty).ne'
    K.isCompact.measure_lt_top.ne).mp (by rw [one_mul]; exact h1.symm)
  rw [hsmul, hc1, one_smul]

end WithBaseSet

/-- When all reference subgroups `U i` are compact and open, the restricted-product Haar measure
of the everywhere-integral subgroup is `∏ᶠ i, μ i (U i)`. -/
theorem restrictedAddHaar_integralAddSubgroup (U : ∀ i, AddSubgroup (G i))
    [MeasurableSpace (RestrictedProductAddGroup U)] [BorelSpace (RestrictedProductAddGroup U)]
    (hUo : ∀ i, IsOpen (U i : Set (G i))) (hUc : ∀ i, IsCompact (U i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsAddHaarMeasure]
    (hμ_ev : ∀ᶠ i in Filter.cofinite, μ i (U i : Set (G i)) = 1) :
    restrictedAddHaar U Set.finite_empty (fun i _ ↦ hUo i) (fun i _ ↦ hUc i) μ hμ_ev
        (integralAddSubgroup U : Set (RestrictedProductAddGroup U)) =
      ∏ᶠ i : ι, μ i (U i : Set (G i)) := by
  have hset : (integralAddSubgroup U : Set (RestrictedProductAddGroup U)) =
      {x | (∀ i : (∅ : Set ι), x i.1 ∈ (Set.univ : Set (G i.1))) ∧
        ∀ i ∉ (∅ : Set ι), x i ∈ U i} := by ext x; simp [mem_integralAddSubgroup]
  rw [hset, restrictedAddHaar_box U Set.finite_empty (fun i _ ↦ hUo i) (fun i _ ↦ hUc i)
    μ hμ_ev Set.finite_empty Subset.rfl (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact finprod_comp_equiv (Equiv.subtypeUnivEquiv fun i ↦ Set.notMem_empty i)
    (f := fun i ↦ μ i (U i : Set (G i)))

end RestrictedProductHaar

end

@[expose] public section

section QuotientHaar

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- The quotient measure on `G ⧸ Γ` obtained by restricting `μ` to a fundamental domain `𝓕` and
pushing forward along `QuotientAddGroup.mk`. -/
noncomputable def addQuotientHaarMeasure (Γ : AddSubgroup G) (μ : Measure G) (𝓕 : Set G) :
    Measure (G ⧸ Γ) := (μ.restrict 𝓕).map QuotientAddGroup.mk

/-- Definitional formula for `addQuotientHaarMeasure`. -/
theorem addQuotientHaarMeasure_def (Γ : AddSubgroup G) (μ : Measure G) (𝓕 : Set G) :
    addQuotientHaarMeasure Γ μ 𝓕 = (μ.restrict 𝓕).map QuotientAddGroup.mk := rfl

/-- The total mass of `addQuotientHaarMeasure Γ μ 𝓕` equals `μ 𝓕`. -/
theorem addQuotientHaarMeasure_univ (Γ : AddSubgroup G) (μ : Measure G) (𝓕 : Set G) :
    addQuotientHaarMeasure Γ μ 𝓕 Set.univ = μ 𝓕 := by
  have hmeas : Measurable (QuotientAddGroup.mk : G → G ⧸ Γ) :=
    measurable_quotient_mk' (s := AddAction.orbitRel Γ.op G)
  rw [addQuotientHaarMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

/-- Any measure `ν` on `G ⧸ Γ` satisfying `AddQuotientMeasureEqMeasurePreimage μ ν` has total
mass equal to `μ 𝓕` for any fundamental domain `𝓕`. -/
theorem addQuotientMeasureEqMeasurePreimage_univ {Γ : AddSubgroup G} {μ : Measure G} {𝓕 : Set G}
    (h𝓕 : IsAddFundamentalDomain Γ.op 𝓕 μ) (ν : Measure (G ⧸ Γ))
    [AddQuotientMeasureEqMeasurePreimage μ ν] : ν Set.univ = μ 𝓕 := by
  rw [h𝓕.addProjection_respects_measure ν]
  exact addQuotientHaarMeasure_univ Γ μ 𝓕

/-- Any two quotient measures on `G ⧸ Γ` satisfying `AddQuotientMeasureEqMeasurePreimage` with
respect to `μ` coincide once `Γ.op` admits a fundamental domain. -/
theorem addQuotientMeasureEqMeasurePreimage_unique {Γ : AddSubgroup G} {μ : Measure G}
    [HasAddFundamentalDomain Γ.op G μ] (ν₁ ν₂ : Measure (G ⧸ Γ))
    [AddQuotientMeasureEqMeasurePreimage μ ν₁] [AddQuotientMeasureEqMeasurePreimage μ ν₂] :
    ν₁ = ν₂ := AddQuotientMeasureEqMeasurePreimage.unique (ν := μ) ν₁ ν₂

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]

/-- For a countable subgroup `Γ` and an additive Haar measure `μ` with fundamental domain `𝓕`,
`addQuotientHaarMeasure Γ μ 𝓕` satisfies `AddQuotientMeasureEqMeasurePreimage`. -/
theorem addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure {Γ : AddSubgroup G}
    [Countable Γ] {μ : Measure G} [μ.IsAddHaarMeasure] {𝓕 : Set G}
    (h𝓕 : IsAddFundamentalDomain Γ.op 𝓕 μ) :
    AddQuotientMeasureEqMeasurePreimage μ (addQuotientHaarMeasure Γ μ 𝓕) := by
  refine ⟨fun t ht ↦ ?_⟩
  ext U hU
  have hmeas : Measurable (QuotientAddGroup.mk : G → G ⧸ Γ) :=
    measurable_quotient_mk' (s := AddAction.orbitRel Γ.op G)
  change (μ.restrict 𝓕).map QuotientAddGroup.mk U = (μ.restrict t).map QuotientAddGroup.mk U
  rw [Measure.map_apply hmeas hU, Measure.map_apply hmeas hU,
    Measure.restrict_apply (hmeas hU), Measure.restrict_apply (hmeas hU)]
  refine h𝓕.measure_set_eq ht (hmeas hU) fun g ↦ ?_
  ext x
  have hmk : QuotientAddGroup.mk (g +ᵥ x) = (QuotientAddGroup.mk x : G ⧸ Γ) :=
    Quotient.sound ⟨g, rfl⟩
  simp only [Set.mem_preimage, hmk]

variable [LocallyCompactSpace G] [SecondCountableTopology G]

/-- For a locally compact Hausdorff second-countable abelian group `G`, a countable subgroup `Γ`
with Hausdorff quotient `G ⧸ Γ`, and an additive Haar measure `μ` admitting a finite-volume
fundamental domain `𝓕`, `addQuotientHaarMeasure Γ μ 𝓕` is an additive Haar measure on `G ⧸ Γ`. -/
theorem isAddHaarMeasure_addQuotientHaarMeasure [T2Space G] {Γ : AddSubgroup G} [Countable Γ]
    [T2Space (G ⧸ Γ)] {μ : Measure G} [μ.IsAddHaarMeasure] {𝓕 : Set G}
    (h𝓕 : IsAddFundamentalDomain Γ.op 𝓕 μ) (htop : μ 𝓕 ≠ ∞) :
    (addQuotientHaarMeasure Γ μ 𝓕).IsAddHaarMeasure := by
  have _ : PolishSpace G := polishSpace_of_locallyCompact_secondCountable
  have _ : HasAddFundamentalDomain Γ.op G μ := h𝓕.hasAddFundamentalDomain μ
  have _ := addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure h𝓕
  have _ : IsFiniteMeasure (addQuotientHaarMeasure Γ μ 𝓕) :=
    ⟨by rw [addQuotientHaarMeasure_univ]; exact htop.lt_top⟩
  exact AddQuotientMeasureEqMeasurePreimage.addHaarMeasure_quotient μ

/-- Existence and uniqueness of the covolume-$1$ additive Haar measure on `G` relative to a
countable subgroup `Γ` admitting a fundamental domain `𝓕` of positive finite Haar measure; by
`addQuotientMeasureEqMeasurePreimage_univ`, this unique measure satisfies `ν 𝓕 = 1`. -/
theorem existsUnique_normalized_addHaar_of_isAddFundamentalDomain {Γ : AddSubgroup G}
    [Countable Γ] (μ₀ : Measure G) [μ₀.IsAddHaarMeasure] {𝓕 : Set G}
    (h𝓕 : ∀ μ : Measure G, μ.IsAddHaarMeasure → IsAddFundamentalDomain Γ.op 𝓕 μ)
    (h0 : μ₀ 𝓕 ≠ 0) (htop : μ₀ 𝓕 ≠ ∞) :
    ∃! ν : Measure G, ν.IsAddHaarMeasure ∧
      ∃ νq : Measure (G ⧸ Γ), AddQuotientMeasureEqMeasurePreimage ν νq ∧ νq Set.univ = 1 := by
  let ν : Measure G := (μ₀ 𝓕)⁻¹ • μ₀
  have hν : ν.IsAddHaarMeasure :=
    IsAddHaarMeasure.smul μ₀ (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0)
  refine ⟨ν, ⟨hν, addQuotientHaarMeasure Γ ν 𝓕,
    addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure (h𝓕 ν hν), ?_⟩, ?_⟩
  · rw [addQuotientHaarMeasure_univ]; simp [ν, ENNReal.inv_mul_cancel h0 htop]
  · rintro ν' ⟨hν', νq', hq', hq'1⟩
    set c : ℝ≥0 := Measure.addHaarScalarFactor ν' μ₀
    have hsmul : ν' = (c : ℝ≥0∞) • μ₀ := Measure.isAddLeftInvariant_eq_smul ν' μ₀
    have hν'𝓕 : ν' 𝓕 = 1 :=
      (addQuotientMeasureEqMeasurePreimage_univ (h𝓕 ν' hν') νq').symm.trans hq'1
    have hc : (c : ℝ≥0∞) * μ₀ 𝓕 = (μ₀ 𝓕)⁻¹ * μ₀ 𝓕 := by
      rw [ENNReal.inv_mul_cancel h0 htop, ← hν'𝓕, hsmul, smul_apply, smul_eq_mul]
    rw [hsmul, (ENNReal.mul_left_inj h0 htop).mp hc]

end QuotientHaar

end

end MeasureTheory.RestrictedHaar
