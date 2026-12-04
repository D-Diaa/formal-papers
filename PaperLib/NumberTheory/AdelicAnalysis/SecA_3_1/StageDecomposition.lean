module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.GlobalTamagawa

/-!
# Unimodularity, $S$-Local Polish Topology, and Open-Stage Decomposition

Establishes unimodularity of the global and $S$-local additive Tamagawa measures, the Hausdorff,
locally compact, $\sigma$-compact, second-countable, and Polish topology of the $S$-local adele
ring $\mathbb{A}_{F,S}$, and the open-stage Radon product decomposition of the global additive
Tamagawa measure on $\mathbb{A}_F$ at any finite set $S$ of finite places of a number field $F$.

## Main declarations

* Unimodularity and $S$-local Polish topology: `t2Space_sAdeleRing`,
  `locallyCompactSpace_sAdeleRing`, `sigmaCompactSpace_sAdeleRing`,
  `secondCountableTopology_sAdeleRing`, `polishSpace_sAdeleRing`,
  `isAddRightInvariant_additiveTamagawaMeasure`, `isAddRightInvariant_sAdditiveTamagawaMeasure`.
* Open-stage product decomposition: `adeleStageEquiv`, `adeleStageEquiv_apply_fst`,
  `adeleStageEquiv_apply_snd_val`, `adeleStageFactorEmbed`, `adeleStageFactorEmbed_apply`,
  `adeleStageFactorEmbed_fst`, `adeleStageFactorEmbed_snd_of_mem`,
  `adeleStageFactorEmbed_snd_of_notMem`, `range_adeleStageFactorEmbed`,
  `isOpenEmbedding_adeleStageFactorEmbed`, `measurableEmbedding_adeleStageFactorEmbed`,
  `stageTailMeasure`, `stageTailMeasure_def`, `isProbabilityMeasure_stageTailMeasure`,
  `isAddHaarMeasure_stageTailMeasure`, `additiveTamagawaMeasure_comap_stage`,
  `additiveTamagawaMeasure_comap_stage_of_contains_ramified`, `additiveTamagawaMeasure_stageBox`.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Chapter 5.
-/

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure NumberField Set TauCeti
  TauCeti.GlobalNumberFields TopologicalSpace Topology
open scoped ENNReal NNReal NumberField NumberField.AdeleRing NumberField.AdelicTamagawa
  Pointwise RestrictedProduct

namespace NumberField.AdelicTamagawa

section Helpers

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

end Helpers

@[expose] public section

/-! ### Unimodularity and $S$-Local Polish Topology -/

section UnimodularityAndSLocalTopology

variable (F : Type*) [Field F] [NumberField F]

/-- The $S$-local adele ring $\mathbb{A}_{F,S}$ is Hausdorff. -/
theorem t2Space_sAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) : T2Space (sAdeleRing F S) :=
  inferInstance

/-- The $S$-local adele ring $\mathbb{A}_{F,S}$ is locally compact. -/
theorem locallyCompactSpace_sAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) :
    LocallyCompactSpace (sAdeleRing F S) :=
  inferInstance

/-- The $S$-local adele ring $\mathbb{A}_{F,S}$ is $\sigma$-compact. -/
theorem sigmaCompactSpace_sAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SigmaCompactSpace (sAdeleRing F S) :=
  inferInstance

/-- The $S$-local adele ring $\mathbb{A}_{F,S}$ is second-countable. -/
@[scoped instance] theorem secondCountableTopology_sAdeleRing
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SecondCountableTopology (sAdeleRing F S) :=
  have _ := secondCountableTopology_infiniteAdeleRing F
  inferInstance

/-- The $S$-local adele ring $\mathbb{A}_{F,S}$ is a Polish space. -/
@[scoped instance] theorem polishSpace_sAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) :
    PolishSpace (sAdeleRing F S) :=
  MeasureTheory.RestrictedHaar.polishSpace_of_locallyCompact_secondCountable

/-- Being an additive Haar measure on the commutative group $\mathbb{A}_F$, the global additive
Tamagawa measure is also right-invariant (unimodular). -/
theorem isAddRightInvariant_additiveTamagawaMeasure
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    (additiveTamagawaMeasure F).IsAddRightInvariant :=
  inferInstance

/-- Being an additive Haar measure on the commutative group $\mathbb{A}_{F,S}$, the $S$-local
additive Tamagawa measure is also right-invariant (unimodular). -/
theorem isAddRightInvariant_sAdditiveTamagawaMeasure
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    (sAdditiveTamagawaMeasure F S).IsAddRightInvariant :=
  inferInstance

end UnimodularityAndSLocalTopology

/-! ### Open-Stage Product Decomposition of the Global Tamagawa Measure -/

section StageDecomposition

variable (F : Type*) [Field F] [NumberField F]

/-- Canonical topological additive group isomorphism splitting the open stage subgroup
$U_S \subset \mathbb{A}_F$ into the $S$-local adele ring $\mathbb{A}_{F,S}$ and the compact
product $\prod_{v \notin S} \mathcal{O}_{F_v}$. -/
noncomputable def adeleStageEquiv (S : Finset (HeightOneSpectrum (𝓞 F))) :
    adeleStageSubgroup F S ≃ₜ+
      sAdeleRing F S ×
        (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F) :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  let coord (p : sAdeleRing F S ×
        (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F))
      (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F :=
    if hv : v ∈ S then p.1.2 ⟨v, hv⟩ else (p.2 ⟨v, hv⟩ : v.adicCompletion F)
  let inv :
      sAdeleRing F S ×
          (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F) →
        adeleStageSubgroup F S :=
    fun p ↦
      ⟨(p.1.1, ⟨coord p, Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun v hv ↦ by
          change coord p v ∉ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) at hv
          by_contra hnot
          have hnot' : v ∉ S := hnot
          refine hv ?_
          dsimp only [coord]
          simp only [hnot', ↓reduceDIte, SetLike.mem_coe]
          exact (p.2 ⟨v, hnot'⟩).2)⟩),
        fun v hv ↦ by
          change coord p v ∈ v.adicCompletionIntegers F
          dsimp only [coord]
          simp only [hv, ↓reduceDIte]
          exact (p.2 ⟨v, hv⟩).2⟩
  have hfin_cont : Continuous fun x : adeleStageSubgroup F S ↦ (x : 𝔸[F]).2 :=
    continuous_snd.comp continuous_subtype_val
  have hinv_sInt : Continuous fun p : sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F) ↦
      (⟨(inv p : 𝔸[F]).2, FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v hv ↦ by
        have hv' : v ∉ S := hv
        change coord p v ∈ v.adicCompletionIntegers F
        dsimp only [coord]; simp only [hv', ↓reduceDIte]; exact (p.2 ⟨v, hv'⟩).2⟩ :
        FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) := by
    refine (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles (R := 𝓞 F) (K := F)
      (S := (S : Set (HeightOneSpectrum (𝓞 F)))) S.finite_toSet).continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    by_cases hv : v ∈ S
    · exact ((continuous_apply (⟨v, hv⟩ : S)).comp (continuous_snd.comp continuous_fst)).congr
        fun p ↦ by
          change p.1.2 ⟨v, hv⟩ = coord p v; dsimp only [coord]; simp only [hv, ↓reduceDIte]
    · exact ((continuous_subtype_val :
          Continuous (Subtype.val : v.adicCompletionIntegers F → v.adicCompletion F)).comp
        ((continuous_apply (⟨v, hv⟩ : {v : HeightOneSpectrum (𝓞 F) // v ∉ S})).comp
          continuous_snd)).congr
        fun p ↦ by
          change (p.2 ⟨v, hv⟩ : v.adicCompletion F) = coord p v
          dsimp only [coord]; simp only [hv, ↓reduceDIte]
  { toFun := fun x ↦
      (((x : 𝔸[F]).1, fun v : S ↦ (x : 𝔸[F]).2 v.1),
        fun v ↦ ⟨(x : 𝔸[F]).2 v.1, (mem_adeleStageSubgroup_iff F S _).mp x.2 v.1 v.2⟩)
    invFun := inv
    left_inv := fun x ↦ Subtype.ext <| Prod.ext rfl <|
      DFunLike.ext _ _ fun v ↦ by
        change coord _ v = (x : 𝔸[F]).2 v
        dsimp only [coord]
        by_cases hv : v ∈ S <;> simp only [hv, ↓reduceDIte]
    right_inv := fun p ↦ Prod.ext
      (Prod.ext rfl (funext fun v ↦ by
        change coord p v.1 = p.1.2 v; dsimp only [coord]; simp only [v.2, ↓reduceDIte]))
      (funext fun v ↦ Subtype.ext (by
        change coord p v.1 = (p.2 v : v.1.adicCompletion F)
        dsimp only [coord]; simp only [v.2, ↓reduceDIte]))
    map_add' := fun _ _ ↦ rfl
    continuous_toFun :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_pi fun v ↦ (RestrictedProduct.continuous_eval v.1).comp hfin_cont)).prodMk
        (continuous_pi fun v ↦
          ((RestrictedProduct.continuous_eval v.1).comp hfin_cont).subtype_mk _)
    continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr <|
      (continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp hinv_sInt) }

@[simp] theorem adeleStageEquiv_apply_fst (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : adeleStageSubgroup F S) :
    (adeleStageEquiv F S x).1 = ((x : 𝔸[F]).1, fun v : S ↦ (x : 𝔸[F]).2 v.1) := rfl

@[simp] theorem adeleStageEquiv_apply_snd_val (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : adeleStageSubgroup F S) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    ((adeleStageEquiv F S x).2 v : v.1.adicCompletion F) = (x : 𝔸[F]).2 v.1 := rfl

/-- The open embedding of the $S$-local product decomposition
$\mathbb{A}_{F,S} \times \prod_{v \notin S} \mathcal{O}_{F_v}$ into $\mathbb{A}_F$ with image
$U_S$. -/
noncomputable def adeleStageFactorEmbed (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (sAdeleRing F S ×
        (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F)) →+
      𝔸[F] :=
  (adeleStageSubgroup F S).subtype.comp
    (adeleStageEquiv F S).symm.toAddEquiv.toAddMonoidHom

@[simp] theorem adeleStageFactorEmbed_apply (S : Finset (HeightOneSpectrum (𝓞 F)))
    (p : sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F)) :
    adeleStageFactorEmbed F S p = ((adeleStageEquiv F S).symm p : 𝔸[F]) := rfl

/-- The infinite coordinate of `adeleStageFactorEmbed F S p` is `p.1.1`. -/
theorem adeleStageFactorEmbed_fst (S : Finset (HeightOneSpectrum (𝓞 F)))
    (p : sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F)) :
    (adeleStageFactorEmbed F S p).1 = p.1.1 :=
  congrArg Prod.fst (congrArg Prod.fst ((adeleStageEquiv F S).apply_symm_apply p))

/-- At a finite place $v \in S$, `adeleStageFactorEmbed F S p` evaluates to the $S$-local finite
coordinate `p.1.2 ⟨v, hv⟩`. -/
theorem adeleStageFactorEmbed_snd_of_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (p : sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) :
    (adeleStageFactorEmbed F S p).2 v = p.1.2 ⟨v, hv⟩ :=
  congrFun (congrArg Prod.snd (congrArg Prod.fst ((adeleStageEquiv F S).apply_symm_apply p)))
    ⟨v, hv⟩

/-- At a finite place $v \notin S$, `adeleStageFactorEmbed F S p` evaluates to the tail integer
coordinate `p.2 ⟨v, hv⟩`. -/
theorem adeleStageFactorEmbed_snd_of_notMem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (p : sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    (adeleStageFactorEmbed F S p).2 v = (p.2 ⟨v, hv⟩ : v.adicCompletion F) :=
  congrArg Subtype.val
    (congrFun (congrArg Prod.snd ((adeleStageEquiv F S).apply_symm_apply p)) ⟨v, hv⟩)

/-- The range of `adeleStageFactorEmbed F S` is the open stage subgroup `adeleStageSubgroup F S`. -/
theorem range_adeleStageFactorEmbed (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Set.range (adeleStageFactorEmbed F S) = (adeleStageSubgroup F S : Set 𝔸[F]) := by
  ext a
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ ((adeleStageEquiv F S).symm p).2, fun ha ↦
    ⟨adeleStageEquiv F S ⟨a, ha⟩, ?_⟩⟩
  rw [adeleStageFactorEmbed_apply, ContinuousAddEquiv.symm_apply_apply]

/-- `adeleStageFactorEmbed F S` is an open embedding into $\mathbb{A}_F$. -/
theorem isOpenEmbedding_adeleStageFactorEmbed (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsOpenEmbedding (adeleStageFactorEmbed F S) :=
  (isOpen_adeleStageSubgroup F S).isOpenEmbedding_subtypeVal.comp
    (adeleStageEquiv F S).symm.toHomeomorph.isOpenEmbedding

/-- `adeleStageFactorEmbed F S` is a measurable embedding into $\mathbb{A}_F$. -/
theorem measurableEmbedding_adeleStageFactorEmbed (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    MeasurableEmbedding (adeleStageFactorEmbed F S) := by
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have _ : BorelSpace (sAdeleRing F S) := Prod.borelSpace
  have _ : BorelSpace
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F) :=
    Pi.borelSpace
  exact (isOpenEmbedding_adeleStageFactorEmbed F S).measurableEmbedding

/-- The normalized product Haar probability measure on $\prod_{v \notin S} \mathcal{O}_{F_v}$. -/
noncomputable def stageTailMeasure (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    Measure (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F) :=
  Measure.infinitePi fun v ↦
    (localFiniteTamagawaMeasure v.1
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))⁻¹ •
      (localFiniteTamagawaMeasure v.1).comap
        (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F)

/-- Definitional infinite-product formula for `stageTailMeasure F S`. -/
theorem stageTailMeasure_def (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    stageTailMeasure F S =
      Measure.infinitePi fun v ↦
        (localFiniteTamagawaMeasure v.1
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))⁻¹ •
          (localFiniteTamagawaMeasure v.1).comap
            (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F) := rfl

section StageMeasures

variable (S : Finset (HeightOneSpectrum (𝓞 F)))
  [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
  [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]

private lemma isProbabilityMeasure_localIntegersFactor
    (v : HeightOneSpectrum (𝓞 F)) :
    IsProbabilityMeasure
      ((localFiniteTamagawaMeasure v
          (v.adicCompletionIntegers F : Set (v.adicCompletion F)))⁻¹ •
        (localFiniteTamagawaMeasure v).comap
          (Subtype.val : v.adicCompletionIntegers F → v.adicCompletion F)) := by
  have hemb : MeasurableEmbedding (Subtype.val : v.adicCompletionIntegers F → v.adicCompletion F) :=
    (isOpen_adicCompletionIntegers v).isOpenEmbedding_subtypeVal.measurableEmbedding
  have h0 : localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) ≠
      0 :=
    ((isOpen_adicCompletionIntegers v).measure_pos _ ⟨0, zero_mem _⟩).ne'
  have htop : localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) ≠
      ⊤ :=
    (isCompact_adicCompletionIntegers v).measure_lt_top.ne
  exact ⟨by rw [smul_apply, smul_eq_mul, Measure.comap_apply _ hemb.injective
      (fun _ ↦ hemb.measurableSet_image.mpr) _ .univ, Set.image_univ, Subtype.range_coe,
      ENNReal.inv_mul_cancel h0 htop]⟩

/-- `stageTailMeasure F S` is a probability measure on $\prod_{v \notin S} \mathcal{O}_{F_v}$. -/
@[instance] theorem isProbabilityMeasure_stageTailMeasure :
    IsProbabilityMeasure (stageTailMeasure F S) := by
  have _ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      IsProbabilityMeasure
        ((localFiniteTamagawaMeasure v.1
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))⁻¹ •
          (localFiniteTamagawaMeasure v.1).comap
            (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F)) :=
    isProbabilityMeasure_localIntegersFactor F v.1
  change IsProbabilityMeasure (Measure.infinitePi _)
  infer_instance

/-- `stageTailMeasure F S` is an additive Haar measure on $\prod_{v \notin S} \mathcal{O}_{F_v}$. -/
@[instance] theorem isAddHaarMeasure_stageTailMeasure :
    (stageTailMeasure F S).IsAddHaarMeasure := by
  have _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have _ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      IsProbabilityMeasure
        ((localFiniteTamagawaMeasure v.1
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))⁻¹ •
          (localFiniteTamagawaMeasure v.1).comap
            (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F)) :=
    isProbabilityMeasure_localIntegersFactor F v.1
  have _ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      ((localFiniteTamagawaMeasure v.1
          (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))⁻¹ •
        (localFiniteTamagawaMeasure v.1).comap
          (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F)).IsAddHaarMeasure :=
    by
    have _ : ((localFiniteTamagawaMeasure v.1).comap
        (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F)).IsAddHaarMeasure :=
      IsAddHaarMeasure.comap (mH := inferInstance) (localFiniteTamagawaMeasure v.1)
        (f := (v.1.adicCompletionIntegers F).toAddSubgroup.subtype)
        (isOpen_adicCompletionIntegers v.1).isOpenEmbedding_subtypeVal
    have h0 : localFiniteTamagawaMeasure v.1
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) ≠ 0 :=
      ((isOpen_adicCompletionIntegers v.1).measure_pos _ ⟨0, zero_mem _⟩).ne'
    have htop : localFiniteTamagawaMeasure v.1
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) ≠ ⊤ :=
      (isCompact_adicCompletionIntegers v.1).measure_lt_top.ne
    exact IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0)
  have _ : (stageTailMeasure F S).IsAddLeftInvariant := ⟨fun a ↦ by
    have hfun : (fun x : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        v.1.adicCompletionIntegers F ↦ a + x) = fun x v ↦ a v + x v := rfl
    rw [stageTailMeasure, hfun, Measure.infinitePi_map_pi _ fun v ↦ measurable_const_add (a v)]
    exact congrArg Measure.infinitePi
      (funext fun v ↦ IsAddLeftInvariant.map_add_left_eq_self (a v))⟩
  exact isAddHaarMeasure_of_isCompact_nonempty_interior (stageTailMeasure F S) Set.univ
    isCompact_univ (by simp) (by simp) (by simp)

variable [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
  [∀ w : InfinitePlace F, BorelSpace w.Completion]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]

/-- **Open-stage product decomposition of the global additive Tamagawa measure:** restricting
`additiveTamagawaMeasure F` along `adeleStageFactorEmbed F S` yields the product of
`sAdditiveTamagawaMeasure F S` with the normalized tail probability measure `stageTailMeasure F S`.
-/
theorem additiveTamagawaMeasure_comap_stage :
    (additiveTamagawaMeasure F).comap (adeleStageFactorEmbed F S) =
      (sAdditiveTamagawaMeasure F S).prod (stageTailMeasure F S) := by
  have _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have _ : BorelSpace (sAdeleRing F S) := Prod.borelSpace
  have _ : BorelSpace
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F) :=
    Pi.borelSpace
  let μ₁ : Measure (sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F)) :=
    (additiveTamagawaMeasure F).comap (adeleStageFactorEmbed F S)
  let μ₂ : Measure (sAdeleRing F S ×
      (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, v.1.adicCompletionIntegers F)) :=
    (sAdditiveTamagawaMeasure F S).prod (stageTailMeasure F S)
  have _ : μ₁.IsAddHaarMeasure :=
    IsAddHaarMeasure.comap (mH := inferInstance) (additiveTamagawaMeasure F)
      (f := adeleStageFactorEmbed F S) (isOpenEmbedding_adeleStageFactorEmbed F S)
  have _ : μ₂.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have himg : adeleStageFactorEmbed F S '' (sAdeleFundamentalDomain F S ×ˢ Set.univ) =
      adeleFundamentalDomain F := by
    rw [adeleFundamentalDomain_def, sAdeleFundamentalDomain_def]
    ext a; constructor
    · rintro ⟨p, ⟨⟨hp1, hp2⟩, _⟩, rfl⟩
      refine ⟨?_, FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩
      · rw [adeleStageFactorEmbed_fst F S p]; exact hp1
      · by_cases hv : v ∈ S
        · rw [adeleStageFactorEmbed_snd_of_mem F S p hv]; exact hp2 ⟨v, hv⟩ trivial
        · rw [adeleStageFactorEmbed_snd_of_notMem F S p hv]; exact (p.2 ⟨v, hv⟩).2
    · rintro ⟨ha1, ha2⟩
      have haU : a ∈ adeleStageSubgroup F S := fun v _ ↦ FiniteAdeleRing.mem_integralAdeles.mp ha2 v
      refine ⟨adeleStageEquiv F S ⟨a, haU⟩, ⟨⟨ha1, fun v _ ↦ ?_⟩, trivial⟩, ?_⟩
      · exact FiniteAdeleRing.mem_integralAdeles.mp ha2 v.1
      · rw [adeleStageFactorEmbed_apply, ContinuousAddEquiv.symm_apply_apply]
  have hemb := measurableEmbedding_adeleStageFactorEmbed F S
  have hμ₁ : μ₁ (sAdeleFundamentalDomain F S ×ˢ Set.univ) = 1 := by
    rw [Measure.comap_apply _ hemb.injective (fun _ ↦ hemb.measurableSet_image.mpr) _
      ((measurableSet_sAdeleFundamentalDomain F S).prod MeasurableSet.univ), himg,
      additiveTamagawaMeasure_adeleFundamentalDomain F]
  have hμ₂ : μ₂ (sAdeleFundamentalDomain F S ×ˢ Set.univ) = 1 := by
    rw [Measure.prod_prod, sAdditiveTamagawaMeasure_fundamentalDomain F S, measure_univ, mul_one]
  set c : ℝ≥0 := μ₁.addHaarScalarFactor μ₂
  have hc : μ₁ = (c : ℝ≥0∞) • μ₂ := Measure.isAddLeftInvariant_eq_smul μ₁ μ₂
  have h1 : (1 : ℝ≥0∞) = (c : ℝ≥0∞) * 1 := by
    calc
      (1 : ℝ≥0∞) = μ₁ (sAdeleFundamentalDomain F S ×ˢ Set.univ) := hμ₁.symm
      _ = ((c : ℝ≥0∞) • μ₂) (sAdeleFundamentalDomain F S ×ˢ Set.univ) := by rw [← hc]
      _ = (c : ℝ≥0∞) * 1 := by rw [smul_apply, smul_eq_mul, hμ₂]
  have hc1 : (c : ℝ≥0∞) = 1 := by simpa using h1.symm
  change μ₁ = μ₂
  rw [hc, hc1, one_smul]

/-- When $S$ contains every finite place ramified over $\mathbb{Z}$, the stage restriction of
`additiveTamagawaMeasure F` splits into the raw local product measure
`sLocalProductTamagawaMeasure F S` times `stageTailMeasure F S`. -/
theorem additiveTamagawaMeasure_comap_stage_of_contains_ramified
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), ¬ Algebra.IsUnramifiedAt ℤ v.asIdeal → v ∈ S) :
    (additiveTamagawaMeasure F).comap (adeleStageFactorEmbed F S) =
      (sLocalProductTamagawaMeasure F S).prod (stageTailMeasure F S) := by
  rw [additiveTamagawaMeasure_comap_stage F S,
    sAdditiveTamagawaMeasure_eq_sLocalProduct_of_contains_ramified F S hS]

/-- Box volume formula for `additiveTamagawaMeasure F` on an open-stage product box at $S$. -/
theorem additiveTamagawaMeasure_stageBox (A_inf : Set (InfiniteAdeleRing F))
    (A_S : ∀ v : S, Set (v.1.adicCompletion F))
    (hA_inf : MeasurableSet A_inf) (hA_S : ∀ v : S, MeasurableSet (A_S v)) :
    additiveTamagawaMeasure F
        (adeleStageFactorEmbed F S '' ((A_inf ×ˢ Set.univ.pi A_S) ×ˢ Set.univ)) =
      infiniteTamagawaMeasure F A_inf *
        (∏ v : S, localFiniteTamagawaMeasure v.1 (A_S v)) *
        (∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
          localFiniteTamagawaMeasure v.1
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) := by
  have hemb := measurableEmbedding_adeleStageFactorEmbed F S
  have _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have _ : BorelSpace (sAdeleRing F S) := Prod.borelSpace
  have hmeas : MeasurableSet ((A_inf ×ˢ Set.univ.pi A_S) ×ˢ
      (Set.univ : Set (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        v.1.adicCompletionIntegers F))) :=
    (hA_inf.prod (MeasurableSet.univ_pi hA_S)).prod MeasurableSet.univ
  have h1 := Measure.comap_apply (adeleStageFactorEmbed F S) hemb.injective
    (fun _ ↦ hemb.measurableSet_image.mpr) (additiveTamagawaMeasure F) hmeas
  change ((additiveTamagawaMeasure F).comap (adeleStageFactorEmbed F S)) _ = _ at h1
  rw [additiveTamagawaMeasure_comap_stage F S, Measure.prod_prod, measure_univ, mul_one,
    sAdditiveTamagawaMeasure_def, smul_apply, smul_eq_mul, sLocalProductTamagawaMeasure_def,
    Measure.prod_prod, Measure.pi_pi] at h1
  rw [← h1]; ring

end StageMeasures

end StageDecomposition

end

end NumberField.AdelicTamagawa
