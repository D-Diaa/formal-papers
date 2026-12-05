module

public import PaperLib.Computability.QueryComplexity.Learning.StreamDeduplication

/-!
# Collection-Level Language Generation, Closure Dimension, and Collection Isomorphisms

Domain-agnostic collection-level language generation in the limit over arbitrary and countable
universes (Gold 1967; Kleinberg and Mullainathan 2024; Li, Raman, and Tewari 2025; Raman and Raman
2025; Charikar and Pabbaraju 2025; Bai, Panigrahi, and Zhang 2025): language collections and
prefix-extension lemmas for noiseless and finite-noise enumerations; repetition, bounded-omission,
and bounded-noise enumeration regimes; online history-reconstructing element generators; uniform,
non-uniform, and in-the-limit generation predicates across contamination regimes, stream
repetitions, and sampleless generation; consistent languages, collection-relative closures,
closure dimension, the Li--Raman--Tewari finite closure dimension bound for uniformly generatable
collections, and the monotone countable-union decomposition of non-uniformly generatable
collections; and universe projections, subtype restrictions, pushforward mappings, and collection
isomorphisms.

## Main declarations

- `PaperLib.LanguageIdentification.IsLanguageCollection`,
  `PaperLib.LanguageIdentification.exists_isEnumeration_of_prefix`,
  `PaperLib.LanguageIdentification.exists_isFiniteNoiseEnumeration_of_prefix`
- `PaperLib.LanguageIdentification.IsRepetitionEnumeration`,
  `PaperLib.LanguageIdentification.IsBoundedOmissionEnumeration`,
  `PaperLib.LanguageIdentification.IsBoundedNoiseEnumeration`,
  `PaperLib.LanguageIdentification.onlineGenerator`
- `PaperLib.LanguageIdentification.GeneratesInLimitUnder`,
  `PaperLib.LanguageIdentification.IsGeneratableInLimitUnder`,
  `PaperLib.LanguageIdentification.NonUniformGeneratesUnder`,
  `PaperLib.LanguageIdentification.IsNonUniformlyGeneratableUnder`,
  `PaperLib.LanguageIdentification.UniformGeneratesUnder`,
  `PaperLib.LanguageIdentification.IsUniformlyGeneratableUnder`
- `PaperLib.LanguageIdentification.GeneratesInLimit`,
  `PaperLib.LanguageIdentification.IsGeneratableInLimit`,
  `PaperLib.LanguageIdentification.NonUniformGenerates`,
  `PaperLib.LanguageIdentification.IsNonUniformlyGeneratable`,
  `PaperLib.LanguageIdentification.UniformGenerates`,
  `PaperLib.LanguageIdentification.IsUniformlyGeneratable`
- `PaperLib.LanguageIdentification.GeneratesNoisilyInLimit`,
  `PaperLib.LanguageIdentification.IsNoisilyGeneratableInLimit`,
  `PaperLib.LanguageIdentification.GeneratesWithNoiseLevel`,
  `PaperLib.LanguageIdentification.IsGeneratableWithNoiseLevel`,
  `PaperLib.LanguageIdentification.GeneratesWithOmissions`,
  `PaperLib.LanguageIdentification.IsGeneratableWithOmissions`
- `PaperLib.LanguageIdentification.UniformGeneratesWithRepetitions`,
  `PaperLib.LanguageIdentification.NonUniformGeneratesWithRepetitions`,
  `PaperLib.LanguageIdentification.one_le_ncard_enumPrefixSet`,
  `PaperLib.LanguageIdentification.eraseDups_seqPrefix_eq`,
  `PaperLib.LanguageIdentification.GeneratesUniformlyWithoutSamples`,
  `PaperLib.LanguageIdentification.GeneratesInLimitWithoutSamples`
- `PaperLib.LanguageIdentification.consistentLanguages`,
  `PaperLib.LanguageIdentification.langClosure`,
  `PaperLib.LanguageIdentification.closureDimSet`,
  `PaperLib.LanguageIdentification.closureDim`,
  `PaperLib.LanguageIdentification.infinite_langClosure_of_uniformGenerates`,
  `PaperLib.LanguageIdentification.bddAbove_closureDimSet_of_isUniformlyGeneratable`,
  `PaperLib.LanguageIdentification.IsNonUniformlyGeneratable.exists_countable_union_uniform`
- `PaperLib.LanguageIdentification.projCollection`,
  `PaperLib.LanguageIdentification.restrictCollection`,
  `PaperLib.LanguageIdentification.mapCollection`,
  `PaperLib.LanguageIdentification.CollectionIso`
-/

public section

namespace PaperLib.LanguageIdentification

section LanguageCollectionsAndPrefixes

variable {U : Type*}

/-- A collection of languages over $U$ is a family $C \subseteq \mathcal{P}(U)$ whose members are
infinite subsets of $U$. -/
def IsLanguageCollection (C : Set (Set U)) : Prop := ∀ L ∈ C, IsLanguage L

/-- Definitional equation for `IsLanguageCollection`. -/
lemma isLanguageCollection_def (C : Set (Set U)) :
    IsLanguageCollection C = ∀ L ∈ C, IsLanguage L := by rfl

/-- Characterization of `IsLanguageCollection C`. -/
@[grind =] lemma isLanguageCollection_iff {C : Set (Set U)} :
    IsLanguageCollection C ↔ ∀ L ∈ C, IsLanguage L := Iff.rfl

variable (U) in
/-- Over any universe $U$, the empty collection is vacuously a collection of languages. -/
theorem isLanguageCollection_empty : IsLanguageCollection (∅ : Set (Set U)) :=
  fun _ h ↦ False.elim h

/-- Any subcollection of a language collection is a language collection. -/
theorem IsLanguageCollection.mono {C₁ C₂ : Set (Set U)} (hC₂ : IsLanguageCollection C₂)
    (hsub : C₁ ⊆ C₂) : IsLanguageCollection C₁ :=
  fun L hL ↦ hC₂ L (hsub hL)

/-- Over a countable universe $U$, any duplicate-free list $l$ of elements of an infinite subset
$K \subseteq U$ extends to a noiseless enumeration of $K$ having initial prefix $l$. -/
theorem exists_isEnumeration_of_prefix [Countable U] {K : Set U} (hK : K.Infinite) {l : List U}
    (hl : l.Nodup) (hlK : ∀ u ∈ l, u ∈ K) :
    ∃ x : ℕ → U, IsEnumeration K x ∧ seqPrefix x l.length = l := by
  classical
  let R : Set U := K \ (l.toFinset : Set U)
  have hR : R.Infinite := hK.sdiff l.toFinset.finite_toSet
  have hInfR : Infinite R := hR.to_subtype
  rcases Countable.exists_injective_nat R with ⟨g, hg⟩
  rcases Function.Embedding.schroeder_bernstein (Infinite.natEmbedding R).injective hg with
    ⟨e, he⟩
  let x : ℕ → U := fun n ↦ if hn : n < l.length then l[n] else (e (n - l.length)).1
  refine ⟨x, isEnumeration_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    by_cases hi : i < l.length <;> by_cases hj : j < l.length
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      exact (hl.getElem_inj_iff (hi := hi) (hj := hj)).mp hij
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      exact ((e (j - l.length)).2.2 (Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (hij ▸ List.getElem_mem hi)))).elim
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      exact ((e (i - l.length)).2.2 (Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (hij.symm ▸ List.getElem_mem hj)))).elim
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      have hsub_eq : i - l.length = j - l.length := he.injective (Subtype.ext hij)
      omega
  · refine Set.ext fun u ↦ ⟨?_, fun huK ↦ ?_⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : n < l.length
      · simp only [x, hn, ↓reduceDIte]; exact hlK _ (List.getElem_mem hn)
      · simp only [x, hn, ↓reduceDIte]; exact (e (n - l.length)).2.1
    · by_cases hul : u ∈ l
      · rcases List.mem_iff_getElem.mp hul with ⟨i, hi, rfl⟩
        exact ⟨i, by simp [x, hi]⟩
      · have huR : u ∈ R := ⟨huK, by simp [hul]⟩
        rcases he.surjective ⟨u, huR⟩ with ⟨m, hm⟩
        refine ⟨l.length + m, ?_⟩
        have hlt : ¬ l.length + m < l.length := by omega
        simp [x, hlt, hm]
  · rw [seqPrefix_apply]
    refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
    simp [x, hi2]

/-- Over a countable universe $U$, any duplicate-free list $l$ in $U$ extends to a finite-noise
enumeration of any infinite subset $K \subseteq U$ having initial prefix $l$. -/
theorem exists_isFiniteNoiseEnumeration_of_prefix [Countable U] {K : Set U} (hK : K.Infinite)
    {l : List U} (hl : l.Nodup) :
    ∃ x : ℕ → U, IsFiniteNoiseEnumeration K x ∧ seqPrefix x l.length = l := by
  classical
  let K' : Set U := K ∪ (l.toFinset : Set U)
  have hK' : K'.Infinite := hK.mono Set.subset_union_left
  have hlK' : ∀ u ∈ l, u ∈ K' := fun _ hu ↦ Or.inr (Finset.mem_coe.mpr (List.mem_toFinset.mpr hu))
  rcases exists_isEnumeration_of_prefix hK' hl hlK' with ⟨x, hx_enum, hx_pref⟩
  rcases isEnumeration_iff.mp hx_enum with ⟨hinj, hrange⟩
  refine ⟨x, isFiniteNoiseEnumeration_iff.mpr ⟨isNoisyEnumerationOf_iff.mpr
    ⟨hinj, hrange ▸ Set.subset_union_left⟩, ?_⟩, hx_pref⟩
  rw [hrange]
  exact l.toFinset.finite_toSet.subset fun u ⟨hu1, hu2⟩ ↦ hu1.resolve_left hu2

end LanguageCollectionsAndPrefixes

section EnumerationRegimesAndOnlineGenerator

variable {U : Type*}

/-- A stream $x : \mathbb{N} \to U$ is an enumeration of $L \subseteq U$ allowing repetitions if
$\mathrm{range}(x) = L$. -/
def IsRepetitionEnumeration (L : Set U) (x : ℕ → U) : Prop := Set.range x = L

/-- Definitional equation for `IsRepetitionEnumeration`. -/
lemma isRepetitionEnumeration_def (L : Set U) (x : ℕ → U) :
    IsRepetitionEnumeration L x = (Set.range x = L) := by rfl

/-- Characterization of `IsRepetitionEnumeration L x`. -/
@[simp, grind =] lemma isRepetitionEnumeration_iff {L : Set U} {x : ℕ → U} :
    IsRepetitionEnumeration L x ↔ Set.range x = L := Iff.rfl

/-- Every noiseless enumeration of $L \subseteq U$ is an enumeration with repetitions of $L$. -/
theorem IsEnumeration.isRepetitionEnumeration {L : Set U} {x : ℕ → U} (hx : IsEnumeration L x) :
    IsRepetitionEnumeration L x := (isEnumeration_iff.mp hx).2

/-- For any infinite subset $L \subseteq U$ and any enumeration $x$ of $L$ with repetitions,
`uniqueSubEnum x` is a noiseless enumeration of $L$. -/
theorem isEnumeration_uniqueSubEnum_of_isRepetition {L : Set U} {x : ℕ → U} (hL : L.Infinite)
    (hx : IsRepetitionEnumeration L x) : IsEnumeration L (uniqueSubEnum x) :=
  isEnumeration_uniqueSubEnum hL hx

/-- Stream $x : \mathbb{N} \to U$ enumerates $L \subseteq U$ with at most $i$ omissions if $x$ is
injective, $\mathrm{range}(x) \subseteq L$, and $L \setminus \mathrm{range}(x)$ is finite of
cardinality at most $i$. -/
def IsBoundedOmissionEnumeration (i : ℕ) (L : Set U) (x : ℕ → U) : Prop :=
  Function.Injective x ∧ Set.range x ⊆ L ∧ (L \ Set.range x).Finite ∧ (L \ Set.range x).ncard ≤ i

/-- Definitional equation for `IsBoundedOmissionEnumeration`. -/
lemma isBoundedOmissionEnumeration_def (i : ℕ) (L : Set U) (x : ℕ → U) :
    IsBoundedOmissionEnumeration i L x =
      (Function.Injective x ∧ Set.range x ⊆ L ∧ (L \ Set.range x).Finite ∧
        (L \ Set.range x).ncard ≤ i) := by rfl

/-- Characterization of `IsBoundedOmissionEnumeration i L x`. -/
@[grind =] lemma isBoundedOmissionEnumeration_iff {i : ℕ} {L : Set U} {x : ℕ → U} :
    IsBoundedOmissionEnumeration i L x ↔ Function.Injective x ∧ Set.range x ⊆ L ∧
      (L \ Set.range x).Finite ∧ (L \ Set.range x).ncard ≤ i := Iff.rfl

/-- Every bounded-omission enumeration of $L \subseteq U$ is an arbitrary-omission enumeration of
$L$. -/
theorem IsBoundedOmissionEnumeration.isArbitraryOmissionEnumeration {i : ℕ} {L : Set U}
    {x : ℕ → U} (hx : IsBoundedOmissionEnumeration i L x) :
    IsArbitraryOmissionEnumeration L x :=
  isArbitraryOmissionEnumeration_iff_injective_range_subset.mpr ⟨hx.1, hx.2.1⟩

/-- Every noiseless enumeration of $L \subseteq U$ is an enumeration of $L$ with at most $i$
omissions for every $i \in \mathbb{N}$. -/
theorem IsEnumeration.isBoundedOmissionEnumeration {L : Set U} {x : ℕ → U}
    (hx : IsEnumeration L x) (i : ℕ) : IsBoundedOmissionEnumeration i L x := by
  rcases isEnumeration_iff.mp hx with ⟨hinj, rfl⟩
  exact ⟨hinj, le_rfl, by simp, by simp⟩

/-- Monotonicity of bounded-omission enumerations in the omission budget $i \le j$. -/
theorem IsBoundedOmissionEnumeration.mono {i j : ℕ} {L : Set U} {x : ℕ → U}
    (hx : IsBoundedOmissionEnumeration i L x) (hij : i ≤ j) :
    IsBoundedOmissionEnumeration j L x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans hij⟩

/-- An enumeration with at most $0$ omissions is equivalent to a noiseless enumeration. -/
theorem isBoundedOmissionEnumeration_zero_iff {L : Set U} {x : ℕ → U} :
    IsBoundedOmissionEnumeration 0 L x ↔ IsEnumeration L x := by
  refine ⟨fun ⟨hinj, hsub, hfin, hle⟩ ↦ isEnumeration_iff.mpr ⟨hinj, Set.Subset.antisymm hsub ?_⟩,
    fun hx ↦ hx.isBoundedOmissionEnumeration 0⟩
  have hemp : L \ Set.range x = ∅ :=
    (Set.ncard_eq_zero (hs := hfin)).mp (Nat.eq_zero_of_le_zero hle)
  exact Set.sdiff_eq_empty.mp hemp

/-- Stream $x : \mathbb{N} \to U$ enumerates $L \subseteq U$ with noise level at most $i$ if $x$ is
injective, $L \subseteq \mathrm{range}(x)$, and $\mathrm{range}(x) \setminus L$ is finite of
cardinality at most $i$. -/
def IsBoundedNoiseEnumeration (i : ℕ) (L : Set U) (x : ℕ → U) : Prop :=
  Function.Injective x ∧ L ⊆ Set.range x ∧ (Set.range x \ L).Finite ∧ (Set.range x \ L).ncard ≤ i

/-- Definitional equation for `IsBoundedNoiseEnumeration`. -/
lemma isBoundedNoiseEnumeration_def (i : ℕ) (L : Set U) (x : ℕ → U) :
    IsBoundedNoiseEnumeration i L x =
      (Function.Injective x ∧ L ⊆ Set.range x ∧ (Set.range x \ L).Finite ∧
        (Set.range x \ L).ncard ≤ i) := by rfl

/-- Characterization of `IsBoundedNoiseEnumeration i L x`. -/
@[grind =] lemma isBoundedNoiseEnumeration_iff {i : ℕ} {L : Set U} {x : ℕ → U} :
    IsBoundedNoiseEnumeration i L x ↔ Function.Injective x ∧ L ⊆ Set.range x ∧
      (Set.range x \ L).Finite ∧ (Set.range x \ L).ncard ≤ i := Iff.rfl

/-- Every bounded-noise enumeration of $L \subseteq U$ is a finite-noise enumeration of $L$. -/
theorem IsBoundedNoiseEnumeration.isFiniteNoiseEnumeration {i : ℕ} {L : Set U} {x : ℕ → U}
    (hx : IsBoundedNoiseEnumeration i L x) : IsFiniteNoiseEnumeration L x :=
  isFiniteNoiseEnumeration_iff.mpr ⟨isNoisyEnumerationOf_iff.mpr ⟨hx.1, hx.2.1⟩, hx.2.2.1⟩

/-- Every noiseless enumeration of $L \subseteq U$ is an enumeration of $L$ with noise level at most
$i$ for every $i \in \mathbb{N}$. -/
theorem IsEnumeration.isBoundedNoiseEnumeration {L : Set U} {x : ℕ → U} (hx : IsEnumeration L x)
    (i : ℕ) : IsBoundedNoiseEnumeration i L x := by
  rcases isEnumeration_iff.mp hx with ⟨hinj, rfl⟩
  exact ⟨hinj, le_rfl, by simp, by simp⟩

/-- Monotonicity of bounded-noise enumerations in the noise budget $i \le j$. -/
theorem IsBoundedNoiseEnumeration.mono {i j : ℕ} {L : Set U} {x : ℕ → U}
    (hx : IsBoundedNoiseEnumeration i L x) (hij : i ≤ j) :
    IsBoundedNoiseEnumeration j L x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans hij⟩

/-- An enumeration with noise level at most $0$ is equivalent to a noiseless enumeration. -/
theorem isBoundedNoiseEnumeration_zero_iff {L : Set U} {x : ℕ → U} :
    IsBoundedNoiseEnumeration 0 L x ↔ IsEnumeration L x := by
  refine ⟨fun ⟨hinj, hsub, hfin, hle⟩ ↦ isEnumeration_iff.mpr ⟨hinj, Set.Subset.antisymm ?_ hsub⟩,
    fun hx ↦ hx.isBoundedNoiseEnumeration 0⟩
  have hemp : Set.range x \ L = ∅ :=
    (Set.ncard_eq_zero (hs := hfin)).mp (Nat.eq_zero_of_le_zero hle)
  exact Set.sdiff_eq_empty.mp hemp

/-- Online history-reconstructing generator `List U → U` induced by a step function
`List U → List U → U` that simulates its own prior outputs on proper prefixes. -/
def onlineGenerator (step : List U → List U → U) : List U → U :=
  fun hist ↦ step hist ((⟨step⟩ : ElementGenerator U).outputHistoryAux hist (hist.length - 1))

/-- Definitional equation for `onlineGenerator`. -/
lemma onlineGenerator_def (step : List U → List U → U) :
    onlineGenerator step = fun hist ↦
      step hist ((⟨step⟩ : ElementGenerator U).outputHistoryAux hist (hist.length - 1)) := by rfl

/-- Evaluation of `onlineGenerator step` on a finite observed history `hist`. -/
@[simp, grind =] lemma onlineGenerator_apply (step : List U → List U → U) (hist : List U) :
    onlineGenerator step hist =
      step hist ((⟨step⟩ : ElementGenerator U).outputHistoryAux hist (hist.length - 1)) := by rfl

/-- Evaluating `onlineGenerator step` on `seqPrefix x (t + 1)` coincides with the round-$t$ output
of the `ElementGenerator` `⟨step⟩` on stream $x$. -/
theorem onlineGenerator_seqPrefix (step : List U → List U → U) (x : ℕ → U) (t : ℕ) :
    onlineGenerator step (seqPrefix x (t + 1)) = (⟨step⟩ : ElementGenerator U).outputAt x t := by
  rw [onlineGenerator_apply, length_seqPrefix, Nat.add_sub_cancel,
    ElementGenerator.outputHistoryAux_seqPrefix_eq ⟨step⟩ x (Nat.le_succ t),
    ElementGenerator.outputAt_apply]

end EnumerationRegimesAndOnlineGenerator

section CollectionGenerationPredicates

variable {U : Type*}

/-- Generator $G : \mathrm{List}(U) \to U$ generates in the limit for a collection $C$ under
enumeration regime `Regime` if for every $K \in C$ and stream $x$ satisfying `Regime K x`, all
outputs from some round $t^\star$ onward belong to $K \setminus S_{t+1}$. -/
def GeneratesInLimitUnder (Regime : Set U → (ℕ → U) → Prop) (G : List U → U)
    (C : Set (Set U)) : Prop :=
  ∀ K ∈ C, ∀ x : ℕ → U, Regime K x →
    ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `GeneratesInLimitUnder`. -/
lemma generatesInLimitUnder_def (Regime : Set U → (ℕ → U) → Prop) (G : List U → U)
    (C : Set (Set U)) :
    GeneratesInLimitUnder Regime G C = (∀ K ∈ C, ∀ x : ℕ → U, Regime K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) := by rfl

/-- Characterization of `GeneratesInLimitUnder Regime G C`. -/
@[grind =] lemma generatesInLimitUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : List U → U} {C : Set (Set U)} :
    GeneratesInLimitUnder Regime G C ↔ ∀ K ∈ C, ∀ x : ℕ → U, Regime K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Collection $C$ is generatable in the limit under `Regime` if some generator $G$ generates in the
limit for $C$ under `Regime`. -/
def IsGeneratableInLimitUnder (Regime : Set U → (ℕ → U) → Prop) (C : Set (Set U)) : Prop :=
  ∃ G : List U → U, GeneratesInLimitUnder Regime G C

/-- Definitional equation for `IsGeneratableInLimitUnder`. -/
lemma isGeneratableInLimitUnder_def (Regime : Set U → (ℕ → U) → Prop) (C : Set (Set U)) :
    IsGeneratableInLimitUnder Regime C = ∃ G : List U → U, GeneratesInLimitUnder Regime G C := by
      rfl

/-- Characterization of `IsGeneratableInLimitUnder Regime C`. -/
@[grind =] lemma isGeneratableInLimitUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {C : Set (Set U)} :
    IsGeneratableInLimitUnder Regime C ↔ ∃ G : List U → U, GeneratesInLimitUnder Regime G C :=
  Iff.rfl

/-- Generator $G : \mathrm{List}(U) \to U$ non-uniformly generates for $C$ under `Regime` if for
every $K \in C$ there exists a stabilization time $t^\star$ independent of the stream $x$ satisfying
`Regime K x`. -/
def NonUniformGeneratesUnder (Regime : Set U → (ℕ → U) → Prop) (G : List U → U)
    (C : Set (Set U)) : Prop :=
  ∀ K ∈ C, ∃ t_star : ℕ, ∀ x : ℕ → U, Regime K x →
    ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `NonUniformGeneratesUnder`. -/
lemma nonUniformGeneratesUnder_def (Regime : Set U → (ℕ → U) → Prop) (G : List U → U)
    (C : Set (Set U)) :
    NonUniformGeneratesUnder Regime G C = (∀ K ∈ C, ∃ t_star : ℕ, ∀ x : ℕ → U, Regime K x →
      ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) := by rfl

/-- Characterization of `NonUniformGeneratesUnder Regime G C`. -/
@[grind =] lemma nonUniformGeneratesUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : List U → U} {C : Set (Set U)} :
    NonUniformGeneratesUnder Regime G C ↔ ∀ K ∈ C, ∃ t_star : ℕ, ∀ x : ℕ → U, Regime K x →
      ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Collection $C$ is non-uniformly generatable under `Regime` if some generator $G$ non-uniformly
generates for $C$ under `Regime`. -/
def IsNonUniformlyGeneratableUnder (Regime : Set U → (ℕ → U) → Prop) (C : Set (Set U)) : Prop :=
  ∃ G : List U → U, NonUniformGeneratesUnder Regime G C

/-- Definitional equation for `IsNonUniformlyGeneratableUnder`. -/
lemma isNonUniformlyGeneratableUnder_def (Regime : Set U → (ℕ → U) → Prop) (C : Set (Set U)) :
    IsNonUniformlyGeneratableUnder Regime C =
      ∃ G : List U → U, NonUniformGeneratesUnder Regime G C := by rfl

/-- Characterization of `IsNonUniformlyGeneratableUnder Regime C`. -/
@[grind =] lemma isNonUniformlyGeneratableUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {C : Set (Set U)} :
    IsNonUniformlyGeneratableUnder Regime C ↔
      ∃ G : List U → U, NonUniformGeneratesUnder Regime G C := Iff.rfl

/-- Generator $G : \mathrm{List}(U) \to U$ uniformly generates for $C$ under `Regime` if there
exists a single stabilization time $t^\star$ valid across all $K \in C$ and all streams $x$
satisfying `Regime K x`. -/
def UniformGeneratesUnder (Regime : Set U → (ℕ → U) → Prop) (G : List U → U)
    (C : Set (Set U)) : Prop :=
  ∃ t_star : ℕ, ∀ K ∈ C, ∀ x : ℕ → U, Regime K x →
    ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `UniformGeneratesUnder`. -/
lemma uniformGeneratesUnder_def (Regime : Set U → (ℕ → U) → Prop) (G : List U → U)
    (C : Set (Set U)) :
    UniformGeneratesUnder Regime G C = (∃ t_star : ℕ, ∀ K ∈ C, ∀ x : ℕ → U, Regime K x →
      ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) := by rfl

/-- Characterization of `UniformGeneratesUnder Regime G C`. -/
@[grind =] lemma uniformGeneratesUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : List U → U} {C : Set (Set U)} :
    UniformGeneratesUnder Regime G C ↔ ∃ t_star : ℕ, ∀ K ∈ C, ∀ x : ℕ → U, Regime K x →
      ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Collection $C$ is uniformly generatable under `Regime` if some generator $G$ uniformly generates
for $C$ under `Regime`. -/
def IsUniformlyGeneratableUnder (Regime : Set U → (ℕ → U) → Prop) (C : Set (Set U)) : Prop :=
  ∃ G : List U → U, UniformGeneratesUnder Regime G C

/-- Definitional equation for `IsUniformlyGeneratableUnder`. -/
lemma isUniformlyGeneratableUnder_def (Regime : Set U → (ℕ → U) → Prop) (C : Set (Set U)) :
    IsUniformlyGeneratableUnder Regime C = ∃ G : List U → U, UniformGeneratesUnder Regime G C := by
      rfl

/-- Characterization of `IsUniformlyGeneratableUnder Regime C`. -/
@[grind =] lemma isUniformlyGeneratableUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {C : Set (Set U)} :
    IsUniformlyGeneratableUnder Regime C ↔ ∃ G : List U → U, UniformGeneratesUnder Regime G C :=
  Iff.rfl

/-- Noiseless generation in the limit for a collection $C$. -/
abbrev GeneratesInLimit (G : List U → U) (C : Set (Set U)) : Prop :=
  GeneratesInLimitUnder IsEnumeration G C

/-- Noiseless generatability in the limit of a collection $C$. -/
abbrev IsGeneratableInLimit (C : Set (Set U)) : Prop :=
  IsGeneratableInLimitUnder IsEnumeration C

/-- Noiseless non-uniform generation for a collection $C$. -/
abbrev NonUniformGenerates (G : List U → U) (C : Set (Set U)) : Prop :=
  NonUniformGeneratesUnder IsEnumeration G C

/-- Noiseless non-uniform generatability of a collection $C$. -/
abbrev IsNonUniformlyGeneratable (C : Set (Set U)) : Prop :=
  IsNonUniformlyGeneratableUnder IsEnumeration C

/-- Noiseless uniform generation for a collection $C$. -/
abbrev UniformGenerates (G : List U → U) (C : Set (Set U)) : Prop :=
  UniformGeneratesUnder IsEnumeration G C

/-- Noiseless uniform generatability of a collection $C$. -/
abbrev IsUniformlyGeneratable (C : Set (Set U)) : Prop :=
  IsUniformlyGeneratableUnder IsEnumeration C

/-- Finite-noise generation in the limit for a collection $C$. -/
abbrev GeneratesNoisilyInLimit (G : List U → U) (C : Set (Set U)) : Prop :=
  GeneratesInLimitUnder IsFiniteNoiseEnumeration G C

/-- Finite-noise generatability in the limit of a collection $C$. -/
abbrev IsNoisilyGeneratableInLimit (C : Set (Set U)) : Prop :=
  IsGeneratableInLimitUnder IsFiniteNoiseEnumeration C

/-- Finite-noise non-uniform generation for a collection $C$. -/
abbrev NonUniformNoisilyGenerates (G : List U → U) (C : Set (Set U)) : Prop :=
  NonUniformGeneratesUnder IsFiniteNoiseEnumeration G C

/-- Finite-noise non-uniform generatability of a collection $C$. -/
abbrev IsNonUniformlyNoisilyGeneratable (C : Set (Set U)) : Prop :=
  IsNonUniformlyGeneratableUnder IsFiniteNoiseEnumeration C

/-- Finite-noise uniform generation for a collection $C$. -/
abbrev UniformNoisilyGenerates (G : List U → U) (C : Set (Set U)) : Prop :=
  UniformGeneratesUnder IsFiniteNoiseEnumeration G C

/-- Finite-noise uniform generatability of a collection $C$. -/
abbrev IsUniformlyNoisilyGeneratable (C : Set (Set U)) : Prop :=
  IsUniformlyGeneratableUnder IsFiniteNoiseEnumeration C

/-- Generation in the limit with noise level at most $i$ for a collection $C$. -/
abbrev GeneratesWithNoiseLevel (i : ℕ) (G : List U → U) (C : Set (Set U)) : Prop :=
  GeneratesInLimitUnder (IsBoundedNoiseEnumeration i) G C

/-- Generatability in the limit with noise level at most $i$ of a collection $C$. -/
abbrev IsGeneratableWithNoiseLevel (i : ℕ) (C : Set (Set U)) : Prop :=
  IsGeneratableInLimitUnder (IsBoundedNoiseEnumeration i) C

/-- Non-uniform generation with noise level at most $i$ for a collection $C$. -/
abbrev NonUniformGeneratesWithNoiseLevel (i : ℕ) (G : List U → U) (C : Set (Set U)) : Prop :=
  NonUniformGeneratesUnder (IsBoundedNoiseEnumeration i) G C

/-- Non-uniform generatability with noise level at most $i$ of a collection $C$. -/
abbrev IsNonUniformlyGeneratableWithNoiseLevel (i : ℕ) (C : Set (Set U)) : Prop :=
  IsNonUniformlyGeneratableUnder (IsBoundedNoiseEnumeration i) C

/-- Uniform generation under arbitrary infinite omissions for a collection $C$. -/
abbrev UniformGeneratesWithInfOmissions (G : List U → U) (C : Set (Set U)) : Prop :=
  UniformGeneratesUnder IsArbitraryOmissionEnumeration G C

/-- Uniform generatability under arbitrary infinite omissions of a collection $C$. -/
abbrev IsUniformlyGeneratableWithInfOmissions (C : Set (Set U)) : Prop :=
  IsUniformlyGeneratableUnder IsArbitraryOmissionEnumeration C

/-- Non-uniform generation under arbitrary infinite omissions for a collection $C$. -/
abbrev NonUniformGeneratesWithInfOmissions (G : List U → U) (C : Set (Set U)) : Prop :=
  NonUniformGeneratesUnder IsArbitraryOmissionEnumeration G C

/-- Non-uniform generatability under arbitrary infinite omissions of a collection $C$. -/
abbrev IsNonUniformlyGeneratableWithInfOmissions (C : Set (Set U)) : Prop :=
  IsNonUniformlyGeneratableUnder IsArbitraryOmissionEnumeration C

/-- Generation in the limit with at most $i$ omissions for a collection $C$. -/
abbrev GeneratesWithOmissions (i : ℕ) (G : List U → U) (C : Set (Set U)) : Prop :=
  GeneratesInLimitUnder (IsBoundedOmissionEnumeration i) G C

/-- Generatability in the limit with at most $i$ omissions of a collection $C$. -/
abbrev IsGeneratableWithOmissions (i : ℕ) (C : Set (Set U)) : Prop :=
  IsGeneratableInLimitUnder (IsBoundedOmissionEnumeration i) C

/-- Uniform generation with repetitions for a collection $C$: there exists a distinct-element
threshold $d^\star$ such that whenever $|S_{t+1}| \ge d^\star$ along a repetition enumeration of
$K \in C$, the output belongs to $K \setminus S_{t+1}$. -/
def UniformGeneratesWithRepetitions (G : List U → U) (C : Set (Set U)) : Prop :=
  ∃ d_star : ℕ, ∀ K ∈ C, ∀ x : ℕ → U, IsRepetitionEnumeration K x →
    ∀ t : ℕ, d_star ≤ (enumPrefixSet x (t + 1)).ncard →
      G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `UniformGeneratesWithRepetitions`. -/
lemma uniformGeneratesWithRepetitions_def (G : List U → U) (C : Set (Set U)) :
    UniformGeneratesWithRepetitions G C =
      (∃ d_star : ℕ, ∀ K ∈ C, ∀ x : ℕ → U, IsRepetitionEnumeration K x →
        ∀ t : ℕ, d_star ≤ (enumPrefixSet x (t + 1)).ncard →
          G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) := by rfl

/-- Characterization of `UniformGeneratesWithRepetitions G C`. -/
@[grind =] lemma uniformGeneratesWithRepetitions_iff {G : List U → U} {C : Set (Set U)} :
    UniformGeneratesWithRepetitions G C ↔
      ∃ d_star : ℕ, ∀ K ∈ C, ∀ x : ℕ → U, IsRepetitionEnumeration K x →
        ∀ t : ℕ, d_star ≤ (enumPrefixSet x (t + 1)).ncard →
          G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Collection $C$ is uniformly generatable with repetitions if some generator $G$ uniformly
generates with repetitions for $C$. -/
def IsUniformlyGeneratableWithRepetitions (C : Set (Set U)) : Prop :=
  ∃ G : List U → U, UniformGeneratesWithRepetitions G C

/-- Definitional equation for `IsUniformlyGeneratableWithRepetitions`. -/
lemma isUniformlyGeneratableWithRepetitions_def (C : Set (Set U)) :
    IsUniformlyGeneratableWithRepetitions C =
      ∃ G : List U → U, UniformGeneratesWithRepetitions G C := by rfl

/-- Characterization of `IsUniformlyGeneratableWithRepetitions C`. -/
@[grind =] lemma isUniformlyGeneratableWithRepetitions_iff {C : Set (Set U)} :
    IsUniformlyGeneratableWithRepetitions C ↔
      ∃ G : List U → U, UniformGeneratesWithRepetitions G C := Iff.rfl

/-- Non-uniform generation with repetitions for a collection $C$: for each $K \in C$ there exists a
distinct-element threshold $d^\star$ valid along every repetition enumeration of $K$. -/
def NonUniformGeneratesWithRepetitions (G : List U → U) (C : Set (Set U)) : Prop :=
  ∀ K ∈ C, ∃ d_star : ℕ, ∀ x : ℕ → U, IsRepetitionEnumeration K x →
    ∀ t : ℕ, d_star ≤ (enumPrefixSet x (t + 1)).ncard →
      G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `NonUniformGeneratesWithRepetitions`. -/
lemma nonUniformGeneratesWithRepetitions_def (G : List U → U) (C : Set (Set U)) :
    NonUniformGeneratesWithRepetitions G C =
      (∀ K ∈ C, ∃ d_star : ℕ, ∀ x : ℕ → U, IsRepetitionEnumeration K x →
        ∀ t : ℕ, d_star ≤ (enumPrefixSet x (t + 1)).ncard →
          G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) := by rfl

/-- Characterization of `NonUniformGeneratesWithRepetitions G C`. -/
@[grind =] lemma nonUniformGeneratesWithRepetitions_iff {G : List U → U} {C : Set (Set U)} :
    NonUniformGeneratesWithRepetitions G C ↔
      ∀ K ∈ C, ∃ d_star : ℕ, ∀ x : ℕ → U, IsRepetitionEnumeration K x →
        ∀ t : ℕ, d_star ≤ (enumPrefixSet x (t + 1)).ncard →
          G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Collection $C$ is non-uniformly generatable with repetitions if some generator $G$ non-uniformly
generates with repetitions for $C$. -/
def IsNonUniformlyGeneratableWithRepetitions (C : Set (Set U)) : Prop :=
  ∃ G : List U → U, NonUniformGeneratesWithRepetitions G C

/-- Definitional equation for `IsNonUniformlyGeneratableWithRepetitions`. -/
lemma isNonUniformlyGeneratableWithRepetitions_def (C : Set (Set U)) :
    IsNonUniformlyGeneratableWithRepetitions C =
      ∃ G : List U → U, NonUniformGeneratesWithRepetitions G C := by rfl

/-- Characterization of `IsNonUniformlyGeneratableWithRepetitions C`. -/
@[grind =] lemma isNonUniformlyGeneratableWithRepetitions_iff {C : Set (Set U)} :
    IsNonUniformlyGeneratableWithRepetitions C ↔
      ∃ G : List U → U, NonUniformGeneratesWithRepetitions G C := Iff.rfl

/-- Generation in the limit with repetitions for a collection $C$. -/
abbrev GeneratesInLimitWithRepetitions (G : List U → U) (C : Set (Set U)) : Prop :=
  GeneratesInLimitUnder IsRepetitionEnumeration G C

/-- Generatability in the limit with repetitions of a collection $C$. -/
abbrev IsGeneratableInLimitWithRepetitions (C : Set (Set U)) : Prop :=
  IsGeneratableInLimitUnder IsRepetitionEnumeration C

private lemma eraseDups_append_singleton_aux [DecidableEq U] :
    ∀ (m : ℕ) (l : List U), l.length = m → ∀ b : U,
      (l ++ [b]).eraseDups = if b ∈ l then l.eraseDups else l.eraseDups ++ [b] := fun m ↦
  Nat.strongRecOn m fun m ih l hlen b ↦ by
    cases l with
    | nil => rfl
    | cons a l =>
      rw [List.cons_append, List.eraseDups_cons, List.eraseDups_cons, List.filter_append]
      by_cases hba : b = a
      · subst hba; simp
      · have hfb : List.filter (fun x ↦ !x == a) [b] = [b] := by simp [hba]
        have hlt : (List.filter (fun x ↦ !x == a) l).length < m :=
          hlen ▸ Nat.lt_succ_of_le (List.length_filter_le _ l)
        rw [hfb, ih _ hlt _ rfl b]
        by_cases hbl : b ∈ l <;> simp [hba, hbl]

private lemma enumPrefixSet_succ_eq_insert (x : ℕ → U) (n : ℕ) :
    enumPrefixSet x (n + 1) = insert (x n) (enumPrefixSet x n) := by
  ext w
  simp only [mem_enumPrefixSet, Set.mem_insert_iff]
  exact ⟨fun ⟨k, hk, hkw⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
    (fun hlt ↦ Or.inr ⟨k, hlt, hkw⟩) (fun heq ↦ Or.inl (heq ▸ hkw.symm)),
    fun h ↦ h.elim (fun heq ↦ ⟨n, Nat.lt_succ_self n, heq.symm⟩)
      fun ⟨k, hk, hkw⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hkw⟩⟩

private lemma ncard_enumPrefixSet_eq_count [DecidableEq U] (x : ℕ → U) :
    ∀ n : ℕ, (enumPrefixSet x n).ncard = Nat.count (IsFirstOccurrence x) n
  | 0 => by simp
  | n + 1 => by
    rw [enumPrefixSet_succ_eq_insert, Nat.count_succ]
    by_cases hfirst : IsFirstOccurrence x n
    · have hnot : x n ∉ enumPrefixSet x n := fun hmem ↦ by
        rcases mem_enumPrefixSet.mp hmem with ⟨m, hm, hmx⟩
        exact isFirstOccurrence_iff.mp hfirst m hm hmx
      rw [Set.ncard_insert_of_notMem hnot (finite_enumPrefixSet x n),
        ncard_enumPrefixSet_eq_count x n, ite_eq_left hfirst]
    · have hmem : x n ∈ enumPrefixSet x n := by
        rw [isFirstOccurrence_iff] at hfirst; push Not at hfirst
        rcases hfirst with ⟨m, hm, hmx⟩
        exact mem_enumPrefixSet.mpr ⟨m, hm, hmx⟩
      rw [Set.insert_eq_of_mem hmem, ncard_enumPrefixSet_eq_count x n, ite_eq_right hfirst,
        add_zero]

private lemma eraseDups_seqPrefix_eq_count [DecidableEq U] (x : ℕ → U) :
    ∀ n : ℕ, (seqPrefix x n).eraseDups =
      seqPrefix (uniqueSubEnum x) (Nat.count (IsFirstOccurrence x) n)
  | 0 => by simp
  | n + 1 => by
    have hstep : seqPrefix x (n + 1) = seqPrefix x n ++ [x n] := by
      rw [seqPrefix_apply, List.range_succ, List.map_append, List.map_singleton, ← seqPrefix_apply]
    rw [hstep, eraseDups_append_singleton_aux _ _ rfl, Nat.count_succ]
    by_cases hfirst : IsFirstOccurrence x n
    · have hnot : x n ∉ seqPrefix x n := fun hmem ↦ by
        rcases mem_seqPrefix.mp hmem with ⟨m, hm, hmx⟩
        exact isFirstOccurrence_iff.mp hfirst m hm hmx
      have hrhs : seqPrefix (uniqueSubEnum x) (Nat.count (IsFirstOccurrence x) n + 1) =
          seqPrefix (uniqueSubEnum x) (Nat.count (IsFirstOccurrence x) n) ++
            [uniqueSubEnum x (Nat.count (IsFirstOccurrence x) n)] := by
        rw [seqPrefix_apply, List.range_succ, List.map_append, List.map_singleton,
          ← seqPrefix_apply]
      rw [ite_eq_right hnot, ite_eq_left hfirst, eraseDups_seqPrefix_eq_count x n, hrhs,
        uniqueSubEnum_apply, Nat.nth_count hfirst]
    · have hmem : x n ∈ seqPrefix x n := by
        rw [isFirstOccurrence_iff] at hfirst; push Not at hfirst
        rcases hfirst with ⟨m, hm, hmx⟩
        exact mem_seqPrefix.mpr ⟨m, hm, hmx⟩
      rw [ite_eq_left hmem, ite_eq_right hfirst, add_zero, eraseDups_seqPrefix_eq_count x n]

/-- At any round $t$, the observed prefix set `enumPrefixSet x (t + 1)` contains at least $1$
element. -/
theorem one_le_ncard_enumPrefixSet (x : ℕ → U) (t : ℕ) :
    1 ≤ (enumPrefixSet x (t + 1)).ncard :=
  Set.Nonempty.ncard_pos (finite_enumPrefixSet x (t + 1))
    ⟨x 0, mem_enumPrefixSet.mpr ⟨0, Nat.zero_lt_succ t, rfl⟩⟩

/-- Left-to-right deduplication of `seqPrefix x (t + 1)` equals the prefix of `uniqueSubEnum x` of
length `(enumPrefixSet x (t + 1)).ncard`, unconditionally for any stream $x : \mathbb{N} \to U$. -/
theorem eraseDups_seqPrefix_eq [DecidableEq U] (x : ℕ → U) (t : ℕ) :
    (seqPrefix x (t + 1)).eraseDups =
      seqPrefix (uniqueSubEnum x) (enumPrefixSet x (t + 1)).ncard := by
  rw [eraseDups_seqPrefix_eq_count x (t + 1), ncard_enumPrefixSet_eq_count x (t + 1)]

/-- The prefix set of `uniqueSubEnum x` of length `(enumPrefixSet x (t + 1)).ncard` equals
`enumPrefixSet x (t + 1)`. -/
theorem enumPrefixSet_uniqueSubEnum_ncard (x : ℕ → U) (t : ℕ) :
    enumPrefixSet (uniqueSubEnum x) (enumPrefixSet x (t + 1)).ncard =
      enumPrefixSet x (t + 1) := by
  classical
  ext w
  rw [mem_enumPrefixSet_iff_mem_seqPrefix, ← eraseDups_seqPrefix_eq x t, List.mem_eraseDups,
    ← mem_enumPrefixSet_iff_mem_seqPrefix]

private lemma ncard_enumPrefixSet_of_injective {x : ℕ → U} (hx : Function.Injective x) (n : ℕ) :
    (enumPrefixSet x n).ncard = n := by
  rw [enumPrefixSet_def, Set.ncard_image_of_injective _ hx, ← Finset.coe_range,
    Set.ncard_coe_finset, Finset.card_range]

/-- For any language collection $C$, noiseless uniform generatability is equivalent to uniform
generatability with repetitions. -/
theorem isUniformlyGeneratable_iff_withRepetitions {C : Set (Set U)}
    (hC : IsLanguageCollection C) :
    IsUniformlyGeneratable C ↔ IsUniformlyGeneratableWithRepetitions C := by
  classical
  refine ⟨fun ⟨G, t_star, ht⟩ ↦ ⟨fun hist ↦ G hist.eraseDups, t_star + 1,
    fun K hKC x hx t hcard ↦ ?_⟩, fun ⟨G, d_star, hd⟩ ↦ ⟨G, d_star, fun K hKC x hx t hle ↦ ?_⟩⟩
  · let c := (enumPrefixSet x (t + 1)).ncard
    have hc_eq : (c - 1) + 1 = c := by omega
    have hc_ge : t_star ≤ c - 1 := by omega
    have hy : IsEnumeration K (uniqueSubEnum x) :=
      isEnumeration_uniqueSubEnum_of_isRepetition (isLanguage_iff.mp (hC K hKC)) hx
    have hout := ht K hKC (uniqueSubEnum x) hy (c - 1) hc_ge
    rw [hc_eq, ← eraseDups_seqPrefix_eq x t, enumPrefixSet_uniqueSubEnum_ncard x t] at hout
    exact hout
  · rcases isEnumeration_iff.mp hx with ⟨hinj, hrange⟩
    exact hd K hKC x hrange t
      ((ncard_enumPrefixSet_of_injective hinj (t + 1)).symm ▸ Nat.le_succ_of_le hle)

/-- For any language collection $C$, noiseless non-uniform generatability is equivalent to
non-uniform generatability with repetitions. -/
theorem isNonUniformlyGeneratable_iff_withRepetitions {C : Set (Set U)}
    (hC : IsLanguageCollection C) :
    IsNonUniformlyGeneratable C ↔ IsNonUniformlyGeneratableWithRepetitions C := by
  classical
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨fun hist ↦ G hist.eraseDups, fun K hKC ↦ ?_⟩,
    fun ⟨G, hG⟩ ↦ ⟨G, fun K hKC ↦ ?_⟩⟩
  · rcases hG K hKC with ⟨t_star, ht⟩
    refine ⟨t_star + 1, fun x hx t hcard ↦ ?_⟩
    let c := (enumPrefixSet x (t + 1)).ncard
    have hc_eq : (c - 1) + 1 = c := by omega
    have hc_ge : t_star ≤ c - 1 := by omega
    have hy : IsEnumeration K (uniqueSubEnum x) :=
      isEnumeration_uniqueSubEnum_of_isRepetition (isLanguage_iff.mp (hC K hKC)) hx
    have hout := ht (uniqueSubEnum x) hy (c - 1) hc_ge
    rw [hc_eq, ← eraseDups_seqPrefix_eq x t, enumPrefixSet_uniqueSubEnum_ncard x t] at hout
    exact hout
  · rcases hG K hKC with ⟨d_star, hd⟩
    refine ⟨d_star, fun x hx t hle ↦ ?_⟩
    rcases isEnumeration_iff.mp hx with ⟨hinj, hrange⟩
    exact hd x hrange t
      ((ncard_enumPrefixSet_of_injective hinj (t + 1)).symm ▸ Nat.le_succ_of_le hle)

/-- For any language collection $C$, noiseless generatability in the limit is equivalent to
generatability in the limit with repetitions. -/
theorem isGeneratableInLimit_iff_withRepetitions {C : Set (Set U)} (hC : IsLanguageCollection C) :
    IsGeneratableInLimit C ↔ IsGeneratableInLimitWithRepetitions C := by
  classical
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨fun hist ↦ G hist.eraseDups, fun K hKC x hx ↦ ?_⟩,
    fun ⟨G, hG⟩ ↦ ⟨G, fun K hKC x hx ↦ hG K hKC x hx.isRepetitionEnumeration⟩⟩
  have hK_inf : K.Infinite := isLanguage_iff.mp (hC K hKC)
  have hy : IsEnumeration K (uniqueSubEnum x) :=
    isEnumeration_uniqueSubEnum_of_isRepetition hK_inf hx
  rcases hG K hKC (uniqueSubEnum x) hy with ⟨m_star, hm⟩
  have hfo_inf : (Set.ofPred (IsFirstOccurrence x)).Infinite :=
    firstOccurrenceSet_def x ▸ infinite_firstOccurrenceSet (hx.symm ▸ hK_inf)
  refine ⟨Nat.nth (IsFirstOccurrence x) m_star, fun t hle ↦ ?_⟩
  have hcnt : m_star + 1 ≤ (enumPrefixSet x (t + 1)).ncard := by
    rw [ncard_enumPrefixSet_eq_count, ← Nat.count_nth_succ_of_infinite hfo_inf m_star]
    exact Nat.count_monotone (IsFirstOccurrence x) (Nat.succ_le_succ hle)
  let c := (enumPrefixSet x (t + 1)).ncard
  have hc_eq : (c - 1) + 1 = c := by omega
  have hc_ge : m_star ≤ c - 1 := by omega
  have hout := hm (c - 1) hc_ge
  rw [hc_eq, ← eraseDups_seqPrefix_eq x t, enumPrefixSet_uniqueSubEnum_ncard x t] at hout
  exact hout

/-- Sampleless generator $G : \mathbb{N} \to U$ uniformly generates without samples for $C$ if $G$
is injective and there exists $t^\star$ such that $G(t) \in K$ for all $K \in C$ and $t \ge
t^\star$. -/
def GeneratesUniformlyWithoutSamples (G : ℕ → U) (C : Set (Set U)) : Prop :=
  Function.Injective G ∧ ∃ t_star : ℕ, ∀ K ∈ C, ∀ t ≥ t_star, G t ∈ K

/-- Definitional equation for `GeneratesUniformlyWithoutSamples`. -/
lemma generatesUniformlyWithoutSamples_def (G : ℕ → U) (C : Set (Set U)) :
    GeneratesUniformlyWithoutSamples G C =
      (Function.Injective G ∧ ∃ t_star : ℕ, ∀ K ∈ C, ∀ t ≥ t_star, G t ∈ K) := by rfl

/-- Characterization of `GeneratesUniformlyWithoutSamples G C`. -/
@[grind =] lemma generatesUniformlyWithoutSamples_iff {G : ℕ → U} {C : Set (Set U)} :
    GeneratesUniformlyWithoutSamples G C ↔
      Function.Injective G ∧ ∃ t_star : ℕ, ∀ K ∈ C, ∀ t ≥ t_star, G t ∈ K := Iff.rfl

/-- Collection $C$ is uniformly generatable without samples if some injective sequence $G$ uniformly
generates without samples for $C$. -/
def IsUniformlyGeneratableWithoutSamples (C : Set (Set U)) : Prop :=
  ∃ G : ℕ → U, GeneratesUniformlyWithoutSamples G C

/-- Definitional equation for `IsUniformlyGeneratableWithoutSamples`. -/
lemma isUniformlyGeneratableWithoutSamples_def (C : Set (Set U)) :
    IsUniformlyGeneratableWithoutSamples C = ∃ G : ℕ → U, GeneratesUniformlyWithoutSamples G C := by
  rfl

/-- Characterization of `IsUniformlyGeneratableWithoutSamples C`. -/
@[grind =] lemma isUniformlyGeneratableWithoutSamples_iff {C : Set (Set U)} :
    IsUniformlyGeneratableWithoutSamples C ↔ ∃ G : ℕ → U, GeneratesUniformlyWithoutSamples G C :=
  Iff.rfl

/-- Sampleless generator $G : \mathbb{N} \to U$ generates in the limit without samples for $C$ if
$G$ is injective and for every $K \in C$ eventually $G(t) \in K$. -/
def GeneratesInLimitWithoutSamples (G : ℕ → U) (C : Set (Set U)) : Prop :=
  Function.Injective G ∧ ∀ K ∈ C, ∃ t_star : ℕ, ∀ t ≥ t_star, G t ∈ K

/-- Definitional equation for `GeneratesInLimitWithoutSamples`. -/
lemma generatesInLimitWithoutSamples_def (G : ℕ → U) (C : Set (Set U)) :
    GeneratesInLimitWithoutSamples G C =
      (Function.Injective G ∧ ∀ K ∈ C, ∃ t_star : ℕ, ∀ t ≥ t_star, G t ∈ K) := by rfl

/-- Characterization of `GeneratesInLimitWithoutSamples G C`. -/
@[grind =] lemma generatesInLimitWithoutSamples_iff {G : ℕ → U} {C : Set (Set U)} :
    GeneratesInLimitWithoutSamples G C ↔
      Function.Injective G ∧ ∀ K ∈ C, ∃ t_star : ℕ, ∀ t ≥ t_star, G t ∈ K := Iff.rfl

/-- Collection $C$ is generatable in the limit without samples if some injective sequence $G$
generates in the limit without samples for $C$. -/
def IsGeneratableInLimitWithoutSamples (C : Set (Set U)) : Prop :=
  ∃ G : ℕ → U, GeneratesInLimitWithoutSamples G C

/-- Definitional equation for `IsGeneratableInLimitWithoutSamples`. -/
lemma isGeneratableInLimitWithoutSamples_def (C : Set (Set U)) :
    IsGeneratableInLimitWithoutSamples C = ∃ G : ℕ → U, GeneratesInLimitWithoutSamples G C := by rfl

/-- Characterization of `IsGeneratableInLimitWithoutSamples C`. -/
@[grind =] lemma isGeneratableInLimitWithoutSamples_iff {C : Set (Set U)} :
    IsGeneratableInLimitWithoutSamples C ↔ ∃ G : ℕ → U, GeneratesInLimitWithoutSamples G C :=
  Iff.rfl

/-- Uniform generation under `Regime` implies non-uniform generation under `Regime`. -/
theorem UniformGeneratesUnder.nonUniform {Regime : Set U → (ℕ → U) → Prop} {G : List U → U}
    {C : Set (Set U)} (h : UniformGeneratesUnder Regime G C) :
    NonUniformGeneratesUnder Regime G C :=
  let ⟨t_star, ht⟩ := h; fun K hK ↦ ⟨t_star, ht K hK⟩

/-- Uniform generatability under `Regime` implies non-uniform generatability under `Regime`. -/
theorem IsUniformlyGeneratableUnder.nonUniform {Regime : Set U → (ℕ → U) → Prop} {C : Set (Set U)}
    (h : IsUniformlyGeneratableUnder Regime C) : IsNonUniformlyGeneratableUnder Regime C :=
  let ⟨G, hG⟩ := h; ⟨G, hG.nonUniform⟩

/-- Non-uniform generation under `Regime` implies generation in the limit under `Regime`. -/
theorem NonUniformGeneratesUnder.inLimit {Regime : Set U → (ℕ → U) → Prop} {G : List U → U}
    {C : Set (Set U)} (h : NonUniformGeneratesUnder Regime G C) :
    GeneratesInLimitUnder Regime G C :=
  fun K hK x hx ↦ let ⟨t_star, ht⟩ := h K hK; ⟨t_star, ht x hx⟩

/-- Non-uniform generatability under `Regime` implies generatability in the limit under `Regime`. -/
theorem IsNonUniformlyGeneratableUnder.inLimit {Regime : Set U → (ℕ → U) → Prop} {C : Set (Set U)}
    (h : IsNonUniformlyGeneratableUnder Regime C) : IsGeneratableInLimitUnder Regime C :=
  let ⟨G, hG⟩ := h; ⟨G, hG.inLimit⟩

/-- Anti-monotonicity of `GeneratesInLimitUnder` with respect to subcollections $C_1 \subseteq
C_2$. -/
theorem GeneratesInLimitUnder.mono_collection {Regime : Set U → (ℕ → U) → Prop} {G : List U → U}
    {C₁ C₂ : Set (Set U)} (h : GeneratesInLimitUnder Regime G C₂) (hsub : C₁ ⊆ C₂) :
    GeneratesInLimitUnder Regime G C₁ :=
  fun K hK ↦ h K (hsub hK)

/-- Contravariance of `GeneratesInLimitUnder` with respect to strengthening the enumeration
regime. -/
theorem GeneratesInLimitUnder.mono_regime {R₁ R₂ : Set U → (ℕ → U) → Prop} {G : List U → U}
    {C : Set (Set U)} (h : GeneratesInLimitUnder R₂ G C)
    (hR : ∀ K ∈ C, ∀ x, R₁ K x → R₂ K x) :
    GeneratesInLimitUnder R₁ G C :=
  fun K hK x hx ↦ h K hK x (hR K hK x hx)

/-- Anti-monotonicity of `UniformGeneratesUnder` with respect to subcollections $C_1 \subseteq
C_2$. -/
theorem UniformGeneratesUnder.mono_collection {Regime : Set U → (ℕ → U) → Prop} {G : List U → U}
    {C₁ C₂ : Set (Set U)} (h : UniformGeneratesUnder Regime G C₂) (hsub : C₁ ⊆ C₂) :
    UniformGeneratesUnder Regime G C₁ :=
  let ⟨t_star, ht⟩ := h; ⟨t_star, fun K hK ↦ ht K (hsub hK)⟩

/-- Generatability in the limit with noise level $i$ implies noiseless generatability in the
limit. -/
theorem IsGeneratableWithNoiseLevel.to_noiseless {i : ℕ} {C : Set (Set U)}
    (h : IsGeneratableWithNoiseLevel i C) : IsGeneratableInLimit C :=
  let ⟨G, hG⟩ := h; ⟨G, hG.mono_regime fun _ _ _ hx ↦ hx.isBoundedNoiseEnumeration i⟩

/-- Finite-noise generatability in the limit implies generatability in the limit at every bounded
noise level $i \in \mathbb{N}$. -/
theorem IsNoisilyGeneratableInLimit.to_noiseLevel {C : Set (Set U)}
    (h : IsNoisilyGeneratableInLimit C) (i : ℕ) : IsGeneratableWithNoiseLevel i C :=
  let ⟨G, hG⟩ := h; ⟨G, hG.mono_regime fun _ _ _ hx ↦ hx.isFiniteNoiseEnumeration⟩

/-- Generatability in the limit with $i$ omissions implies noiseless generatability in the limit. -/
theorem IsGeneratableWithOmissions.to_noiseless {i : ℕ} {C : Set (Set U)}
    (h : IsGeneratableWithOmissions i C) : IsGeneratableInLimit C :=
  let ⟨G, hG⟩ := h; ⟨G, hG.mono_regime fun _ _ _ hx ↦ hx.isBoundedOmissionEnumeration i⟩

/-- Uniform generation without samples implies generation in the limit without samples. -/
theorem GeneratesUniformlyWithoutSamples.to_inLimit {G : ℕ → U} {C : Set (Set U)}
    (h : GeneratesUniformlyWithoutSamples G C) : GeneratesInLimitWithoutSamples G C :=
  ⟨h.1, fun K hK ↦ let ⟨t_star, ht⟩ := h.2; ⟨t_star, ht K hK⟩⟩

/-- Uniform generatability without samples implies generatability in the limit without samples. -/
theorem IsUniformlyGeneratableWithoutSamples.to_inLimit {C : Set (Set U)}
    (h : IsUniformlyGeneratableWithoutSamples C) : IsGeneratableInLimitWithoutSamples C :=
  let ⟨G, hG⟩ := h; ⟨G, hG.to_inLimit⟩

private lemma exists_noiseless_matching_prefix [Countable U] {K : Set U} {x : ℕ → U}
    (hx : IsArbitraryOmissionEnumeration K x) (t : ℕ) :
    ∃ y : ℕ → U, IsEnumeration K y ∧ seqPrefix y (t + 1) = seqPrefix x (t + 1) ∧
      enumPrefixSet y (t + 1) = enumPrefixSet x (t + 1) := by
  rcases isArbitraryOmissionEnumeration_iff_injective_range_subset.mp hx with ⟨hinj, hsub⟩
  have hK : K.Infinite := (Set.infinite_range_of_injective hinj).mono hsub
  have hl_nodup : (seqPrefix x (t + 1)).Nodup := by
    rw [seqPrefix_apply]; exact List.nodup_range.map hinj
  have hlK : ∀ u ∈ seqPrefix x (t + 1), u ∈ K := fun u hu ↦ by
    rcases mem_seqPrefix.mp hu with ⟨k, _, rfl⟩; exact hsub ⟨k, rfl⟩
  rcases exists_isEnumeration_of_prefix hK hl_nodup hlK with ⟨y, hy_enum, hy_pref⟩
  rw [length_seqPrefix] at hy_pref
  refine ⟨y, hy_enum, hy_pref, ?_⟩
  ext w; rw [mem_enumPrefixSet_iff_mem_seqPrefix, mem_enumPrefixSet_iff_mem_seqPrefix, hy_pref]

/-- Over a countable universe $U$, any generator that uniformly generates for a collection $C$ also
uniformly generates for $C$ under arbitrary infinite omissions. -/
theorem UniformGenerates.to_infOmissions [Countable U] {G : List U → U} {C : Set (Set U)}
    (hG : UniformGenerates G C) : UniformGeneratesWithInfOmissions G C := by
  rcases hG with ⟨t_star, ht⟩
  refine ⟨t_star, fun K hKC x hx t hle ↦ ?_⟩
  rcases exists_noiseless_matching_prefix hx t with ⟨y, hy_enum, hy_pref, hy_set⟩
  have hout := ht K hKC y hy_enum t hle
  rwa [hy_pref, hy_set] at hout

/-- Over a countable universe $U$, any uniformly generatable collection $C$ is uniformly generatable
under arbitrary infinite omissions. -/
theorem IsUniformlyGeneratable.to_infOmissions [Countable U] {C : Set (Set U)}
    (h : IsUniformlyGeneratable C) : IsUniformlyGeneratableWithInfOmissions C :=
  let ⟨G, hG⟩ := h; ⟨G, UniformGenerates.to_infOmissions hG⟩

/-- Over a countable universe $U$, any generator that non-uniformly generates for a collection $C$
also non-uniformly generates for $C$ under arbitrary infinite omissions. -/
theorem NonUniformGenerates.to_infOmissions [Countable U] {G : List U → U} {C : Set (Set U)}
    (hG : NonUniformGenerates G C) : NonUniformGeneratesWithInfOmissions G C := by
  intro K hKC
  rcases hG K hKC with ⟨t_star, ht⟩
  refine ⟨t_star, fun x hx t hle ↦ ?_⟩
  rcases exists_noiseless_matching_prefix hx t with ⟨y, hy_enum, hy_pref, hy_set⟩
  have hout := ht y hy_enum t hle
  rwa [hy_pref, hy_set] at hout

/-- Over a countable universe $U$, any non-uniformly generatable collection $C$ is non-uniformly
generatable under arbitrary infinite omissions. -/
theorem IsNonUniformlyGeneratable.to_infOmissions [Countable U] {C : Set (Set U)}
    (h : IsNonUniformlyGeneratable C) : IsNonUniformlyGeneratableWithInfOmissions C :=
  let ⟨G, hG⟩ := h; ⟨G, NonUniformGenerates.to_infOmissions hG⟩

end CollectionGenerationPredicates

section ClosureAndDecomposition

open Finset

variable {U : Type*}

/-- Subcollection of languages in $C$ containing the sample $S \subseteq U$. -/
def consistentLanguages (C : Set (Set U)) (S : Set U) : Set (Set U) := {L ∈ C | S ⊆ L}

/-- Definitional equation for `consistentLanguages`. -/
lemma consistentLanguages_def (C : Set (Set U)) (S : Set U) :
    consistentLanguages C S = {L ∈ C | S ⊆ L} := by rfl

/-- Membership characterization for `consistentLanguages C S`. -/
@[simp, grind =] lemma mem_consistentLanguages_iff {C : Set (Set U)} {S L : Set U} :
    L ∈ consistentLanguages C S ↔ L ∈ C ∧ S ⊆ L := Iff.rfl

/-- Monotonicity of `consistentLanguages` in the collection $C_1 \subseteq C_2$. -/
theorem consistentLanguages_mono {C₁ C₂ : Set (Set U)} (hC : C₁ ⊆ C₂) (S : Set U) :
    consistentLanguages C₁ S ⊆ consistentLanguages C₂ S :=
  fun _ ⟨hL, hSL⟩ ↦ ⟨hC hL, hSL⟩

/-- Antitonicity of `consistentLanguages` in the sample $S_1 \subseteq S_2$. -/
theorem consistentLanguages_anti (C : Set (Set U)) {S₁ S₂ : Set U} (hS : S₁ ⊆ S₂) :
    consistentLanguages C S₂ ⊆ consistentLanguages C S₁ :=
  fun _ ⟨hL, hS₂L⟩ ↦ ⟨hL, hS.trans hS₂L⟩

/-- Collection-relative closure $\mathrm{Cl}_C(S) = \bigcap_{L \in C,\, S \subseteq L} L$ of a
sample $S \subseteq U$. -/
def langClosure (C : Set (Set U)) (S : Set U) : Set U := ⋂ L ∈ consistentLanguages C S, L

/-- Definitional equation for `langClosure`. -/
lemma langClosure_def (C : Set (Set U)) (S : Set U) :
    langClosure C S = ⋂ L ∈ consistentLanguages C S, L := by rfl

/-- Membership characterization for `langClosure C S`. -/
@[grind =] lemma mem_langClosure_iff {C : Set (Set U)} {S : Set U} {u : U} :
    u ∈ langClosure C S ↔ ∀ L ∈ C, S ⊆ L → u ∈ L := by simp [langClosure]

/-- Every sample $S \subseteq U$ is contained in its closure `langClosure C S`. -/
theorem subset_langClosure (C : Set (Set U)) (S : Set U) : S ⊆ langClosure C S :=
  fun _ hu ↦ mem_langClosure_iff.mpr fun _ _ hSL ↦ hSL hu

/-- Monotonicity of `langClosure C S` in the sample $S_1 \subseteq S_2$. -/
theorem langClosure_mono_sample (C : Set (Set U)) {S₁ S₂ : Set U} (hS : S₁ ⊆ S₂) :
    langClosure C S₁ ⊆ langClosure C S₂ :=
  fun _ hu ↦ mem_langClosure_iff.mpr fun L hLC hS₂L ↦
    (mem_langClosure_iff.mp hu) L hLC (hS.trans hS₂L)

/-- For any $L \in C$ containing $S$, `langClosure C S` is contained in $L$. -/
theorem langClosure_subset_of_mem {C : Set (Set U)} {S L : Set U} (hL : L ∈ C) (hSL : S ⊆ L) :
    langClosure C S ⊆ L :=
  fun _ hu ↦ (mem_langClosure_iff.mp hu) L hL hSL

/-- Over an infinite universe $U$, if no language in $C$ is consistent with $S$, then
`langClosure C S` equals $U$ and is therefore infinite. -/
theorem infinite_langClosure_of_not_nonempty [Infinite U] {C : Set (Set U)} {S : Set U}
    (h : ¬ (consistentLanguages C S).Nonempty) : (langClosure C S).Infinite := by
  have huniv : langClosure C S = Set.univ := by
    ext u; simp only [mem_langClosure_iff, Set.mem_univ, iff_true]
    exact fun L hLC hSL ↦ (h ⟨L, hLC, hSL⟩).elim
  rw [huniv]; exact Set.infinite_univ

/-- Set of finite sample cardinalities $|S|$ whose closure `langClosure C S` is finite. -/
def closureDimSet (C : Set (Set U)) : Set ℕ :=
  {d : ℕ | ∃ S : Finset U, #S = d ∧ (langClosure C (S : Set U)).Finite}

/-- Definitional equation for `closureDimSet`. -/
lemma closureDimSet_def (C : Set (Set U)) :
    closureDimSet C = {d : ℕ | ∃ S : Finset U, #S = d ∧ (langClosure C (S : Set U)).Finite} := by
      rfl

/-- Membership characterization for `closureDimSet C`. -/
@[simp, grind =] lemma mem_closureDimSet {C : Set (Set U)} {d : ℕ} :
    d ∈ closureDimSet C ↔ ∃ S : Finset U, #S = d ∧ (langClosure C (S : Set U)).Finite := Iff.rfl

/-- Closure dimension of a collection $C$, defined as $\sup \{|S| \mid |\mathrm{Cl}_C(S)| <
\infty\}$. -/
noncomputable def closureDim (C : Set (Set U)) : ℕ := sSup (closureDimSet C)

/-- Definitional equation for `closureDim`. -/
lemma closureDim_def : (closureDim : Set (Set U) → ℕ) = fun C ↦ sSup (closureDimSet C) := by rfl

/-- Evaluation of `closureDim` on a collection $C$. -/
@[simp, grind =] lemma closureDim_apply (C : Set (Set U)) :
    closureDim C = sSup (closureDimSet C) := by rfl

/-- Whenever `closureDimSet C` is bounded above, every finite sample $S$ with `#S > closureDim C`
has infinite closure `langClosure C S`. -/
theorem infinite_langClosure_of_closureDim_lt {C : Set (Set U)} (hbdd : BddAbove (closureDimSet C))
    {S : Finset U} (hS : closureDim C < #S) :
    (langClosure C (S : Set U)).Infinite :=
  fun hfin ↦ not_le_of_gt hS (by rw [closureDim_apply]; exact le_csSup hbdd ⟨S, rfl, hfin⟩)

/-- Li--Raman--Tewari uniform generation closure bound: over a countably infinite universe $U$, if
$G$ uniformly generates for a language collection $C$ from round $t^\star$ onward, then every finite
sample $S$ of cardinality `#S > t_star` has infinite closure `langClosure C S`. -/
theorem infinite_langClosure_of_uniformGenerates [Countable U] [Infinite U] {G : List U → U}
    {C : Set (Set U)} {t_star : ℕ} (hC : IsLanguageCollection C)
    (hG : ∀ K ∈ C, ∀ x, IsEnumeration K x → ∀ t ≥ t_star,
      G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1))
    {S : Finset U} (hS : t_star < #S) :
    (langClosure C (S : Set U)).Infinite := by
  by_cases hne : (consistentLanguages C (S : Set U)).Nonempty
  · intro hfin
    let F : Finset U := hfin.toFinset
    have hSF : S ⊆ F := fun u hu ↦ hfin.mem_toFinset.mpr (subset_langClosure C (S : Set U) hu)
    have hcard : t_star < #F := hS.trans_le (card_le_card hSF)
    let l : List U := F.toList
    have hlen : l.length = #F := F.length_toList
    have hl_nodup : l.Nodup := F.nodup_toList
    have ht_eq : (l.length - 1) + 1 = l.length := by omega
    have ht_ge : t_star ≤ l.length - 1 := by omega
    have hG_mem : ∀ K ∈ consistentLanguages C (S : Set U),
        G l ∈ K ∧ G l ∉ langClosure C (S : Set U) := by
      rintro K ⟨hKC, hSK⟩
      have hlK : ∀ u ∈ l, u ∈ K := fun u hu ↦
        langClosure_subset_of_mem hKC hSK (hfin.mem_toFinset.mp (F.mem_toList.mp hu))
      rcases exists_isEnumeration_of_prefix (isLanguage_iff.mp (hC K hKC)) hl_nodup hlK with
        ⟨x, hx_enum, hx_pref⟩
      have hout := hG K hKC x hx_enum (l.length - 1) ht_ge
      rw [ht_eq, hx_pref] at hout
      refine ⟨hout.1, fun hcl ↦ hout.2 ?_⟩
      rw [mem_enumPrefixSet_iff_mem_seqPrefix, hx_pref]
      exact F.mem_toList.mpr (hfin.mem_toFinset.mpr hcl)
    rcases hne with ⟨K₀, hK₀⟩
    exact (hG_mem K₀ hK₀).2
      (mem_langClosure_iff.mpr fun K hKC hSK ↦ (hG_mem K ⟨hKC, hSK⟩).1)
  · exact infinite_langClosure_of_not_nonempty hne

/-- Over a countably infinite universe $U$, every uniformly generatable language collection $C$ has
a bounded-above `closureDimSet C` (finite closure dimension). -/
theorem bddAbove_closureDimSet_of_isUniformlyGeneratable [Countable U] [Infinite U]
    {C : Set (Set U)} (hC : IsLanguageCollection C) (hgen : IsUniformlyGeneratable C) :
    BddAbove (closureDimSet C) := by
  rcases hgen with ⟨G, t_star, hG⟩
  refine ⟨t_star, fun d ⟨S, hd, hfin⟩ ↦ ?_⟩
  by_contra hlt
  exact infinite_langClosure_of_uniformGenerates hC hG (hd ▸ Nat.lt_of_not_ge hlt) hfin

/-- Over a countably infinite universe $U$, for any uniformly generatable language collection $C$,
every finite sample $S$ with `#S > closureDim C` has infinite closure `langClosure C S`. -/
theorem infinite_langClosure_of_closureDim_lt_of_uniform [Countable U] [Infinite U]
    {C : Set (Set U)} (hC : IsLanguageCollection C) (hgen : IsUniformlyGeneratable C)
    {S : Finset U} (hS : closureDim C < #S) :
    (langClosure C (S : Set U)).Infinite :=
  infinite_langClosure_of_closureDim_lt (bddAbove_closureDimSet_of_isUniformlyGeneratable hC hgen)
    hS

/-- Li--Raman--Tewari countable-union decomposition: every non-uniformly generatable collection $C$
is the union of a monotone sequence $C_0 \subseteq C_1 \subseteq \dots$ of uniformly generatable
subcollections. -/
theorem IsNonUniformlyGeneratable.exists_countable_union_uniform {C : Set (Set U)}
    (hgen : IsNonUniformlyGeneratable C) :
    ∃ C_seq : ℕ → Set (Set U), Monotone C_seq ∧ C = ⋃ i, C_seq i ∧
      ∀ i, IsUniformlyGeneratable (C_seq i) := by
  rcases hgen with ⟨G, hG⟩
  let C_seq : ℕ → Set (Set U) := fun i ↦
    {K ∈ C | ∀ x : ℕ → U, IsEnumeration K x →
      ∀ t ≥ i, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)}
  refine ⟨C_seq, fun i j hij K ⟨hKC, hKi⟩ ↦ ⟨hKC, fun x hx t htj ↦ hKi x hx t (hij.trans htj)⟩,
    Set.Subset.antisymm (fun K hKC ↦ ?_) (Set.iUnion_subset fun _ _ hK ↦ hK.1),
    fun i ↦ ⟨G, i, fun _ hK ↦ hK.2⟩⟩
  rcases hG K hKC with ⟨t_star, ht⟩
  exact Set.mem_iUnion.mpr ⟨t_star, hKC, ht⟩

end ClosureAndDecomposition

section ProjectionsAndIsomorphisms

variable {U V W : Type*}

/-- Projection of a collection $C \subseteq \mathcal{P}(U)$ onto a sub-universe $U' \subseteq U$,
retaining only infinite intersections $K \cap U'$. -/
def projCollection (C : Set (Set U)) (U' : Set U) : Set (Set U) :=
  {K' : Set U | ∃ K ∈ C, K ∩ U' = K' ∧ K'.Infinite}

/-- Definitional equation for `projCollection`. -/
lemma projCollection_def (C : Set (Set U)) (U' : Set U) :
    projCollection C U' = {K' : Set U | ∃ K ∈ C, K ∩ U' = K' ∧ K'.Infinite} := by rfl

/-- Membership characterization for `projCollection C U'`. -/
@[grind =] lemma mem_projCollection_iff {C : Set (Set U)} {U' K' : Set U} :
    K' ∈ projCollection C U' ↔ ∃ K ∈ C, K ∩ U' = K' ∧ K'.Infinite := Iff.rfl

/-- Every projected collection `projCollection C U'` is a collection of infinite languages. -/
theorem isLanguageCollection_projCollection (C : Set (Set U)) (U' : Set U) :
    IsLanguageCollection (projCollection C U') :=
  fun _ ⟨_, _, _, hinf⟩ ↦ isLanguage_iff.mpr hinf

/-- Projecting the empty collection onto any $U' \subseteq U$ yields the empty collection. -/
@[simp] theorem projCollection_empty (U' : Set U) :
    projCollection (∅ : Set (Set U)) U' = ∅ := by ext; simp [mem_projCollection_iff]

/-- Subtype restriction of a collection $C \subseteq \mathcal{P}(U)$ onto the carrier type $U'$ for
a subset $U' \subseteq U$, retaining only infinite preimages. -/
def restrictCollection (C : Set (Set U)) (U' : Set U) : Set (Set U') :=
  {K' : Set U' | ∃ K ∈ C, Subtype.val ⁻¹' K = K' ∧ K'.Infinite}

/-- Definitional equation for `restrictCollection`. -/
lemma restrictCollection_def (C : Set (Set U)) (U' : Set U) :
    restrictCollection C U' = {K' : Set U' | ∃ K ∈ C, Subtype.val ⁻¹' K = K' ∧ K'.Infinite} := by
      rfl

/-- Membership characterization for `restrictCollection C U'`. -/
@[grind =] lemma mem_restrictCollection_iff {C : Set (Set U)} {U' : Set U} {K' : Set U'} :
    K' ∈ restrictCollection C U' ↔ ∃ K ∈ C, Subtype.val ⁻¹' K = K' ∧ K'.Infinite := Iff.rfl

private lemma pmap_seqPrefix_eq {U' : Set U} {x : ℕ → U} (hxU' : ∀ n, x n ∈ U') (m : ℕ)
    (hsub : ∀ u ∈ seqPrefix x m, u ∈ U') :
    (seqPrefix x m).pmap (fun u hu ↦ (⟨u, hu⟩ : U')) hsub =
      seqPrefix (fun n ↦ (⟨x n, hxU' n⟩ : U')) m := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_pmap, seqPrefix_apply, List.getElem_map, List.getElem_range]

/-- For any non-empty sub-universe $U' \subseteq U$, noiseless generatability in the limit of the
ambient projection `projCollection C U'` is equivalent to noiseless generatability in the limit of
the subtype collection `restrictCollection C U'`. -/
theorem isGeneratableInLimit_projCollection_iff_restrictCollection {C : Set (Set U)} {U' : Set U}
    (hU' : U'.Nonempty) :
    IsGeneratableInLimit (projCollection C U') ↔
      IsGeneratableInLimit (restrictCollection C U') := by
  classical
  rcases hU' with ⟨u₀, hu₀⟩
  refine ⟨fun ⟨G, hG⟩ ↦ ?_, fun ⟨G', hG'⟩ ↦ ?_⟩
  · let G' : List U' → U' := fun hist ↦
      if hm : G (hist.map Subtype.val) ∈ U' then ⟨G (hist.map Subtype.val), hm⟩ else ⟨u₀, hu₀⟩
    refine ⟨G', fun K' ⟨K, hKC, hpre, hK'inf⟩ x' hx' ↦ ?_⟩
    rcases isEnumeration_iff.mp hx' with ⟨hinj', hrange'⟩
    have himg : Subtype.val '' K' = K ∩ U' :=
      Set.ext fun u ↦ ⟨fun ⟨⟨v, hvU'⟩, hvK', hvu⟩ ↦
          hvu ▸ ⟨Set.mem_preimage.mp (hpre.symm ▸ hvK'), hvU'⟩,
        fun ⟨huK, huU'⟩ ↦ ⟨⟨u, huU'⟩, hpre ▸ Set.mem_preimage.mpr huK, rfl⟩⟩
    have hK₁_mem : K ∩ U' ∈ projCollection C U' :=
      ⟨K, hKC, rfl, himg ▸ hK'inf.image Subtype.val_injective.injOn⟩
    let x : ℕ → U := Subtype.val ∘ x'
    have hx_enum : IsEnumeration (K ∩ U') x := isEnumeration_iff.mpr
      ⟨Subtype.val_injective.comp hinj', by rw [Set.range_comp, hrange', himg]⟩
    rcases hG (K ∩ U') hK₁_mem x hx_enum with ⟨t_star, ht⟩
    refine ⟨t_star, fun t hle ↦ ?_⟩
    have hpref : (seqPrefix x' (t + 1)).map Subtype.val = seqPrefix x (t + 1) := by
      rw [seqPrefix_apply, seqPrefix_apply, List.map_map]
    have hout := ht t hle
    have hm : G ((seqPrefix x' (t + 1)).map Subtype.val) ∈ U' := by rw [hpref]; exact hout.1.2
    have hG'_eq : (G' (seqPrefix x' (t + 1))).1 = G (seqPrefix x (t + 1)) := by
      dsimp only [G']; rw [dite_eq_left hm]; exact congrArg G hpref
    refine ⟨?_, fun hseen ↦ hout.2 ?_⟩
    · rw [← hpre, Set.mem_preimage, hG'_eq]; exact hout.1.1
    · rcases mem_enumPrefixSet.mp hseen with ⟨k, hk, hkx⟩
      exact mem_enumPrefixSet.mpr ⟨k, hk, by rw [← hG'_eq, ← hkx]; rfl⟩
  · let G : List U → U := fun hist ↦
      if hsub : ∀ u ∈ hist, u ∈ U' then
        (G' (hist.pmap (fun u hu ↦ (⟨u, hu⟩ : U')) hsub)).1
      else u₀
    refine ⟨G, fun K₁ ⟨K, hKC, hK₁_eq, hK₁_inf⟩ x hx ↦ ?_⟩
    rcases isEnumeration_iff.mp hx with ⟨hinj, hrange⟩
    let K' : Set U' := Subtype.val ⁻¹' K
    have himg : Subtype.val '' K' = K₁ :=
      Set.ext fun u ↦ ⟨fun ⟨⟨v, hvU'⟩, hvK, hvu⟩ ↦ hvu ▸ hK₁_eq ▸ ⟨hvK, hvU'⟩,
        fun hu ↦ let ⟨huK, huU'⟩ := hK₁_eq.symm ▸ hu; ⟨⟨u, huU'⟩, huK, rfl⟩⟩
    have hK'_inf : K'.Infinite := fun hfin ↦ hK₁_inf (himg ▸ hfin.image Subtype.val)
    have hxU' : ∀ n : ℕ, x n ∈ U' := fun n ↦ (hK₁_eq ▸ hrange ▸ ⟨n, rfl⟩ : x n ∈ K ∩ U').2
    let x' : ℕ → U' := fun n ↦ ⟨x n, hxU' n⟩
    have hx'_enum : IsEnumeration K' x' := isEnumeration_iff.mpr
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), Set.ext fun y ↦ ⟨fun ⟨n, hn⟩ ↦ by
        have hmem : x n ∈ K ∩ U' := hK₁_eq ▸ hrange ▸ ⟨n, rfl⟩
        exact hn ▸ hmem.1, fun hy ↦ by
        have hy_mem : y.1 ∈ Set.range x := by rw [hrange, ← hK₁_eq]; exact ⟨hy, y.2⟩
        rcases hy_mem with ⟨n, hn⟩
        exact ⟨n, Subtype.ext hn⟩⟩⟩
    rcases hG' K' ⟨K, hKC, rfl, hK'_inf⟩ x' hx'_enum with ⟨t_star, ht⟩
    refine ⟨t_star, fun t hle ↦ ?_⟩
    have hsub : ∀ u ∈ seqPrefix x (t + 1), u ∈ U' := fun u hu ↦ by
      rcases mem_seqPrefix.mp hu with ⟨k, _, rfl⟩; exact hxU' k
    have hG_eq : G (seqPrefix x (t + 1)) = (G' (seqPrefix x' (t + 1))).1 := by
      dsimp only [G]
      rw [dite_eq_left hsub, pmap_seqPrefix_eq hxU' (t + 1) hsub]
    have hout := ht t hle
    rw [hG_eq]
    refine ⟨hK₁_eq ▸ ⟨hout.1, (G' (seqPrefix x' (t + 1))).2⟩, fun hseen ↦ hout.2 ?_⟩
    rcases mem_enumPrefixSet.mp hseen with ⟨k, hk, hkx⟩
    exact mem_enumPrefixSet.mpr ⟨k, hk, Subtype.ext hkx⟩

/-- Pushforward collection $f(C) = \{f(L) \mid L \in C\}$ induced by a map $f : U \to V$. -/
def mapCollection (f : U → V) (C : Set (Set U)) : Set (Set V) := (fun L ↦ f '' L) '' C

/-- Definitional equation for `mapCollection`. -/
lemma mapCollection_def (f : U → V) (C : Set (Set U)) :
    mapCollection f C = (fun L ↦ f '' L) '' C := by rfl

/-- Membership characterization for `mapCollection f C`. -/
@[grind =] lemma mem_mapCollection_iff {f : U → V} {C : Set (Set U)} {L' : Set V} :
    L' ∈ mapCollection f C ↔ ∃ L ∈ C, f '' L = L' := Iff.rfl

/-- Mapping a collection by the identity function leaves it unchanged. -/
@[simp] theorem mapCollection_id (C : Set (Set U)) : mapCollection id C = C := by
  ext L; simp [mapCollection]

/-- Functoriality of `mapCollection` under function composition. -/
theorem mapCollection_comp (g : V → W) (f : U → V) (C : Set (Set U)) :
    mapCollection (g ∘ f) C = mapCollection g (mapCollection f C) := by
  ext L; simp [mapCollection, Set.image_image]

/-- Two collections $C \subseteq \mathcal{P}(U)$ and $C' \subseteq \mathcal{P}(V)$ are isomorphic if
there exists a bijection $e : U \simeq V$ pushing $C$ forward to $C'$. -/
def CollectionIso (C : Set (Set U)) (C' : Set (Set V)) : Prop :=
  ∃ e : U ≃ V, mapCollection e C = C'

/-- Definitional equation for `CollectionIso`. -/
lemma collectionIso_def (C : Set (Set U)) (C' : Set (Set V)) :
    CollectionIso C C' = ∃ e : U ≃ V, mapCollection e C = C' := by rfl

/-- Characterization of `CollectionIso C C'`. -/
@[grind =] lemma collectionIso_iff {C : Set (Set U)} {C' : Set (Set V)} :
    CollectionIso C C' ↔ ∃ e : U ≃ V, mapCollection e C = C' := Iff.rfl

/-- Reflexivity of `CollectionIso`. -/
theorem CollectionIso.refl (C : Set (Set U)) : CollectionIso C C :=
  ⟨Equiv.refl U, by ext L; simp [mapCollection]⟩

/-- Symmetry of `CollectionIso`. -/
theorem CollectionIso.symm {C : Set (Set U)} {C' : Set (Set V)} (h : CollectionIso C C') :
    CollectionIso C' C := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e.symm, ?_⟩; ext L; simp [mapCollection, Set.image_image]

/-- Transitivity of `CollectionIso`. -/
theorem CollectionIso.trans {C₁ : Set (Set U)} {C₂ : Set (Set V)} {C₃ : Set (Set W)}
    (h₁₂ : CollectionIso C₁ C₂) (h₂₃ : CollectionIso C₂ C₃) :
    CollectionIso C₁ C₃ := by
  rcases h₁₂ with ⟨e₁, rfl⟩; rcases h₂₃ with ⟨e₂, rfl⟩
  refine ⟨e₁.trans e₂, ?_⟩; ext L; simp [mapCollection, Set.image_image]

private lemma CollectionIso.isGeneratableInLimit_imp {C : Set (Set U)} {C' : Set (Set V)}
    (h : CollectionIso C C') (hgen : IsGeneratableInLimit C) : IsGeneratableInLimit C' := by
  rcases h with ⟨e, rfl⟩
  rcases hgen with ⟨G, hG⟩
  refine ⟨fun hist ↦ e (G (hist.map e.symm)), fun L' hL' x' hx' ↦ ?_⟩
  rcases mem_mapCollection_iff.mp hL' with ⟨K, hKC, rfl⟩
  rcases isEnumeration_iff.mp hx' with ⟨hinj', hrange'⟩
  let x : ℕ → U := e.symm ∘ x'
  have hx : IsEnumeration K x := isEnumeration_iff.mpr
    ⟨e.symm.injective.comp hinj', by rw [Set.range_comp, hrange', e.symm_image_image]⟩
  rcases hG K hKC x hx with ⟨t_star, ht⟩
  refine ⟨t_star, fun t hle ↦ ?_⟩
  have hpref : (seqPrefix x' (t + 1)).map e.symm = seqPrefix x (t + 1) := by
    rw [seqPrefix_apply, seqPrefix_apply, List.map_map]
  dsimp only
  rw [hpref]
  have hout := ht t hle
  refine ⟨⟨G (seqPrefix x (t + 1)), hout.1, rfl⟩, fun hseen ↦ hout.2 ?_⟩
  rcases mem_enumPrefixSet.mp hseen with ⟨k, hk, hkx⟩
  exact mem_enumPrefixSet.mpr ⟨k, hk, by simpa [x] using congrArg e.symm hkx⟩

/-- Isomorphic collections are simultaneously generatable or ungeneratable in the limit. -/
theorem CollectionIso.isGeneratableInLimit_iff {C : Set (Set U)} {C' : Set (Set V)}
    (h : CollectionIso C C') :
    IsGeneratableInLimit C ↔ IsGeneratableInLimit C' :=
  ⟨h.isGeneratableInLimit_imp, h.symm.isGeneratableInLimit_imp⟩

end ProjectionsAndIsomorphisms

section ConcreteWitnesses

open Finset

/-- Two-language parity collection over $\mathbb{N}$ consisting of the even natural numbers and the
odd natural numbers. -/
def evenOddCollection : Set (Set ℕ) := {{k : ℕ | Even k}, {k : ℕ | Odd k}}

/-- Definitional equation for `evenOddCollection`. -/
lemma evenOddCollection_def :
    evenOddCollection = ({{k : ℕ | Even k}, {k : ℕ | Odd k}} : Set (Set ℕ)) := by rfl

/-- Membership characterization for `evenOddCollection`. -/
@[simp, grind =] lemma mem_evenOddCollection_iff {L : Set ℕ} :
    L ∈ evenOddCollection ↔ L = {k : ℕ | Even k} ∨ L = {k : ℕ | Odd k} := by
  simp [evenOddCollection]

/-- The parity collection `evenOddCollection` is a language collection of infinite subsets of
$\mathbb{N}$. -/
theorem isLanguageCollection_evenOddCollection : IsLanguageCollection evenOddCollection := by
  intro L hL
  rcases mem_evenOddCollection_iff.mp hL with rfl | rfl
  · exact isLanguage_iff.mpr <| Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
      (fun a b hab ↦ by dsimp at hab; omega) fun m ↦ by simp
  · exact isLanguage_iff.mpr <| Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
      (fun a b hab ↦ by dsimp at hab; omega) fun m ↦ by simp [Odd]

private lemma le_foldr_max_of_mem : ∀ {l : List ℕ} {u : ℕ}, u ∈ l → u ≤ l.foldr max 0
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: l, u, h => by
    rcases List.mem_cons.mp h with ha | hmem
    · exact ha ▸ le_max_left a (l.foldr max 0)
    · exact (le_foldr_max_of_mem hmem).trans (le_max_right a (l.foldr max 0))

private lemma headD_seqPrefix_succ (x : ℕ → ℕ) (t : ℕ) :
    (seqPrefix x (t + 1)).headD 0 = x 0 := by
  have htake : (seqPrefix x (t + 1)).take 1 = [x 0] := by
    rw [seqPrefix_take x (Nat.succ_le_succ (Nat.zero_le t)), seqPrefix_apply]; rfl
  cases h : seqPrefix x (t + 1) with
  | nil => simp [h] at htake
  | cons a tl => simpa [h] using htake

private lemma evenOddGenerator_mem :
    ∀ K ∈ evenOddCollection, ∀ x : ℕ → ℕ, IsEnumeration K x → ∀ t ≥ 0,
      (2 * (seqPrefix x (t + 1)).foldr max 0 + 2 + (seqPrefix x (t + 1)).headD 0 % 2) ∈
        K \ enumPrefixSet x (t + 1) := by
  intro K hKC x hx t _
  rcases isEnumeration_iff.mp hx with ⟨_, hrange⟩
  have hhead := headD_seqPrefix_succ x t
  have hx0 : x 0 ∈ K := hrange ▸ ⟨0, rfl⟩
  refine ⟨?_, fun hseen ↦ ?_⟩
  · rw [hhead]
    rcases mem_evenOddCollection_iff.mp hKC with rfl | rfl
    · simp only [Set.mem_ofPred_eq, even_iff_two_dvd] at hx0 ⊢; omega
    · simp only [Set.mem_ofPred_eq, Nat.odd_iff] at hx0 ⊢; omega
  · have hle := le_foldr_max_of_mem (mem_enumPrefixSet_iff_mem_seqPrefix.mp hseen)
    omega

/-- The parity collection `evenOddCollection` is uniformly generatable over $\mathbb{N}$. -/
theorem isUniformlyGeneratable_evenOddCollection : IsUniformlyGeneratable evenOddCollection :=
  ⟨fun hist ↦ 2 * hist.foldr max 0 + 2 + hist.headD 0 % 2, 0, evenOddGenerator_mem⟩

/-- The parity collection `evenOddCollection` is not generatable in the limit without samples. -/
theorem not_isGeneratableInLimitWithoutSamples_evenOddCollection :
    ¬ IsGeneratableInLimitWithoutSamples evenOddCollection := by
  rintro ⟨G, _, hlim⟩
  rcases hlim {k : ℕ | Even k} (mem_evenOddCollection_iff.mpr (Or.inl rfl)) with ⟨t₁, ht₁⟩
  rcases hlim {k : ℕ | Odd k} (mem_evenOddCollection_iff.mpr (Or.inr rfl)) with ⟨t₂, ht₂⟩
  have hev : Even (G (max t₁ t₂)) := ht₁ (max t₁ t₂) (le_max_left t₁ t₂)
  have hodd : Odd (G (max t₁ t₂)) := ht₂ (max t₁ t₂) (le_max_right t₁ t₂)
  rw [even_iff_two_dvd] at hev
  rw [Nat.odd_iff] at hodd
  omega

/-- The parity collection `evenOddCollection` is not uniformly generatable without samples. -/
theorem not_isUniformlyGeneratableWithoutSamples_evenOddCollection :
    ¬ IsUniformlyGeneratableWithoutSamples evenOddCollection :=
  fun h ↦ not_isGeneratableInLimitWithoutSamples_evenOddCollection h.to_inLimit

/-- The closure dimension of `evenOddCollection` equals $0$. -/
theorem closureDim_evenOddCollection : closureDim evenOddCollection = 0 := by
  rw [closureDim_apply]
  have hsub : closureDimSet evenOddCollection ⊆ {0} := by
    rintro d ⟨S, rfl, hfin⟩
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact infinite_langClosure_of_uniformGenerates
      (G := fun hist : List ℕ ↦ 2 * hist.foldr max 0 + 2 + hist.headD 0 % 2)
      isLanguageCollection_evenOddCollection evenOddGenerator_mem (Nat.pos_of_ne_zero hne) hfin
  refine Nat.eq_zero_of_le_zero ?_
  rcases Set.eq_empty_or_nonempty (closureDimSet evenOddCollection) with hemp | hne
  · rw [hemp, csSup_empty]; exact le_rfl
  · exact csSup_le hne fun d hd ↦ Nat.le_of_eq (Set.mem_singleton_iff.mp (hsub hd))

/-- The singleton collection $\{\emptyset\}$ over $\mathbb{N}$ is not a collection of languages. -/
theorem not_isLanguageCollection_singleton_empty :
    ¬ IsLanguageCollection ({∅} : Set (Set ℕ)) :=
  fun h ↦ not_isLanguage_empty ℕ (h ∅ (Set.mem_singleton ∅))

end ConcreteWitnesses

end PaperLib.LanguageIdentification
