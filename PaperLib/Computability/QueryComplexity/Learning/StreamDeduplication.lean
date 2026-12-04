module

public import PaperLib.Computability.QueryComplexity.Learning.LanguageGeneration

/-!
# Stream Deduplication under Repetitions for Language Generation in the Limit

First-occurrence indices, canonical unique sub-enumerations, left-to-right history deduplication of
set-based language generators, repetition streams, and invariance of generation in the limit,
approximate breadth, and set-based asymptotic densities under stream repetitions (Gold 1967;
Kleinberg and Mullainathan 2024; Kleinberg and Wei 2025; Raman, Raman, and Tewari 2025).

## Main declarations

- `PaperLib.LanguageIdentification.IsFirstOccurrence`,
  `PaperLib.LanguageIdentification.firstOccurrenceSet`,
  `PaperLib.LanguageIdentification.uniqueSubEnum`
- `PaperLib.LanguageIdentification.dedupSetGenerator`,
  `PaperLib.LanguageIdentification.IsRepetitionStreamOf`,
  `PaperLib.LanguageIdentification.RepetitionRegime`
- `PaperLib.LanguageIdentification.range_restrict_firstOccurrenceSet`,
  `PaperLib.LanguageIdentification.range_uniqueSubEnum`,
  `PaperLib.LanguageIdentification.infinite_firstOccurrenceSet`,
  `PaperLib.LanguageIdentification.injective_uniqueSubEnum`,
  `PaperLib.LanguageIdentification.isEnumeration_uniqueSubEnum`
- `PaperLib.LanguageIdentification.GeneratesInLimitSetUnder.dedup`,
  `PaperLib.LanguageIdentification.GeneratesInLimitSetUnder.toElementGenerator_dedup`,
  `PaperLib.LanguageIdentification.AchievesApproximateBreadthUnder.dedup`,
  `PaperLib.LanguageIdentification.setLowerDensity_dedupSetGenerator_eq`,
  `PaperLib.LanguageIdentification.setUpperDensity_dedupSetGenerator_eq`,
  `PaperLib.LanguageIdentification.AchievesSetLowerDensityUnder.dedup`
-/

public section

namespace PaperLib.LanguageIdentification

section FirstOccurrences

variable {U : Type*}

/-- An index $n \in \mathbb{N}$ is a first occurrence in $x$ if $x_m \ne x_n$ for all $m < n$. -/
def IsFirstOccurrence (x : ℕ → U) (n : ℕ) : Prop := ∀ m < n, x m ≠ x n

/-- Definitional equation for `IsFirstOccurrence`. -/
lemma isFirstOccurrence_def (x : ℕ → U) :
    IsFirstOccurrence x = fun n ↦ ∀ m < n, x m ≠ x n := by rfl

/-- Index $n$ is a first occurrence in $x$ iff $x_m \ne x_n$ for all $m < n$. -/
@[grind =] lemma isFirstOccurrence_iff {x : ℕ → U} {n : ℕ} :
    IsFirstOccurrence x n ↔ ∀ m < n, x m ≠ x n := Iff.rfl

/-- Index $0$ is always a first occurrence in any stream $x$. -/
lemma isFirstOccurrence_zero (x : ℕ → U) : IsFirstOccurrence x 0 :=
  fun _ hm ↦ absurd hm (Nat.not_lt_zero _)

/-- Computable decidability of `IsFirstOccurrence` on $x$ when $U$ has decidable equality. -/
instance instDecidablePredIsFirstOccurrence [DecidableEq U] (x : ℕ → U) :
    DecidablePred (IsFirstOccurrence x) := fun n ↦
  @decidable_of_iff _ _ isFirstOccurrence_iff.symm (Nat.decidableBallLT n (fun m _ ↦ x m ≠ x n))

/-- Index $1$ is a first occurrence in the identity stream on $\mathbb{N}$. -/
theorem isFirstOccurrence_id_one : IsFirstOccurrence (id : ℕ → ℕ) 1 :=
  fun _ hm ↦ by dsimp; omega

/-- Index $1$ is not a first occurrence in any constant stream. -/
theorem not_isFirstOccurrence_const_one (u : U) : ¬ IsFirstOccurrence (fun _ ↦ u) 1 :=
  fun h ↦ h 0 Nat.zero_lt_one rfl

/-- The set of first-occurrence indices in a stream $x : \mathbb{N} \to U$. -/
def firstOccurrenceSet (x : ℕ → U) : Set ℕ := {n : ℕ | IsFirstOccurrence x n}

/-- Definitional equation for `firstOccurrenceSet`. -/
lemma firstOccurrenceSet_def (x : ℕ → U) :
    firstOccurrenceSet x = {n : ℕ | IsFirstOccurrence x n} := by rfl

/-- Membership in `firstOccurrenceSet x` holds iff the index is a first occurrence in $x$. -/
@[simp, grind =] lemma mem_firstOccurrenceSet_iff {x : ℕ → U} {n : ℕ} :
    n ∈ firstOccurrenceSet x ↔ IsFirstOccurrence x n := Iff.rfl

/-- Canonical unique sub-enumeration $\tilde{x}_k = x_{\nu_k}$ along first-occurrence indices. -/
noncomputable def uniqueSubEnum (x : ℕ → U) : ℕ → U := fun k ↦ x (Nat.nth (IsFirstOccurrence x) k)

/-- Definitional equation for `uniqueSubEnum`. -/
lemma uniqueSubEnum_def (x : ℕ → U) :
    uniqueSubEnum x = fun k ↦ x (Nat.nth (IsFirstOccurrence x) k) := by rfl

/-- Evaluation of `uniqueSubEnum x` at index $k$. -/
@[simp, grind =] lemma uniqueSubEnum_apply (x : ℕ → U) (k : ℕ) :
    uniqueSubEnum x k = x (Nat.nth (IsFirstOccurrence x) k) := by rfl

/-- Over any universe $U$, restricting $x : \mathbb{N} \to U$ to `firstOccurrenceSet x` preserves
its range. -/
@[simp] theorem range_restrict_firstOccurrenceSet (x : ℕ → U) :
    Set.range (fun p : firstOccurrenceSet x ↦ x p.1) = Set.range x := by
  classical exact Set.ext fun w ↦ ⟨fun ⟨⟨n, _⟩, h⟩ ↦ ⟨n, h⟩, fun hw ↦
    ⟨⟨Nat.find hw, fun m hm heq ↦ Nat.find_min hw hm (heq.trans (Nat.find_spec hw))⟩,
      Nat.find_spec hw⟩⟩

/-- Over any universe $U$, the canonical unique sub-enumeration of $x : \mathbb{N} \to U$ has range
$\mathrm{range}(x)$. -/
@[simp] theorem range_uniqueSubEnum (x : ℕ → U) : Set.range (uniqueSubEnum x) = Set.range x := by
  classical
  refine Set.ext fun w ↦ ⟨fun ⟨k, h⟩ ↦ ⟨_, h⟩, fun hw ↦ ?_⟩
  rcases (range_restrict_firstOccurrenceSet x).symm ▸ hw with ⟨⟨n, hn⟩, rfl⟩
  have hn' : IsFirstOccurrence x n := mem_firstOccurrenceSet_iff.mp hn
  exact ⟨Nat.count (IsFirstOccurrence x) n, congrArg x (Nat.nth_count hn')⟩

/-- If $x : \mathbb{N} \to U$ has infinite range, its set of first-occurrence indices is
infinite. -/
theorem infinite_firstOccurrenceSet {x : ℕ → U} (hx : (Set.range x).Infinite) :
    (firstOccurrenceSet x).Infinite := fun hfin ↦
  hx (range_restrict_firstOccurrenceSet x ▸ (hfin.image x).subset
    (by rintro _ ⟨⟨n, hn⟩, rfl⟩; exact ⟨n, hn, rfl⟩))

/-- If $x : \mathbb{N} \to U$ has infinite range, its canonical unique sub-enumeration is
injective. -/
theorem injective_uniqueSubEnum {x : ℕ → U} (hx : (Set.range x).Infinite) :
    Function.Injective (uniqueSubEnum x) := by
  classical
  have hinf : (firstOccurrenceSet x).Infinite := infinite_firstOccurrenceSet hx
  intro a b hab; refine Nat.nth_injective (p := IsFirstOccurrence x) hinf ?_
  have ha := Nat.nth_mem_of_infinite (p := IsFirstOccurrence x) hinf a
  have hb := Nat.nth_mem_of_infinite (p := IsFirstOccurrence x) hinf b
  rcases lt_trichotomy (Nat.nth (IsFirstOccurrence x) a) (Nat.nth (IsFirstOccurrence x) b) with
    hlt | heq | hgt
  exacts [(hb _ hlt hab).elim, heq, (ha _ hgt hab.symm).elim]

/-- If $\mathrm{range}(x) = L$ for an infinite subset $L \subseteq U$, `uniqueSubEnum x`
noiselessly enumerates $L$. -/
theorem isEnumeration_uniqueSubEnum {L : Set U} {x : ℕ → U} (hL : L.Infinite)
    (hrange : Set.range x = L) : IsEnumeration L (uniqueSubEnum x) :=
  isEnumeration_iff.mpr
    ⟨injective_uniqueSubEnum (hrange.symm ▸ hL), (range_uniqueSubEnum x).trans hrange⟩

end FirstOccurrences

section DeduplicatedGeneration

open Filter

variable {U ι : Type*}

/-- Deduplicated set-based generator mapping a finite history $\mathrm{hist}$ to
$G(\mathrm{dedup}(\mathrm{hist}))$. -/
def dedupSetGenerator [DecidableEq U] (G : SetGenerator U) : SetGenerator U :=
  ⟨fun hist ↦ G.generate hist.eraseDups⟩

/-- Definitional equation for `dedupSetGenerator`. -/
lemma dedupSetGenerator_def [DecidableEq U] (G : SetGenerator U) :
    dedupSetGenerator G = ⟨fun hist ↦ G.generate hist.eraseDups⟩ := by rfl

/-- Evaluation of `(dedupSetGenerator G).generate` on history `hist`. -/
@[simp, grind =] lemma dedupSetGenerator_generate [DecidableEq U] (G : SetGenerator U)
    (hist : List U) : (dedupSetGenerator G).generate hist = G.generate hist.eraseDups := by rfl

/-- Evaluation of `(dedupSetGenerator G).outputAt` at round $n$ on stream $x$. -/
lemma dedupSetGenerator_outputAt [DecidableEq U] (G : SetGenerator U) (x : ℕ → U) (n : ℕ) :
    (dedupSetGenerator G).outputAt x n = G.generate (seqPrefix x (n + 1)).eraseDups := by
  rw [SetGenerator.outputAt_apply, dedupSetGenerator_generate]

/-- Left-to-right history deduplication preserves unseen-output set generation when $U$ has
decidable equality. -/
theorem SetGenerator.IsUnseen.dedup [DecidableEq U] {G : SetGenerator U} (hG : G.IsUnseen) :
    (dedupSetGenerator G).IsUnseen :=
  SetGenerator.isUnseen_iff.mpr fun hist _ hw ↦
    List.mem_eraseDups.not.mp ((SetGenerator.isUnseen_iff.mp hG) hist.eraseDups hw)

/-- Typeclass instance synthesizing `SetGenerator.IsUnseen` for `dedupSetGenerator G`. -/
instance instIsUnseenDedupSetGenerator [DecidableEq U] (G : SetGenerator U) [hG : G.IsUnseen] :
    (dedupSetGenerator G).IsUnseen := hG.dedup

/-- Stream $x$ is a repetition stream of $y$ via a monotone surjective time-reindexing
$\tau : \mathbb{N} \to \mathbb{N}$. -/
def IsRepetitionStreamOf [DecidableEq U] (y x : ℕ → U) : Prop := ∃ τ : ℕ → ℕ, Monotone τ ∧
  Function.Surjective τ ∧ ∀ n : ℕ, (seqPrefix x (n + 1)).eraseDups = seqPrefix y (τ n + 1)

/-- Definitional equation for `IsRepetitionStreamOf`. -/
lemma isRepetitionStreamOf_def [DecidableEq U] (y : ℕ → U) :
    IsRepetitionStreamOf y = fun x ↦ ∃ τ : ℕ → ℕ, Monotone τ ∧ Function.Surjective τ ∧
      ∀ n : ℕ, (seqPrefix x (n + 1)).eraseDups = seqPrefix y (τ n + 1) := by rfl

/-- Characterization of `IsRepetitionStreamOf y x`. -/
@[grind =] lemma isRepetitionStreamOf_iff [DecidableEq U] {y x : ℕ → U} :
    IsRepetitionStreamOf y x ↔ ∃ τ : ℕ → ℕ, Monotone τ ∧ Function.Surjective τ ∧
      ∀ n : ℕ, (seqPrefix x (n + 1)).eraseDups = seqPrefix y (τ n + 1) := Iff.rfl

private lemma eraseDups_of_nodup [DecidableEq U] {l : List U} (hl : l.Nodup) :
    l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    rw [List.eraseDups_cons, List.filter_eq_self.mpr fun x hx ↦ by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      exact fun hxa ↦ ha (hxa ▸ hx), ih hl']

private lemma eraseDups_append_singleton [DecidableEq U] :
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
        rw [hfb, ih _ hlt _ rfl b]; by_cases hbl : b ∈ l <;> simp [hba, hbl]

/-- Every injective stream $y : \mathbb{N} \to U$ over a universe with decidable equality is a
repetition stream of itself. -/
theorem isRepetitionStreamOf_self_of_injective [DecidableEq U] {y : ℕ → U}
    (hy : Function.Injective y) : IsRepetitionStreamOf y y :=
  ⟨id, monotone_id, Function.surjective_id, fun n ↦ by
    rw [seqPrefix_apply, id_eq, eraseDups_of_nodup (List.nodup_range.map hy), ← seqPrefix_apply]⟩

/-- The two-to-one stream $n \mapsto \lfloor n / 2 \rfloor$ is a repetition stream of the identity
stream on $\mathbb{N}$. -/
theorem isRepetitionStreamOf_id_div_two : IsRepetitionStreamOf (id : ℕ → ℕ) (fun n ↦ n / 2) := by
  refine ⟨fun n ↦ n / 2, fun _ _ hab ↦ Nat.div_le_div_right hab,
    fun m ↦ ⟨2 * m, Nat.mul_div_right m Nat.zero_lt_two⟩, fun n ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only; rw [seqPrefix_apply, List.range_succ, List.map_append, List.map_singleton,
      ← seqPrefix_apply, eraseDups_append_singleton _ _ rfl, ih]
    by_cases hmem : (n + 1) / 2 ∈ seqPrefix (fun k ↦ k / 2) (n + 1)
    · simp only [hmem, ↓reduceIte]; rcases mem_seqPrefix.mp hmem with ⟨k, hk, hkeq⟩
      exact congrArg (fun t ↦ seqPrefix id (t + 1)) (by omega)
    · simp only [hmem, ↓reduceIte]
      have h0 : n / 2 ≠ (n + 1) / 2 := fun h ↦ hmem (mem_seqPrefix.mpr ⟨n, Nat.lt_succ_self n, h⟩)
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hdiv]; symm
      rw [seqPrefix_apply, List.range_succ, List.map_append, List.map_singleton,
        ← seqPrefix_apply, id_eq]

/-- The constant-zero stream is not a repetition stream of the identity stream on $\mathbb{N}$. -/
theorem not_isRepetitionStreamOf_id_const_zero : ¬ IsRepetitionStreamOf (id : ℕ → ℕ) (fun _ ↦ 0) :=
  fun ⟨τ, _, hsurj, hdedup⟩ ↦ by
    rcases hsurj 1 with ⟨n, hn⟩
    have h1 : (1 : ℕ) ∈ seqPrefix (id : ℕ → ℕ) (τ n + 1) := mem_seqPrefix.mpr ⟨1, by omega, rfl⟩
    rw [← hdedup n, List.mem_eraseDups, mem_seqPrefix] at h1; rcases h1 with ⟨_, _, hk⟩; omega

/-- Repetition regime $P^{\mathrm{rep}}(L, x)$ holding when $x$ is a repetition stream of some $y$
satisfying $P(L, y)$. -/
def RepetitionRegime [DecidableEq U] (Regime : Set U → (ℕ → U) → Prop) (L : Set U) (x : ℕ → U) :
    Prop := ∃ y : ℕ → U, Regime L y ∧ IsRepetitionStreamOf y x

/-- Definitional equation for `RepetitionRegime`. -/
lemma repetitionRegime_def [DecidableEq U] (Regime : Set U → (ℕ → U) → Prop) (L : Set U) :
    RepetitionRegime Regime L = fun x ↦ ∃ y : ℕ → U, Regime L y ∧ IsRepetitionStreamOf y x := by
  rfl

/-- Characterization of `RepetitionRegime Regime L x`. -/
@[grind =] lemma repetitionRegime_iff [DecidableEq U] {Regime : Set U → (ℕ → U) → Prop}
    {L : Set U} {x : ℕ → U} :
    RepetitionRegime Regime L x ↔ ∃ y : ℕ → U, Regime L y ∧ IsRepetitionStreamOf y x := Iff.rfl

/-- Any injective stream satisfying `Regime L y` also satisfies `RepetitionRegime Regime L y`. -/
theorem repetitionRegime_of_injective [DecidableEq U] {Regime : Set U → (ℕ → U) → Prop}
    {L : Set U} {y : ℕ → U} (hR : Regime L y) (hy : Function.Injective y) :
    RepetitionRegime Regime L y :=
  ⟨y, hR, isRepetitionStreamOf_self_of_injective hy⟩

/-- Every noiseless enumeration of $L \subseteq U$ satisfies the noiseless repetition regime when
$U$ has decidable equality. -/
theorem IsEnumeration.repetitionRegime [DecidableEq U] {L : Set U} {x : ℕ → U}
    (hx : IsEnumeration L x) : RepetitionRegime IsEnumeration L x :=
  repetitionRegime_of_injective hx (isEnumeration_iff.mp hx).1

/-- The stream $n \mapsto \lfloor n / 2 \rfloor$ satisfies the noiseless repetition regime for
$\mathbb{N}$. -/
theorem repetitionRegime_isEnumeration_univ_div_two :
    RepetitionRegime IsEnumeration (Set.univ : Set ℕ) (fun n ↦ n / 2) :=
  ⟨id, isEnumeration_univ_id, isRepetitionStreamOf_id_div_two⟩

/-- The empty subset of $\mathbb{N}$ does not admit a stream in the noiseless repetition regime. -/
theorem not_repetitionRegime_isEnumeration_empty_id :
    ¬ RepetitionRegime IsEnumeration (∅ : Set ℕ) id :=
  fun ⟨_, hy, _⟩ ↦ not_isLanguage_empty ℕ hy.isLanguage

/-- Set-based generation in the limit under `Regime` transfers to `RepetitionRegime Regime` via
`dedupSetGenerator`. -/
theorem GeneratesInLimitSetUnder.dedup [DecidableEq U] {Regime : Set U → (ℕ → U) → Prop}
    {G : SetGenerator U} {ℒ : ι → Set U} (hG : GeneratesInLimitSetUnder Regime G ℒ) :
    GeneratesInLimitSetUnder (RepetitionRegime Regime) (dedupSetGenerator G) ℒ := by
  rcases generatesInLimitSetUnder_iff.mp hG with ⟨hUnseen, hlim⟩
  refine generatesInLimitSetUnder_iff.mpr ⟨hUnseen.dedup, fun i_star x hx ↦ ?_⟩
  rcases hx with ⟨y, hy, τ, hmono, hsurj, hdedup⟩
  rcases hlim i_star y hy with ⟨m_star, hm_star⟩; rcases hsurj m_star with ⟨n_star, rfl⟩
  exact ⟨n_star, fun n hn ↦ by
    simpa only [SetGenerator.outputAt_apply, dedupSetGenerator_generate, hdedup n] using
      hm_star (τ n) (hmono hn)⟩

/-- Over $\mathbb{N}$, set-based generation with eventually infinite outputs induces element-based
generation under `RepetitionRegime`. -/
theorem GeneratesInLimitSetUnder.toElementGenerator_dedup {Regime : Set ℕ → (ℕ → ℕ) → Prop}
    {G : SetGenerator ℕ} {ℒ : ι → Set ℕ} (hG : GeneratesInLimitSetUnder Regime G ℒ)
    (hinf : ∀ i_star : ι, ∀ y : ℕ → ℕ, Regime (ℒ i_star) y →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, (G.outputAt y m).Infinite) :
    GeneratesInLimitElementUnder (RepetitionRegime Regime)
      (dedupSetGenerator G).toElementGenerator ℒ := by
  refine hG.dedup.to_element fun i_star x ⟨y, hy, τ, hmono, hsurj, hdedup⟩ ↦ ?_
  rcases hinf i_star y hy with ⟨m₀, hm₀⟩; rcases hsurj m₀ with ⟨n₀, rfl⟩
  exact ⟨n₀, fun n hn ↦ by
    simpa only [SetGenerator.outputAt_apply, dedupSetGenerator_generate, hdedup n] using
      hm₀ (τ n) (hmono hn)⟩

/-- Approximate breadth under `Regime` transfers to `RepetitionRegime Regime` via
`dedupSetGenerator`. -/
theorem AchievesApproximateBreadthUnder.dedup [DecidableEq U] {Regime : Set U → (ℕ → U) → Prop}
    {G : SetGenerator U} {ℒ : ι → Set U} (hG : AchievesApproximateBreadthUnder Regime G ℒ) :
    AchievesApproximateBreadthUnder (RepetitionRegime Regime) (dedupSetGenerator G) ℒ := by
  rcases achievesApproximateBreadthUnder_iff.mp hG with ⟨hUnseen, hbreadth⟩
  refine achievesApproximateBreadthUnder_iff.mpr ⟨hUnseen.dedup, fun i_star x hx ↦ ?_⟩
  rcases hx with ⟨y, hy, τ, hmono, hsurj, hdedup⟩
  rcases hbreadth i_star y hy with ⟨m_star, hm_star⟩; rcases hsurj m_star with ⟨n_star, rfl⟩
  exact ⟨n_star, fun n hn ↦ by
    simpa only [SetGenerator.outputAt_apply, dedupSetGenerator_generate, hdedup n] using
      hm_star (τ n) (hmono hn)⟩

private lemma map_atTop_eq_of_monotone_surjective {τ : ℕ → ℕ} (hmono : Monotone τ)
    (hsurj : Function.Surjective τ) : Filter.map τ atTop = atTop := by
  refine le_antisymm (tendsto_atTop_atTop.mpr fun b ↦ ?_) fun S hS ↦ ?_
  · rcases hsurj b with ⟨N, rfl⟩; exact ⟨N, fun n hn ↦ hmono hn⟩
  · rcases mem_atTop_sets.mp (Filter.mem_map.mp hS) with ⟨N, hN⟩
    refine mem_atTop_sets.mpr ⟨τ N, fun m hm ↦ ?_⟩
    rcases hsurj m with ⟨n, rfl⟩; rcases le_total n N with hnN | hNn
    · exact le_antisymm (hmono hnN) hm ▸ hN N le_rfl
    · exact hN n hNn

private lemma lowerDensity_dedupSetGenerator_comp_eq (G : SetGenerator ℕ) (K : Set ℕ)
    {y x : ℕ → ℕ} {τ : ℕ → ℕ}
    (hdedup : ∀ n : ℕ, (seqPrefix x (n + 1)).eraseDups = seqPrefix y (τ n + 1)) :
    (fun n ↦ lowerDensity ((dedupSetGenerator G).outputAt x n) K) =
      (fun m ↦ lowerDensity (G.outputAt y m) K) ∘ τ := funext fun n ↦ by
  simp only [Function.comp_apply, SetGenerator.outputAt_apply, dedupSetGenerator_generate, hdedup n]

/-- On any repetition stream $x$ of $y$ over $\mathbb{N}$, `dedupSetGenerator G` on $x$ has the same
set-based lower density as $G$ on $y$. -/
theorem setLowerDensity_dedupSetGenerator_eq (G : SetGenerator ℕ) (K : Set ℕ) {y x : ℕ → ℕ}
    (hrep : IsRepetitionStreamOf y x) :
    setLowerDensity (dedupSetGenerator G) K x = setLowerDensity G K y := by
  rcases hrep with ⟨τ, hmono, hsurj, hdedup⟩
  rw [setLowerDensity_apply, setLowerDensity_apply,
    lowerDensity_dedupSetGenerator_comp_eq G K hdedup, Filter.liminf_comp,
    map_atTop_eq_of_monotone_surjective hmono hsurj]

/-- On any repetition stream $x$ of $y$ over $\mathbb{N}$, `dedupSetGenerator G` on $x$ has the same
set-based upper density as $G$ on $y$. -/
theorem setUpperDensity_dedupSetGenerator_eq (G : SetGenerator ℕ) (K : Set ℕ) {y x : ℕ → ℕ}
    (hrep : IsRepetitionStreamOf y x) :
    setUpperDensity (dedupSetGenerator G) K x = setUpperDensity G K y := by
  rcases hrep with ⟨τ, hmono, hsurj, hdedup⟩
  rw [setUpperDensity_apply, setUpperDensity_apply,
    lowerDensity_dedupSetGenerator_comp_eq G K hdedup, Filter.limsup_comp,
    map_atTop_eq_of_monotone_surjective hmono hsurj]

/-- Achievement of set-based lower density $\rho$ under `Regime` transfers to
`RepetitionRegime Regime` via `dedupSetGenerator`. -/
theorem AchievesSetLowerDensityUnder.dedup {Regime : Set ℕ → (ℕ → ℕ) → Prop} {ρ : ℝ}
    {G : SetGenerator ℕ} {ℒ : ι → Set ℕ} (hG : AchievesSetLowerDensityUnder Regime ρ G ℒ) :
    AchievesSetLowerDensityUnder (RepetitionRegime Regime) ρ (dedupSetGenerator G) ℒ := by
  rcases achievesSetLowerDensityUnder_iff.mp hG with ⟨hLim, hDens⟩
  exact achievesSetLowerDensityUnder_iff.mpr ⟨hLim.dedup, fun i_star _ ⟨y, hy, hrep⟩ ↦
    (hDens i_star y hy).trans_eq (setLowerDensity_dedupSetGenerator_eq G (ℒ i_star) hrep).symm⟩

end DeduplicatedGeneration

end PaperLib.LanguageIdentification
