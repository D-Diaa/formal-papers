module

public import PaperLib.Computability.QueryComplexity.Learning.LanguageGeneration

/-!
# Language Generation and Identification in the Limit with Membership Feedback

Language generation and non-uniform identification in the limit augmented with active membership
queries (Charikar and Pabbaraju 2025; Bai, Panigrahi, and Zhang 2025): online membership-feedback
generators and transcripts, optional-feedback generators with guarded finite query budgets,
arbitrary-answer transcript runs, finite-prefix oracle simulation, non-uniform feedback
identifiers, embeddings of no-feedback and bounded-query generators into the feedback hierarchy,
and concrete positive and negative witnesses over $\mathbb{N}$.

## Main declarations

- `PaperLib.LanguageIdentification.FeedbackGenerator`,
  `PaperLib.LanguageIdentification.FeedbackGenerator.answer`,
  `PaperLib.LanguageIdentification.FeedbackGenerator.transcript`,
  `PaperLib.LanguageIdentification.FeedbackGenerator.queryAt`,
  `PaperLib.LanguageIdentification.FeedbackGenerator.outputAt`,
  `PaperLib.LanguageIdentification.FeedbackGenerator.ofNoFeedback`
- `PaperLib.LanguageIdentification.GeneratesInLimitWithFeedback`,
  `PaperLib.LanguageIdentification.IsGeneratableInLimitWithFeedback`
- `PaperLib.LanguageIdentification.OptionalFeedbackGenerator`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.answer`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.transcript`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.runTranscript`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.prefixTranscript`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.simulateNoFeedback`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.ofNoFeedback`,
  `PaperLib.LanguageIdentification.OptionalFeedbackGenerator.toFeedbackGenerator`
- `PaperLib.LanguageIdentification.HasQueryBudget`,
  `PaperLib.LanguageIdentification.GeneratesInLimitWithQueries`,
  `PaperLib.LanguageIdentification.IsGeneratableInLimitWithQueries`
- `PaperLib.LanguageIdentification.FeedbackIdentifier`,
  `PaperLib.LanguageIdentification.FeedbackIdentifier.transcript`,
  `PaperLib.LanguageIdentification.FeedbackIdentifier.queryAt`,
  `PaperLib.LanguageIdentification.FeedbackIdentifier.outputAt`,
  `PaperLib.LanguageIdentification.NonUniformIdentifiesWithFeedback`,
  `PaperLib.LanguageIdentification.IsNonUniformlyIdentifiableWithFeedback`
-/

public section

namespace PaperLib.LanguageIdentification

section SequenceHelpers

variable {U : Type*}

/-- Extending the ordered prefix `seqPrefix x t` by one step appends `x t`. -/
theorem seqPrefix_succ (x : ℕ → U) (t : ℕ) :
    seqPrefix x (t + 1) = seqPrefix x t ++ [x t] := by
  rw [seqPrefix_apply, seqPrefix_apply, List.range_succ, List.map_append, List.map_singleton]

/-- Indexing `seqPrefix x m` at $k < m$ yields `some (x k)`. -/
theorem getElem?_seqPrefix (x : ℕ → U) {m k : ℕ} (hk : k < m) :
    (seqPrefix x m)[k]? = some (x k) := by
  rw [seqPrefix_apply, List.getElem?_map, List.getElem?_range hk, Option.map_some]

/-- The set of elements appearing in `seqPrefix x n` equals `enumPrefixSet x n`. -/
theorem setOf_mem_seqPrefix (x : ℕ → U) (n : ℕ) :
    {u : U | u ∈ seqPrefix x n} = enumPrefixSet x n :=
  Set.ext fun _ ↦ mem_enumPrefixSet_iff_mem_seqPrefix.symm

private lemma length_of_append_singleton {α : Type*} (f : ℕ → List α) (g : ℕ → α)
    (h0 : f 0 = []) (hs : ∀ t, f (t + 1) = f t ++ [g t]) (t : ℕ) :
    (f t).length = t := by
  induction t with | zero => simp [h0] | succ t ih => simp [hs t, ih]

private lemma take_of_append_singleton {α : Type*} (f : ℕ → List α) (g : ℕ → α)
    (h0 : f 0 = []) (hs : ∀ t, f (t + 1) = f t ++ [g t]) {m n : ℕ} (hmn : m ≤ n) :
    (f n).take m = f m := by
  induction n with
  | zero => rcases Nat.eq_zero_of_le_zero hmn with rfl; simp [h0]
  | succ n ih =>
    have hlen : (f n).length = n := length_of_append_singleton f g h0 hs n
    rcases Nat.of_le_succ hmn with hle | h_eq
    · rw [hs n, List.take_append_of_le_length (by omega), ih hle]
    · rw [h_eq, hs n, List.take_of_length_le (by simp [hlen])]

private lemma getElem?_of_append_singleton {α : Type*} (f : ℕ → List α) (g : ℕ → α)
    (h0 : f 0 = []) (hs : ∀ t, f (t + 1) = f t ++ [g t]) {t j : ℕ} (hj : j < t) :
    (f t)[j]? = some (g j) := by
  induction t with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ t ih =>
    have hlen : (f t).length = t := length_of_append_singleton f g h0 hs t
    rw [hs t]; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [List.getElem?_append_left (by omega), ih hlt]
    · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp

private lemma map_fst_of_append_singleton {β : Type*} (f : ℕ → List (U × β)) (x : ℕ → U)
    (b : ℕ → β) (h0 : f 0 = []) (hs : ∀ t, f (t + 1) = f t ++ [(x t, b t)]) (t : ℕ) :
    (f t).map Prod.fst = seqPrefix x t := by
  induction t with
  | zero => simp [h0]
  | succ t ih => rw [hs t, List.map_append, ih, List.map_singleton, seqPrefix_succ]

end SequenceHelpers

section FeedbackGenerators

/-- A language generator with membership feedback over universe $U$, querying an element after each
revealed input $x_t$ and outputting a candidate element after observing the Boolean answer. -/
@[ext] structure FeedbackGenerator (U : Type*) where
  /-- Selects a query element $y_t \in U$ from the prior transcript and current input $x_t$. -/
  query : List (U × Bool) → U → U
  /-- Produces an output element $z_t \in U$ from the updated transcript through round $t$. -/
  output : List (U × Bool) → U

variable {U : Type*}

/-- Any nontrivial universe $U$ admits distinct feedback generators. -/
instance FeedbackGenerator.instNontrivial [Nontrivial U] : Nontrivial (FeedbackGenerator U) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  exact ⟨⟨fun _ u ↦ u, fun _ ↦ a⟩, ⟨fun _ u ↦ u, fun _ ↦ b⟩, fun h ↦
    hab (congrFun (FeedbackGenerator.mk.inj h).2 [])⟩

/-- Classical Boolean membership answer indicating whether $y \in K$. -/
noncomputable def FeedbackGenerator.answer (K : Set U) (y : U) : Bool := by
  classical exact decide (y ∈ K)

/-- Definitional evaluation of `FeedbackGenerator.answer` under an explicit `Decidable` instance. -/
lemma FeedbackGenerator.answer_def (K : Set U) (y : U) [Decidable (y ∈ K)] :
    FeedbackGenerator.answer K y = decide (y ∈ K) := by
  dsimp [FeedbackGenerator.answer]; congr

@[simp, grind =] lemma FeedbackGenerator.answer_eq_true_iff {K : Set U} {y : U} :
    FeedbackGenerator.answer K y = true ↔ y ∈ K := by
  classical simp [FeedbackGenerator.answer_def]

@[simp, grind =] lemma FeedbackGenerator.answer_eq_false_iff {K : Set U} {y : U} :
    FeedbackGenerator.answer K y = false ↔ y ∉ K := by
  classical simp [FeedbackGenerator.answer_def]

@[simp] lemma FeedbackGenerator.answer_eq_answer_iff {K₁ K₂ : Set U} {y : U} :
    FeedbackGenerator.answer K₁ y = FeedbackGenerator.answer K₂ y ↔ (y ∈ K₁ ↔ y ∈ K₂) := by
  cases h1 : FeedbackGenerator.answer K₁ y <;> cases h2 : FeedbackGenerator.answer K₂ y <;>
    simp_all

/-- Online interaction transcript $[(x_0, a_0), \dots, (x_{t-1}, a_{t-1})]$ of `FeedbackGenerator`
$G$ against target set $K$ and input stream $x$ up to round $t$. -/
noncomputable def FeedbackGenerator.transcript (G : FeedbackGenerator U) (K : Set U) (x : ℕ → U) :
    ℕ → List (U × Bool)
  | 0 => []
  | t + 1 => G.transcript K x t ++
      [(x t, FeedbackGenerator.answer K (G.query (G.transcript K x t) (x t)))]

@[simp, grind =] lemma FeedbackGenerator.transcript_zero (G : FeedbackGenerator U) (K : Set U)
    (x : ℕ → U) : G.transcript K x 0 = [] := by rfl

@[simp, grind =] lemma FeedbackGenerator.transcript_succ (G : FeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : G.transcript K x (t + 1) = G.transcript K x t ++
      [(x t, FeedbackGenerator.answer K (G.query (G.transcript K x t) (x t)))] := by rfl

/-- The feedback transcript up to round $t$ has length $t$. -/
@[simp] theorem FeedbackGenerator.length_transcript (G : FeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : (G.transcript K x t).length = t :=
  length_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) t

/-- Projecting the first coordinates of `G.transcript K x t` recovers `seqPrefix x t`. -/
@[simp] theorem FeedbackGenerator.map_fst_transcript (G : FeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : (G.transcript K x t).map Prod.fst = seqPrefix x t :=
  map_fst_of_append_singleton (G.transcript K x) x _ rfl (G.transcript_succ K x) t

/-- Taking the first $m \le n$ entries of `G.transcript K x n` yields `G.transcript K x m`. -/
theorem FeedbackGenerator.transcript_take (G : FeedbackGenerator U) (K : Set U) (x : ℕ → U)
    {m n : ℕ} (hmn : m ≤ n) : (G.transcript K x n).take m = G.transcript K x m :=
  take_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) hmn

/-- The element $y_t \in U$ queried by `FeedbackGenerator` $G$ at round $t$ against $(K, x)$. -/
noncomputable def FeedbackGenerator.queryAt (G : FeedbackGenerator U) (K : Set U) (x : ℕ → U)
    (t : ℕ) : U := G.query (G.transcript K x t) (x t)

/-- Definitional equation for `FeedbackGenerator.queryAt`. -/
lemma FeedbackGenerator.queryAt_def (G : FeedbackGenerator U) (K : Set U) (x : ℕ → U) :
    G.queryAt K x = fun t ↦ G.query (G.transcript K x t) (x t) := by rfl

@[grind =] lemma FeedbackGenerator.queryAt_apply (G : FeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : G.queryAt K x t = G.query (G.transcript K x t) (x t) := by rfl

/-- The element $z_t \in U$ output by `FeedbackGenerator` $G$ at round $t$ against $(K, x)$. -/
noncomputable def FeedbackGenerator.outputAt (G : FeedbackGenerator U) (K : Set U) (x : ℕ → U)
    (t : ℕ) : U := G.output (G.transcript K x (t + 1))

/-- Definitional equation for `FeedbackGenerator.outputAt`. -/
lemma FeedbackGenerator.outputAt_def (G : FeedbackGenerator U) (K : Set U) (x : ℕ → U) :
    G.outputAt K x = fun t ↦ G.output (G.transcript K x (t + 1)) := by rfl

@[grind =] lemma FeedbackGenerator.outputAt_apply (G : FeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : G.outputAt K x t = G.output (G.transcript K x (t + 1)) := by rfl

/-- Entry $j < t$ of `G.transcript K x t` equals `(x j, answer K (G.queryAt K x j))`. -/
theorem FeedbackGenerator.getElem?_transcript (G : FeedbackGenerator U) {K : Set U} {x : ℕ → U}
    {t j : ℕ} (hj : j < t) :
    (G.transcript K x t)[j]? = some (x j, FeedbackGenerator.answer K (G.queryAt K x j)) :=
  getElem?_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) hj

/-- Causal prefix agreement: if $K_1$ and $K_2$ agree on all queries made before round $t$, then
`G.transcript K₁ x t = G.transcript K₂ x t`. -/
theorem FeedbackGenerator.transcript_eq_of_eq_on (G : FeedbackGenerator U) {K₁ K₂ : Set U}
    (x : ℕ → U) {t : ℕ} (h : ∀ j < t, G.queryAt K₁ x j ∈ K₁ ↔ G.queryAt K₁ x j ∈ K₂) :
    G.transcript K₁ x t = G.transcript K₂ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev : G.transcript K₁ x t = G.transcript K₂ x t :=
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hqt := h t (Nat.lt_succ_self t)
    rw [G.queryAt_apply, hprev] at hqt
    rw [G.transcript_succ, G.transcript_succ, hprev]
    simp [FeedbackGenerator.answer_eq_answer_iff.mpr hqt]

/-- Causal agreement for `FeedbackGenerator.queryAt` at round $t$. -/
theorem FeedbackGenerator.queryAt_eq_of_eq_on (G : FeedbackGenerator U) {K₁ K₂ : Set U}
    (x : ℕ → U) {t : ℕ} (h : ∀ j < t, G.queryAt K₁ x j ∈ K₁ ↔ G.queryAt K₁ x j ∈ K₂) :
    G.queryAt K₁ x t = G.queryAt K₂ x t := by
  rw [G.queryAt_apply, G.queryAt_apply, G.transcript_eq_of_eq_on x h]

/-- Causal agreement for `FeedbackGenerator.outputAt` at round $t$. -/
theorem FeedbackGenerator.outputAt_eq_of_eq_on (G : FeedbackGenerator U) {K₁ K₂ : Set U}
    (x : ℕ → U) {t : ℕ} (h : ∀ j < t + 1, G.queryAt K₁ x j ∈ K₁ ↔ G.queryAt K₁ x j ∈ K₂) :
    G.outputAt K₁ x t = G.outputAt K₂ x t := by
  rw [G.outputAt_apply, G.outputAt_apply, G.transcript_eq_of_eq_on x h]

/-- `FeedbackGenerator` $G$ generates in the limit with feedback for a collection $C$ if along every
$K \in C$ and noiseless enumeration $x$ of $K$, its outputs eventually lie in
$K \setminus S_{t+1}$. -/
def GeneratesInLimitWithFeedback (G : FeedbackGenerator U) (C : Set (Set U)) : Prop :=
  ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
    ∃ t_star : ℕ, ∀ t ≥ t_star, G.outputAt K x t ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `GeneratesInLimitWithFeedback`. -/
lemma generatesInLimitWithFeedback_def (G : FeedbackGenerator U) (C : Set (Set U)) :
    GeneratesInLimitWithFeedback G C = ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G.outputAt K x t ∈ K \ enumPrefixSet x (t + 1) := by rfl

@[grind =] lemma generatesInLimitWithFeedback_iff {G : FeedbackGenerator U}
    {C : Set (Set U)} :
    GeneratesInLimitWithFeedback G C ↔ ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G.outputAt K x t ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Downward monotonicity of `GeneratesInLimitWithFeedback` with respect to collection inclusion. -/
theorem GeneratesInLimitWithFeedback.mono {G : FeedbackGenerator U} {C₁ C₂ : Set (Set U)}
    (hG : GeneratesInLimitWithFeedback G C₂) (hC : C₁ ⊆ C₂) :
    GeneratesInLimitWithFeedback G C₁ :=
  fun K hK ↦ hG K (hC hK)

/-- A collection $C$ is generatable in the limit with membership feedback if some
`FeedbackGenerator` generates in the limit with feedback for $C$. -/
def IsGeneratableInLimitWithFeedback (C : Set (Set U)) : Prop :=
  ∃ G : FeedbackGenerator U, GeneratesInLimitWithFeedback G C

/-- Definitional equation for `IsGeneratableInLimitWithFeedback`. -/
lemma isGeneratableInLimitWithFeedback_def (C : Set (Set U)) :
    IsGeneratableInLimitWithFeedback C =
      ∃ G : FeedbackGenerator U, GeneratesInLimitWithFeedback G C := by rfl

@[grind =] lemma isGeneratableInLimitWithFeedback_iff {C : Set (Set U)} :
    IsGeneratableInLimitWithFeedback C ↔
      ∃ G : FeedbackGenerator U, GeneratesInLimitWithFeedback G C := Iff.rfl

/-- Downward monotonicity of `IsGeneratableInLimitWithFeedback` under collection inclusion. -/
theorem IsGeneratableInLimitWithFeedback.mono {C₁ C₂ : Set (Set U)}
    (hC₂ : IsGeneratableInLimitWithFeedback C₂) (hC : C₁ ⊆ C₂) :
    IsGeneratableInLimitWithFeedback C₁ :=
  let ⟨G, hG⟩ := hC₂; ⟨G, hG.mono hC⟩

/-- Embeds a history-only generator `G : List U → U` as a `FeedbackGenerator` that ignores oracle
answers. -/
def FeedbackGenerator.ofNoFeedback (G : List U → U) : FeedbackGenerator U :=
  ⟨fun _ u ↦ u, fun hist ↦ G (hist.map Prod.fst)⟩

/-- Definitional equation for `FeedbackGenerator.ofNoFeedback`. -/
lemma FeedbackGenerator.ofNoFeedback_def (G : List U → U) :
    FeedbackGenerator.ofNoFeedback G = ⟨fun _ u ↦ u, fun hist ↦ G (hist.map Prod.fst)⟩ := by rfl

@[simp, grind =] lemma FeedbackGenerator.ofNoFeedback_query (G : List U → U)
    (hist : List (U × Bool)) (u : U) : (FeedbackGenerator.ofNoFeedback G).query hist u = u := by rfl

@[simp, grind =] lemma FeedbackGenerator.ofNoFeedback_output (G : List U → U)
    (hist : List (U × Bool)) :
    (FeedbackGenerator.ofNoFeedback G).output hist = G (hist.map Prod.fst) := by rfl

/-- At round $t$, `FeedbackGenerator.ofNoFeedback G` outputs `G (seqPrefix x (t + 1))`. -/
@[simp] theorem FeedbackGenerator.ofNoFeedback_outputAt (G : List U → U) (K : Set U) (x : ℕ → U)
    (t : ℕ) : (FeedbackGenerator.ofNoFeedback G).outputAt K x t = G (seqPrefix x (t + 1)) := by
  rw [FeedbackGenerator.outputAt_apply, FeedbackGenerator.ofNoFeedback_output,
    FeedbackGenerator.map_fst_transcript]

/-- Lifting a no-feedback generator `G : List U → U` preserves generation in the limit on $C$. -/
theorem FeedbackGenerator.generatesInLimitWithFeedback_ofNoFeedback {G : List U → U}
    {C : Set (Set U)}
    (hG : ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) :
    GeneratesInLimitWithFeedback (FeedbackGenerator.ofNoFeedback G) C :=
  fun K hK x hx ↦ let ⟨t_star, ht⟩ := hG K hK x hx; ⟨t_star, fun t hle ↦ by simpa using ht t hle⟩

/-- Any collection $C$ generatable in the limit without feedback is generatable in the limit with
membership feedback. -/
theorem IsGeneratableInLimitWithFeedback.of_noFeedback {C : Set (Set U)} {G : List U → U}
    (hG : ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) :
    IsGeneratableInLimitWithFeedback C :=
  ⟨FeedbackGenerator.ofNoFeedback G, FeedbackGenerator.generatesInLimitWithFeedback_ofNoFeedback hG⟩

end FeedbackGenerators

section OptionalFeedbackGenerators

/-- A language generator with optional membership queries over universe $U$, returning `none` when
abstaining from querying at round $t$ and `some y` when querying $y \in U$. -/
@[ext] structure OptionalFeedbackGenerator (U : Type*) where
  /-- Selects an optional query $y_t \in \mathrm{Option}(U)$ from the prior transcript and $x_t$. -/
  query : List (U × Option Bool) → U → Option U
  /-- Produces an output element $z_t \in U$ from the updated optional-feedback transcript. -/
  output : List (U × Option Bool) → U

variable {U : Type*}

/-- Any nontrivial universe $U$ admits distinct optional-feedback generators. -/
instance OptionalFeedbackGenerator.instNontrivial [Nontrivial U] :
    Nontrivial (OptionalFeedbackGenerator U) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  exact ⟨⟨fun _ _ ↦ none, fun _ ↦ a⟩, ⟨fun _ _ ↦ none, fun _ ↦ b⟩, fun h ↦
    hab (congrFun (OptionalFeedbackGenerator.mk.inj h).2 [])⟩

/-- Classical optional Boolean membership response: `none` on `none`, and `some (decide (u ∈ K))`
on `some u`. -/
noncomputable def OptionalFeedbackGenerator.answer (K : Set U) (y : Option U) : Option Bool := by
  classical exact y.map fun u ↦ decide (u ∈ K)

/-- Definitional evaluation of `OptionalFeedbackGenerator.answer` under explicit decidability. -/
lemma OptionalFeedbackGenerator.answer_def (K : Set U) (y : Option U) [DecidablePred (· ∈ K)] :
    OptionalFeedbackGenerator.answer K y = y.map fun u ↦ decide (u ∈ K) := by
  dsimp [OptionalFeedbackGenerator.answer]; cases y with | none => rfl | some u => simp

@[simp, grind =] lemma OptionalFeedbackGenerator.answer_none (K : Set U) :
    OptionalFeedbackGenerator.answer K none = none := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.answer_some (K : Set U) (u : U) :
    OptionalFeedbackGenerator.answer K (some u) = some (FeedbackGenerator.answer K u) := by
  classical simp [OptionalFeedbackGenerator.answer_def, FeedbackGenerator.answer_def]

@[simp] theorem OptionalFeedbackGenerator.answer_isSome_iff {K : Set U} {y : Option U} :
    (OptionalFeedbackGenerator.answer K y).isSome ↔ y.isSome := by cases y <;> simp

@[simp] lemma OptionalFeedbackGenerator.answer_eq_none_iff {K : Set U} {y : Option U} :
    OptionalFeedbackGenerator.answer K y = none ↔ y = none := by cases y <;> simp

/-- Online interaction transcript $[(x_0, a_0), \dots, (x_{t-1}, a_{t-1})]$ of
`OptionalFeedbackGenerator` $G$ against target set $K$ and input stream $x$ up to round $t$. -/
noncomputable def OptionalFeedbackGenerator.transcript (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) : ℕ → List (U × Option Bool)
  | 0 => []
  | t + 1 => G.transcript K x t ++
      [(x t, OptionalFeedbackGenerator.answer K (G.query (G.transcript K x t) (x t)))]

@[simp, grind =] lemma OptionalFeedbackGenerator.transcript_zero (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) : G.transcript K x 0 = [] := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.transcript_succ (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) (t : ℕ) : G.transcript K x (t + 1) = G.transcript K x t ++
      [(x t, OptionalFeedbackGenerator.answer K (G.query (G.transcript K x t) (x t)))] := by rfl

/-- The optional-feedback transcript up to round $t$ has length $t$. -/
@[simp] theorem OptionalFeedbackGenerator.length_transcript (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) (t : ℕ) : (G.transcript K x t).length = t :=
  length_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) t

/-- Projecting the first coordinates of `G.transcript K x t` recovers `seqPrefix x t`. -/
@[simp] theorem OptionalFeedbackGenerator.map_fst_transcript (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) (t : ℕ) : (G.transcript K x t).map Prod.fst = seqPrefix x t :=
  map_fst_of_append_singleton (G.transcript K x) x _ rfl (G.transcript_succ K x) t

/-- Taking the first $m \le n$ entries of `G.transcript K x n` yields `G.transcript K x m`. -/
theorem OptionalFeedbackGenerator.transcript_take (G : OptionalFeedbackGenerator U) (K : Set U)
    (x : ℕ → U) {m n : ℕ} (hmn : m ≤ n) : (G.transcript K x n).take m = G.transcript K x m :=
  take_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) hmn

/-- Optional query $y_t \in \mathrm{Option}(U)$ issued by $G$ at round $t$ against $(K, x)$. -/
noncomputable def OptionalFeedbackGenerator.queryAt (G : OptionalFeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : Option U := G.query (G.transcript K x t) (x t)

/-- Definitional equation for `OptionalFeedbackGenerator.queryAt`. -/
lemma OptionalFeedbackGenerator.queryAt_def (G : OptionalFeedbackGenerator U) (K : Set U)
    (x : ℕ → U) : G.queryAt K x = fun t ↦ G.query (G.transcript K x t) (x t) := by rfl

@[grind =] lemma OptionalFeedbackGenerator.queryAt_apply (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) (t : ℕ) : G.queryAt K x t = G.query (G.transcript K x t) (x t) := by rfl

/-- Candidate element $z_t \in U$ output by $G$ at round $t$ against $(K, x)$. -/
noncomputable def OptionalFeedbackGenerator.outputAt (G : OptionalFeedbackGenerator U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : U := G.output (G.transcript K x (t + 1))

/-- Definitional equation for `OptionalFeedbackGenerator.outputAt`. -/
lemma OptionalFeedbackGenerator.outputAt_def (G : OptionalFeedbackGenerator U) (K : Set U)
    (x : ℕ → U) : G.outputAt K x = fun t ↦ G.output (G.transcript K x (t + 1)) := by rfl

@[grind =] lemma OptionalFeedbackGenerator.outputAt_apply (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) (t : ℕ) : G.outputAt K x t = G.output (G.transcript K x (t + 1)) := by
      rfl

/-- At index $j < t$, `G.transcript K x t` records `(x j, answer K (G.queryAt K x j))`. -/
theorem OptionalFeedbackGenerator.getElem?_transcript (G : OptionalFeedbackGenerator U)
    {K : Set U} {x : ℕ → U} {t j : ℕ} (hj : j < t) :
    (G.transcript K x t)[j]? = some (x j, OptionalFeedbackGenerator.answer K (G.queryAt K x j)) :=
  getElem?_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) hj

/-- Causal prefix agreement: if two oracle sets $K_1, K_2 \subseteq U$ agree on every query
`G.queryAt K₁ x j = some y` prior to round $t$, then `G.transcript K₁ x t = G.transcript K₂ x t`. -/
theorem OptionalFeedbackGenerator.transcript_eq_of_eq_on (G : OptionalFeedbackGenerator U)
    {K₁ K₂ : Set U} (x : ℕ → U) {t : ℕ}
    (h : ∀ j < t, ∀ y, G.queryAt K₁ x j = some y → (y ∈ K₁ ↔ y ∈ K₂)) :
    G.transcript K₁ x t = G.transcript K₂ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev : G.transcript K₁ x t = G.transcript K₂ x t :=
      ih fun j hj y hy ↦ h j (Nat.lt_succ_of_lt hj) y hy
    have hqt : G.queryAt K₁ x t = G.query (G.transcript K₂ x t) (x t) := by
      rw [G.queryAt_apply, hprev]
    rw [G.transcript_succ, G.transcript_succ, hprev]
    cases hq : G.query (G.transcript K₂ x t) (x t) with
    | none => simp
    | some y =>
      simp [FeedbackGenerator.answer_eq_answer_iff.mpr (h t (Nat.lt_succ_self t) y (hqt.trans hq))]

/-- Causal prefix agreement for `OptionalFeedbackGenerator.queryAt` at round $t$. -/
theorem OptionalFeedbackGenerator.queryAt_eq_of_eq_on (G : OptionalFeedbackGenerator U)
    {K₁ K₂ : Set U} (x : ℕ → U) {t : ℕ}
    (h : ∀ j < t, ∀ y, G.queryAt K₁ x j = some y → (y ∈ K₁ ↔ y ∈ K₂)) :
    G.queryAt K₁ x t = G.queryAt K₂ x t := by
  rw [G.queryAt_apply, G.queryAt_apply, G.transcript_eq_of_eq_on x h]

/-- Causal prefix agreement for `OptionalFeedbackGenerator.outputAt` at round $t$. -/
theorem OptionalFeedbackGenerator.outputAt_eq_of_eq_on (G : OptionalFeedbackGenerator U)
    {K₁ K₂ : Set U} (x : ℕ → U) {t : ℕ}
    (h : ∀ j < t + 1, ∀ y, G.queryAt K₁ x j = some y → (y ∈ K₁ ↔ y ∈ K₂)) :
    G.outputAt K₁ x t = G.outputAt K₂ x t := by
  rw [G.outputAt_apply, G.outputAt_apply, G.transcript_eq_of_eq_on x h]

/-- Alternating transcript $[(x_0, a_0), \dots, (x_{t-1}, a_{t-1})]$ formed from an arbitrary stream
$x : \mathbb{N} \to U$ and arbitrary responses $a : \mathbb{N} \to \mathrm{Option}(Bool)$. -/
def OptionalFeedbackGenerator.runTranscript (G : OptionalFeedbackGenerator U) (x : ℕ → U)
    (a : ℕ → Option Bool) : ℕ → List (U × Option Bool)
  | 0 => []
  | t + 1 => G.runTranscript x a t ++ [(x t, a t)]

@[simp, grind =] lemma OptionalFeedbackGenerator.runTranscript_zero
    (G : OptionalFeedbackGenerator U) (x : ℕ → U) (a : ℕ → Option Bool) :
    G.runTranscript x a 0 = [] := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.runTranscript_succ
    (G : OptionalFeedbackGenerator U) (x : ℕ → U) (a : ℕ → Option Bool) (t : ℕ) :
    G.runTranscript x a (t + 1) = G.runTranscript x a t ++ [(x t, a t)] := by rfl

/-- The arbitrary-response transcript `G.runTranscript x a t` has length $t$. -/
@[simp] theorem OptionalFeedbackGenerator.length_runTranscript (G : OptionalFeedbackGenerator U)
    (x : ℕ → U) (a : ℕ → Option Bool) (t : ℕ) : (G.runTranscript x a t).length = t :=
  length_of_append_singleton (G.runTranscript x a) _ rfl (G.runTranscript_succ x a) t

/-- Projecting the first coordinates of `G.runTranscript x a t` recovers `seqPrefix x t`. -/
@[simp] theorem OptionalFeedbackGenerator.map_fst_runTranscript (G : OptionalFeedbackGenerator U)
    (x : ℕ → U) (a : ℕ → Option Bool) (t : ℕ) :
    (G.runTranscript x a t).map Prod.fst = seqPrefix x t :=
  map_fst_of_append_singleton (G.runTranscript x a) x a rfl (G.runTranscript_succ x a) t

/-- Taking the first $m \le n$ entries of `G.runTranscript x a n` yields `G.runTranscript x a m`. -/
theorem OptionalFeedbackGenerator.runTranscript_take (G : OptionalFeedbackGenerator U) (x : ℕ → U)
    (a : ℕ → Option Bool) {m n : ℕ} (hmn : m ≤ n) :
    (G.runTranscript x a n).take m = G.runTranscript x a m :=
  take_of_append_singleton (G.runTranscript x a) _ rfl (G.runTranscript_succ x a) hmn

/-- The oracle transcript `G.transcript K x t` coincides with `G.runTranscript` along the oracle's
roundwise answers to `G.queryAt K x`. -/
theorem OptionalFeedbackGenerator.transcript_eq_runTranscript (G : OptionalFeedbackGenerator U)
    (K : Set U) (x : ℕ → U) (t : ℕ) :
    G.transcript K x t =
      G.runTranscript x (fun j ↦ OptionalFeedbackGenerator.answer K (G.queryAt K x j)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [G.transcript_succ, G.runTranscript_succ, ← G.queryAt_apply, ih]

/-- Step-by-step simulated transcript of `OptionalFeedbackGenerator` $G$ on a finite observed
history `hist : List U`, answering membership queries against a candidate set $S \subseteq U$. -/
noncomputable def OptionalFeedbackGenerator.prefixTranscript (G : OptionalFeedbackGenerator U)
    (S : Set U) (hist : List U) : ℕ → List (U × Option Bool)
  | 0 => []
  | k + 1 =>
    match hist[k]? with
    | none => G.prefixTranscript S hist k
    | some u => G.prefixTranscript S hist k ++
        [(u, OptionalFeedbackGenerator.answer S (G.query (G.prefixTranscript S hist k) u))]

@[simp, grind =] lemma OptionalFeedbackGenerator.prefixTranscript_zero
    (G : OptionalFeedbackGenerator U) (S : Set U) (hist : List U) :
    G.prefixTranscript S hist 0 = [] := by rfl

/-- Recursive step equation for `OptionalFeedbackGenerator.prefixTranscript` at step $k + 1$. -/
lemma OptionalFeedbackGenerator.prefixTranscript_succ (G : OptionalFeedbackGenerator U) (S : Set U)
    (hist : List U) (k : ℕ) : G.prefixTranscript S hist (k + 1) =
      match hist[k]? with
      | none => G.prefixTranscript S hist k
      | some u => G.prefixTranscript S hist k ++
          [(u, OptionalFeedbackGenerator.answer S (G.query (G.prefixTranscript S hist k) u))] := by
            rfl

@[simp] lemma OptionalFeedbackGenerator.prefixTranscript_succ_of_getElem?_eq_some
    (G : OptionalFeedbackGenerator U) (S : Set U) (hist : List U) {k : ℕ} {u : U}
    (hk : hist[k]? = some u) : G.prefixTranscript S hist (k + 1) = G.prefixTranscript S hist k ++
      [(u, OptionalFeedbackGenerator.answer S (G.query (G.prefixTranscript S hist k) u))] := by
  rw [G.prefixTranscript_succ, hk]

@[simp] lemma OptionalFeedbackGenerator.prefixTranscript_succ_of_getElem?_eq_none
    (G : OptionalFeedbackGenerator U) (S : Set U) (hist : List U) {k : ℕ} (hk : hist[k]? = none) :
    G.prefixTranscript S hist (k + 1) = G.prefixTranscript S hist k := by
  rw [G.prefixTranscript_succ, hk]

/-- Simulating `G.prefixTranscript` on `seqPrefix x m` with oracle $S$ for $k \le m$ steps agrees
with the online transcript `G.transcript S x k`. -/
theorem OptionalFeedbackGenerator.prefixTranscript_seqPrefix_eq (G : OptionalFeedbackGenerator U)
    (S : Set U) (x : ℕ → U) {k m : ℕ} (hkm : k ≤ m) :
    G.prefixTranscript S (seqPrefix x m) k = G.transcript S x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [G.prefixTranscript_succ_of_getElem?_eq_some S (seqPrefix x m) (getElem?_seqPrefix x hkm),
      ih (Nat.le_of_succ_le hkm), G.transcript_succ]

/-- Query-free simulation map running `OptionalFeedbackGenerator` $G$ from scratch on a finite
history `hist : List U` by answering all queries via membership in `{w | w ∈ hist}`. -/
noncomputable def OptionalFeedbackGenerator.simulateNoFeedback (G : OptionalFeedbackGenerator U) :
    List U → U :=
  fun hist ↦ G.output (G.prefixTranscript {w : U | w ∈ hist} hist hist.length)

/-- Definitional equation for `OptionalFeedbackGenerator.simulateNoFeedback`. -/
lemma OptionalFeedbackGenerator.simulateNoFeedback_def (G : OptionalFeedbackGenerator U) :
    G.simulateNoFeedback =
      fun hist ↦ G.output (G.prefixTranscript {w : U | w ∈ hist} hist hist.length) := by rfl

@[grind =] lemma OptionalFeedbackGenerator.simulateNoFeedback_apply
    (G : OptionalFeedbackGenerator U) (hist : List U) :
    G.simulateNoFeedback hist =
      G.output (G.prefixTranscript {w : U | w ∈ hist} hist hist.length) := by rfl

/-- On `seqPrefix x (t + 1)`, `G.simulateNoFeedback` equals `G.outputAt (enumPrefixSet x (t + 1))`
at round $t$. -/
@[simp] theorem OptionalFeedbackGenerator.simulateNoFeedback_seqPrefix
    (G : OptionalFeedbackGenerator U) (x : ℕ → U) (t : ℕ) :
    G.simulateNoFeedback (seqPrefix x (t + 1)) = G.outputAt (enumPrefixSet x (t + 1)) x t := by
  rw [G.simulateNoFeedback_apply, setOf_mem_seqPrefix, length_seqPrefix,
    G.prefixTranscript_seqPrefix_eq _ x le_rfl, G.outputAt_apply]

/-- `OptionalFeedbackGenerator` $G$ has query budget $q \in \mathbb{N}$ if along every input stream
$x$ and response sequence $a$, the set of rounds $t$ at which $G$ issues a query is finite and has
cardinality at most $q$. -/
def HasQueryBudget (G : OptionalFeedbackGenerator U) (q : ℕ) : Prop :=
  ∀ (x : ℕ → U) (a : ℕ → Option Bool),
    let Q := {t : ℕ | (G.query (G.runTranscript x a t) (x t)).isSome}
    Q.Finite ∧ Q.ncard ≤ q

/-- Definitional equation for `HasQueryBudget`. -/
lemma hasQueryBudget_def (G : OptionalFeedbackGenerator U) (q : ℕ) :
    HasQueryBudget G q = ∀ (x : ℕ → U) (a : ℕ → Option Bool),
      ({t : ℕ | (G.query (G.runTranscript x a t) (x t)).isSome}).Finite ∧
        ({t : ℕ | (G.query (G.runTranscript x a t) (x t)).isSome}).ncard ≤ q := by rfl

@[grind =] lemma hasQueryBudget_iff {G : OptionalFeedbackGenerator U} {q : ℕ} :
    HasQueryBudget G q ↔ ∀ (x : ℕ → U) (a : ℕ → Option Bool),
      ({t : ℕ | (G.query (G.runTranscript x a t) (x t)).isSome}).Finite ∧
        ({t : ℕ | (G.query (G.runTranscript x a t) (x t)).isSome}).ncard ≤ q := Iff.rfl

/-- Upward monotonicity of `HasQueryBudget` in the query budget $q \le q'$. -/
theorem HasQueryBudget.mono {G : OptionalFeedbackGenerator U} {q q' : ℕ}
    (hG : HasQueryBudget G q) (hq : q ≤ q') : HasQueryBudget G q' :=
  fun x a ↦ let ⟨hfin, hle⟩ := hG x a; ⟨hfin, hle.trans hq⟩

/-- Under `HasQueryBudget G q`, the set of rounds where `G.queryAt K x t` is `some` is finite. -/
theorem HasQueryBudget.finite_queryAt {G : OptionalFeedbackGenerator U} {q : ℕ}
    (hG : HasQueryBudget G q) (K : Set U) (x : ℕ → U) :
    ({t : ℕ | (G.queryAt K x t).isSome}).Finite := by
  have hspec := (hG x (fun j ↦ OptionalFeedbackGenerator.answer K (G.queryAt K x j))).1
  refine hspec.subset fun t ht ↦ ?_
  simpa only [Set.mem_ofPred_eq, G.queryAt_apply, G.transcript_eq_runTranscript K x t] using ht

/-- Under `HasQueryBudget G q`, the number of rounds where `G.queryAt K x t` is `some` is at most
$q$. -/
theorem HasQueryBudget.ncard_queryAt_le {G : OptionalFeedbackGenerator U} {q : ℕ}
    (hG : HasQueryBudget G q) (K : Set U) (x : ℕ → U) :
    ({t : ℕ | (G.queryAt K x t).isSome}).ncard ≤ q := by
  have hspec := hG x (fun j ↦ OptionalFeedbackGenerator.answer K (G.queryAt K x j))
  have heq : {t : ℕ | (G.queryAt K x t).isSome} =
      {t : ℕ | (G.query (G.runTranscript x
        (fun j ↦ OptionalFeedbackGenerator.answer K (G.queryAt K x j)) t) (x t)).isSome} := by
    ext t; simp only [Set.mem_ofPred_eq, G.queryAt_apply, G.transcript_eq_runTranscript K x t]
  exact heq ▸ hspec.2

/-- Under `HasQueryBudget G q`, the query rounds of $G$ within any subset $T \subseteq \mathbb{N}$
form a finite set. -/
theorem HasQueryBudget.finite_queryAt_inter {G : OptionalFeedbackGenerator U} {q : ℕ}
    (hG : HasQueryBudget G q) (K : Set U) (x : ℕ → U) (T : Set ℕ) :
    ({t : ℕ | (G.queryAt K x t).isSome} ∩ T).Finite :=
  (hG.finite_queryAt K x).subset Set.inter_subset_left

/-- Under `HasQueryBudget G q`, the number of query rounds of $G$ within any $T \subseteq
\mathbb{N}$ is at most $q$. -/
theorem HasQueryBudget.ncard_queryAt_inter_le {G : OptionalFeedbackGenerator U} {q : ℕ}
    (hG : HasQueryBudget G q) (K : Set U) (x : ℕ → U) (T : Set ℕ) :
    ({t : ℕ | (G.queryAt K x t).isSome} ∩ T).ncard ≤ q :=
  (Set.ncard_le_ncard Set.inter_subset_left (hG.finite_queryAt K x)).trans (hG.ncard_queryAt_le K x)

/-- `OptionalFeedbackGenerator` $G$ generates in the limit with $q$ queries for $C$ if it satisfies
`HasQueryBudget G q` and eventually outputs unseen elements of $K$ along every noiseless enumeration
of every $K \in C$. -/
def GeneratesInLimitWithQueries (G : OptionalFeedbackGenerator U) (C : Set (Set U)) (q : ℕ) :
    Prop :=
  HasQueryBudget G q ∧ ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
    ∃ t_star : ℕ, ∀ t ≥ t_star, G.outputAt K x t ∈ K \ enumPrefixSet x (t + 1)

/-- Definitional equation for `GeneratesInLimitWithQueries`. -/
lemma generatesInLimitWithQueries_def (G : OptionalFeedbackGenerator U) (C : Set (Set U))
    (q : ℕ) :
    GeneratesInLimitWithQueries G C q = (HasQueryBudget G q ∧ ∀ K ∈ C, ∀ x : ℕ → U,
      IsEnumeration K x → ∃ t_star : ℕ, ∀ t ≥ t_star,
        G.outputAt K x t ∈ K \ enumPrefixSet x (t + 1)) := by rfl

@[grind =] lemma generatesInLimitWithQueries_iff {G : OptionalFeedbackGenerator U}
    {C : Set (Set U)} {q : ℕ} :
    GeneratesInLimitWithQueries G C q ↔ HasQueryBudget G q ∧ ∀ K ∈ C, ∀ x : ℕ → U,
      IsEnumeration K x → ∃ t_star : ℕ, ∀ t ≥ t_star,
        G.outputAt K x t ∈ K \ enumPrefixSet x (t + 1) := Iff.rfl

/-- Joint monotonicity of `GeneratesInLimitWithQueries` under $C_1 \subseteq C_2$ and $q \le q'$. -/
theorem GeneratesInLimitWithQueries.mono {G : OptionalFeedbackGenerator U} {C₁ C₂ : Set (Set U)}
    {q q' : ℕ} (hG : GeneratesInLimitWithQueries G C₂ q) (hC : C₁ ⊆ C₂) (hq : q ≤ q') :
    GeneratesInLimitWithQueries G C₁ q' :=
  ⟨hG.1.mono hq, fun K hK ↦ hG.2 K (hC hK)⟩

/-- A collection $C$ is generatable in the limit with $q$ queries if some
`OptionalFeedbackGenerator` generates in the limit with $q$ queries for $C$. -/
def IsGeneratableInLimitWithQueries (C : Set (Set U)) (q : ℕ) : Prop :=
  ∃ G : OptionalFeedbackGenerator U, GeneratesInLimitWithQueries G C q

/-- Definitional equation for `IsGeneratableInLimitWithQueries`. -/
lemma isGeneratableInLimitWithQueries_def (C : Set (Set U)) (q : ℕ) :
    IsGeneratableInLimitWithQueries C q =
      ∃ G : OptionalFeedbackGenerator U, GeneratesInLimitWithQueries G C q := by rfl

@[grind =] lemma isGeneratableInLimitWithQueries_iff {C : Set (Set U)} {q : ℕ} :
    IsGeneratableInLimitWithQueries C q ↔
      ∃ G : OptionalFeedbackGenerator U, GeneratesInLimitWithQueries G C q := Iff.rfl

/-- Joint monotonicity of `IsGeneratableInLimitWithQueries` under $C_1 \subseteq C_2$ and
$q \le q'$. -/
theorem IsGeneratableInLimitWithQueries.mono {C₁ C₂ : Set (Set U)} {q q' : ℕ}
    (hC₂ : IsGeneratableInLimitWithQueries C₂ q) (hC : C₁ ⊆ C₂) (hq : q ≤ q') :
    IsGeneratableInLimitWithQueries C₁ q' :=
  let ⟨G, hG⟩ := hC₂; ⟨G, hG.mono hC hq⟩

/-- Embeds a history-only generator `G : List U → U` as an `OptionalFeedbackGenerator` that never
issues membership queries. -/
def OptionalFeedbackGenerator.ofNoFeedback (G : List U → U) : OptionalFeedbackGenerator U :=
  ⟨fun _ _ ↦ none, fun hist ↦ G (hist.map Prod.fst)⟩

/-- Definitional equation for `OptionalFeedbackGenerator.ofNoFeedback`. -/
lemma OptionalFeedbackGenerator.ofNoFeedback_def (G : List U → U) :
    OptionalFeedbackGenerator.ofNoFeedback G =
      ⟨fun _ _ ↦ none, fun hist ↦ G (hist.map Prod.fst)⟩ := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.ofNoFeedback_query (G : List U → U)
    (hist : List (U × Option Bool)) (u : U) :
    (OptionalFeedbackGenerator.ofNoFeedback G).query hist u = none := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.ofNoFeedback_output (G : List U → U)
    (hist : List (U × Option Bool)) :
    (OptionalFeedbackGenerator.ofNoFeedback G).output hist = G (hist.map Prod.fst) := by rfl

/-- At round $t$, `OptionalFeedbackGenerator.ofNoFeedback G` outputs `G (seqPrefix x (t + 1))`. -/
@[simp] theorem OptionalFeedbackGenerator.ofNoFeedback_outputAt (G : List U → U) (K : Set U)
    (x : ℕ → U) (t : ℕ) :
    (OptionalFeedbackGenerator.ofNoFeedback G).outputAt K x t = G (seqPrefix x (t + 1)) := by
  rw [OptionalFeedbackGenerator.outputAt_apply, OptionalFeedbackGenerator.ofNoFeedback_output,
    OptionalFeedbackGenerator.map_fst_transcript]

/-- For every budget $q \in \mathbb{N}$ (including $q = 0$),
`OptionalFeedbackGenerator.ofNoFeedback G` satisfies `HasQueryBudget _ q`. -/
theorem OptionalFeedbackGenerator.hasQueryBudget_ofNoFeedback (G : List U → U) (q : ℕ) :
    HasQueryBudget (OptionalFeedbackGenerator.ofNoFeedback G) q := by
  intro x a
  simp only [OptionalFeedbackGenerator.ofNoFeedback_query, Option.isSome_none, Bool.false_eq_true,
    Set.ofPred_false]
  exact ⟨Set.finite_empty, by simp⟩

/-- Lifting a no-feedback generator `G : List U → U` yields generation in the limit with $q$ queries
for every $q \in \mathbb{N}$. -/
theorem OptionalFeedbackGenerator.generatesInLimitWithQueries_ofNoFeedback {G : List U → U}
    {C : Set (Set U)} (q : ℕ)
    (hG : ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) :
    GeneratesInLimitWithQueries (OptionalFeedbackGenerator.ofNoFeedback G) C q :=
  ⟨OptionalFeedbackGenerator.hasQueryBudget_ofNoFeedback G q, fun K hK x hx ↦
    let ⟨t_star, ht⟩ := hG K hK x hx; ⟨t_star, fun t hle ↦ by simpa using ht t hle⟩⟩

/-- Any collection $C$ generatable in the limit without feedback is generatable in the limit with
$q$ queries for every $q \in \mathbb{N}$. -/
theorem IsGeneratableInLimitWithQueries.of_noFeedback {C : Set (Set U)} {G : List U → U} (q : ℕ)
    (hG : ∀ K ∈ C, ∀ x : ℕ → U, IsEnumeration K x →
      ∃ t_star : ℕ, ∀ t ≥ t_star, G (seqPrefix x (t + 1)) ∈ K \ enumPrefixSet x (t + 1)) :
    IsGeneratableInLimitWithQueries C q :=
  ⟨OptionalFeedbackGenerator.ofNoFeedback G,
    OptionalFeedbackGenerator.generatesInLimitWithQueries_ofNoFeedback q hG⟩

/-- Reconstructs the optional-feedback transcript of $G$ from a mandatory-query transcript by
masking rounds where $G$ abstained. -/
def OptionalFeedbackGenerator.decodeTranscript (G : OptionalFeedbackGenerator U)
    (hist : List (U × Bool)) : List (U × Option Bool) :=
  hist.foldl (fun acc p ↦ acc ++ [(p.1, (G.query acc p.1).map fun _ ↦ p.2)]) []

@[simp, grind =] lemma OptionalFeedbackGenerator.decodeTranscript_nil
    (G : OptionalFeedbackGenerator U) : G.decodeTranscript [] = [] := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.decodeTranscript_append_singleton
    (G : OptionalFeedbackGenerator U) (hist : List (U × Bool)) (u : U) (b : Bool) :
    G.decodeTranscript (hist ++ [(u, b)]) = G.decodeTranscript hist ++
      [(u, (G.query (G.decodeTranscript hist) u).map fun _ ↦ b)] := by
  simp [OptionalFeedbackGenerator.decodeTranscript]

/-- Converts an `OptionalFeedbackGenerator` into a `FeedbackGenerator` by querying the current
input $u$ as a dummy query whenever $G$ abstains. -/
def OptionalFeedbackGenerator.toFeedbackGenerator (G : OptionalFeedbackGenerator U) :
    FeedbackGenerator U where
  query hist u := (G.query (G.decodeTranscript hist) u).getD u
  output hist := G.output (G.decodeTranscript hist)

@[simp, grind =] lemma OptionalFeedbackGenerator.toFeedbackGenerator_query
    (G : OptionalFeedbackGenerator U) (hist : List (U × Bool)) (u : U) :
    G.toFeedbackGenerator.query hist u = (G.query (G.decodeTranscript hist) u).getD u := by rfl

@[simp, grind =] lemma OptionalFeedbackGenerator.toFeedbackGenerator_output
    (G : OptionalFeedbackGenerator U) (hist : List (U × Bool)) :
    G.toFeedbackGenerator.output hist = G.output (G.decodeTranscript hist) := by rfl

/-- Decoding the mandatory transcript of `G.toFeedbackGenerator` recovers `G.transcript`. -/
@[simp] theorem OptionalFeedbackGenerator.decodeTranscript_transcript
    (G : OptionalFeedbackGenerator U) (K : Set U) (x : ℕ → U) (t : ℕ) :
    G.decodeTranscript (G.toFeedbackGenerator.transcript K x t) = G.transcript K x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [FeedbackGenerator.transcript_succ, G.decodeTranscript_append_singleton,
      G.toFeedbackGenerator_query, ih, G.transcript_succ]
    cases hq : G.query (G.transcript K x t) (x t) <;> simp

/-- At every round $t$, `G.toFeedbackGenerator` produces the same output as $G$. -/
@[simp] theorem OptionalFeedbackGenerator.toFeedbackGenerator_outputAt
    (G : OptionalFeedbackGenerator U) (K : Set U) (x : ℕ → U) (t : ℕ) :
    G.toFeedbackGenerator.outputAt K x t = G.outputAt K x t := by
  rw [FeedbackGenerator.outputAt_apply, OptionalFeedbackGenerator.outputAt_apply,
    G.toFeedbackGenerator_output, G.decodeTranscript_transcript]

/-- Every `OptionalFeedbackGenerator` generating in the limit with $q$ queries converts to a
`FeedbackGenerator` generating in the limit with feedback. -/
theorem GeneratesInLimitWithQueries.generatesInLimitWithFeedback
    {G : OptionalFeedbackGenerator U} {C : Set (Set U)} {q : ℕ}
    (hG : GeneratesInLimitWithQueries G C q) :
    GeneratesInLimitWithFeedback G.toFeedbackGenerator C :=
  fun K hK x hx ↦ let ⟨t_star, ht⟩ := hG.2 K hK x hx
    ⟨t_star, fun t hle ↦ by simpa using ht t hle⟩

/-- Any collection generatable in the limit with $q$ queries is generatable in the limit with
membership feedback. -/
theorem IsGeneratableInLimitWithQueries.isGeneratableInLimitWithFeedback {C : Set (Set U)}
    {q : ℕ} (hC : IsGeneratableInLimitWithQueries C q) :
    IsGeneratableInLimitWithFeedback C :=
  let ⟨G, hG⟩ := hC; ⟨G.toFeedbackGenerator, hG.generatesInLimitWithFeedback⟩

end OptionalFeedbackGenerators

section FeedbackIdentifiers

/-- An identifier with membership feedback over universe $U$, querying an element after each
revealed $x_t$ and outputting a hypothesis index in $\mathbb{N}$ after observing the answer. -/
@[ext] structure FeedbackIdentifier (U : Type*) where
  /-- Selects a query element $y_t \in U$ from the prior transcript and current input $x_t$. -/
  query : List (U × Bool) → U → U
  /-- Outputs a hypothesis index $z_t \in \mathbb{N}$ from the updated transcript. -/
  output : List (U × Bool) → ℕ

variable {U : Type*}

/-- Every universe $U$ admits distinct feedback identifiers. -/
instance FeedbackIdentifier.instNontrivial : Nontrivial (FeedbackIdentifier U) :=
  ⟨⟨fun _ u ↦ u, fun _ ↦ 0⟩, ⟨fun _ u ↦ u, fun _ ↦ 1⟩, fun h ↦
    absurd (congrFun (FeedbackIdentifier.mk.inj h).2 []) (by decide)⟩

/-- Online interaction transcript $[(x_0, a_0), \dots, (x_{t-1}, a_{t-1})]$ of `FeedbackIdentifier`
$G$ against target set $K$ and input stream $x$ up to round $t$. -/
noncomputable def FeedbackIdentifier.transcript (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) : ℕ → List (U × Bool)
  | 0 => []
  | t + 1 => G.transcript K x t ++
      [(x t, FeedbackGenerator.answer K (G.query (G.transcript K x t) (x t)))]

@[simp, grind =] lemma FeedbackIdentifier.transcript_zero (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) : G.transcript K x 0 = [] := by rfl

@[simp, grind =] lemma FeedbackIdentifier.transcript_succ (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : G.transcript K x (t + 1) = G.transcript K x t ++
      [(x t, FeedbackGenerator.answer K (G.query (G.transcript K x t) (x t)))] := by rfl

/-- The identifier transcript up to round $t$ has length $t$. -/
@[simp] theorem FeedbackIdentifier.length_transcript (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : (G.transcript K x t).length = t :=
  length_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) t

/-- Projecting the first coordinates of `G.transcript K x t` recovers `seqPrefix x t`. -/
@[simp] theorem FeedbackIdentifier.map_fst_transcript (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : (G.transcript K x t).map Prod.fst = seqPrefix x t :=
  map_fst_of_append_singleton (G.transcript K x) x _ rfl (G.transcript_succ K x) t

/-- Taking the first $m \le n$ entries of `G.transcript K x n` yields `G.transcript K x m`. -/
theorem FeedbackIdentifier.transcript_take (G : FeedbackIdentifier U) (K : Set U) (x : ℕ → U)
    {m n : ℕ} (hmn : m ≤ n) : (G.transcript K x n).take m = G.transcript K x m :=
  take_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) hmn

/-- The element $y_t \in U$ queried by `FeedbackIdentifier` $G$ at round $t$ against $(K, x)$. -/
noncomputable def FeedbackIdentifier.queryAt (G : FeedbackIdentifier U) (K : Set U) (x : ℕ → U)
    (t : ℕ) : U := G.query (G.transcript K x t) (x t)

/-- Definitional equation for `FeedbackIdentifier.queryAt`. -/
lemma FeedbackIdentifier.queryAt_def (G : FeedbackIdentifier U) (K : Set U) (x : ℕ → U) :
    G.queryAt K x = fun t ↦ G.query (G.transcript K x t) (x t) := by rfl

@[grind =] lemma FeedbackIdentifier.queryAt_apply (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : G.queryAt K x t = G.query (G.transcript K x t) (x t) := by rfl

/-- Hypothesis index $z_t \in \mathbb{N}$ output by `FeedbackIdentifier` $G$ at round $t$. -/
noncomputable def FeedbackIdentifier.outputAt (G : FeedbackIdentifier U) (K : Set U) (x : ℕ → U)
    (t : ℕ) : ℕ := G.output (G.transcript K x (t + 1))

/-- Definitional equation for `FeedbackIdentifier.outputAt`. -/
lemma FeedbackIdentifier.outputAt_def (G : FeedbackIdentifier U) (K : Set U) (x : ℕ → U) :
    G.outputAt K x = fun t ↦ G.output (G.transcript K x (t + 1)) := by rfl

@[grind =] lemma FeedbackIdentifier.outputAt_apply (G : FeedbackIdentifier U) (K : Set U)
    (x : ℕ → U) (t : ℕ) : G.outputAt K x t = G.output (G.transcript K x (t + 1)) := by rfl

/-- Entry $j < t$ of `G.transcript K x t` equals `(x j, answer K (G.queryAt K x j))`. -/
theorem FeedbackIdentifier.getElem?_transcript (G : FeedbackIdentifier U) {K : Set U} {x : ℕ → U}
    {t j : ℕ} (hj : j < t) :
    (G.transcript K x t)[j]? = some (x j, FeedbackGenerator.answer K (G.queryAt K x j)) :=
  getElem?_of_append_singleton (G.transcript K x) _ rfl (G.transcript_succ K x) hj

/-- Causal prefix agreement for `FeedbackIdentifier.transcript`. -/
theorem FeedbackIdentifier.transcript_eq_of_eq_on (G : FeedbackIdentifier U) {K₁ K₂ : Set U}
    (x : ℕ → U) {t : ℕ} (h : ∀ j < t, G.queryAt K₁ x j ∈ K₁ ↔ G.queryAt K₁ x j ∈ K₂) :
    G.transcript K₁ x t = G.transcript K₂ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev : G.transcript K₁ x t = G.transcript K₂ x t :=
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hqt := h t (Nat.lt_succ_self t)
    rw [G.queryAt_apply, hprev] at hqt
    rw [G.transcript_succ, G.transcript_succ, hprev]
    simp [FeedbackGenerator.answer_eq_answer_iff.mpr hqt]

/-- Causal prefix agreement for `FeedbackIdentifier.outputAt` at round $t$. -/
theorem FeedbackIdentifier.outputAt_eq_of_eq_on (G : FeedbackIdentifier U) {K₁ K₂ : Set U}
    (x : ℕ → U) {t : ℕ} (h : ∀ j < t + 1, G.queryAt K₁ x j ∈ K₁ ↔ G.queryAt K₁ x j ∈ K₂) :
    G.outputAt K₁ x t = G.outputAt K₂ x t := by
  rw [G.outputAt_apply, G.outputAt_apply, G.transcript_eq_of_eq_on x h]

/-- `FeedbackIdentifier` $G$ non-uniformly identifies $C$ with feedback relative to $\mathcal{L}$ if
for every $K \in C$ there exists a horizon $t^\star$ (depending only on $K$) such that along every
noiseless enumeration $x$ of $K$, $K = \mathcal{L}_{z_t}$ holds for all $t \ge t^\star$. -/
def NonUniformIdentifiesWithFeedback (G : FeedbackIdentifier U) (ℒ : ℕ → Set U)
    (C : Set (Set U)) : Prop :=
  ∀ K ∈ C, ∃ t_star : ℕ, ∀ x : ℕ → U, IsEnumeration K x →
    ∀ t ≥ t_star, K = ℒ (G.outputAt K x t)

/-- Definitional equation for `NonUniformIdentifiesWithFeedback`. -/
lemma nonUniformIdentifiesWithFeedback_def (G : FeedbackIdentifier U) (ℒ : ℕ → Set U)
    (C : Set (Set U)) :
    NonUniformIdentifiesWithFeedback G ℒ C = ∀ K ∈ C, ∃ t_star : ℕ, ∀ x : ℕ → U,
      IsEnumeration K x → ∀ t ≥ t_star, K = ℒ (G.outputAt K x t) := by rfl

@[grind =] lemma nonUniformIdentifiesWithFeedback_iff {G : FeedbackIdentifier U}
    {ℒ : ℕ → Set U} {C : Set (Set U)} :
    NonUniformIdentifiesWithFeedback G ℒ C ↔ ∀ K ∈ C, ∃ t_star : ℕ, ∀ x : ℕ → U,
      IsEnumeration K x → ∀ t ≥ t_star, K = ℒ (G.outputAt K x t) := Iff.rfl

/-- Downward monotonicity of `NonUniformIdentifiesWithFeedback` under collection inclusion. -/
theorem NonUniformIdentifiesWithFeedback.mono {G : FeedbackIdentifier U} {ℒ : ℕ → Set U}
    {C₁ C₂ : Set (Set U)} (hG : NonUniformIdentifiesWithFeedback G ℒ C₂) (hC : C₁ ⊆ C₂) :
    NonUniformIdentifiesWithFeedback G ℒ C₁ :=
  fun K hK ↦ hG K (hC hK)

/-- A collection $C$ is non-uniformly identifiable with feedback relative to $\mathcal{L}$ if some
`FeedbackIdentifier` non-uniformly identifies $C$ with feedback relative to $\mathcal{L}$. -/
def IsNonUniformlyIdentifiableWithFeedback (ℒ : ℕ → Set U) (C : Set (Set U)) : Prop :=
  ∃ G : FeedbackIdentifier U, NonUniformIdentifiesWithFeedback G ℒ C

/-- Definitional equation for `IsNonUniformlyIdentifiableWithFeedback`. -/
lemma isNonUniformlyIdentifiableWithFeedback_def (ℒ : ℕ → Set U) (C : Set (Set U)) :
    IsNonUniformlyIdentifiableWithFeedback ℒ C =
      ∃ G : FeedbackIdentifier U, NonUniformIdentifiesWithFeedback G ℒ C := by rfl

@[grind =] lemma isNonUniformlyIdentifiableWithFeedback_iff {ℒ : ℕ → Set U}
    {C : Set (Set U)} :
    IsNonUniformlyIdentifiableWithFeedback ℒ C ↔
      ∃ G : FeedbackIdentifier U, NonUniformIdentifiesWithFeedback G ℒ C := Iff.rfl

/-- Downward monotonicity of `IsNonUniformlyIdentifiableWithFeedback` under collection inclusion. -/
theorem IsNonUniformlyIdentifiableWithFeedback.mono {ℒ : ℕ → Set U} {C₁ C₂ : Set (Set U)}
    (hC₂ : IsNonUniformlyIdentifiableWithFeedback ℒ C₂) (hC : C₁ ⊆ C₂) :
    IsNonUniformlyIdentifiableWithFeedback ℒ C₁ :=
  let ⟨G, hG⟩ := hC₂; ⟨G, hG.mono hC⟩

end FeedbackIdentifiers

section ConcreteWitnesses

/-- Single-query optional-feedback generator over $\mathbb{N}$ querying $0$ at round $0$ and
outputting the least unseen integer if `some true`, or the least unseen positive integer else. -/
noncomputable def zeroProbeOptionalGenerator : OptionalFeedbackGenerator ℕ where
  query hist _ := if hist.isEmpty then some 0 else none
  output hist := match hist[0]? with
    | some (_, some true) => sInf {k : ℕ | k ∉ hist.map Prod.fst}
    | _ => sInf {k : ℕ | 1 ≤ k ∧ k ∉ hist.map Prod.fst}

@[simp, grind =] lemma zeroProbeOptionalGenerator_query (hist : List (ℕ × Option Bool)) (u : ℕ) :
    zeroProbeOptionalGenerator.query hist u = if hist.isEmpty then some 0 else none := by rfl

@[simp, grind =] lemma zeroProbeOptionalGenerator_output (hist : List (ℕ × Option Bool)) :
    zeroProbeOptionalGenerator.output hist = match hist[0]? with
      | some (_, some true) => sInf {k : ℕ | k ∉ hist.map Prod.fst}
      | _ => sInf {k : ℕ | 1 ≤ k ∧ k ∉ hist.map Prod.fst} := by rfl

/-- `zeroProbeOptionalGenerator` satisfies query budget $1$. -/
theorem hasQueryBudget_zeroProbeOptionalGenerator :
    HasQueryBudget zeroProbeOptionalGenerator 1 := by
  intro x a
  have hQ : {t : ℕ | (zeroProbeOptionalGenerator.query
      (zeroProbeOptionalGenerator.runTranscript x a t) (x t)).isSome} = {0} := by
    ext t
    simp only [Set.mem_ofPred_eq, zeroProbeOptionalGenerator_query, List.isEmpty_iff_length_eq_zero,
      OptionalFeedbackGenerator.length_runTranscript, Set.mem_singleton_iff]
    split_ifs with ht <;> simp [ht]
  rw [hQ]; exact ⟨Set.finite_singleton 0, by simp⟩

/-- `zeroProbeOptionalGenerator` does not satisfy query budget $0$. -/
theorem not_hasQueryBudget_zeroProbeOptionalGenerator_zero :
    ¬ HasQueryBudget zeroProbeOptionalGenerator 0 := by
  intro h; have ⟨hfin, hle⟩ := h (fun _ ↦ 0) (fun _ ↦ none)
  have hpos : 1 ≤ ({t : ℕ | (zeroProbeOptionalGenerator.query
      (zeroProbeOptionalGenerator.runTranscript (fun _ ↦ 0) (fun _ ↦ none) t) 0).isSome}).ncard :=
    (Set.ncard_pos hfin).mpr ⟨0, by simp⟩
  omega

/-- Single-query `zeroProbeOptionalGenerator` generates in the limit with $1$ query on
$\{\mathbb{N}, \{k \in \mathbb{N} \mid 1 \le k\}\}$. -/
theorem generatesInLimitWithQueries_zeroProbeOptionalGenerator :
    GeneratesInLimitWithQueries zeroProbeOptionalGenerator
      ({Set.univ, {k : ℕ | 1 ≤ k}} : Set (Set ℕ)) 1 := by
  refine ⟨hasQueryBudget_zeroProbeOptionalGenerator, fun K hK x hx ↦ ⟨0, fun t _ ↦ ?_⟩⟩
  have h0 : (zeroProbeOptionalGenerator.transcript K x (t + 1))[0]? =
      some (x 0, some (FeedbackGenerator.answer K 0)) := by
    rw [zeroProbeOptionalGenerator.getElem?_transcript (Nat.zero_lt_succ t),
      OptionalFeedbackGenerator.queryAt_apply]; simp
  rcases hK with rfl | rfl
  · have hmem : FeedbackGenerator.answer (Set.univ : Set ℕ) 0 = true := by simp
    rw [OptionalFeedbackGenerator.outputAt_apply, zeroProbeOptionalGenerator_output, h0, hmem,
      OptionalFeedbackGenerator.map_fst_transcript]
    have hne : ({k : ℕ | k ∉ seqPrefix x (t + 1)}).Nonempty := by
      rcases hx.isLanguage.nonempty_sdiff (finite_enumPrefixSet x (t + 1)) with ⟨w, _, hw⟩
      exact ⟨w, mem_enumPrefixSet_iff_mem_seqPrefix.not.mp hw⟩
    exact ⟨Set.mem_univ _, mem_enumPrefixSet_iff_mem_seqPrefix.not.mpr (Nat.sInf_mem hne)⟩
  · have hmem : FeedbackGenerator.answer {k : ℕ | 1 ≤ k} 0 = false := by simp
    rw [OptionalFeedbackGenerator.outputAt_apply, zeroProbeOptionalGenerator_output, h0, hmem,
      OptionalFeedbackGenerator.map_fst_transcript]
    have hne : ({k : ℕ | 1 ≤ k ∧ k ∉ seqPrefix x (t + 1)}).Nonempty := by
      rcases hx.isLanguage.nonempty_sdiff (finite_enumPrefixSet x (t + 1)) with ⟨w, hw1, hw2⟩
      exact ⟨w, hw1, mem_enumPrefixSet_iff_mem_seqPrefix.not.mp hw2⟩
    have hs := Nat.sInf_mem hne
    exact ⟨hs.1, mem_enumPrefixSet_iff_mem_seqPrefix.not.mpr hs.2⟩

/-- $\{\mathbb{N}, \{k \mid 1 \le k\}\}$ is generatable in the limit with $1$ query. -/
theorem isGeneratableInLimitWithQueries_univ_ici_one :
    IsGeneratableInLimitWithQueries ({Set.univ, {k : ℕ | 1 ≤ k}} : Set (Set ℕ)) 1 :=
  ⟨zeroProbeOptionalGenerator, generatesInLimitWithQueries_zeroProbeOptionalGenerator⟩

/-- `zeroProbeOptionalGenerator.toFeedbackGenerator` generates in the limit with feedback on
$\{\mathbb{N}, \{k \mid 1 \le k\}\}$. -/
theorem generatesInLimitWithFeedback_zeroProbe :
    GeneratesInLimitWithFeedback zeroProbeOptionalGenerator.toFeedbackGenerator
      ({Set.univ, {k : ℕ | 1 ≤ k}} : Set (Set ℕ)) :=
  generatesInLimitWithQueries_zeroProbeOptionalGenerator.generatesInLimitWithFeedback

/-- $\{\mathbb{N}, \{k \mid 1 \le k\}\}$ is generatable in the limit with feedback. -/
theorem isGeneratableInLimitWithFeedback_univ_ici_one :
    IsGeneratableInLimitWithFeedback ({Set.univ, {k : ℕ | 1 ≤ k}} : Set (Set ℕ)) :=
  isGeneratableInLimitWithQueries_univ_ici_one.isGeneratableInLimitWithFeedback

/-- Optional-feedback generator over $\mathbb{N}$ that queries `some 0` at every round. -/
def alwaysQueryZeroGenerator : OptionalFeedbackGenerator ℕ := ⟨fun _ _ ↦ some 0, fun _ ↦ 0⟩

@[simp, grind =] lemma alwaysQueryZeroGenerator_query (hist : List (ℕ × Option Bool)) (u : ℕ) :
    alwaysQueryZeroGenerator.query hist u = some 0 := by rfl

@[simp, grind =] lemma alwaysQueryZeroGenerator_output (hist : List (ℕ × Option Bool)) :
    alwaysQueryZeroGenerator.output hist = 0 := by rfl

/-- Querying `some 0` every round violates `HasQueryBudget` for every $q \in \mathbb{N}$. -/
theorem not_hasQueryBudget_alwaysQueryZero (q : ℕ) :
    ¬ HasQueryBudget alwaysQueryZeroGenerator q := by
  intro h; have hfin := (h (fun _ ↦ 0) (fun _ ↦ none)).1
  simp only [alwaysQueryZeroGenerator_query, Option.isSome_some, Set.ofPred_true] at hfin
  exact Set.infinite_univ hfin

/-- `alwaysQueryZeroGenerator` fails `GeneratesInLimitWithQueries` for every $q \in \mathbb{N}$. -/
theorem not_generatesInLimitWithQueries_alwaysQueryZero (q : ℕ) :
    ¬ GeneratesInLimitWithQueries alwaysQueryZeroGenerator {Set.univ} q :=
  fun h ↦ not_hasQueryBudget_alwaysQueryZero q h.1

/-- Outputting $0$ constantly fails `GeneratesInLimitWithFeedback` on $\{\mathbb{N}\}$. -/
theorem not_generatesInLimitWithFeedback_const_zero :
    ¬ GeneratesInLimitWithFeedback (⟨fun _ _ ↦ 0, fun _ ↦ 0⟩ : FeedbackGenerator ℕ) {Set.univ} := by
  intro h; rcases h Set.univ (Set.mem_singleton _) id isEnumeration_univ_id with ⟨t_star, ht⟩
  exact (ht t_star le_rfl).2 (mem_enumPrefixSet.mpr ⟨0, Nat.zero_lt_succ t_star, rfl⟩)

/-- Feedback identifier over $\mathbb{N}$ querying $0$ and branching on the round-$0$ answer. -/
def parityFeedbackIdentifier : FeedbackIdentifier ℕ where
  query _ _ := 0
  output hist := match hist[0]? with | some (_, true) => 0 | _ => 1

@[simp, grind =] lemma parityFeedbackIdentifier_query (hist : List (ℕ × Bool)) (u : ℕ) :
    parityFeedbackIdentifier.query hist u = 0 := by rfl

@[simp, grind =] lemma parityFeedbackIdentifier_output (hist : List (ℕ × Bool)) :
    parityFeedbackIdentifier.output hist =
      match hist[0]? with | some (_, true) => 0 | _ => 1 := by rfl

/-- `parityFeedbackIdentifier` non-uniformly identifies $\{\text{evens}, \text{odds}\}$ with
membership feedback. -/
theorem nonUniformIdentifiesWithFeedback_parity :
    NonUniformIdentifiesWithFeedback parityFeedbackIdentifier
      (fun i ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | Odd k})
      ({{k : ℕ | Even k}, {k : ℕ | Odd k}} : Set (Set ℕ)) := by
  intro K hK; refine ⟨0, fun x _ t _ ↦ ?_⟩
  have h0 : (parityFeedbackIdentifier.transcript K x (t + 1))[0]? =
      some (x 0, FeedbackGenerator.answer K 0) := by
    rw [parityFeedbackIdentifier.getElem?_transcript (Nat.zero_lt_succ t),
      FeedbackIdentifier.queryAt_apply, parityFeedbackIdentifier_query]
  rcases hK with rfl | rfl
  · have ha : FeedbackGenerator.answer {k : ℕ | Even k} 0 = true := by simp
    rw [FeedbackIdentifier.outputAt_apply, parityFeedbackIdentifier_output, h0, ha]; simp
  · have ha : FeedbackGenerator.answer {k : ℕ | Odd k} 0 = false := by simp
    rw [FeedbackIdentifier.outputAt_apply, parityFeedbackIdentifier_output, h0, ha]; simp

/-- The collection $\{\text{evens}, \text{odds}\}$ is non-uniformly identifiable with feedback. -/
theorem isNonUniformlyIdentifiableWithFeedback_parity :
    IsNonUniformlyIdentifiableWithFeedback
      (fun i ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | Odd k})
      ({{k : ℕ | Even k}, {k : ℕ | Odd k}} : Set (Set ℕ)) :=
  ⟨parityFeedbackIdentifier, nonUniformIdentifiesWithFeedback_parity⟩

/-- Outputting index $0$ constantly fails `NonUniformIdentifiesWithFeedback` on
$\{\text{evens}, \text{odds}\}$. -/
theorem not_nonUniformIdentifiesWithFeedback_const_zero :
    ¬ NonUniformIdentifiesWithFeedback (⟨fun _ u ↦ u, fun _ ↦ 0⟩ : FeedbackIdentifier ℕ)
      (fun i ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | Odd k})
      ({{k : ℕ | Even k}, {k : ℕ | Odd k}} : Set (Set ℕ)) := by
  intro h
  have hx : IsEnumeration {k : ℕ | Odd k} (fun n ↦ 2 * n + 1) :=
    isEnumeration_iff.mpr ⟨fun a b hab ↦ by dsimp at hab; omega, Set.ext fun k ↦ by
      simp only [Set.mem_range, Set.mem_ofPred_eq, Odd]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩⟩
  rcases h {k : ℕ | Odd k} (Or.inr rfl) with ⟨t_star, ht⟩
  have heq := ht (fun n ↦ 2 * n + 1) hx t_star le_rfl
  rw [FeedbackIdentifier.outputAt_apply] at heq; simp only [↓reduceIte] at heq
  have hmem : (0 : ℕ) ∈ {k : ℕ | Odd k} := heq.symm ▸ (by simp : (0 : ℕ) ∈ {k : ℕ | Even k})
  simp at hmem

end ConcreteWitnesses

end PaperLib.LanguageIdentification
