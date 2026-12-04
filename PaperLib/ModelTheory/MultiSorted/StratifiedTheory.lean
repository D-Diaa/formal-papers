module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.ModelTheory.MultiSorted.FragmentBridge

/-!
# Sequence-Stratified Multi-Sorted Theories, Turing Reductions, and Limit Arches

This module develops sequence-stratified theories, fragment-restricted deductive closures over
stratifications, Gödel-coded Turing reducibility and equivalence on multi-sorted sentence sets and
uniform index-sentence pairs, and limit-arch lifting theorems over multi-sorted contexts.

## Main declarations

- `FirstOrder.MSLanguage.TheoryTuringReducible`, `FirstOrder.MSLanguage.TheoryTuringEquiv`,
  `FirstOrder.MSLanguage.godelPairSet`, `FirstOrder.MSLanguage.computablePred_godelPairSet_iff`:
  Turing reducibility and equivalence of multi-sorted sentence sets via Gödel code oracles, and
  Gödel coding of sentence-index pairs.
- `FirstOrder.MSLanguage.MSTheory.stratifiedAxiomsAt`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedAt`, `FirstOrder.MSLanguage.MSTheory.stratifiedGt`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedEventual`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedUniform`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedFragmentAt`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedFragmentGt`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedFragmentEventual`,
  `FirstOrder.MSLanguage.MSTheory.stratifiedFragmentUniform`: limit, tail-intersection, eventual,
  and uniform theories stratified by a sequence `ρ : ℕ → L.MSSentence`.
- `FirstOrder.MSLanguage.MSTheory.existsUnique_stratifiedAt_of_models`,
  `FirstOrder.MSLanguage.MSTheory.models_stratifiedEventual_iff`,
  `FirstOrder.MSLanguage.MSTheory.consequencesNonempty_eq_stratifiedAt_zero_inter_gt_zero`,
  `FirstOrder.MSLanguage.MSTheory.fragmentConsequences_union_of_equiv_neg`: unique stratification
  fiber of every model, characterization of models of the eventual theory, decomposition into fiber
  zero and positive tail, and fragment-closure commutation with adjoined axiom sets.
- `FirstOrder.MSLanguage.MSArch.liftedTheory`,
  `FirstOrder.MSLanguage.MSArch.stratifiedZeroBridge`,
  `FirstOrder.MSLanguage.MSArch.stratifiedAt_eq_liftedTheory`,
  `FirstOrder.MSLanguage.MSArch.stratifiedFragmentGt_eq_liftedTheory`,
  `FirstOrder.MSLanguage.MSArch.stratifiedFragmentEventual_eq_liftedTheory`: limit-arch lifted
  theories and commutation of stratification operations across arches.
-/

@[expose] public section

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage Computability

/-! ### 1. Turing Reducibility and Gödel Coding of Uniform Sentence-Index Sets -/

section TuringAndPairs

private lemma computable_decode₂_pair (α : Type*) [Primcodable α] :
    Computable (Encodable.decode₂ α) := by
  have hp : Primrec (Encodable.decode₂ α) := by
    refine (Primrec.option_bind
      (g := fun n (a : α) ↦ if Encodable.encode a = n then some a else none) .decode <|
      Primrec₂.mk <| Primrec.ite (Primrec.eq.comp (Primrec.encode.comp .snd) .fst)
        (Primrec.option_some.comp .snd) (.const none)).of_eq fun n ↦ ?_
    simp only [Encodable.decode₂]
    cases Encodable.decode (α := α) n with | none => rfl | some a => simp [Option.guard]
  exact hp.to_comp

/-- Turing reducibility `T₁ ≤_T T₂` between sets of sentences in effective multi-sorted languages
via the characteristic oracles of their Gödel code sets in `ℕ`. -/
def TheoryTuringReducible {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    (T₁ : Set L₁.MSSentence) (T₂ : Set L₂.MSSentence) : Prop :=
  (godelSet T₁).oracle ≤ᵀ (godelSet T₂).oracle

/-- Turing equivalence `T₁ ≡_T T₂` between sets of sentences in effective multi-sorted languages
via the characteristic oracles of their Gödel code sets in `ℕ`. -/
def TheoryTuringEquiv {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    (T₁ : Set L₁.MSSentence) (T₂ : Set L₂.MSSentence) : Prop :=
  (godelSet T₁).oracle ≡ᵀ (godelSet T₂).oracle

theorem turingDegree_godelSet_le_iff {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {T₁ : Set L₁.MSSentence} {T₂ : Set L₂.MSSentence} :
    TuringDegree.ofSet (godelSet T₁) ≤ TuringDegree.ofSet (godelSet T₂) ↔
      TheoryTuringReducible T₁ T₂ :=
  TuringDegree.ofSet_le_ofSet_iff

theorem turingDegree_godelSet_eq_iff {S₁ S₂ : Type} [Primcodable S₁] [DecidableEq S₁]
    [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {T₁ : Set L₁.MSSentence} {T₂ : Set L₂.MSSentence} :
    TuringDegree.ofSet (godelSet T₁) = TuringDegree.ofSet (godelSet T₂) ↔
      TheoryTuringEquiv T₁ T₂ :=
  TuringDegree.ofSet_eq_ofSet_iff

/-- Every many-one reduction between theories induces a Turing reduction. -/
theorem TheoryManyOneReducible.theoryTuringReducible {S₁ S₂ : Type}
    [Primcodable S₁] [DecidableEq S₁] [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {T₁ : Set L₁.MSSentence} {T₂ : Set L₂.MSSentence}
    (h : TheoryManyOneReducible T₁ T₂) : TheoryTuringReducible T₁ T₂ :=
  h.turingReducible_oracle

/-- Every many-one equivalence between theories induces a Turing equivalence. -/
theorem TheoryManyOneEquiv.theoryTuringEquiv {S₁ S₂ : Type}
    [Primcodable S₁] [DecidableEq S₁] [Primcodable S₂] [DecidableEq S₂]
    {L₁ : MSLanguage.{0, 0, 0} S₁} {L₂ : MSLanguage.{0, 0, 0} S₂}
    [EffectiveMSLanguage S₁ L₁] [EffectiveMSLanguage S₂ L₂]
    {T₁ : Set L₁.MSSentence} {T₂ : Set L₂.MSSentence}
    (h : TheoryManyOneEquiv T₁ T₂) : TheoryTuringEquiv T₁ T₂ :=
  h.turingEquivalent_oracle

/-- Gödel code set in `ℕ` of a set of sentence-index pairs `U ⊆ L.MSSentence × ℕ`. -/
def godelPairSet {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]
    (U : Set (L.MSSentence × ℕ)) : Set ℕ :=
  Encodable.encode '' U

theorem pair_five_zero_not_mem_godelPairSet {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]
    (U : Set (L.MSSentence × ℕ)) :
    Nat.pair (Nat.pair 5 0) 0 ∉ godelPairSet U := by
  rintro ⟨⟨φ, m⟩, _, hcode⟩
  have henc : Encodable.encode (φ, m) = Nat.pair (Encodable.encode φ) m := rfl
  rw [henc] at hcode
  have hφ : Encodable.encode φ = Nat.pair 5 0 := (Nat.pair_eq_pair.mp hcode).1
  exact pair_five_zero_not_mem_godelSet Set.univ ⟨φ, trivial, hφ⟩

/-- Unconditional decidability characterization for sets of sentence-index pairs via
`godelPairSet`. -/
theorem computablePred_godelPairSet_iff {S : Type} [Primcodable S] [DecidableEq S]
    {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]
    (U : Set (L.MSSentence × ℕ)) :
    ComputablePred (· ∈ godelPairSet U) ↔ ComputablePred (· ∈ U) := by
  refine ⟨fun h ↦ ComputablePred.computable_of_manyOneReducible
    ⟨Encodable.encode, Computable.encode, fun p ↦ ?_⟩ h, fun h ↦ ?_⟩
  · simp [godelPairSet, Encodable.encode_inj]
  · rcases ComputablePred.computable_iff.mp h with ⟨b, hb, hbeq⟩
    refine ComputablePred.computable_iff.mpr
      ⟨fun n ↦ ((Encodable.decode₂ (L.MSSentence × ℕ) n).map b).getD false,
       Computable.option_getD
         (Computable.option_map (computable_decode₂_pair (L.MSSentence × ℕ))
           (hb.comp Computable.snd).to₂)
         (Computable.const false), ?_⟩
    funext n
    apply propext
    dsimp only
    cases hd : Encodable.decode₂ (L.MSSentence × ℕ) n with
    | none =>
      simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, iff_false]
      rintro ⟨p, _, rfl⟩
      simp at hd
    | some p =>
      have henc : Encodable.encode p = n := Encodable.decode₂_eq_some.mp hd
      subst henc
      have hbp : (p ∈ U) ↔ b p = true := Eq.to_iff (congrFun hbeq p)
      simp [godelPairSet, Encodable.encode_inj, hbp]

end TuringAndPairs

/-! ### 2. Sequence-Stratified Theories and Fragment Commutation -/

section Stratification

universe u v w
variable {S : Type w} {L : MSLanguage.{u, v, w} S}

namespace MSTheory

/-- Axiom sets of the fiber stratification of `T` along a sequence `ρ : ℕ → L.MSSentence` (evaluated
at positive indices `n ≥ 1`):
- at `0`: `T ∪ {ρ n | 1 ≤ n}`;
- at `n + 1`: `T ∪ {ρ i | 1 ≤ i ∧ i < n + 1} ∪ {∼(ρ (n + 1))}`. -/
def stratifiedAxiomsAt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) : ℕ → L.MSTheory
  | 0 => T ∪ { φ | ∃ n : ℕ, 1 ≤ n ∧ φ = ρ n }
  | n + 1 => T ∪ ({ φ | ∃ i : ℕ, 1 ≤ i ∧ i < n + 1 ∧ φ = ρ i } ∪ {∼(ρ (n + 1))})

/-- Deductively closed fiber `T_n` of `T` along `ρ` (`n = 0` or `n ≥ 1`). -/
def stratifiedAt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) (n : ℕ) : L.MSTheory :=
  (T.stratifiedAxiomsAt ρ n).consequencesNonempty

/-- Strict tail-intersection theory `T_{>m} = ⋂_{n > m} T_n`. -/
def stratifiedGt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) (m : ℕ) : L.MSTheory :=
  ⋂ (n : ℕ) (_ : m < n), T.stratifiedAt ρ n

/-- Eventual ("almost all") theory `T_{≫ 0} = ⋃_{m ≥ 1} ⋂_{n ≥ m} T_n`. -/
def stratifiedEventual (T : L.MSTheory) (ρ : ℕ → L.MSSentence) : L.MSTheory :=
  ⋃ (m : ℕ) (_ : 1 ≤ m), ⋂ (n : ℕ) (_ : m ≤ n), T.stratifiedAt ρ n

/-- Uniform indexed theory `T_N = {(φ, n) | n ∈ N ∧ φ ∈ T_n}` for `N ⊆ ℕ`. -/
def stratifiedUniform (T : L.MSTheory) (ρ : ℕ → L.MSSentence) (N : Set ℕ) :
    Set (L.MSSentence × ℕ) :=
  { p | p.2 ∈ N ∧ p.1 ∈ T.stratifiedAt ρ p.2 }

/-- Fragment-restricted fiber `T_{n, F} = T_n ∩ F`. -/
def stratifiedFragmentAt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) (F : Set L.MSSentence)
    (n : ℕ) : L.MSTheory :=
  T.stratifiedAt ρ n ∩ F

/-- Fragment-restricted tail-intersection theory `T_{>m, F} = T_{>m} ∩ F`. -/
def stratifiedFragmentGt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) (F : Set L.MSSentence)
    (m : ℕ) : L.MSTheory :=
  T.stratifiedGt ρ m ∩ F

/-- Fragment-restricted eventual theory `T_{≫ 0, F} = T_{≫ 0} ∩ F`. -/
def stratifiedFragmentEventual (T : L.MSTheory) (ρ : ℕ → L.MSSentence)
    (F : Set L.MSSentence) : L.MSTheory :=
  T.stratifiedEventual ρ ∩ F

/-- Fragment-restricted uniform theory `T_{N, F} = T_N ∩ (F × ℕ)`. -/
def stratifiedFragmentUniform (T : L.MSTheory) (ρ : ℕ → L.MSSentence)
    (F : Set L.MSSentence) (N : Set ℕ) : Set (L.MSSentence × ℕ) :=
  { p | p.2 ∈ N ∧ p.1 ∈ T.stratifiedFragmentAt ρ F p.2 }

theorem subset_stratifiedAxiomsAt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) (n : ℕ) :
    T ⊆ T.stratifiedAxiomsAt ρ n := by
  cases n <;> exact Set.subset_union_left

theorem models_stratifiedAt_zero_iff {M : MSStruct L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} :
    M.Models (T.stratifiedAt ρ 0) ↔ M.Models T ∧ ∀ n : ℕ, 1 ≤ n → M.Realize (ρ n) := by
  rw [stratifiedAt, models_consequencesNonempty_iff, stratifiedAxiomsAt, M.models_union]
  refine ⟨fun ⟨hT, hρ⟩ ↦ ⟨hT, fun n hn ↦ hρ (ρ n) ⟨n, hn, rfl⟩⟩,
    fun ⟨hT, hρ⟩ ↦ ⟨hT, ?_⟩⟩
  rintro _ ⟨n, hn, rfl⟩
  exact hρ n hn

theorem models_stratifiedAt_succ_iff {M : MSStruct L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} {n : ℕ} :
    M.Models (T.stratifiedAt ρ (n + 1)) ↔
      M.Models T ∧ (∀ i : ℕ, 1 ≤ i → i < n + 1 → M.Realize (ρ i)) ∧
        ¬ M.Realize (ρ (n + 1)) := by
  rw [stratifiedAt, models_consequencesNonempty_iff, stratifiedAxiomsAt, M.models_union,
    M.models_union]
  refine ⟨fun ⟨hT, hpre, hneg⟩ ↦ ⟨hT, fun i hi₁ hi₂ ↦ hpre (ρ i) ⟨i, hi₁, hi₂, rfl⟩,
    hneg (∼(ρ (n + 1))) rfl⟩, fun ⟨hT, hpre, hneg⟩ ↦ ⟨hT, ?_, ?_⟩⟩
  · rintro _ ⟨i, hi₁, hi₂, rfl⟩
    exact hpre i hi₁ hi₂
  · rintro _ rfl
    exact hneg

/-- Every nonempty-sort model of `T` satisfies `T.stratifiedAt ρ n` for a unique `n : ℕ`. -/
theorem existsUnique_stratifiedAt_of_models {M : MSStruct L} {T : L.MSTheory}
    (ρ : ℕ → L.MSSentence) (hM : M.Models T) :
    ∃! n : ℕ, M.Models (T.stratifiedAt ρ n) := by
  classical
  have hex_or : (∀ n : ℕ, 1 ≤ n → M.Realize (ρ n)) ∨
      ∃ n : ℕ, 1 ≤ n ∧ ¬ M.Realize (ρ n) := by
    by_cases h : ∀ n : ℕ, 1 ≤ n → M.Realize (ρ n)
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have huniq : ∀ n₁ n₂ : ℕ, M.Models (T.stratifiedAt ρ n₁) →
      M.Models (T.stratifiedAt ρ n₂) → n₁ = n₂ := by
    have hlt : ∀ n₁ n₂ : ℕ, n₁ < n₂ → M.Models (T.stratifiedAt ρ n₁) →
        M.Models (T.stratifiedAt ρ n₂) → False := by
      intro n₁ n₂ h12 hm1 hm2
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        obtain ⟨_, hpre2, hneg2⟩ := models_stratifiedAt_succ_iff.mp hm2
        cases n₁ with
        | zero =>
          obtain ⟨_, h0⟩ := models_stratifiedAt_zero_iff.mp hm1
          exact hneg2 (h0 (m₂ + 1) (by omega))
        | succ m₁ =>
          obtain ⟨_, _, hneg1⟩ := models_stratifiedAt_succ_iff.mp hm1
          exact hneg1 (hpre2 (m₁ + 1) (by omega) h12)
    intro n₁ n₂ hm1 hm2
    rcases lt_trichotomy n₁ n₂ with h | rfl | h
    · exact False.elim (hlt n₁ n₂ h hm1 hm2)
    · rfl
    · exact False.elim (hlt n₂ n₁ h hm2 hm1)
  rcases hex_or with hall | hex
  · exact ⟨0, models_stratifiedAt_zero_iff.mpr ⟨hM, hall⟩, fun y hy ↦ huniq y 0 hy
      (models_stratifiedAt_zero_iff.mpr ⟨hM, hall⟩)⟩
  · let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    obtain ⟨m, hk⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_mod : M.Models (T.stratifiedAt ρ (m + 1)) := by
      refine models_stratifiedAt_succ_iff.mpr ⟨hM, fun i hi₁ hi₂ ↦ ?_, ?_⟩
      · by_contra hnot
        exact Nat.find_min hex (by omega) ⟨hi₁, hnot⟩
      · intro hreal
        have heq : Nat.find hex = m + 1 := hk
        exact hk_spec.2 (heq ▸ hreal)
    exact ⟨m + 1, hm_mod, fun y hy ↦ huniq y (m + 1) hy hm_mod⟩

/-- `T.stratifiedGt ρ m` is deductively closed. -/
@[simp] theorem stratifiedGt_consequencesNonempty (T : L.MSTheory) (ρ : ℕ → L.MSSentence)
    (m : ℕ) :
    (T.stratifiedGt ρ m).consequencesNonempty = T.stratifiedGt ρ m := by
  refine Subset.antisymm (fun φ hφ ↦ Set.mem_iInter₂.mpr fun n hn ↦ ?_)
    (T.stratifiedGt ρ m).subset_consequencesNonempty
  have hsub : T.stratifiedGt ρ m ⊆ T.stratifiedAt ρ n :=
    fun _ h ↦ Set.mem_iInter₂.mp h n hn
  have hm := consequencesNonempty_mono hsub hφ
  simpa [stratifiedAt] using hm

theorem stratifiedGt_mono (T : L.MSTheory) (ρ : ℕ → L.MSSentence) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) :
    T.stratifiedGt ρ m₁ ⊆ T.stratifiedGt ρ m₂ :=
  fun _ hφ ↦ Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hφ n (lt_of_le_of_lt h hn)

/-- The eventual theory `T.stratifiedEventual ρ` coincides with `⋃ k : ℕ, T.stratifiedGt ρ k`. -/
theorem stratifiedEventual_eq_iUnion_stratifiedGt (T : L.MSTheory) (ρ : ℕ → L.MSSentence) :
    T.stratifiedEventual ρ = ⋃ k : ℕ, T.stratifiedGt ρ k := by
  ext φ
  simp only [stratifiedEventual, stratifiedGt, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m - 1, fun n hn ↦ h n (by omega)⟩
  · rintro ⟨k, h⟩
    exact ⟨k + 1, by omega, fun n hn ↦ h n (by omega)⟩

/-- Characterization of models of the eventual theory: `M` models `T.stratifiedEventual ρ` if and
only if `M` models `T.stratifiedGt ρ 0 ∪ T.stratifiedAt ρ 0`. -/
theorem models_stratifiedEventual_iff {M : MSStruct L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} :
    M.Models (T.stratifiedEventual ρ) ↔
      M.Models (T.stratifiedGt ρ 0 ∪ T.stratifiedAt ρ 0) := by
  rw [stratifiedEventual_eq_iUnion_stratifiedGt, M.models_union]
  constructor
  · intro h
    have hgt0 : M.Models (T.stratifiedGt ρ 0) :=
      fun φ hφ ↦ h φ (Set.mem_iUnion.mpr ⟨0, hφ⟩)
    have hT : M.Models T := by
      intro φ hφ
      refine hgt0 φ (Set.mem_iInter₂.mpr fun n _ ↦ ?_)
      exact (T.stratifiedAxiomsAt ρ n).subset_consequencesNonempty
        (T.subset_stratifiedAxiomsAt ρ n hφ)
    refine ⟨hgt0, models_stratifiedAt_zero_iff.mpr ⟨hT, fun l hl ↦ ?_⟩⟩
    refine h (ρ l) (Set.mem_iUnion.mpr ⟨l, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩)
    cases n with
    | zero => omega
    | succ m =>
      rw [stratifiedAt, mem_consequencesNonempty, modelsNonempty_iff_forall_msStruct]
      intro N hN
      have hN' : N.Models (T.stratifiedAt ρ (m + 1)) :=
        models_consequencesNonempty_iff.mpr hN
      exact (models_stratifiedAt_succ_iff.mp hN').2.1 l hl hn
  · rintro ⟨hgt0, h0⟩ φ hφ
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hφ
    obtain ⟨_, hallρ⟩ := models_stratifiedAt_zero_iff.mp h0
    let negList : List L.MSSentence := (List.range k).map fun j ↦ ∼(ρ (j + 1))
    let χ : L.MSSentence := φ ⊔ MSBoundedFormula.listSup negList
    have hχ_gt0 : χ ∈ T.stratifiedGt ρ 0 := by
      refine Set.mem_iInter₂.mpr fun n hn ↦ ?_
      cases n with
      | zero => omega
      | succ m =>
        rw [stratifiedAt, mem_consequencesNonempty, modelsNonempty_iff_forall_msStruct]
        intro N hN
        have hN' : N.Models (T.stratifiedAt ρ (m + 1)) :=
          models_consequencesNonempty_iff.mpr hN
        by_cases hmk : k < m + 1
        · have hNφ : N.Realize φ :=
            (modelsNonempty_iff_forall_msStruct.mp (Set.mem_iInter₂.mp hk (m + 1) hmk)) N hN
          exact (N.realize_sup _ _).mpr (Or.inl hNφ)
        · have hlt : m < k := by omega
          have hmem : ∼(ρ (m + 1)) ∈ negList :=
            List.mem_map.mpr ⟨m, List.mem_range.mpr hlt, rfl⟩
          have hNneg : N.Realize (∼(ρ (m + 1))) := (models_stratifiedAt_succ_iff.mp hN').2.2
          exact (N.realize_sup _ _).mpr
            (Or.inr ((N.realize_listSup _).mpr ⟨∼(ρ (m + 1)), hmem, hNneg⟩))
    rcases (M.realize_sup _ _).mp (hgt0 χ hχ_gt0) with hMφ | hMneg
    · exact hMφ
    · obtain ⟨ψ, hψmem, hMψ⟩ := (M.realize_listSup _).mp hMneg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψmem
      exact False.elim (hMψ (hallρ (j + 1) (by omega)))

/-- Unconditional decomposition of deductive closure into fiber zero and positive tail:
`T.consequencesNonempty = T.stratifiedAt ρ 0 ∩ T.stratifiedGt ρ 0`. -/
theorem consequencesNonempty_eq_stratifiedAt_zero_inter_gt_zero (T : L.MSTheory)
    (ρ : ℕ → L.MSSentence) :
    T.consequencesNonempty = T.stratifiedAt ρ 0 ∩ T.stratifiedGt ρ 0 := by
  refine Subset.antisymm (fun φ hφ ↦ ⟨?_, Set.mem_iInter₂.mpr fun n _ ↦ ?_⟩) fun φ ⟨h0, hgt⟩ ↦ ?_
  · exact consequencesNonempty_mono (T.subset_stratifiedAxiomsAt ρ 0) hφ
  · exact consequencesNonempty_mono (T.subset_stratifiedAxiomsAt ρ n) hφ
  · rw [mem_consequencesNonempty, modelsNonempty_iff_forall_msStruct]
    intro M hMT
    obtain ⟨n, hn, _⟩ := existsUnique_stratifiedAt_of_models ρ hMT
    cases n with
    | zero =>
      exact (modelsNonempty_iff_forall_msStruct.mp h0) M
        (models_consequencesNonempty_iff.mp hn)
    | succ m =>
      have hmem : φ ∈ T.stratifiedAt ρ (m + 1) := Set.mem_iInter₂.mp hgt (m + 1) (by omega)
      exact (modelsNonempty_iff_forall_msStruct.mp hmem) M
        (models_consequencesNonempty_iff.mp hn)

/-- Fragment-restricted decomposition `T_F = T_{0, F} ∩ T_{>0, F}`. -/
theorem fragmentConsequences_eq_stratifiedFragmentAt_zero_inter_gt_zero (T : L.MSTheory)
    (ρ : ℕ → L.MSSentence) (F : Set L.MSSentence) :
    T.fragmentConsequences F =
      T.stratifiedFragmentAt ρ F 0 ∩ T.stratifiedFragmentGt ρ F 0 := by
  ext φ
  simp only [fragmentConsequences_def, stratifiedFragmentAt, stratifiedFragmentGt,
    Set.mem_inter_iff]
  rw [consequencesNonempty_eq_stratifiedAt_zero_inter_gt_zero T ρ, Set.mem_inter_iff]
  tauto

/-- Commutation of `fragmentConsequences` with adjoining an axiom set `S` whose negations are
logically equivalent to sentences in a fragment `F`:
`(T_F ∪ S)_F = (T ∪ S)_F`. -/
theorem fragmentConsequences_union_of_equiv_neg {F : MSFragment L} {T S : L.MSTheory}
    (hS : ∀ σ ∈ S, ∃ τ ∈ F, (∅ : L.MSTheory).ModelsNonempty (∼σ ⇔ τ)) :
    (T.fragmentConsequences F ∪ S).fragmentConsequences F =
      (T ∪ S).fragmentConsequences F := by
  refine Subset.antisymm ?_ ?_
  · intro φ ⟨hm, hφF⟩
    refine ⟨?_, hφF⟩
    rw [mem_consequencesNonempty, modelsNonempty_iff_forall_msStruct] at hm ⊢
    intro M hMU
    obtain ⟨hMT, hMS⟩ := (M.models_union _ _).mp hMU
    refine hm M ((M.models_union _ _).mpr ⟨fun ψ hψ ↦ ?_, hMS⟩)
    exact (modelsNonempty_iff_forall_msStruct.mp hψ.1) M hMT
  · intro φ ⟨hm, hφF⟩
    refine ⟨?_, hφF⟩
    classical
    obtain ⟨U, hUsub, hUmod⟩ := (modelsNonempty_iff_exists_finset.mp hm)
    let B : Finset L.MSSentence := U.filter (· ∈ S)
    let fNeg : L.MSSentence → L.MSSentence := fun σ ↦
      if h : σ ∈ S then Classical.choose (hS σ h) else ⊤
    have hfF : ∀ σ ∈ B, fNeg σ ∈ F := by
      intro σ hσ
      have hσS : σ ∈ S := (Finset.mem_filter.mp hσ).2
      dsimp only [fNeg]
      simp only [hσS, ↓reduceDIte]
      exact (Classical.choose_spec (hS σ hσS)).1
    have hfEq : ∀ σ ∈ B, ∀ M : MSStruct L, ¬ M.Realize σ ↔ M.Realize (fNeg σ) := by
      intro σ hσ M
      have hσS : σ ∈ S := (Finset.mem_filter.mp hσ).2
      dsimp only [fNeg]
      simp only [hσS, ↓reduceDIte]
      have hvalid := (modelsNonempty_iff_forall_msStruct.mp
        (Classical.choose_spec (hS σ hσS)).2) M (fun _ h ↦ False.elim h)
      simpa [MSStruct.realize_iff] using hvalid
    let ψ : L.MSSentence := MSBoundedFormula.listSup (B.toList.map fNeg) ⊔ φ
    have hψF : ψ ∈ F := F.sup_mem (F.listSup_mem fun χ hχ ↦ by
      obtain ⟨σ, hσl, rfl⟩ := List.mem_map.mp hχ
      exact hfF σ (Finset.mem_toList.mp hσl)) hφF
    have hTψ : T.ModelsNonempty ψ := by
      rw [modelsNonempty_iff_forall_msStruct]
      intro M hMT
      by_cases hMB : ∀ σ ∈ B, M.Realize σ
      · have hMU : M.Models (U : Set L.MSSentence) := by
          intro χ hχ
          rcases hUsub hχ with hχT | hχS
          · exact hMT χ hχT
          · exact hMB χ (Finset.mem_filter.mpr ⟨hχ, hχS⟩)
        exact (M.realize_sup _ _).mpr
          (Or.inr ((modelsNonempty_iff_forall_msStruct.mp hUmod) M hMU))
      · push Not at hMB
        obtain ⟨σ, hσB, hnotσ⟩ := hMB
        have hMf : M.Realize (fNeg σ) := (hfEq σ hσB M).mp hnotσ
        have hmem : fNeg σ ∈ B.toList.map fNeg :=
          List.mem_map.mpr ⟨σ, Finset.mem_toList.mpr hσB, rfl⟩
        exact (M.realize_sup _ _).mpr
          (Or.inl ((M.realize_listSup _).mpr ⟨fNeg σ, hmem, hMf⟩))
    rw [mem_consequencesNonempty, modelsNonempty_iff_forall_msStruct]
    intro M hMU'
    obtain ⟨hMTF, hMS⟩ := (M.models_union _ _).mp hMU'
    rcases (M.realize_sup _ _).mp (hMTF ψ ⟨hTψ, hψF⟩) with hlist | hMφ
    · obtain ⟨χ, hχl, hMχ⟩ := (M.realize_listSup _).mp hlist
      obtain ⟨σ, hσl, rfl⟩ := List.mem_map.mp hχl
      have hσB : σ ∈ B := Finset.mem_toList.mp hσl
      have hnotσ : ¬ M.Realize σ := (hfEq σ hσB M).mpr hMχ
      exact False.elim (hnotσ (hMS σ (Finset.mem_filter.mp hσB).2))
    · exact hMφ

/-- Specialization of `fragmentConsequences_union_of_equiv_neg` when `∼σ ∈ F` for every `σ ∈ S`. -/
theorem fragmentConsequences_union_of_neg_mem {F : MSFragment L} {T S : L.MSTheory}
    (hS : ∀ σ ∈ S, ∼σ ∈ F) :
    (T.fragmentConsequences F ∪ S).fragmentConsequences F =
      (T ∪ S).fragmentConsequences F :=
  fragmentConsequences_union_of_equiv_neg fun σ hσ ↦
    ⟨∼σ, hS σ hσ, modelsNonempty_iff_forall_msStruct.mpr fun _ _ ↦ by simp⟩

/-- If `∼(ρ n) ∈ F` for all `n ≥ 1`, then `(T_F)_{0, F} = T_{0, F}`. -/
theorem stratifiedFragmentAt_zero_fragmentConsequences {F : MSFragment L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} (hneg : ∀ n : ℕ, 1 ≤ n → ∼(ρ n) ∈ F) :
    (T.fragmentConsequences F).stratifiedFragmentAt ρ F 0 =
      T.stratifiedFragmentAt ρ F 0 := by
  refine fragmentConsequences_union_of_neg_mem ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hneg n hn

/-- If `ρ n ∈ F` and `∼(ρ n) ∈ F` for all `n ≥ 1`, then `(T_F)_{n, F} = T_{n, F}` for all
`n : ℕ`. -/
theorem stratifiedFragmentAt_fragmentConsequences {F : MSFragment L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} (hρ : ∀ n : ℕ, 1 ≤ n → ρ n ∈ F ∧ ∼(ρ n) ∈ F) (n : ℕ) :
    (T.fragmentConsequences F).stratifiedFragmentAt ρ F n =
      T.stratifiedFragmentAt ρ F n := by
  cases n with
  | zero => exact stratifiedFragmentAt_zero_fragmentConsequences (fun k hk ↦ (hρ k hk).2)
  | succ m =>
    refine fragmentConsequences_union_of_equiv_neg ?_
    rintro σ (⟨i, hi₁, _, rfl⟩ | rfl)
    · exact ⟨∼(ρ i), (hρ i hi₁).2, modelsNonempty_iff_forall_msStruct.mpr fun _ _ ↦ by simp⟩
    · refine ⟨ρ (m + 1), (hρ (m + 1) (by omega)).1,
        modelsNonempty_iff_forall_msStruct.mpr fun M _ ↦ ?_⟩
      simp only [MSStruct.realize_iff]
      exact Classical.not_not

/-- If `ρ n ∈ F` and `∼(ρ n) ∈ F` for all `n ≥ 1`, then `(T_F)_{>m, F} = T_{>m, F}` for all
`m : ℕ`. -/
theorem stratifiedFragmentGt_fragmentConsequences {F : MSFragment L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} (hρ : ∀ n : ℕ, 1 ≤ n → ρ n ∈ F ∧ ∼(ρ n) ∈ F) (m : ℕ) :
    (T.fragmentConsequences F).stratifiedFragmentGt ρ F m =
      T.stratifiedFragmentGt ρ F m := by
  ext φ
  simp only [stratifiedFragmentGt, stratifiedGt, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨h, hφF⟩
    refine ⟨fun n hn ↦ ?_, hφF⟩
    have hmem : φ ∈ (T.fragmentConsequences F).stratifiedFragmentAt ρ F n := ⟨h n hn, hφF⟩
    rw [stratifiedFragmentAt_fragmentConsequences hρ n] at hmem
    exact hmem.1
  · rintro ⟨h, hφF⟩
    refine ⟨fun n hn ↦ ?_, hφF⟩
    have hmem : φ ∈ T.stratifiedFragmentAt ρ F n := ⟨h n hn, hφF⟩
    rw [← stratifiedFragmentAt_fragmentConsequences hρ n] at hmem
    exact hmem.1

/-- If `ρ n ∈ F` and `∼(ρ n) ∈ F` for all `n ≥ 1`, then `(T_F)_{≫ 0, F} = T_{≫ 0, F}`. -/
theorem stratifiedFragmentEventual_fragmentConsequences {F : MSFragment L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} (hρ : ∀ n : ℕ, 1 ≤ n → ρ n ∈ F ∧ ∼(ρ n) ∈ F) :
    (T.fragmentConsequences F).stratifiedFragmentEventual ρ F =
      T.stratifiedFragmentEventual ρ F := by
  ext φ
  simp only [stratifiedFragmentEventual, stratifiedEventual_eq_iUnion_stratifiedGt,
    Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hφF⟩
    have hmem : φ ∈ (T.fragmentConsequences F).stratifiedFragmentGt ρ F k := ⟨hk, hφF⟩
    rw [stratifiedFragmentGt_fragmentConsequences hρ k] at hmem
    exact ⟨⟨k, hmem.1⟩, hφF⟩
  · rintro ⟨⟨k, hk⟩, hφF⟩
    have hmem : φ ∈ T.stratifiedFragmentGt ρ F k := ⟨hk, hφF⟩
    rw [← stratifiedFragmentGt_fragmentConsequences hρ k] at hmem
    exact ⟨⟨k, hmem.1⟩, hφF⟩

/-- If `ρ n ∈ F` and `∼(ρ n) ∈ F` for all `n ≥ 1`, then `(T_F)_{N, F} = T_{N, F}` for every
`N ⊆ ℕ`. -/
theorem stratifiedFragmentUniform_fragmentConsequences {F : MSFragment L} {T : L.MSTheory}
    {ρ : ℕ → L.MSSentence} (hρ : ∀ n : ℕ, 1 ≤ n → ρ n ∈ F ∧ ∼(ρ n) ∈ F) (N : Set ℕ) :
    (T.fragmentConsequences F).stratifiedFragmentUniform ρ F N =
      T.stratifiedFragmentUniform ρ F N := by
  ext ⟨φ, n⟩
  change (n ∈ N ∧ φ ∈ (T.fragmentConsequences F).stratifiedFragmentAt ρ F n) ↔
    (n ∈ N ∧ φ ∈ T.stratifiedFragmentAt ρ F n)
  rw [stratifiedFragmentAt_fragmentConsequences hρ n]

/-- Deductive closure commutes with unions of monotone `ℕ`-indexed chains of theories. -/
theorem iUnion_consequencesNonempty_of_monotone {U : ℕ → L.MSTheory}
    (hmono : Monotone U) :
    MSTheory.consequencesNonempty (⋃ m : ℕ, U m) =
      ⋃ m : ℕ, (U m).consequencesNonempty := by
  refine Subset.antisymm (fun φ hφ ↦ ?_)
    (Set.iUnion_subset fun m ↦ consequencesNonempty_mono (Set.subset_iUnion U m))
  classical
  obtain ⟨F₀, hF₀sub, hF₀mod⟩ := modelsNonempty_iff_exists_finset.mp hφ
  let idx : L.MSSentence → ℕ := fun χ ↦
    if h : χ ∈ ⋃ m : ℕ, U m then Classical.choose (Set.mem_iUnion.mp h) else 0
  let m₀ : ℕ := F₀.sup idx
  have hsub : (F₀ : Set L.MSSentence) ⊆ U m₀ := by
    intro χ hχ
    have hχU : χ ∈ ⋃ m : ℕ, U m := hF₀sub hχ
    have hspec : χ ∈ U (idx χ) := by
      dsimp only [idx]
      simp only [hχU, ↓reduceDIte]
      exact Classical.choose_spec (Set.mem_iUnion.mp hχU)
    exact hmono (Finset.le_sup hχ) hspec
  exact Set.mem_iUnion.mpr ⟨m₀, consequencesNonempty_mono hsub hF₀mod⟩

end MSTheory

end Stratification

/-! ### 3. Limit Arches and Stratification Commutation -/

section LimitArches

universe u₁ v₁ w₁ u₂ v₂ w₂
variable {S₁ : Type w₁} {S₂ : Type w₂}
  {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}

/-- Fiber-zero context `C_0 = (C.fragment, C.theory.stratifiedAt ρ 0)`. -/
def MSFragTheory.stratifiedZero (C : MSFragTheory L₁) (ρ : ℕ → L₁.MSSentence) : MSFragTheory L₁ :=
  ⟨C.fragment, C.theory.stratifiedAt ρ 0⟩

namespace MSArch

variable {C₁ C₁' : MSFragTheory L₁} {C₂ C₂' : MSFragTheory L₂}
  {B : MSBridge C₁ C₂} {B_hat : MSBridge C₁' C₂'} {ι : L₁.MSSentence → L₂.MSSentence}

/-- Lifted `L₂`-theory `T₂(R) = C₂.theory ∪ ι '' (R.fragmentConsequences C₁'.fragment)` associated
to an arch and an `L₁`-theory `R`. -/
def liftedTheory (_ : MSArch B B_hat ι) (R : L₁.MSTheory) : L₂.MSTheory :=
  C₂.theory ∪ ι '' (R.fragmentConsequences C₁'.fragment)

theorem models_liftedTheory_iff (hA : MSArch B B_hat ι) {R : L₁.MSTheory} {M : MSStruct L₂} :
    M.Models (hA.liftedTheory R) ↔
      ∃ hM : M.Models C₂.theory,
        (B_hat.onModel M (hA.isFragmentExtension.2.2 ▸ hM)).Models
          (R.fragmentConsequences C₁'.fragment) := by
  rcases hA.isFragmentExtension with ⟨_, _, hT₂⟩
  rw [liftedTheory, M.models_union]
  constructor
  · rintro ⟨hM, hι⟩
    refine ⟨hM, fun φ ⟨hm, hf⟩ ↦ ?_⟩
    exact (hA.isInterpretation_hat.2 hf M (hT₂ ▸ hM)).mpr
      (hι (ι φ) ⟨φ, ⟨hm, hf⟩, rfl⟩)
  · rintro ⟨hM, hBM⟩
    refine ⟨hM, ?_⟩
    rintro _ ⟨φ, ⟨hm, hf⟩, rfl⟩
    exact (hA.isInterpretation_hat.2 hf M (hT₂ ▸ hM)).mp (hBM φ ⟨hm, hf⟩)

/-- Fiber-zero bridge `B_0` induced by an arch along a sequence `ρ` in `C₁.fragment`. -/
def stratifiedZeroBridge (hA : MSArch B B_hat ι) (ρ : ℕ → L₁.MSSentence)
    (hρ : ∀ n : ℕ, 1 ≤ n → ρ n ∈ C₁.fragment) :
    MSBridge (C₁.stratifiedZero ρ) (C₂.stratifiedZero (ι ∘ ρ)) :=
  B.theoryExtend
    ((C₁.theory.subset_stratifiedAxiomsAt ρ 0).trans
      (C₁.theory.stratifiedAxiomsAt ρ 0).subset_consequencesNonempty)
    ((C₂.theory.subset_stratifiedAxiomsAt (ι ∘ ρ) 0).trans
      (C₂.theory.stratifiedAxiomsAt (ι ∘ ρ) 0).subset_consequencesNonempty)
    fun M hM0 ↦ by
      obtain ⟨hMT₂, hall⟩ := MSTheory.models_stratifiedAt_zero_iff.mp hM0
      refine MSTheory.models_stratifiedAt_zero_iff.mpr
        ⟨B.onModel_models M hMT₂, fun n hn ↦ ?_⟩
      exact (hA.isInterpretation_base.2 (hρ n hn) M hMT₂).mpr (hall n hn)

/-- `(T₂(T₁))^⊢ = T₂^⊢` for any arch. -/
theorem liftedTheory_base_consequencesNonempty (hA : MSArch B B_hat ι) :
    (hA.liftedTheory C₁.theory).consequencesNonempty = C₂.theory.consequencesNonempty := by
  ext ψ
  simp only [MSTheory.mem_consequencesNonempty, MSTheory.modelsNonempty_iff_forall_msStruct]
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ h M (hM.mono Set.subset_union_left)⟩
  rcases hA.isFragmentExtension with ⟨_, hT₁, hT₂⟩
  refine h M ((hA.models_liftedTheory_iff).mpr ⟨hM, fun φ ⟨hm, _⟩ ↦ ?_⟩)
  have hM' : M.Models C₂'.theory := hT₂ ▸ hM
  have hBM' : (B_hat.onModel M hM').Models C₁.theory := hT₁.symm ▸ B_hat.onModel_models M hM'
  exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp hm) _ hBM'

/-- `T_{2, n} = (T₂(T_{1, n}))^⊢` for all `n : ℕ` when `ρ k, ∼(ρ k) ∈ C₁.fragment` for all
`k ≥ 1`. -/
theorem stratifiedAt_eq_liftedTheory (hA : MSArch B B_hat ι) (ρ : ℕ → L₁.MSSentence)
    (hρ : ∀ k : ℕ, 1 ≤ k → ρ k ∈ C₁.fragment ∧ ∼(ρ k) ∈ C₁.fragment) (n : ℕ) :
    C₂.theory.stratifiedAt (ι ∘ ρ) n =
      (hA.liftedTheory (C₁.theory.stratifiedAt ρ n)).consequencesNonempty := by
  rcases hA.isFragmentExtension with ⟨⟨h₁, _, _⟩, hT₁, hT₂⟩
  ext ψ
  change ψ ∈ (C₂.theory.stratifiedAxiomsAt (ι ∘ ρ) n).consequencesNonempty ↔
    ψ ∈ (hA.liftedTheory (C₁.theory.stratifiedAt ρ n)).consequencesNonempty
  simp only [MSTheory.mem_consequencesNonempty, MSTheory.modelsNonempty_iff_forall_msStruct]
  have hiff : ∀ M : MSStruct L₂,
      M.Models (C₂.theory.stratifiedAxiomsAt (ι ∘ ρ) n) ↔
        M.Models (hA.liftedTheory (C₁.theory.stratifiedAt ρ n)) := by
    intro M
    rw [← MSTheory.models_consequencesNonempty_iff, hA.models_liftedTheory_iff]
    change M.Models (C₂.theory.stratifiedAt (ι ∘ ρ) n) ↔ _
    cases n with
    | zero =>
      rw [MSTheory.models_stratifiedAt_zero_iff]
      refine ⟨fun ⟨hM, hall⟩ ↦ ⟨hM, fun φ ⟨hm, _⟩ ↦ ?_⟩,
        fun ⟨hM, hBM⟩ ↦ ⟨hM, fun k hk ↦ ?_⟩⟩
      · have hM' : M.Models C₂'.theory := hT₂ ▸ hM
        have hBM0 : (B_hat.onModel M hM').Models (C₁.theory.stratifiedAt ρ 0) :=
          MSTheory.models_stratifiedAt_zero_iff.mpr
            ⟨hT₁.symm ▸ B_hat.onModel_models M hM', fun k hk ↦
              (hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ k hk).1) M hM').mpr
                (hall k hk)⟩
        exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp hm) _ hBM0
      · have hk_at : ρ k ∈ C₁.theory.stratifiedAt ρ 0 :=
          (C₁.theory.stratifiedAxiomsAt ρ 0).subset_consequencesNonempty (Or.inr ⟨k, hk, rfl⟩)
        have hk_mem : ρ k ∈ (C₁.theory.stratifiedAt ρ 0).fragmentConsequences C₁'.fragment :=
          ⟨(C₁.theory.stratifiedAt ρ 0).subset_consequencesNonempty hk_at,
            MSFragTheory.fragment_le h₁ (hρ k hk).1⟩
        exact (hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ k hk).1) M
          (hT₂ ▸ hM)).mp (hBM (ρ k) hk_mem)
    | succ m =>
      rw [MSTheory.models_stratifiedAt_succ_iff]
      refine ⟨fun ⟨hM, hpre, hneg⟩ ↦ ⟨hM, fun φ ⟨hm, _⟩ ↦ ?_⟩,
        fun ⟨hM, hBM⟩ ↦ ⟨hM, fun i hi₁ hi₂ ↦ ?_, ?_⟩⟩
      · have hM' : M.Models C₂'.theory := hT₂ ▸ hM
        have hBM_m : (B_hat.onModel M hM').Models (C₁.theory.stratifiedAt ρ (m + 1)) := by
          refine MSTheory.models_stratifiedAt_succ_iff.mpr
            ⟨hT₁.symm ▸ B_hat.onModel_models M hM', fun i hi₁ hi₂ ↦
              (hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ i hi₁).1) M hM').mpr
                (hpre i hi₁ hi₂), fun hreal ↦ hneg ?_⟩
          exact (hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ (m + 1) (by omega)).1)
            M hM').mp hreal
        exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp hm) _ hBM_m
      · have hi_at : ρ i ∈ C₁.theory.stratifiedAt ρ (m + 1) :=
          (C₁.theory.stratifiedAxiomsAt ρ (m + 1)).subset_consequencesNonempty
            (Or.inr (Or.inl ⟨i, hi₁, hi₂, rfl⟩))
        have hi_mem :
            ρ i ∈ (C₁.theory.stratifiedAt ρ (m + 1)).fragmentConsequences C₁'.fragment :=
          ⟨(C₁.theory.stratifiedAt ρ (m + 1)).subset_consequencesNonempty hi_at,
            MSFragTheory.fragment_le h₁ (hρ i hi₁).1⟩
        exact (hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ i hi₁).1) M
          (hT₂ ▸ hM)).mp (hBM (ρ i) hi_mem)
      · have hneg_at : ∼(ρ (m + 1)) ∈ C₁.theory.stratifiedAt ρ (m + 1) :=
          (C₁.theory.stratifiedAxiomsAt ρ (m + 1)).subset_consequencesNonempty
            (Or.inr (Or.inr rfl))
        have hneg_mem : ∼(ρ (m + 1)) ∈
            (C₁.theory.stratifiedAt ρ (m + 1)).fragmentConsequences C₁'.fragment :=
          ⟨(C₁.theory.stratifiedAt ρ (m + 1)).subset_consequencesNonempty hneg_at,
            MSFragTheory.fragment_le h₁ (hρ (m + 1) (by omega)).2⟩
        have hBM_neg : (B_hat.onModel M (hT₂ ▸ hM)).Realize (∼(ρ (m + 1))) :=
          hBM (∼(ρ (m + 1))) hneg_mem
        intro hMreal
        exact hBM_neg ((hA.isInterpretation_hat.2
          (MSFragTheory.fragment_le h₁ (hρ (m + 1) (by omega)).1) M (hT₂ ▸ hM)).mpr hMreal)
  exact ⟨fun h M hM ↦ h M ((hiff M).mpr hM), fun h M hM ↦ h M ((hiff M).mp hM)⟩

/-- Limit-arch tail-intersection theorem: if `B` satisfies `(sur)` and `B_0` satisfies `(mon)`,
then `(T_{2, >m})_{F₂} = (T₂(T_{1, >m}))_{F₂}` for every `m : ℕ`. -/
theorem stratifiedFragmentGt_eq_liftedTheory (hA : MSArch B B_hat ι) (ρ : ℕ → L₁.MSSentence)
    (hρ : ∀ k : ℕ, 1 ≤ k → ρ k ∈ C₁.fragment ∧ ∼(ρ k) ∈ C₁.fragment)
    (hsur : B.IsSurjective)
    (hmon₀ : (hA.stratifiedZeroBridge ρ fun k hk ↦ (hρ k hk).1).IsMonotone) (m : ℕ) :
    (C₂.theory.stratifiedGt (ι ∘ ρ) m).fragmentConsequences C₂.fragment =
      (hA.liftedTheory (C₁.theory.stratifiedGt ρ m)).fragmentConsequences C₂.fragment := by
  rcases hA.isFragmentExtension with ⟨⟨h₁, _, hsig⟩, _, hT₂⟩
  refine Subset.antisymm ?_ ?_
  · intro ψ ⟨hmψ, hψF⟩
    have hψ_gt : ψ ∈ C₂.theory.stratifiedGt (ι ∘ ρ) m := by
      rwa [C₂.theory.stratifiedGt_consequencesNonempty (ι ∘ ρ) m] at hmψ
    refine ⟨MSTheory.modelsNonempty_iff_forall_msStruct.mpr fun M hML ↦ ?_, hψF⟩
    obtain ⟨hMT₂, hBM_gt⟩ := hA.models_liftedTheory_iff.mp hML
    have hBM_eq : B_hat.onModel M (hT₂ ▸ hMT₂) = B.onModel M hMT₂ := hsig M (hT₂ ▸ hMT₂)
    have hM_pre : ∀ i : ℕ, 1 ≤ i → i ≤ m → M.Realize (ι (ρ i)) := by
      intro i hi₁ him
      have hρ_gt : ρ i ∈ (C₁.theory.stratifiedGt ρ m).fragmentConsequences C₁'.fragment := by
        rw [MSTheory.fragmentConsequences_def,
          C₁.theory.stratifiedGt_consequencesNonempty ρ m]
        refine ⟨Set.mem_iInter₂.mpr fun n hn ↦ ?_, MSFragTheory.fragment_le h₁ (hρ i hi₁).1⟩
        cases n with
        | zero => omega
        | succ r =>
          exact (C₁.theory.stratifiedAxiomsAt ρ (r + 1)).subset_consequencesNonempty
            (Or.inr (Or.inl ⟨i, hi₁, by omega, rfl⟩))
      exact (hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ i hi₁).1) M
        (hT₂ ▸ hMT₂)).mp (hBM_gt (ρ i) hρ_gt)
    obtain ⟨nM, hnM, _⟩ := MSTheory.existsUnique_stratifiedAt_of_models (ι ∘ ρ) hMT₂
    cases nM with
    | succ r =>
      have hmr : m < r + 1 := by
        by_contra hle
        have h1 : 1 ≤ r + 1 := by omega
        have h2 : r + 1 ≤ m := by omega
        exact (MSTheory.models_stratifiedAt_succ_iff.mp hnM).2.2 (hM_pre (r + 1) h1 h2)
      exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp
        (Set.mem_iInter₂.mp hψ_gt (r + 1) hmr)) M
        (MSTheory.models_consequencesNonempty_iff.mp hnM)
    | zero =>
      obtain ⟨N, hN_gt_mod, hN_sub⟩ := MSTheory.exists_msStruct_fragmentTheory_subset hBM_gt
      have hNT₁ : N.Models C₁.theory := by
        intro φ hφ
        refine hN_gt_mod φ (Set.mem_iInter₂.mpr fun n _ ↦ ?_)
        exact (C₁.theory.stratifiedAxiomsAt ρ n).subset_consequencesNonempty
          (C₁.theory.subset_stratifiedAxiomsAt ρ n hφ)
      have hN0 : N.Models (C₁.theory.stratifiedAt ρ 0) := by
        refine MSTheory.models_stratifiedAt_zero_iff.mpr ⟨hNT₁, fun k hk ↦ ?_⟩
        by_contra hnotN
        have hnegF : ∼(ρ k) ∈ C₁'.fragment := MSFragTheory.fragment_le h₁ (hρ k hk).2
        have hBM_neg : (B_hat.onModel M (hT₂ ▸ hMT₂)).Realize (∼(ρ k)) :=
          (hN_sub ⟨hnotN, hnegF⟩).1
        have hM_ρk : M.Realize (ι (ρ k)) :=
          (MSTheory.models_stratifiedAt_zero_iff.mp hnM).2 k hk
        exact hBM_neg ((hA.isInterpretation_hat.2 (MSFragTheory.fragment_le h₁ (hρ k hk).1) M
          (hT₂ ▸ hMT₂)).mpr hM_ρk)
      have hN_allGt : ∀ k : ℕ, m ≤ k → N.Models (C₁.theory.stratifiedGt ρ k) := by
        intro k hmk χ hχ
        let negTail : List L₁.MSSentence := (List.range k).map fun j ↦ ∼(ρ (j + 1))
        let χ' : L₁.MSSentence := χ ⊔ MSBoundedFormula.listSup negTail
        have hχ'_gt : χ' ∈ C₁.theory.stratifiedGt ρ m := by
          refine Set.mem_iInter₂.mpr fun n hn ↦ ?_
          cases n with
          | zero => omega
          | succ r =>
            rw [MSTheory.stratifiedAt, MSTheory.mem_consequencesNonempty,
              MSTheory.modelsNonempty_iff_forall_msStruct]
            intro H hHax
            have hH : H.Models (C₁.theory.stratifiedAt ρ (r + 1)) :=
              MSTheory.models_consequencesNonempty_iff.mpr hHax
            by_cases hrk : k < r + 1
            · have hHχ : H.Realize χ :=
                (MSTheory.modelsNonempty_iff_forall_msStruct.mp
                  (Set.mem_iInter₂.mp hχ (r + 1) hrk)) H hHax
              exact (H.realize_sup _ _).mpr (Or.inl hHχ)
            · have hlt : r < k := by omega
              have hmem : ∼(ρ (r + 1)) ∈ negTail :=
                List.mem_map.mpr ⟨r, List.mem_range.mpr hlt, rfl⟩
              have hHneg : H.Realize (∼(ρ (r + 1))) :=
                (MSTheory.models_stratifiedAt_succ_iff.mp hH).2.2
              exact (H.realize_sup _ _).mpr
                (Or.inr ((H.realize_listSup _).mpr ⟨∼(ρ (r + 1)), hmem, hHneg⟩))
        rcases (N.realize_sup _ _).mp (hN_gt_mod χ' hχ'_gt) with hNχ | hNneg
        · exact hNχ
        · obtain ⟨θ, hθl, hNθ⟩ := (N.realize_listSup _).mp hNneg
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hθl
          exact False.elim (hNθ ((MSTheory.models_stratifiedAt_zero_iff.mp hN0).2
            (j + 1) (by omega)))
      let axρ0 : L₂.MSTheory := { θ | ∃ k : ℕ, 1 ≤ k ∧ θ = ι (ρ k) }
      let negN : L₂.MSTheory := { θ | ∃ φ ∈ C₁.fragment, ¬ N.Realize φ ∧ θ = ∼(ι φ) }
      let Γ : L₂.MSTheory :=
        (C₂.theory ∪ axρ0) ∪ C₂.theory.stratifiedGt (ι ∘ ρ) m ∪ negN
      have hΓsat : Γ.IsSatisfiableNonempty := by
        rw [MSTheory.isSatisfiableNonempty_iff_isFinitelySatisfiableNonempty]
        intro U hU
        classical
        let U_ax : Finset L₂.MSSentence := U.filter (· ∈ axρ0)
        let idxρ : L₂.MSSentence → ℕ := fun θ ↦
          if h : θ ∈ axρ0 then Classical.choose h else 0
        let k_max : ℕ := max m (U_ax.sup idxρ)
        let U_neg : Finset L₁.MSSentence :=
          (U.filter (· ∈ negN)).biUnion fun θ ↦
            if h : θ ∈ negN then {Classical.choose h} else ∅
        have hU_neg_spec : ∀ φ ∈ U_neg, φ ∈ C₁.fragment ∧ ¬ N.Realize φ := by
          intro φ hφ
          rcases Finset.mem_biUnion.mp hφ with ⟨θ, hθf, hθc⟩
          have hθneg : θ ∈ negN := (Finset.mem_filter.mp hθf).2
          simp only [hθneg, ↓reduceDIte, Finset.mem_singleton] at hθc
          subst hθc
          exact ⟨(Classical.choose_spec hθneg).1, (Classical.choose_spec hθneg).2.1⟩
        let φ_star : L₁.MSSentence := MSBoundedFormula.listSup U_neg.toList
        have hnotN_star : ¬ N.Realize φ_star := by
          rw [MSStruct.realize_listSup]
          rintro ⟨φ, hφl, hNφ⟩
          exact (hU_neg_spec φ (Finset.mem_toList.mp hφl)).2 hNφ
        have hnot_gt : φ_star ∉ C₁.theory.stratifiedGt ρ k_max :=
          fun hmem ↦ hnotN_star (hN_allGt k_max (le_max_left m _) φ_star hmem)
        simp only [MSTheory.stratifiedGt, Set.mem_iInter] at hnot_gt
        push Not at hnot_gt
        obtain ⟨n_star, hn_star, hnot_at⟩ := hnot_gt
        have hsatH : (C₁.theory.stratifiedAxiomsAt ρ n_star ∪ {∼φ_star}).IsSatisfiableNonempty := by
          by_contra hunsat
          exact hnot_at (MSTheory.modelsNonempty_iff_not_isSatisfiableNonempty.mpr hunsat)
        obtain ⟨H, hHU⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hsatH
        obtain ⟨hHax, hHnstar⟩ := (H.models_union _ _).mp hHU
        have hHnot_star : ¬ H.Realize φ_star := hHnstar (∼φ_star) rfl
        obtain ⟨r, rfl⟩ : ∃ r : ℕ, n_star = r + 1 := ⟨n_star - 1, by omega⟩
        have hH_at : H.Models (C₁.theory.stratifiedAt ρ (r + 1)) :=
          MSTheory.models_consequencesNonempty_iff.mpr hHax
        obtain ⟨hHT₁, hHpre, hHneg⟩ := MSTheory.models_stratifiedAt_succ_iff.mp hH_at
        obtain ⟨K₀, hK₀T₂, hK₀Eq⟩ := hsur H hHT₁
        have hK₀_at : K₀.Models (C₂.theory.stratifiedAt (ι ∘ ρ) (r + 1)) := by
          refine MSTheory.models_stratifiedAt_succ_iff.mpr ⟨hK₀T₂, fun i hi₁ hi₂ ↦ ?_, ?_⟩
          · have hmem : ρ i ∈ (B.onModel K₀ hK₀T₂).fragmentTheory C₁.fragment := by
              rw [← hK₀Eq]; exact ⟨hHpre i hi₁ hi₂, (hρ i hi₁).1⟩
            exact (hA.isInterpretation_base.2 (hρ i hi₁).1 K₀ hK₀T₂).mp hmem.1
          · intro hK₀real
            have hBMreal : (B.onModel K₀ hK₀T₂).Realize (ρ (r + 1)) :=
              (hA.isInterpretation_base.2 (hρ (r + 1) (by omega)).1 K₀ hK₀T₂).mpr hK₀real
            have hmem : ρ (r + 1) ∈ H.fragmentTheory C₁.fragment := by
              rw [hK₀Eq]; exact ⟨hBMreal, (hρ (r + 1) (by omega)).1⟩
            exact hHneg hmem.1
        have hK₀_gt : K₀.Models (C₂.theory.stratifiedGt (ι ∘ ρ) m) := by
          intro χ hχ
          have hmr : m < r + 1 := lt_of_le_of_lt (le_max_left m _) hn_star
          exact (MSTheory.modelsNonempty_iff_forall_msStruct.mp
            (Set.mem_iInter₂.mp hχ (r + 1) hmr)) K₀
            (MSTheory.models_consequencesNonempty_iff.mp hK₀_at)
        refine MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mpr ⟨K₀, fun θ hθU ↦ ?_⟩
        rcases hU hθU with ((hθT₂ | hθax) | hθgt) | hθneg
        · exact hK₀T₂ θ hθT₂
        · have hθUax : θ ∈ U_ax := Finset.mem_filter.mpr ⟨hθU, hθax⟩
          have hspec : 1 ≤ idxρ θ ∧ θ = ι (ρ (idxρ θ)) := by
            dsimp only [idxρ]
            simp only [hθax, ↓reduceDIte]
            exact Classical.choose_spec hθax
          have hle_k : idxρ θ ≤ k_max :=
            le_trans (Finset.le_sup hθUax) (le_max_right m _)
          rw [hspec.2]
          exact (MSTheory.models_stratifiedAt_succ_iff.mp hK₀_at).2.1 (idxρ θ) hspec.1
            (lt_of_le_of_lt hle_k hn_star)
        · exact hK₀_gt θ hθgt
        · have hspec := Classical.choose_spec hθneg
          have hmemU : Classical.choose hθneg ∈ U_neg := by
            refine Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθU, hθneg⟩, ?_⟩
            simp [hθneg]
          rw [hspec.2.2]
          change ¬ K₀.Realize (ι (Classical.choose hθneg))
          intro hK₀φ
          have hBMφ : (B.onModel K₀ hK₀T₂).Realize (Classical.choose hθneg) :=
            (hA.isInterpretation_base.2 hspec.1 K₀ hK₀T₂).mpr hK₀φ
          have hHφ : H.Realize (Classical.choose hθneg) := by
            have hmem : Classical.choose hθneg ∈ H.fragmentTheory C₁.fragment := by
              rw [hK₀Eq]; exact ⟨hBMφ, hspec.1⟩
            exact hmem.1
          exact hHnot_star ((H.realize_listSup _).mpr
            ⟨Classical.choose hθneg, Finset.mem_toList.mpr hmemU, hHφ⟩)
      obtain ⟨K, hKΓ⟩ := MSTheory.isSatisfiableNonempty_iff_exists_msStruct.mp hΓsat
      obtain ⟨hK1, hKneg⟩ := (K.models_union _ _).mp hKΓ
      obtain ⟨hKax0, hKgt⟩ := (K.models_union _ _).mp hK1
      have hK0 : K.Models (C₂.theory.stratifiedAt (ι ∘ ρ) 0) :=
        MSTheory.models_consequencesNonempty_iff.mpr hKax0
      let B₀ := hA.stratifiedZeroBridge ρ fun k hk ↦ (hρ k hk).1
      have hBK_sub_BM : (B₀.onModel K hK0).fragmentTheory C₁.fragment ⊆
          (B₀.onModel M hnM).fragmentTheory C₁.fragment := by
        intro φ ⟨hBKφ, hφF₁⟩
        have hKT₂ : K.Models C₂.theory := (MSTheory.models_stratifiedAt_zero_iff.mp hK0).1
        have hKιφ : K.Realize (ι φ) :=
          (hA.isInterpretation_base.2 hφF₁ K hKT₂).mp hBKφ
        have hNφ : N.Realize φ := by
          by_contra hnotNφ
          exact hKneg (∼(ι φ)) ⟨φ, hφF₁, hnotNφ, rfl⟩ hKιφ
        have hBMφ : (B_hat.onModel M (hT₂ ▸ hMT₂)).Realize φ :=
          (hN_sub ⟨hNφ, MSFragTheory.fragment_le h₁ hφF₁⟩).1
        rw [hBM_eq] at hBMφ
        exact ⟨hBMφ, hφF₁⟩
      exact (hmon₀ K M hK0 hnM hBK_sub_BM ⟨hKgt ψ hψ_gt, hψF⟩).1
  · intro ψ ⟨hmψ, hψF⟩
    rw [MSTheory.fragmentConsequences_def,
      C₂.theory.stratifiedGt_consequencesNonempty (ι ∘ ρ) m]
    refine ⟨Set.mem_iInter₂.mpr fun n hn ↦ ?_, hψF⟩
    rw [hA.stratifiedAt_eq_liftedTheory ρ hρ n]
    have hsub_img : (C₁.theory.stratifiedGt ρ m).fragmentConsequences C₁'.fragment ⊆
        (C₁.theory.stratifiedAt ρ n).fragmentConsequences C₁'.fragment := by
      rintro φ ⟨hφm, hφF⟩
      have hφm' : φ ∈ C₁.theory.stratifiedGt ρ m := by
        rwa [C₁.theory.stratifiedGt_consequencesNonempty ρ m] at hφm
      have hsub : C₁.theory.stratifiedGt ρ m ⊆ C₁.theory.stratifiedAt ρ n :=
        fun _ h ↦ Set.mem_iInter₂.mp h n hn
      exact ⟨(C₁.theory.stratifiedAt ρ n).subset_consequencesNonempty (hsub hφm'), hφF⟩
    exact MSTheory.consequencesNonempty_mono
      (Set.union_subset_union_right _ (Set.image_mono hsub_img)) hmψ

/-- Limit-arch eventual-theory theorem: if `B` satisfies `(sur)` and `B_0` satisfies `(mon)`,
then `(T_{2, ≫ 0})_{F₂} = (T₂(T_{1, ≫ 0}))_{F₂}`. -/
theorem stratifiedFragmentEventual_eq_liftedTheory (hA : MSArch B B_hat ι)
    (ρ : ℕ → L₁.MSSentence)
    (hρ : ∀ k : ℕ, 1 ≤ k → ρ k ∈ C₁.fragment ∧ ∼(ρ k) ∈ C₁.fragment)
    (hsur : B.IsSurjective)
    (hmon₀ : (hA.stratifiedZeroBridge ρ fun k hk ↦ (hρ k hk).1).IsMonotone) :
    (C₂.theory.stratifiedEventual (ι ∘ ρ)).fragmentConsequences C₂.fragment =
      (hA.liftedTheory (C₁.theory.stratifiedEventual ρ)).fragmentConsequences C₂.fragment := by
  have hmono₁ : Monotone (C₁.theory.stratifiedGt ρ) :=
    fun _ _ hle ↦ C₁.theory.stratifiedGt_mono ρ hle
  have hmono₂ : Monotone (C₂.theory.stratifiedGt (ι ∘ ρ)) :=
    fun _ _ hle ↦ C₂.theory.stratifiedGt_mono (ι ∘ ρ) hle
  have hmonoL : Monotone fun k : ℕ ↦ hA.liftedTheory (C₁.theory.stratifiedGt ρ k) := by
    intro k₁ k₂ hle
    refine Set.union_subset_union_right _ (Set.image_mono ?_)
    rintro φ ⟨hm, hf⟩
    exact ⟨MSTheory.consequencesNonempty_mono (hmono₁ hle) hm, hf⟩
  have hlhs : (C₂.theory.stratifiedEventual (ι ∘ ρ)).consequencesNonempty =
      ⋃ k : ℕ, (C₂.theory.stratifiedGt (ι ∘ ρ) k).consequencesNonempty := by
    rw [C₂.theory.stratifiedEventual_eq_iUnion_stratifiedGt (ι ∘ ρ)]
    exact MSTheory.iUnion_consequencesNonempty_of_monotone hmono₂
  have hev₁ : (C₁.theory.stratifiedEventual ρ).consequencesNonempty =
      ⋃ k : ℕ, (C₁.theory.stratifiedGt ρ k).consequencesNonempty := by
    rw [C₁.theory.stratifiedEventual_eq_iUnion_stratifiedGt ρ]
    exact MSTheory.iUnion_consequencesNonempty_of_monotone hmono₁
  have hlifted_eq : hA.liftedTheory (C₁.theory.stratifiedEventual ρ) =
      ⋃ k : ℕ, hA.liftedTheory (C₁.theory.stratifiedGt ρ k) := by
    ext χ
    simp only [liftedTheory, MSTheory.fragmentConsequences_def, hev₁, Set.mem_union,
      Set.mem_image, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro (hT₂ | ⟨φ, ⟨⟨k, hk⟩, hφF⟩, rfl⟩)
      · exact ⟨0, Or.inl hT₂⟩
      · exact ⟨k, Or.inr ⟨φ, ⟨hk, hφF⟩, rfl⟩⟩
    · rintro ⟨k, hT₂ | ⟨φ, ⟨hk, hφF⟩, rfl⟩⟩
      · exact Or.inl hT₂
      · exact Or.inr ⟨φ, ⟨⟨k, hk⟩, hφF⟩, rfl⟩
  have hrhs : (hA.liftedTheory (C₁.theory.stratifiedEventual ρ)).consequencesNonempty =
      ⋃ k : ℕ, (hA.liftedTheory (C₁.theory.stratifiedGt ρ k)).consequencesNonempty := by
    rw [hlifted_eq]
    exact MSTheory.iUnion_consequencesNonempty_of_monotone hmonoL
  ext ψ
  simp only [MSTheory.fragmentConsequences_def, hlhs, hrhs, Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hψF⟩
    have hmem : ψ ∈ (C₂.theory.stratifiedGt (ι ∘ ρ) k).fragmentConsequences C₂.fragment :=
      ⟨hk, hψF⟩
    rw [hA.stratifiedFragmentGt_eq_liftedTheory ρ hρ hsur hmon₀ k] at hmem
    exact ⟨⟨k, hmem.1⟩, hψF⟩
  · rintro ⟨⟨k, hk⟩, hψF⟩
    have hmem : ψ ∈ (hA.liftedTheory (C₁.theory.stratifiedGt ρ k)).fragmentConsequences
        C₂.fragment := ⟨hk, hψF⟩
    rw [← hA.stratifiedFragmentGt_eq_liftedTheory ρ hρ hsur hmon₀ k] at hmem
    exact ⟨⟨k, hmem.1⟩, hψF⟩

end MSArch

end LimitArches

end FirstOrder.MSLanguage
