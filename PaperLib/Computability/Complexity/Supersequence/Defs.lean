module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Common Supersequences, Canonical Encodings, and 2-SCS Complexity Preliminaries

Develops the reusable theory of common supersequences over arbitrary alphabets (`List`),
including `PaperLib.List.IsCommonSupersequence`, `PaperLib.List.HasCommonSupersequenceLen`, and
the shortest common supersequence length functional `PaperLib.List.scsListLength`, together with
canonical decision-problem carriers and prefix-free unary encodings for the Shortest Common
Supersequence (`PaperLib.Computability.SCSInstance`, `PaperLib.Computability.encodeSCS`,
`PaperLib.Computability.scsLanguage`) and its binary-pair specialization
(`PaperLib.Computability.TwoSCSInstance`, `PaperLib.Computability.encodeTwoSCS`,
`PaperLib.Computability.twoSCSLanguage`, `PaperLib.Computability.twoSCSNoUnivLanguage`), concrete
yes/no non-vacuity witnesses, and polynomial-time token extractors on `encodeTwoSCS`.

## Main definitions

- `PaperLib.List.IsCommonSupersequence`, `PaperLib.List.HasCommonSupersequenceLen`,
  `PaperLib.List.scsListLength`: scattered common supersequences and shortest common supersequence
  length over arbitrary alphabets.
- `PaperLib.Computability.SCSInstance`, `PaperLib.Computability.encodeSCS`,
  `PaperLib.Computability.scsLanguage`: canonical SCS decision instances, prefix-free unary
  encoding, and decision language.
- `PaperLib.Computability.TwoSCSInstance`, `PaperLib.Computability.TwoSCSInstance.toSCSInstance`,
  `PaperLib.Computability.TwoSCSInstance.IsDistinctPairs`,
  `PaperLib.Computability.TwoSCSInstance.NoUniversalChar`,
  `PaperLib.Computability.TwoSCSInstance.IsProper`, `PaperLib.Computability.twoSCSLanguage`,
  `PaperLib.Computability.twoSCSNoUnivLanguage`, `PaperLib.Computability.encodeTwoSCS`:
  binary-pair 2-SCS instances, properness predicates, decision languages, and encoding.
- `PaperLib.Computability.yesWitnessTwoSCS`, `PaperLib.Computability.noWitnessTwoSCS`,
  `PaperLib.Computability.yesWitnessSCS`, `PaperLib.Computability.noWitnessSCS`: concrete yes/no
  instances for non-vacuity.

## Main results

- `PaperLib.List.IsCommonSupersequence.mono_sublist`,
  `PaperLib.List.IsCommonSupersequence.mono_subset`, `PaperLib.List.IsCommonSupersequence.map`,
  `PaperLib.List.IsCommonSupersequence.filter`, `PaperLib.List.isCommonSupersequence_flatten`,
  `PaperLib.List.IsCommonSupersequence.count_ge_one`,
  `PaperLib.List.HasCommonSupersequenceLen.mono`,
  `PaperLib.List.exists_length_eq_of_hasCommonSupersequenceLen`,
  `PaperLib.List.exists_isCommonSupersequence_length_eq_scsListLength`,
  `PaperLib.List.scsListLength_le_of_isCommonSupersequence`,
  `PaperLib.List.le_scsListLength_of_forall_isCommonSupersequence`,
  `PaperLib.List.scsListLength_le_iff_hasCommonSupersequenceLen`,
  `PaperLib.List.scsListLength_nil`, `PaperLib.List.scsListLength_singleton`: calculus and
  extremal properties of common supersequences and minimal length.
- `PaperLib.Computability.encodeSCS_injective`, `PaperLib.Computability.encodeTwoSCS_injective`,
  `PaperLib.Computability.twoSCSNoUnivLanguage_subset`,
  `PaperLib.Computability.exists_mem_and_not_mem_twoSCSNoUnivLanguage`,
  `PaperLib.Computability.exists_mem_and_not_mem_scsLanguage`: encoding injectivity, inclusion,
  and non-vacuity.
- `PaperLib.Computability.computableInPolyTime_numChars_twoSCS`,
  `PaperLib.Computability.computableInPolyTime_bound_twoSCS`,
  `PaperLib.Computability.computableInPolyTime_numPairs_twoSCS`,
  `PaperLib.Computability.computableInPolyTime_pairFst_twoSCS`,
  `PaperLib.Computability.computableInPolyTime_pairSnd_twoSCS`,
  `PaperLib.Computability.computableInPolyTime_toSCSInstance`: polynomial-time token extractors
  and canonical embedding into `SCSInstance`.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman and Company, 1979, ISBN `0-7167-1045-5`.
* D. Maier, *The complexity of some problems on subsequences and supersequences*, Journal of the
  Association for Computing Machinery 25 (1978), 322–336, `doi:10.1145/322063.322075`.
* K.-J. Räihä and E. Ukkonen, *The shortest common supersequence problem over binary alphabet is
  NP-complete*, Theoretical Computer Science 16 (1981), 187–198,
  `doi:10.1016/0304-3975(81)90075-x`.
* V. G. Timkovskii, *Complexity of common subsequence and supersequence problems and related
  problems*, Cybernetics 25 (1989/1990), 565–580, `doi:10.1007/bf01075212`.
-/

public section

open scoped List

namespace PaperLib.List

/-! ### Section 1: Common Supersequences and Minimal Supersequence Length -/

/-- `IsCommonSupersequence S strs` asserts that every string `s ∈ strs` is a scattered sublist
(`s <+ S`) of `S`. -/
def IsCommonSupersequence {α : Type*} (S : List α) (strs : List (List α)) : Prop :=
  ∀ s ∈ strs, s <+ S

lemma isCommonSupersequence_def {α : Type*} (S : List α) (strs : List (List α)) :
    IsCommonSupersequence S strs = ∀ s ∈ strs, s <+ S := by rfl

@[grind =]
lemma isCommonSupersequence_iff {α : Type*} {S : List α} {strs : List (List α)} :
    IsCommonSupersequence S strs ↔ ∀ s ∈ strs, s <+ S := by rfl

@[grind =]
lemma isCommonSupersequence_nil {α : Type*} (S : List α) :
    IsCommonSupersequence S [] ↔ True := by simp [isCommonSupersequence_iff]

@[grind =]
lemma isCommonSupersequence_cons {α : Type*} (S : List α) (s : List α) (strs : List (List α)) :
    IsCommonSupersequence S (s :: strs) ↔ s <+ S ∧ IsCommonSupersequence S strs := by
  simp [isCommonSupersequence_iff]

@[grind =]
lemma isCommonSupersequence_append {α : Type*} (S : List α) (strs₁ strs₂ : List (List α)) :
    IsCommonSupersequence S (strs₁ ++ strs₂) ↔
      IsCommonSupersequence S strs₁ ∧ IsCommonSupersequence S strs₂ := by
  simp only [isCommonSupersequence_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun ⟨h₁, h₂⟩ s hs ↦ hs.elim (h₁ s) (h₂ s)⟩

/-- Monotonicity of `IsCommonSupersequence` under enlarging the supersequence along `S₁ <+ S₂`. -/
theorem IsCommonSupersequence.mono_sublist {α : Type*} {S₁ S₂ : List α} {strs : List (List α)}
    (h : IsCommonSupersequence S₁ strs) (hsub : S₁ <+ S₂) : IsCommonSupersequence S₂ strs :=
  fun s hs ↦ (h s hs).trans hsub

/-- Monotonicity of `IsCommonSupersequence` under shrinking the collection of target strings. -/
theorem IsCommonSupersequence.mono_subset {α : Type*} {S : List α} {strs₁ strs₂ : List (List α)}
    (h : IsCommonSupersequence S strs₂) (hsub : strs₁ ⊆ strs₂) :
    IsCommonSupersequence S strs₁ :=
  fun s hs ↦ h s (hsub hs)

/-- Mapping a function `f : α → β` preserves common supersequences. -/
theorem IsCommonSupersequence.map {α β : Type*} (f : α → β) {S : List α} {strs : List (List α)}
    (h : IsCommonSupersequence S strs) :
    IsCommonSupersequence (S.map f) (strs.map (List.map f)) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact (h s hs).map f

/-- Filtering by a predicate `p : α → Bool` preserves common supersequences. -/
theorem IsCommonSupersequence.filter {α : Type*} (p : α → Bool) {S : List α}
    {strs : List (List α)} (h : IsCommonSupersequence S strs) :
    IsCommonSupersequence (S.filter p) (strs.map (List.filter p)) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact (h s hs).filter p

/-- Concatenating `strs` into `strs.flatten` always yields a common supersequence of `strs`. -/
theorem isCommonSupersequence_flatten {α : Type*} (strs : List (List α)) :
    IsCommonSupersequence strs.flatten strs := by
  induction strs with
  | nil => simp [isCommonSupersequence_iff]
  | cons s strs ih =>
    rw [List.flatten_cons, isCommonSupersequence_cons]
    exact ⟨List.sublist_append_left s _, ih.mono_sublist (List.sublist_append_right s _)⟩

/-- If `S` is a common supersequence of `strs` and `a` appears in some `s ∈ strs`, then `a` occurs
at least once in `S`. -/
theorem IsCommonSupersequence.count_ge_one {α : Type*} [BEq α] [LawfulBEq α]
    {S : List α} {strs : List (List α)} (h : IsCommonSupersequence S strs)
    {s : List α} (hs : s ∈ strs) {a : α} (ha : a ∈ s) : 1 ≤ S.count a :=
  (List.count_pos_iff.mpr ha).trans_le ((h s hs).count_le a)

/-- `HasCommonSupersequenceLen strs k` holds if `strs` admits a common supersequence of length at
most `k`. -/
def HasCommonSupersequenceLen {α : Type*} (strs : List (List α)) (k : ℕ) : Prop :=
  ∃ S : List α, S.length ≤ k ∧ IsCommonSupersequence S strs

lemma hasCommonSupersequenceLen_def {α : Type*} (strs : List (List α)) (k : ℕ) :
    HasCommonSupersequenceLen strs k =
      (∃ S : List α, S.length ≤ k ∧ IsCommonSupersequence S strs) := by rfl

@[grind =]
lemma hasCommonSupersequenceLen_iff {α : Type*} {strs : List (List α)} {k : ℕ} :
    HasCommonSupersequenceLen strs k ↔
      ∃ S : List α, S.length ≤ k ∧ IsCommonSupersequence S strs := by rfl

/-- Upward monotonicity of `HasCommonSupersequenceLen` in the length bound `k`. -/
theorem HasCommonSupersequenceLen.mono {α : Type*} {strs : List (List α)} {k₁ k₂ : ℕ}
    (h : HasCommonSupersequenceLen strs k₁) (hle : k₁ ≤ k₂) :
    HasCommonSupersequenceLen strs k₂ :=
  let ⟨S, hSlen, hS⟩ := h; ⟨S, hSlen.trans hle, hS⟩

/-- Over any nonempty alphabet `α`, any common supersequence of length at most `k` can be padded
with `Classical.arbitrary α` to a common supersequence of exact length `k`. -/
theorem exists_length_eq_of_hasCommonSupersequenceLen {α : Type*} [Nonempty α]
    {strs : List (List α)} {k : ℕ} (h : HasCommonSupersequenceLen strs k) :
    ∃ S' : List α, S'.length = k ∧ IsCommonSupersequence S' strs := by
  obtain ⟨S, hlen, hS⟩ := h
  refine ⟨S ++ List.replicate (k - S.length) (Classical.arbitrary α), ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]; omega
  · exact hS.mono_sublist (List.sublist_append_left S _)

/-- Witness showing that `strs.flatten` provides a finite upper bound for `scsListLength strs`. -/
lemma exists_len_isCommonSupersequence {α : Type*} (strs : List (List α)) :
    ∃ k : ℕ, ∃ S : List α, S.length = k ∧ IsCommonSupersequence S strs :=
  ⟨strs.flatten.length, strs.flatten, rfl, isCommonSupersequence_flatten strs⟩

/-- The shortest common supersequence length of `strs : List (List α)`, defined via `Nat.find`
with `strs.flatten` as the nonemptiness witness. -/
noncomputable def scsListLength {α : Type*} (strs : List (List α)) : ℕ :=
  let _ := Classical.propDecidable
  Nat.find (exists_len_isCommonSupersequence strs)

lemma scsListLength_def {α : Type*} (strs : List (List α)) :
    scsListLength strs =
      (let _ := Classical.propDecidable
       Nat.find (exists_len_isCommonSupersequence strs)) := by rfl

/-- Attainment: `strs` admits a common supersequence of length equal to `scsListLength strs`. -/
theorem exists_isCommonSupersequence_length_eq_scsListLength {α : Type*} (strs : List (List α)) :
    ∃ S : List α, S.length = scsListLength strs ∧ IsCommonSupersequence S strs := by
  rw [scsListLength_def]
  let _ := Classical.propDecidable
  exact Nat.find_spec (exists_len_isCommonSupersequence strs)

/-- Upper bound: any common supersequence `S` of `strs` has `scsListLength strs ≤ S.length`. -/
theorem scsListLength_le_of_isCommonSupersequence {α : Type*} {S : List α} {strs : List (List α)}
    (hS : IsCommonSupersequence S strs) : scsListLength strs ≤ S.length := by
  rw [scsListLength_def]
  let _ := Classical.propDecidable
  exact Nat.find_min' (exists_len_isCommonSupersequence strs) ⟨S, rfl, hS⟩

/-- Lower bound: if every common supersequence `S` of `strs` satisfies `k ≤ S.length`, then
`k ≤ scsListLength strs`. -/
theorem le_scsListLength_of_forall_isCommonSupersequence {α : Type*} {strs : List (List α)} {k : ℕ}
    (h : ∀ S : List α, IsCommonSupersequence S strs → k ≤ S.length) :
    k ≤ scsListLength strs := by
  obtain ⟨S, hlen, hS⟩ := exists_isCommonSupersequence_length_eq_scsListLength strs
  rw [← hlen]
  exact h S hS

/-- Exact characterization: `scsListLength strs ≤ k` if and only if
`HasCommonSupersequenceLen strs k`. -/
theorem scsListLength_le_iff_hasCommonSupersequenceLen {α : Type*} (strs : List (List α)) (k : ℕ) :
    scsListLength strs ≤ k ↔ HasCommonSupersequenceLen strs k := by
  constructor
  · intro hle
    obtain ⟨S, hlen, hS⟩ := exists_isCommonSupersequence_length_eq_scsListLength strs
    exact ⟨S, hlen.symm ▸ hle, hS⟩
  · rintro ⟨S, hSk, hS⟩
    exact (scsListLength_le_of_isCommonSupersequence hS).trans hSk

/-- The shortest common supersequence length of the empty string list is `0`. -/
@[simp, grind =]
theorem scsListLength_nil {α : Type*} : scsListLength ([] : List (List α)) = 0 :=
  Nat.eq_zero_of_le_zero
    (scsListLength_le_of_isCommonSupersequence (S := []) (by simp [isCommonSupersequence_iff]))

/-- The shortest common supersequence length of a singleton list `[s]` equals `s.length`. -/
@[simp, grind =]
theorem scsListLength_singleton {α : Type*} (s : List α) : scsListLength [s] = s.length :=
  le_antisymm
    (scsListLength_le_of_isCommonSupersequence (by simp [isCommonSupersequence_iff]))
    (le_scsListLength_of_forall_isCommonSupersequence fun S hS ↦ (hS s (by simp)).length_le)

end PaperLib.List

open Computability

namespace PaperLib.Computability

/-! ### Section 2: Canonical `SCSInstance` and `TwoSCSInstance` Carriers and Encodings -/

/-- Canonical instance of the Shortest Common Supersequence decision problem: an alphabet size
`alphabetSize : ℕ`, a list of strings over `Fin alphabetSize`, and a target length `bound : ℕ`. -/
structure SCSInstance where
  /-- Size of the finite alphabet `Fin alphabetSize`. -/
  alphabetSize : ℕ
  /-- Input collection of strings over `Fin alphabetSize`. -/
  strings : List (List (Fin alphabetSize))
  /-- Target upper bound on the common supersequence length. -/
  bound : ℕ
  deriving DecidableEq

/-- Extensionality for `SCSInstance`. -/
@[ext] theorem SCSInstance.ext {I₁ I₂ : SCSInstance}
    (ha : I₁.alphabetSize = I₂.alphabetSize) (hs : HEq I₁.strings I₂.strings)
    (hb : I₁.bound = I₂.bound) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at ha hs hb; subst ha; subst hb; cases hs; rfl

/-- Canonical prefix-free unary bit-string encoding of `I : SCSInstance`: encodes `alphabetSize`,
`bound`, and each string `s ∈ I.strings` as `1`-shifted entries terminated by `0`, all concatenated
under `encodeUnaryNat`. -/
def encodeSCS (I : SCSInstance) : List Bool :=
  (I.alphabetSize :: I.bound ::
    I.strings.flatMap fun s ↦ s.map (fun a ↦ a.1 + 1) ++ [0]).flatMap encodeUnaryNat

lemma encodeSCS_def (I : SCSInstance) :
    encodeSCS I =
      (I.alphabetSize :: I.bound ::
        I.strings.flatMap fun s ↦ s.map (fun a ↦ a.1 + 1) ++ [0]).flatMap encodeUnaryNat := by rfl

private lemma flatMap_encodeUnaryNat_injective :
    Function.Injective (fun ts : List ℕ ↦ ts.flatMap encodeUnaryNat) := by
  intro ts₁
  induction ts₁ with
  | nil =>
    intro ts₂ h
    cases ts₂ with
    | nil => rfl
    | cons k _ =>
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        length_encodeUnaryNat] at hlen
      omega
  | cons k₁ ts₁ ih =>
    intro ts₂ h
    cases ts₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, length_encodeUnaryNat,
        List.length_nil] at hlen
      omega
    | cons k₂ ts₂ =>
      simp only [List.flatMap_cons] at h
      have hdec := congrArg decodeUnaryNat h
      simp only [decodeUnaryNat_encodeUnaryNat_append, Option.some.injEq, Prod.mk.injEq] at hdec
      obtain ⟨rfl, hrest⟩ := hdec
      exact congrArg (k₁ :: ·) (ih hrest)

private lemma append_zero_eq_append_zero {l₁ l₂ r₁ r₂ : List ℕ}
    (h : l₁ ++ 0 :: r₁ = l₂ ++ 0 :: r₂) (h₁ : 0 ∉ l₁) (h₂ : 0 ∉ l₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, List.cons.inj h |>.2⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (h₂ (h.1 ▸ List.mem_cons_self ..)).elim
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact (h₁ (h.1.symm ▸ List.mem_cons_self ..)).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      have hxs : 0 ∉ xs := fun hm ↦ h₁ (List.mem_cons_of_mem _ hm)
      have hys : 0 ∉ ys := fun hm ↦ h₂ (List.mem_cons_of_mem _ hm)
      obtain ⟨hl, hr⟩ := ih hrest hxs hys
      exact ⟨congrArg (x :: ·) hl, hr⟩

private lemma flatMap_zero_sep_injective {n : ℕ} :
    Function.Injective
      (fun strs : List (List (Fin n)) ↦ strs.flatMap fun s ↦ s.map (fun a ↦ a.1 + 1) ++ [0]) := by
  intro ss₁
  induction ss₁ with
  | nil =>
    intro ss₂ h
    cases ss₂ with
    | nil => rfl
    | cons s _ =>
      have hlen := congrArg List.length h
      simp at hlen
  | cons s₁ ss₁ ih =>
    intro ss₂ h
    cases ss₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
    | cons s₂ ss₂ =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      have hzero₁ : 0 ∉ s₁.map (fun a : Fin n ↦ a.1 + 1) := by simp
      have hzero₂ : 0 ∉ s₂.map (fun a : Fin n ↦ a.1 + 1) := by simp
      obtain ⟨hsmap, hrest⟩ := append_zero_eq_append_zero h hzero₁ hzero₂
      have hs : s₁ = s₂ := List.map_injective_iff.mpr
        (fun a b hab ↦ Fin.ext (by omega)) hsmap
      exact congrArg₂ List.cons hs (ih hrest)

/-- The canonical prefix-free unary encoding `encodeSCS` is injective on `SCSInstance`. -/
theorem encodeSCS_injective : Function.Injective encodeSCS := by
  rintro ⟨a₁, s₁, b₁⟩ ⟨a₂, s₂, b₂⟩ h
  have htok := flatMap_encodeUnaryNat_injective h
  simp only [List.cons.injEq] at htok
  obtain ⟨rfl, rfl, hstrs⟩ := htok
  exact congrArg (SCSInstance.mk a₁ · b₁) (flatMap_zero_sep_injective hstrs)

/-- The canonical Shortest Common Supersequence decision language: instances `I` whose strings
admit a common supersequence of length at most `I.bound`. -/
def scsLanguage : Set SCSInstance :=
  {I | PaperLib.List.HasCommonSupersequenceLen I.strings I.bound}

lemma scsLanguage_def :
    scsLanguage =
      {I : SCSInstance | PaperLib.List.HasCommonSupersequenceLen I.strings I.bound} := by rfl

@[simp, grind =]
lemma mem_scsLanguage_iff {I : SCSInstance} :
    I ∈ scsLanguage ↔ PaperLib.List.HasCommonSupersequenceLen I.strings I.bound := by rfl

/-- Canonical instance of the 2-SCS problem: an alphabet size `numChars : ℕ`, a list of character
pairs `pairs : List (Fin numChars × Fin numChars)`, and a target supersequence length
`bound : ℕ`. -/
structure TwoSCSInstance where
  /-- Size of the finite alphabet `Fin numChars`. -/
  numChars : ℕ
  /-- List of length-2 strings represented as ordered pairs over `Fin numChars`. -/
  pairs : List (Fin numChars × Fin numChars)
  /-- Target upper bound on the common supersequence length. -/
  bound : ℕ
  deriving DecidableEq

/-- Extensionality for `TwoSCSInstance`. -/
@[ext] theorem TwoSCSInstance.ext {I₁ I₂ : TwoSCSInstance}
    (hn : I₁.numChars = I₂.numChars) (hp : HEq I₁.pairs I₂.pairs)
    (hb : I₁.bound = I₂.bound) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hp hb; subst hn; subst hb; cases hp; rfl

namespace TwoSCSInstance

/-- Embeds a `TwoSCSInstance` into `SCSInstance` by expanding each pair `(a, b)` to `[a, b]`. -/
@[expose] def toSCSInstance (I : TwoSCSInstance) : SCSInstance :=
  ⟨I.numChars, I.pairs.map fun p ↦ [p.1, p.2], I.bound⟩

lemma toSCSInstance_def (I : TwoSCSInstance) :
    I.toSCSInstance = ⟨I.numChars, I.pairs.map fun p ↦ [p.1, p.2], I.bound⟩ := by rfl

@[simp, grind =]
lemma toSCSInstance_alphabetSize (I : TwoSCSInstance) :
    I.toSCSInstance.alphabetSize = I.numChars := by rfl

@[simp, grind =]
lemma toSCSInstance_strings (I : TwoSCSInstance) :
    I.toSCSInstance.strings = I.pairs.map fun p ↦ [p.1, p.2] := by rfl

@[simp, grind =]
lemma toSCSInstance_bound (I : TwoSCSInstance) :
    I.toSCSInstance.bound = I.bound := by rfl

/-- Predicate asserting that every pair in `I.pairs` consists of two distinct characters. -/
def IsDistinctPairs (I : TwoSCSInstance) : Prop :=
  ∀ p ∈ I.pairs, p.1 ≠ p.2

lemma isDistinctPairs_def (I : TwoSCSInstance) :
    I.IsDistinctPairs = (∀ p ∈ I.pairs, p.1 ≠ p.2) := by rfl

@[grind =]
lemma isDistinctPairs_iff {I : TwoSCSInstance} :
    I.IsDistinctPairs ↔ ∀ p ∈ I.pairs, p.1 ≠ p.2 := by rfl

/-- Decidability of `TwoSCSInstance.IsDistinctPairs`. -/
instance instDecidableIsDistinctPairs (I : TwoSCSInstance) : Decidable I.IsDistinctPairs :=
  decidable_of_iff _ isDistinctPairs_iff.symm

/-- Predicate asserting that no character `a : Fin I.numChars` appears in every pair of
`I.pairs`. -/
def NoUniversalChar (I : TwoSCSInstance) : Prop :=
  ∀ a : Fin I.numChars, ∃ p ∈ I.pairs, a ≠ p.1 ∧ a ≠ p.2

lemma noUniversalChar_def (I : TwoSCSInstance) :
    I.NoUniversalChar = (∀ a : Fin I.numChars, ∃ p ∈ I.pairs, a ≠ p.1 ∧ a ≠ p.2) := by rfl

@[grind =]
lemma noUniversalChar_iff {I : TwoSCSInstance} :
    I.NoUniversalChar ↔ ∀ a : Fin I.numChars, ∃ p ∈ I.pairs, a ≠ p.1 ∧ a ≠ p.2 := by rfl

/-- Decidability of `TwoSCSInstance.NoUniversalChar`. -/
instance instDecidableNoUniversalChar (I : TwoSCSInstance) : Decidable I.NoUniversalChar :=
  decidable_of_iff _ noUniversalChar_iff.symm

/-- Regularity predicate for `TwoSCSInstance`: every input pair has distinct characters and no
character appears in every input pair. -/
def IsProper (I : TwoSCSInstance) : Prop :=
  I.IsDistinctPairs ∧ I.NoUniversalChar

lemma isProper_def (I : TwoSCSInstance) :
    I.IsProper = (I.IsDistinctPairs ∧ I.NoUniversalChar) := by rfl

@[simp, grind =]
lemma isProper_iff {I : TwoSCSInstance} :
    I.IsProper ↔ I.IsDistinctPairs ∧ I.NoUniversalChar := by rfl

/-- Decidability of `TwoSCSInstance.IsProper`. -/
instance instDecidableIsProper (I : TwoSCSInstance) : Decidable I.IsProper :=
  decidable_of_iff _ isProper_iff.symm

end TwoSCSInstance

/-- The 2-SCS decision language restricted to instances whose pairs have distinct characters. -/
def twoSCSLanguage : Set TwoSCSInstance :=
  {I | I.IsDistinctPairs ∧ I.toSCSInstance ∈ scsLanguage}

lemma twoSCSLanguage_def :
    twoSCSLanguage = {I : TwoSCSInstance | I.IsDistinctPairs ∧ I.toSCSInstance ∈ scsLanguage} := by
  rfl

@[simp, grind =]
lemma mem_twoSCSLanguage_iff {I : TwoSCSInstance} :
    I ∈ twoSCSLanguage ↔ I.IsDistinctPairs ∧ I.toSCSInstance ∈ scsLanguage := by rfl

/-- The 2-SCS decision language restricted to proper instances (`IsDistinctPairs` and
`NoUniversalChar`). -/
def twoSCSNoUnivLanguage : Set TwoSCSInstance :=
  {I | I.IsProper ∧ I.toSCSInstance ∈ scsLanguage}

lemma twoSCSNoUnivLanguage_def :
    twoSCSNoUnivLanguage = {I : TwoSCSInstance | I.IsProper ∧ I.toSCSInstance ∈ scsLanguage} := by
  rfl

@[simp, grind =]
lemma mem_twoSCSNoUnivLanguage_iff {I : TwoSCSInstance} :
    I ∈ twoSCSNoUnivLanguage ↔ I.IsProper ∧ I.toSCSInstance ∈ scsLanguage := by rfl

/-- `twoSCSNoUnivLanguage` is a subset of `twoSCSLanguage`. -/
theorem twoSCSNoUnivLanguage_subset : twoSCSNoUnivLanguage ⊆ twoSCSLanguage :=
  fun _ h ↦ ⟨h.1.1, h.2⟩

/-- Canonical prefix-free unary bit-string encoding of `I : TwoSCSInstance`. -/
def encodeTwoSCS (I : TwoSCSInstance) : List Bool :=
  (I.numChars :: I.bound :: I.pairs.flatMap fun p ↦ [p.1.1, p.2.1]).flatMap encodeUnaryNat

lemma encodeTwoSCS_def (I : TwoSCSInstance) :
    encodeTwoSCS I =
      (I.numChars :: I.bound :: I.pairs.flatMap fun p ↦ [p.1.1, p.2.1]).flatMap encodeUnaryNat := by
  rfl

private lemma flatMap_pair_injective {n : ℕ} :
    Function.Injective (fun ps : List (Fin n × Fin n) ↦ ps.flatMap fun p ↦ [p.1.1, p.2.1]) := by
  intro ps₁
  induction ps₁ with
  | nil =>
    intro ps₂ h
    cases ps₂ with
    | nil => rfl
    | cons p _ => simp at h
  | cons p₁ ps₁ ih =>
    intro ps₂ h
    cases ps₂ with
    | nil => simp at h
    | cons p₂ ps₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, hrest⟩ := h
      exact congrArg₂ List.cons (Prod.ext (Fin.ext h1) (Fin.ext h2)) (ih hrest)

/-- The canonical prefix-free unary encoding `encodeTwoSCS` is injective on `TwoSCSInstance`. -/
theorem encodeTwoSCS_injective : Function.Injective encodeTwoSCS := by
  rintro ⟨n₁, ps₁, b₁⟩ ⟨n₂, ps₂, b₂⟩ h
  have htok := flatMap_encodeUnaryNat_injective h
  simp only [List.cons.injEq] at htok
  obtain ⟨rfl, rfl, hpairs⟩ := htok
  exact congrArg (TwoSCSInstance.mk n₁ · b₁) (flatMap_pair_injective hpairs)

/-! ### Section 3: Concrete Positive and Negative Non-Vacuity Witnesses -/

/-- Concrete positive proper 2-SCS witness: `3` characters, cycle pairs `[(0, 1), (1, 2), (2, 0)]`,
and bound `4`, witnessed by `[0, 1, 2, 0]`. -/
def yesWitnessTwoSCS : TwoSCSInstance :=
  ⟨3, [(0, 1), (1, 2), (2, 0)], 4⟩

/-- Concrete negative proper 2-SCS witness: `4` characters, two opposing pairs
`[(0, 1), (1, 0), (2, 3), (3, 2)]`, and bound `3`. -/
def noWitnessTwoSCS : TwoSCSInstance :=
  ⟨4, [(0, 1), (1, 0), (2, 3), (3, 2)], 3⟩

/-- Concrete positive `SCSInstance` witness derived from `yesWitnessTwoSCS`. -/
def yesWitnessSCS : SCSInstance := yesWitnessTwoSCS.toSCSInstance

/-- Concrete negative `SCSInstance` witness derived from `noWitnessTwoSCS`. -/
def noWitnessSCS : SCSInstance := noWitnessTwoSCS.toSCSInstance

/-- `yesWitnessTwoSCS` satisfies `IsProper`. -/
theorem yesWitnessTwoSCS_isProper : yesWitnessTwoSCS.IsProper := by
  dsimp only [TwoSCSInstance.IsProper, TwoSCSInstance.IsDistinctPairs,
    TwoSCSInstance.NoUniversalChar, yesWitnessTwoSCS]
  refine ⟨by decide, fun a ↦ ?_⟩
  fin_cases a
  · exact ⟨(1, 2), by simp, by decide⟩
  · exact ⟨(2, 0), by simp, by decide⟩
  · exact ⟨(0, 1), by simp, by decide⟩

/-- `yesWitnessTwoSCS` belongs to `twoSCSNoUnivLanguage`. -/
theorem yesWitnessTwoSCS_mem : yesWitnessTwoSCS ∈ twoSCSNoUnivLanguage := by
  rw [mem_twoSCSNoUnivLanguage_iff, mem_scsLanguage_iff]
  refine ⟨yesWitnessTwoSCS_isProper, ?_⟩
  dsimp only [TwoSCSInstance.toSCSInstance, yesWitnessTwoSCS]
  refine ⟨[0, 1, 2, 0], by decide, ?_⟩
  simp only [List.map_cons, List.map_nil, PaperLib.List.isCommonSupersequence_cons,
    PaperLib.List.isCommonSupersequence_nil]
  decide

/-- `noWitnessTwoSCS` satisfies `IsProper`. -/
theorem noWitnessTwoSCS_isProper : noWitnessTwoSCS.IsProper := by
  dsimp only [TwoSCSInstance.IsProper, TwoSCSInstance.IsDistinctPairs,
    TwoSCSInstance.NoUniversalChar, noWitnessTwoSCS]
  refine ⟨by decide, fun a ↦ ?_⟩
  fin_cases a
  · exact ⟨(2, 3), by simp, by decide⟩
  · exact ⟨(2, 3), by simp, by decide⟩
  · exact ⟨(0, 1), by simp, by decide⟩
  · exact ⟨(0, 1), by simp, by decide⟩

private lemma length_eq_sum_count_fin4 (S : List (Fin 4)) :
    S.length = S.count 0 + S.count 1 + S.count 2 + S.count 3 := by
  induction S with
  | nil => simp
  | cons a S ih =>
    fin_cases a <;> simp [Fin.ext_iff] <;> omega

/-- `noWitnessTwoSCS.toSCSInstance` does not belong to `scsLanguage`. -/
theorem noWitnessSCS_not_mem : noWitnessSCS ∉ scsLanguage := by
  rw [mem_scsLanguage_iff]
  dsimp only [noWitnessSCS, TwoSCSInstance.toSCSInstance, noWitnessTwoSCS]
  rintro ⟨S, hlen, hS⟩
  have hmem : ∀ a : Fin 4,
      ∃ s ∈ ([(0, 1), (1, 0), (2, 3), (3, 2)] : List (Fin 4 × Fin 4)).map
        (fun p ↦ [p.1, p.2]), a ∈ s := by
    intro a
    fin_cases a
    · exact ⟨[0, 1], by simp, by simp⟩
    · exact ⟨[0, 1], by simp, by simp⟩
    · exact ⟨[2, 3], by simp, by simp⟩
    · exact ⟨[2, 3], by simp, by simp⟩
  have hcnt : ∀ a : Fin 4, 1 ≤ S.count a := fun a ↦
    let ⟨s, hs, ha⟩ := hmem a; hS.count_ge_one hs ha
  have h0 := hcnt 0; have h1 := hcnt 1; have h2 := hcnt 2; have h3 := hcnt 3
  have hsum := length_eq_sum_count_fin4 S
  omega

/-- `noWitnessTwoSCS` does not belong to `twoSCSNoUnivLanguage`. -/
theorem noWitnessTwoSCS_not_mem : noWitnessTwoSCS ∉ twoSCSNoUnivLanguage :=
  fun h ↦ noWitnessSCS_not_mem (mem_twoSCSNoUnivLanguage_iff.mp h).2

/-- `yesWitnessSCS` belongs to `scsLanguage`. -/
theorem yesWitnessSCS_mem : yesWitnessSCS ∈ scsLanguage :=
  yesWitnessTwoSCS_mem.2

/-- Non-vacuity: `twoSCSNoUnivLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_twoSCSNoUnivLanguage :
    ∃ I₁ I₂ : TwoSCSInstance, I₁ ∈ twoSCSNoUnivLanguage ∧ I₂ ∉ twoSCSNoUnivLanguage :=
  ⟨yesWitnessTwoSCS, noWitnessTwoSCS, yesWitnessTwoSCS_mem, noWitnessTwoSCS_not_mem⟩

/-- Non-vacuity: `scsLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_scsLanguage :
    ∃ I₁ I₂ : SCSInstance, I₁ ∈ scsLanguage ∧ I₂ ∉ scsLanguage :=
  ⟨yesWitnessSCS, noWitnessSCS, yesWitnessSCS_mem, noWitnessSCS_not_mem⟩

/-! ### Section 4: Polynomial-Time Token Extractors on `encodeTwoSCS` and `toSCSInstance` -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end LocalCombinators

private def twoSCSTokens (I : TwoSCSInstance) : List ℕ :=
  I.numChars :: I.bound :: I.pairs.flatMap fun p ↦ [p.1.1, p.2.1]

private lemma encodeTwoSCS_eq_flatMap_tokens (I : TwoSCSInstance) :
    encodeTwoSCS I = (twoSCSTokens I).flatMap encodeUnaryNat := by
  rw [encodeTwoSCS_def, twoSCSTokens]

private lemma filterMap_false_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).filterMap (fun b ↦ if b then none else some ()) = [()] := by
  rw [encodeUnaryNat_def, List.filterMap_append]
  have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  simp [hrep]

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    rw [List.flatMap_cons, List.filterMap_append, filterMap_false_encodeUnaryNat, ih,
      List.length_cons, unaryUnit_succ, List.singleton_append]

private lemma flatMap_pair_getD {n : ℕ} (ps : List (Fin n × Fin n)) (j : ℕ) :
    (ps.flatMap fun p ↦ [p.1.1, p.2.1]).getD (2 * j) 0 = (ps[j]?.map fun p ↦ p.1.val).getD 0 ∧
    (ps.flatMap fun p ↦ [p.1.1, p.2.1]).getD (2 * j + 1) 0 =
      (ps[j]?.map fun p ↦ p.2.val).getD 0 := by
  induction ps generalizing j with
  | nil => simp
  | cons p ps ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [show 2 * (j + 1) = (2 * j) + 2 by omega,
        show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega]
      exact ih j

private lemma twoSCS_encode_id :
    ComputableInPolyTime encodeTwoSCS (id : List Bool → List Bool) encodeTwoSCS :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Decoding `I.numChars` from `encodeTwoSCS I` is computable in polynomial time. -/
theorem computableInPolyTime_numChars_twoSCS :
    ComputableInPolyTime encodeTwoSCS unaryUnit (fun I ↦ I.numChars) :=
  ((twoSCS_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeTwoSCS_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    rfl

/-- Decoding `I.bound` from `encodeTwoSCS I` is computable in polynomial time. -/
theorem computableInPolyTime_bound_twoSCS :
    ComputableInPolyTime encodeTwoSCS unaryUnit (fun I ↦ I.bound) :=
  ((twoSCS_encode_id.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeTwoSCS_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    rfl

/-- Decoding the pair count `I.pairs.length` from `encodeTwoSCS I` is computable in poly time. -/
theorem computableInPolyTime_numPairs_twoSCS :
    ComputableInPolyTime encodeTwoSCS unaryUnit (fun I ↦ I.pairs.length) := by
  have htok : ComputableInPolyTime encodeTwoSCS unaryUnit (fun I ↦ 2 + 2 * I.pairs.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun I ↦ by
        rw [encodeTwoSCS_eq_flatMap_tokens, filterMap_false_flatMap_encodeUnaryNat]
        congr 1
        simp [twoSCSTokens, List.length_flatMap, List.map_const', List.sum_replicate]
        omega
  exact (pdiv (psub htok (pconst 2)) (pconst 2)).of_eq fun I ↦ by omega

private lemma computableInPolyTime_pairToken (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeTwoSCS unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeTwoSCS p.1) (2 * p.2 + off)) :=
  ((pfst.comp twoSCS_encode_id).prodMk
    (padd (pmul (pconst 2) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken

/-- Extracting the first character index of pair `j` from `encodeTwoSCS I` (`0` if out of range). -/
theorem computableInPolyTime_pairFst_twoSCS :
    ComputableInPolyTime (encodeProdList encodeTwoSCS unaryUnit) unaryUnit
      (fun p ↦ (p.1.pairs[p.2]?.map fun q ↦ q.1.val).getD 0) :=
  (computableInPolyTime_pairToken 2).of_eq fun ⟨I, j⟩ ↦ by
    rw [encodeTwoSCS_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    simp only [twoSCSTokens, List.getD_cons_succ]
    exact (flatMap_pair_getD I.pairs j).1

/-- Extracting the second character index of pair `j` from `encodeTwoSCS I`
(`0` if out of range). -/
theorem computableInPolyTime_pairSnd_twoSCS :
    ComputableInPolyTime (encodeProdList encodeTwoSCS unaryUnit) unaryUnit
      (fun p ↦ (p.1.pairs[p.2]?.map fun q ↦ q.2.val).getD 0) :=
  (computableInPolyTime_pairToken 3).of_eq fun ⟨I, j⟩ ↦ by
    rw [encodeTwoSCS_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
    simp only [twoSCSTokens, List.getD_cons_succ]
    exact (flatMap_pair_getD I.pairs j).2

private lemma flatMap_range_eq_map_pairs (I : TwoSCSInstance) :
    (List.range I.pairs.length).flatMap (fun j ↦
      encodeUnaryNat ((I.pairs[j]?.map fun q ↦ q.1.val).getD 0 + 1) ++
        encodeUnaryNat ((I.pairs[j]?.map fun q ↦ q.2.val).getD 0 + 1) ++
        encodeUnaryNat 0) =
    (I.pairs.flatMap fun p ↦ [p.1.1 + 1, p.2.1 + 1, 0]).flatMap encodeUnaryNat := by
  have h1 : (List.range I.pairs.length).flatMap (fun j ↦
      encodeUnaryNat ((I.pairs[j]?.map fun q ↦ q.1.val).getD 0 + 1) ++
        encodeUnaryNat ((I.pairs[j]?.map fun q ↦ q.2.val).getD 0 + 1) ++
        encodeUnaryNat 0) =
      I.pairs.flatMap (fun p ↦
        encodeUnaryNat (p.1.1 + 1) ++ encodeUnaryNat (p.2.1 + 1) ++ encodeUnaryNat 0) := by
    have hfin : (List.finRange I.pairs.length).map Fin.val = List.range I.pairs.length :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [← hfin, List.flatMap_map]
    have hzip : I.pairs = (List.finRange I.pairs.length).map fun j ↦ I.pairs[j.1]'j.2 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    conv_rhs => rw [hzip, List.flatMap_map]
    refine List.flatMap_congr fun j _ ↦ ?_
    simp
  rw [h1, List.flatMap_assoc]
  exact List.flatMap_congr fun p _ ↦ by simp [List.append_assoc]

/-- The canonical embedding `TwoSCSInstance.toSCSInstance` is computable in polynomial time from
`encodeTwoSCS` to `encodeSCS`. -/
theorem computableInPolyTime_toSCSInstance :
    ComputableInPolyTime encodeTwoSCS encodeSCS TwoSCSInstance.toSCSInstance := by
  have hhdr := papp (computableInPolyTime_numChars_twoSCS.comp computableInPolyTime_encodeUnaryNat)
    (computableInPolyTime_bound_twoSCS.comp computableInPolyTime_encodeUnaryNat)
  have hchunk := papp
    (papp ((padd computableInPolyTime_pairFst_twoSCS (pconst 1)).comp
        computableInPolyTime_encodeUnaryNat)
      ((padd computableInPolyTime_pairSnd_twoSCS (pconst 1)).comp
        computableInPolyTime_encodeUnaryNat))
    (pconst (eb := (id : List Bool → List Bool)) (encodeUnaryNat 0))
  have hbody := computableInPolyTime_numPairs_twoSCS.build_flatMap_bool hchunk
  refine (papp hhdr hbody).of_encode_eq fun I ↦ ?_
  rw [encodeSCS_def, TwoSCSInstance.toSCSInstance_def]
  simp only [List.flatMap_cons, List.flatMap_map, ← List.append_assoc]
  congr 1
  dsimp only [Function.comp_apply]
  rw [flatMap_range_eq_map_pairs I, List.flatMap_assoc, List.flatMap_assoc]
  exact List.flatMap_congr fun p _ ↦ by simp

end PaperLib.Computability
