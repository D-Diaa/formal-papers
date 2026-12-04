module

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Sublists

/-!
# The Longest Common Subsequence Problem and Its `NP`-Completeness

An instance of the *Longest Common Subsequence* (`LCS`) decision problem consists of a finite list
of strings `T₁, …, T_r` over `ℕ` together with a target length `ℓ`, asking whether there exists a
string `s` of length at least `ℓ` that is a subsequence (`List.Sublist`) of every `T_i` (Maier
1978; Bodlaender, Downey, Fellows, and Wareham 1995). Under standard Lean axioms, we formalize
`LCSInstance` and `LongestCommonSubsequence`, give a linear-scan subsequence test `isSubseqBool`,
and prove `NP`-membership and `NP`-completeness via a polynomial-time reduction from
`Cslib.Complexity.IndependentSet`.

## Main definitions

* `PaperLib.Complexity.LCSInstance`: an instance `(strings, targetLen)` of Longest Common
  Subsequence.
* `PaperLib.Complexity.encLCSInstance`: canonical binary encoding of `LCSInstance`.
* `PaperLib.Complexity.LongestCommonSubsequence`: the language of satisfiable `LCS` instances.
* `PaperLib.Complexity.subseqMatchedPrefix`, `PaperLib.Complexity.isSubseqBool`: greedy
  left-to-right Boolean test for `List.Sublist`.
* `PaperLib.Complexity.indepSetToLCS`: polynomial-time reduction from `IndependentSet` to
  `LongestCommonSubsequence`.

## Main results

* `PaperLib.Complexity.isSubseqBool_eq_true_iff`: `isSubseqBool s t = true ↔ s <+ t`.
* `PaperLib.Complexity.LongestCommonSubsequence_mem_NP`: `LongestCommonSubsequence ∈ NP`.
* `PaperLib.Complexity.polyTimeReducible_IndependentSet_LCS`: `IndependentSet` reduces in polynomial
  time to `LongestCommonSubsequence`.
* `PaperLib.Complexity.LongestCommonSubsequence_npHard`,
  `PaperLib.Complexity.LongestCommonSubsequence_npComplete`: `LongestCommonSubsequence` is
  `NP`-complete (Maier 1978).

## References

* D. Maier, *The complexity of some problems on subsequences and supersequences*, Journal of the
  ACM 25(2):322–336, 1978, `doi:10.1145/322063.322075`.
* H. L. Bodlaender, R. G. Downey, M. R. Fellows, and H. T. Wareham, *The parameterized complexity
  of sequence alignment and consensus*, Theoretical Computer Science 147(1–2):31–54, 1995,
  `doi:10.1016/0304-3975(94)00251-D`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Problem definition and binary encoding -/

/-- An instance of the *Longest Common Subsequence* decision problem: a finite list of strings
`strings` over alphabet `ℕ` and a target subsequence length `targetLen`. -/
@[ext]
structure LCSInstance where
  /-- The input strings `T₁, …, T_r`. -/
  strings : List (List ℕ)
  /-- The minimum length `ℓ` required of a common subsequence. -/
  targetLen : ℕ
  deriving DecidableEq

instance instInhabitedLCSInstance : Inhabited LCSInstance :=
  ⟨⟨[], 0⟩⟩

/-- Binary encoding of a list of `ℕ`-strings. -/
abbrev encStringList : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Canonical binary encoding of `LCSInstance` as `(strings, targetLen)`. -/
def encLCSInstance : LCSInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encStringList encNat (x.strings, x.targetLen), fun x y h ↦ by
    have h' := (encPair encStringList encNat).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encLCSInstance_apply (x : LCSInstance) :
    encLCSInstance x = encPair encStringList encNat (x.strings, x.targetLen) := by
  rfl

private theorem computableInDegree_lcsFields :
    ComputableInDegree (fun x : LCSInstance ↦ (x.strings, x.targetLen))
      encLCSInstance (encPair encStringList encNat) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `LCSInstance.strings` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lcs_strings {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → LCSInstance} (hf : ComputableInPolyTime f encIn encLCSInstance) :
    ComputableInPolyTime (fun a ↦ (f a).strings) encIn encStringList :=
  (ComputableInDegree.fst' computableInDegree_lcsFields).computableInPolyTime.comp hf

/-- Projecting `LCSInstance.targetLen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lcs_targetLen {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → LCSInstance} (hf : ComputableInPolyTime f encIn encLCSInstance) :
    ComputableInPolyTime (fun a ↦ (f a).targetLen) encIn encNat :=
  (ComputableInDegree.snd' computableInDegree_lcsFields).computableInPolyTime.comp hf

/-- Constructing an `LCSInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lcs_mk {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → List (List ℕ)} {t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encStringList)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨s a, t a⟩ : LCSInstance)) encIn encLCSInstance :=
  (hs.prod ht).of_enc_eq fun _ ↦ rfl

/-- **The Longest Common Subsequence problem**: instances `(strings, targetLen)` admitting a string
`s` of length at least `targetLen` that is a subsequence of every `t ∈ strings`. -/
def LongestCommonSubsequence : Set LCSInstance :=
  {x | ∃ s : List ℕ, x.targetLen ≤ s.length ∧ ∀ t ∈ x.strings, s <+ t}

/-- Membership characterization for `LongestCommonSubsequence`. -/
theorem mem_LongestCommonSubsequence_iff {x : LCSInstance} :
    x ∈ LongestCommonSubsequence ↔
      ∃ s : List ℕ, x.targetLen ≤ s.length ∧ ∀ t ∈ x.strings, s <+ t :=
  Iff.rfl

/-! ### Greedy polynomial-time subsequence test -/

private def stepSubseqMatch (s : List ℕ) (m c : ℕ) : ℕ :=
  if decide (m < s.length) && (s.getD m 0 == c) then m + 1 else m

/-- Length of the longest prefix of `s` matched greedily left-to-right in `t`. -/
def subseqMatchedPrefix (s t : List ℕ) : ℕ :=
  t.foldl (stepSubseqMatch s) 0

/-- Executable Boolean test checking whether `s` is a subsequence (`List.Sublist`) of `t`. -/
def isSubseqBool (s t : List ℕ) : Bool :=
  decide (subseqMatchedPrefix s t = s.length)

private theorem foldl_stepSubseqMatch_eq_iff (s t : List ℕ) {m : ℕ} (hm : m ≤ s.length) :
    t.foldl (stepSubseqMatch s) m = s.length ↔ s.drop m <+ t := by
  induction t generalizing m with
  | nil =>
    simp only [List.foldl_nil, List.sublist_nil, List.drop_eq_nil_iff]
    omega
  | cons c ts ih =>
    simp only [List.foldl_cons, stepSubseqMatch]
    by_cases hlt : m < s.length
    · have hdrop : s.drop m = s[m] :: s.drop (m + 1) := List.drop_eq_getElem_cons hlt
      have hget : s.getD m 0 = s[m] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hget]
      by_cases heq : s[m] = c
      · subst heq
        simp only [decide_eq_true hlt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [ih (by omega), hdrop, List.cons_sublist_cons]
      · simp only [decide_eq_true hlt, beq_false_of_ne heq, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, ih hm]
        rw [hdrop]
        exact ⟨fun h ↦ h.cons _, fun h ↦ h.of_cons_of_ne heq⟩
    · have hmeq : m = s.length := by omega
      subst hmeq
      simp only [lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        ih le_rfl, List.drop_length, List.nil_sublist]

/-- **`isSubseqBool` decides `List.Sublist`**. -/
theorem isSubseqBool_eq_true_iff (s t : List ℕ) : isSubseqBool s t = true ↔ s <+ t := by
  unfold isSubseqBool subseqMatchedPrefix
  rw [decide_eq_true_eq]
  simpa using foldl_stepSubseqMatch_eq_iff s t (Nat.zero_le s.length)

/-- `subseqMatchedPrefix` is computable in polynomial time with unary output. -/
@[fun_prop]
theorem computableInPolyTime_subseqMatchedPrefix :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ subseqMatchedPrefix p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encUnary := by
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encUnary) (encP := encList encNat)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ ↦ 0) (step := stepSubseqMatch)
    (growth := fun _ ↦ 1)
    (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.const 0)
    ?_
    (PolyBounded.const 1)
    fun _ state _ _ ↦ ?_
  · unfold stepSubseqMatch
    have hget : ComputableInPolyTime
        (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1.getD p.1.2 0)
        (encPair (encPair (encList encNat) encUnary) encNat) encNat :=
      ComputableInPolyTime.listGetDWithInput (encA := encNat) (by fun_prop) (by fun_prop) 0
    polytime
  · unfold stepSubseqMatch
    split_ifs <;> simp

/-- `isSubseqBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isSubseqBool {γ : Type} {encIn : γ ↪ List Bool}
    {s t : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn (encList encNat))
    (ht : ComputableInPolyTime t encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ isSubseqBool (s a) (t a)) encIn encBool := by
  have hm := computableInPolyTime_subseqMatchedPrefix.comp (hs.prod ht)
  have hlen : ComputableInPolyTime (fun a ↦ (s a).length) encIn encUnary := by fun_prop
  have heq : (fun a ↦ isSubseqBool (s a) (t a)) =
      fun a ↦ subseqMatchedPrefix (s a) (t a) == (s a).length := by
    funext a
    simp [isSubseqBool, beq_eq_decide]
  rw [heq]
  exact ComputableInPolyTime.unary_beq hm hlen

/-! ### Membership in `NP` -/

private def checkLCSWitness (p : LCSInstance × List ℕ) : Bool :=
  p.1.strings.isEmpty ||
    (decide (p.1.targetLen ≤ p.2.length) && p.1.strings.all fun t ↦ isSubseqBool p.2 t)

private theorem computableInPolyTime_checkLCSWitness :
    ComputableInPolyTime checkLCSWitness (encPair encLCSInstance (encList encNat)) encBool := by
  let encP := encPair encLCSInstance (encList encNat)
  have hstrs : ComputableInPolyTime (fun p : LCSInstance × List ℕ ↦ p.1.strings)
      encP encStringList := by fun_prop
  have htgt : ComputableInPolyTime (fun p : LCSInstance × List ℕ ↦ p.1.targetLen)
      encP encNat := by fun_prop
  have hs : ComputableInPolyTime (fun p : LCSInstance × List ℕ ↦ p.2)
      encP (encList encNat) := by fun_prop
  have hslen_bin : ComputableInPolyTime (fun p : LCSInstance × List ℕ ↦ p.2.length)
      encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hemp : ComputableInPolyTime (fun p : LCSInstance × List ℕ ↦ p.1.strings.isEmpty)
      encP encBool := by
    have heq : (fun p : LCSInstance × List ℕ ↦ p.1.strings.isEmpty) =
        fun p ↦ decide (p.1.strings.length = 0) := by
      funext p
      cases p.1.strings <;> rfl
    rw [heq]
    polytime
  have hle : ComputableInPolyTime
      (fun p : LCSInstance × List ℕ ↦ decide (p.1.targetLen ≤ p.2.length)) encP encBool := by
    have heq : (fun p : LCSInstance × List ℕ ↦ decide (p.1.targetLen ≤ p.2.length)) =
        fun p ↦ !decide (p.2.length < p.1.targetLen) := by
      funext p
      by_cases h : p.2.length < p.1.targetLen
      · have hle : ¬p.1.targetLen ≤ p.2.length := by omega
        simp [h, hle]
      · have hle : p.1.targetLen ≤ p.2.length := by omega
        simp [h, hle]
    rw [heq]
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hslen_bin htgt)
  have hall : ComputableInPolyTime
      (fun p : LCSInstance × List ℕ ↦ p.1.strings.all fun t ↦ isSubseqBool p.2 t) encP encBool :=
    ComputableInPolyTime.allWithInput hstrs
      (computableInPolyTime_isSubseqBool (hs.comp (ComputableInPolyTime.fst encP (encList encNat)))
        (ComputableInPolyTime.snd encP (encList encNat)))
  exact ComputableInPolyTime.bool_or' hemp (ComputableInPolyTime.bool_and' hle hall)

/-- **`LongestCommonSubsequence ∈ NP`**. -/
theorem LongestCommonSubsequence_mem_NP : LongestCommonSubsequence ∈ NP encLCSInstance := by
  refine mem_NP_of_check (p := Polynomial.X + 2) (Decoder.list Decoder.nat)
    computableInPolyTime_checkLCSWitness ?_ ?_
  · intro x s hchk
    simp only [checkLCSWitness, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff,
      decide_eq_true_eq, List.all_eq_true, isSubseqBool_eq_true_iff] at hchk
    rcases hchk with hemp | ⟨hlen, hall⟩
    · exact ⟨List.replicate x.targetLen 0, by simp, fun t ht ↦ by simp [hemp] at ht⟩
    · exact ⟨s, hlen, hall⟩
  · intro x ⟨s, hlen, hall⟩
    rcases hx : x.strings with _ | ⟨t₀, rest⟩
    · refine ⟨[], ?_, ?_⟩
      · simp [checkLCSWitness, hx]
      · simp only [encList_nil, List.length_nil, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        omega
    · have hsub₀ : s <+ t₀ := hall t₀ (hx ▸ List.mem_cons_self)
      have hlen_s : (encList encNat s).length ≤ (encList encNat t₀).length :=
        length_encList_sublist encNat hsub₀
      have hlen_t₀ : (encList encNat t₀).length ≤ (encStringList x.strings).length := by
        rw [hx, encStringList, encList_cons, List.length_append, length_frame]
        omega
      have hlen_pair : (encStringList x.strings).length ≤ (encLCSInstance x).length := by
        rw [encLCSInstance_apply]
        exact length_le_encPair_left encStringList encNat (x.strings, x.targetLen)
      refine ⟨s, ?_, ?_⟩
      · simp only [checkLCSWitness, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, isSubseqBool_eq_true_iff]
        exact Or.inr ⟨hlen, hall⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
        omega

/-! ### `NP`-hardness and `NP`-completeness via `IndependentSet` -/

private theorem sublist_filter_of_forall {l s : List ℕ} (hs : s <+ l) (p : ℕ → Bool)
    (hp : ∀ x ∈ s, p x = true) : s <+ l.filter p := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    rw [List.filter_cons]
    split_ifs
    · exact (ih hp).cons a
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a List.mem_cons_self
    simp only [List.filter_cons, ha, ↓reduceIte]
    exact (ih fun x hx ↦ hp x (List.mem_cons_of_mem a hx)).cons_cons a

/-- String for an edge `(i, j)` (`i < j < n`): `(V \ {i}) ++ (V \ {j})`, which contains every
strictly increasing vertex sequence except those containing both `i` and `j`. -/
private def edgeForbidString (n i j : ℕ) : List ℕ :=
  ((List.range n).filter fun v ↦ v != i) ++ ((List.range n).filter fun v ↦ v != j)

private theorem sublist_edgeForbidString_iff {n i j : ℕ} (hij : i < j) {s : List ℕ}
    (hs : s <+ List.range n) :
    s <+ edgeForbidString n i j ↔ ¬(i ∈ s ∧ j ∈ s) := by
  unfold edgeForbidString
  constructor
  · intro hsub ⟨hi, hj⟩
    have hpair : s.Pairwise (· < ·) := List.pairwise_lt_range.sublist hs
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨b, hb, hjb⟩ := List.getElem_of_mem hj
    have hab : a < b := by
      rcases lt_or_ge a b with hlt | hge
      · exact hlt
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · omega
        · have := List.pairwise_iff_getElem.1 hpair b a hb ha hgt
          omega
    have h2 : [s[a], s[b]] <+ s := by
      have hsplit : List.take (a + 1) s ++ List.drop (a + 1) s = s := List.take_append_drop _ _
      have h1 : [s[a]] <+ s.take (a + 1) := by
        rw [List.take_succ_eq_append_getElem ha]
        exact List.sublist_append_right _ _
      have h2' : [s[b]] <+ s.drop (a + 1) := by
        rw [List.singleton_sublist]
        have : s[b] = (s.drop (a + 1))[b - (a + 1)]'(by simp; omega) := by
          simp [Nat.add_sub_of_le hab]
        rw [this]
        exact List.getElem_mem _
      have hcomb_sub : [s[a], s[b]] <+ List.take (a + 1) s ++ List.drop (a + 1) s :=
        h1.append h2'
      rwa [hsplit] at hcomb_sub
    rw [hjb] at h2
    have hcomb := h2.trans hsub
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.1 hcomb
    rcases u₁ with _ | ⟨x, _ | ⟨y, u₁'⟩⟩
    · simp only [List.nil_append] at hu
      subst hu
      have hj_mem : j ∈ (List.range n).filter (fun v ↦ v != j) := hu₂.subset (by simp)
      simp at hj_mem
    · simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, _⟩ := hu
      have hi_mem : s[a] ∈ (List.range n).filter (fun v ↦ v != s[a]) := hu₁.subset (by simp)
      simp at hi_mem
    · simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, _⟩ := hu
      have hi_mem : s[a] ∈ (List.range n).filter (fun v ↦ v != s[a]) := hu₁.subset (by simp)
      simp at hi_mem
  · intro hnot
    by_cases hi : i ∈ s
    · have hj : j ∉ s := fun hj ↦ hnot ⟨hi, hj⟩
      have hsub : s <+ (List.range n).filter (fun v ↦ v != j) :=
        sublist_filter_of_forall hs _ fun v hv ↦ bne_iff_ne.2 fun h ↦ hj (h ▸ hv)
      exact hsub.trans (List.sublist_append_right _ _)
    · have hsub : s <+ (List.range n).filter (fun v ↦ v != i) :=
        sublist_filter_of_forall hs _ fun v hv ↦ bne_iff_ne.2 fun h ↦ hi (h ▸ hv)
      exact hsub.trans (List.sublist_append_left _ _)

/-- Strings constructed for an `IndependentSet` instance on `V = G.distinctVertices`: the base
range `0, …, |V| - 1` together with `edgeForbidString |V| i j` for each adjacent pair `i < j`. -/
private def indepSetStrings (G : Graph) (V : List ℕ) : List (List ℕ) :=
  let n := V.length
  List.range n ::
    ((List.range n).flatMap fun i ↦
      ((List.range n).filter fun j ↦
        decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j ↦
        edgeForbidString n i j)

/-- **Polynomial-time reduction from `IndependentSet` to `LongestCommonSubsequence`**. -/
def indepSetToLCS (x : IndependentSetInstance) : LCSInstance :=
  if decide (min (x.graph.distinctVertices.length + 1) x.m ≤
      x.graph.distinctVertices.length) then
    ⟨indepSetStrings x.graph x.graph.distinctVertices, x.m⟩
  else
    ⟨[[0], [1]], 1⟩

private theorem noLCSInstance_notMem :
    (⟨[[0], [1]], 1⟩ : LCSInstance) ∉ LongestCommonSubsequence := by
  rintro ⟨s, hlen, hall⟩
  have h0 : s <+ [0] := hall [0] (by simp)
  have h1 : s <+ [1] := hall [1] (by simp)
  rcases List.sublist_singleton.1 h0 with rfl | rfl
  · simp at hlen
  · have : (0 : ℕ) ∈ ([1] : List ℕ) := h1.subset (by simp)
    simp at this

/-- Correctness of `indepSetToLCS`. -/
theorem indepSetToLCS_mem_iff (x : IndependentSetInstance) :
    indepSetToLCS x ∈ LongestCommonSubsequence ↔ x ∈ IndependentSet := by
  unfold indepSetToLCS
  set V := x.graph.distinctVertices
  set n := V.length
  by_cases hmn : min (n + 1) x.m ≤ n
  · have hcond : decide (min (n + 1) x.m ≤ n) = true := decide_eq_true hmn
    simp only [hcond, ↓reduceIte, mem_LongestCommonSubsequence_iff]
    rw [mem_IndependentSet_iff]
    constructor
    · rintro ⟨s, hslen, hall⟩
      have hs0 : s <+ List.range n := hall (List.range n) (by simp [indepSetStrings, n])
      let s' := s.take x.m
      have hs'_sub : s' <+ s := List.take_sublist x.m s
      have hs'_len : s'.length = x.m := List.length_take_of_le hslen
      have hs'_range : s' <+ List.range n := hs'_sub.trans hs0
      have hs'_pair : s'.Pairwise (· < ·) := List.pairwise_lt_range.sublist hs'_range
      let chosen : List ℕ := s'.map (V.getD · 0)
      have hchosen_nodup : chosen.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        simp only [chosen, List.length_map] at ha hb
        simp only [chosen, List.getElem_map] at hab
        have hlt_a : s'[a] < n := List.mem_range.1 (hs'_range.subset (List.getElem_mem ha))
        have hlt_b : s'[b] < n := List.mem_range.1 (hs'_range.subset (List.getElem_mem hb))
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_a,
          List.getElem?_eq_getElem hlt_b, Option.getD_some] at hab
        have heq_idx : s'[a] = s'[b] := by
          have := (List.nodup_iff_injective_getElem.1 x.graph.nodup_distinctVertices)
            (a₁ := ⟨s'[a], hlt_a⟩) (a₂ := ⟨s'[b], hlt_b⟩) hab
          exact congrArg Fin.val this
        by_contra hne
        have hne' : a ≠ b := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have := List.pairwise_iff_getElem.1 hs'_pair a b ha hb hlt; omega
        · have := List.pairwise_iff_getElem.1 hs'_pair b a hb ha hgt; omega
      refine ⟨chosen.toFinset, ?_, ⟨?_, ?_⟩⟩
      · intro v hv
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
        have hlt : idx < n := List.mem_range.1 (hs'_range.subset hidx)
        have hmemV : V.getD idx 0 ∈ V := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        exact (x.graph.mem_distinctVertices).1 hmemV
      · intro u hu v hv huv hadj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
        have hi_lt : i < n := List.mem_range.1 (hs'_range.subset hi)
        have hj_lt : j < n := List.mem_range.1 (hs'_range.subset hj)
        have hij_ne : i ≠ j := fun h ↦ huv (by subst h; rfl)
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · have hbool := (x.graph.adjBool_eq_true_iff _ _).2 hadj
          have hmem_edge : edgeForbidString n i j ∈ indepSetStrings x.graph V := by
            simp only [indepSetStrings, List.mem_cons, List.mem_flatMap, List.mem_range,
              List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨i, hi_lt, j, ⟨hj_lt, hij, hbool⟩, rfl⟩
          have hsub_ij := hs'_sub.trans (hall _ hmem_edge)
          exact (sublist_edgeForbidString_iff hij hs'_range).1 hsub_ij ⟨hi, hj⟩
        · have hbool := (x.graph.adjBool_eq_true_iff _ _).2 hadj.symm
          have hmem_edge : edgeForbidString n j i ∈ indepSetStrings x.graph V := by
            simp only [indepSetStrings, List.mem_cons, List.mem_flatMap, List.mem_range,
              List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨j, hj_lt, i, ⟨hi_lt, hji, hbool⟩, rfl⟩
          have hsub_ji := hs'_sub.trans (hall _ hmem_edge)
          exact (sublist_edgeForbidString_iff hji hs'_range).1 hsub_ji ⟨hj, hi⟩
      · rw [List.toFinset_card_of_nodup hchosen_nodup]
        simp [chosen, hs'_len]
    · rintro ⟨T, hTV, hIndep⟩
      have hpair := hIndep.isIndepSet
      have hcard := hIndep.card_eq
      let s : List ℕ := (List.range n).filter fun i ↦ decide (V.getD i 0 ∈ T)
      have hs_sub : s <+ List.range n := List.filter_sublist
      have hs_card : s.length = x.m := by
        have hbij : s.map (V.getD · 0) ~ T.toList := by
          refine List.perm_of_nodup_nodup_toFinset_eq ?_ (Finset.nodup_toList T) ?_
          · rw [List.nodup_iff_injective_getElem]
            intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            simp only [List.length_map] at ha hb
            simp only [List.getElem_map] at hab
            have ha_lt : s[a] < n := List.mem_range.1 (hs_sub.subset (List.getElem_mem ha))
            have hb_lt : s[b] < n := List.mem_range.1 (hs_sub.subset (List.getElem_mem hb))
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
              List.getElem?_eq_getElem hb_lt, Option.getD_some] at hab
            have heq_idx : s[a] = s[b] := by
              have := (List.nodup_iff_injective_getElem.1 x.graph.nodup_distinctVertices)
                (a₁ := ⟨s[a], ha_lt⟩) (a₂ := ⟨s[b], hb_lt⟩) hab
              exact congrArg Fin.val this
            have hs_nodup : s.Nodup := (List.nodup_range).sublist hs_sub
            have hfin := (List.nodup_iff_injective_getElem.1 hs_nodup)
              (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq_idx
            exact Fin.ext (congrArg (fun x : Fin s.length ↦ x.val) hfin)
          · ext v
            simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, s, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            constructor
            · rintro ⟨i, ⟨-, hvT⟩, rfl⟩; exact hvT
            · intro hvT
              have hvV : v ∈ V := (x.graph.mem_distinctVertices).2 (hTV v hvT)
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvV
              refine ⟨i, ⟨hi, ?_⟩, ?_⟩
              · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hvT
              · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have := hbij.length_eq
        rw [List.length_map, Finset.length_toList, hcard] at this
        exact this
      refine ⟨s, hs_card.ge, fun t ht ↦ ?_⟩
      simp only [indepSetStrings, List.mem_cons, List.mem_flatMap, List.mem_range,
        List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with rfl | ⟨i, hi, j, ⟨hj, hij, hbool⟩, rfl⟩
      · exact hs_sub
      · rw [sublist_edgeForbidString_iff hij hs_sub]
        rintro ⟨his, hjs⟩
        simp only [s, List.mem_filter, List.mem_range, decide_eq_true_eq] at his hjs
        have hadj := (x.graph.adjBool_eq_true_iff _ _).1 hbool
        exact hpair his.2 hjs.2 hadj.ne hadj
  · have hcond : decide (min (n + 1) x.m ≤ n) = false := decide_eq_false hmn
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false noLCSInstance_notMem fun hind ↦ ?_
    obtain ⟨T, hTV, hIndep⟩ := mem_IndependentSet_iff.1 hind
    have hsub : T ⊆ V.toFinset := fun v hv ↦
      List.mem_toFinset.2 ((x.graph.mem_distinctVertices).2 (hTV v hv))
    have hcard_le : T.card ≤ V.toFinset.card := Finset.card_le_card hsub
    rw [hIndep.card_eq, List.toFinset_card_of_nodup x.graph.nodup_distinctVertices] at hcard_le
    simp only [V, n] at hmn hcard_le
    omega

/-- `indepSetToLCS` is computable in polynomial time. -/
theorem computableInPolyTime_indepSetToLCS :
    ComputableInPolyTime indepSetToLCS encIndependentSetInstance encLCSInstance := by
  have hg : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph)
      encIndependentSetInstance encGraph := by fun_prop
  have hm : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.m)
      encIndependentSetInstance encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hg
  have hn : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := by fun_prop
  have hn1 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length + 1)
      encIndependentSetInstance encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hk := ComputableInPolyTime.binary_min_unary' hn1 hm
  have hcond : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        decide (min (x.graph.distinctVertices.length + 1) x.m ≤
          x.graph.distinctVertices.length))
      encIndependentSetInstance encBool := by
    polytime
  have hrange_u : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range x.graph.distinctVertices.length)
      encIndependentSetInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  have hrange : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range x.graph.distinctVertices.length)
      encIndependentSetInstance (encList encNat) := by
    have hm_id := ComputableInPolyTime.mapWithInput (f := fun _ n ↦ n) hrange_u
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encIndependentSetInstance encUnary))
    have heq : (fun x : IndependentSetInstance ↦
        (List.range x.graph.distinctVertices.length).map fun n ↦ n) =
        fun x ↦ List.range x.graph.distinctVertices.length := by
      funext x
      simp
    rwa [heq] at hm_id
  have htail : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range x.graph.distinctVertices.length).flatMap fun i ↦
          ((List.range x.graph.distinctVertices.length).filter fun j ↦
            decide (i < j) && x.graph.adjBool (x.graph.distinctVertices.getD i 0)
              (x.graph.distinctVertices.getD j 0)).map fun j ↦
            edgeForbidString x.graph.distinctVertices.length i j)
      encIndependentSetInstance encStringList := by
    refine ComputableInPolyTime.flatMapWithInput hrange_u ?_
    let encP1 := encPair encIndependentSetInstance encUnary
    have hx1 := ComputableInPolyTime.fst encIndependentSetInstance encUnary
    have hi_u := ComputableInPolyTime.snd encIndependentSetInstance encUnary
    have hi_b := ComputableInPolyTime.unary_to_binary.comp hi_u
    have hr1_u := hrange_u.comp hx1
    have hr1 := hrange.comp hx1
    have hV1 := hV.comp hx1
    have hg1 := hg.comp hx1
    have hfilt : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ ↦
          (List.range p.1.graph.distinctVertices.length).filter fun j ↦
            decide (p.2 < j) && p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
              (p.1.graph.distinctVertices.getD j 0))
        encP1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hr1_u ?_
      let encP2 := encPair encP1 encUnary
      have hp1 := ComputableInPolyTime.fst encP1 encUnary
      have hj_u := ComputableInPolyTime.snd encP1 encUnary
      have hi2_u := hi_u.comp hp1
      have hV2 := hV1.comp hp1
      have hg2 := hg1.comp hp1
      have hget_i := ComputableInPolyTime.listGetDWithInput (encA := encNat) hV2 hi2_u 0
      have hget_j := ComputableInPolyTime.listGetDWithInput (encA := encNat) hV2 hj_u 0
      polytime
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encP2 := encPair encP1 encUnary
    have hp1 := ComputableInPolyTime.fst encP1 encUnary
    have hj_b := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP1 encUnary)
    have hi2_b := hi_b.comp hp1
    have hr2 := hr1.comp hp1
    unfold edgeForbidString
    polytime
  have hstrs : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ indepSetStrings x.graph x.graph.distinctVertices)
      encIndependentSetInstance encStringList :=
    (ComputableInPolyTime.cons (encList encNat)).comp (hrange.prod htail)
  have hyes := computableInPolyTime_lcs_mk hstrs hm
  have hno : ComputableInPolyTime (fun _ : IndependentSetInstance ↦ (⟨[[0], [1]], 1⟩ : LCSInstance))
      encIndependentSetInstance encLCSInstance :=
    ComputableInPolyTime.const _
  exact hcond.ite hyes hno

/-- `IndependentSet` is polynomial-time reducible to `LongestCommonSubsequence`. -/
theorem polyTimeReducible_IndependentSet_LCS :
    PolyTimeReducible encIndependentSetInstance encLCSInstance
      IndependentSet LongestCommonSubsequence :=
  ⟨indepSetToLCS, computableInPolyTime_indepSetToLCS, fun x ↦ (indepSetToLCS_mem_iff x).symm⟩

/-- **`LongestCommonSubsequence` is `NP`-hard** (Maier 1978). -/
theorem LongestCommonSubsequence_npHard : NPHard encLCSInstance LongestCommonSubsequence :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_LCS

/-- **`LongestCommonSubsequence` is `NP`-complete** (Maier 1978). -/
theorem LongestCommonSubsequence_npComplete :
    NPComplete encLCSInstance LongestCommonSubsequence :=
  ⟨LongestCommonSubsequence_mem_NP, LongestCommonSubsequence_npHard⟩

-- Non-vacuity benchmark: common subsequence `[1, 3]` of length `2` across three strings.
example : (⟨[[0, 1, 2, 3], [1, 4, 3, 0], [5, 1, 3]], 2⟩ : LCSInstance) ∈
    LongestCommonSubsequence :=
  ⟨[1, 3], by decide, fun t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (isSubseqBool_eq_true_iff [1, 3] [0, 1, 2, 3]).1 (by decide)
    · exact (isSubseqBool_eq_true_iff [1, 3] [1, 4, 3, 0]).1 (by decide)
    · exact (isSubseqBool_eq_true_iff [1, 3] [5, 1, 3]).1 (by decide)⟩

end Complexity

end PaperLib
