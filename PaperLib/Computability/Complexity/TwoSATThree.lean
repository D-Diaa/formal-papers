module

public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Completeness
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import PaperLib.Computability.Complexity.LogSpaceRange
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Logics.Propositional.CNF.Vars
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Occurrence `2SAT` and Logarithmic-Space Occurrence Splitting

`2SAT_k` (`PaperLib.Computability.TwoSATBounded k`) is the restriction of propositional `2SAT`
(`Cslib.Complexity.TwoSAT`) to conjunctive normal form formulas in which every propositional
variable has at most `k` total literal occurrences (`φ.vars.count v ≤ k`), with `TwoSATThree`
(`2SAT_3`) denoting the `k = 3` case.

Using the logarithmic-space range combinators of `PaperLib.Computability.LogSpaceRange`, we prove:
1. Formula variable lists (`CNF.vars`), distinct variable counts (`CNF.numVars`), clause-width
   checks, and variable-occurrence bounds are all computable in logarithmic space on `encCNF`.
2. Occurrence splitting (`PaperLib.Computability.splitTwoSAT`), which replaces the `L = |φ.vars|`
   literal occurrences of a `2CNF` formula `φ` by fresh variables `0, …, L - 1` and links all
   occurrences of each original variable in a directed binary implication cycle, is computable in
   logarithmic space (`computableInLogSpace_splitTwoSAT`), preserves satisfiability, produces at
   most `3` occurrences per variable, and satisfies `(splitTwoSAT φ).numVars = φ.vars.length` and
   `(splitTwoSAT φ).length = φ.length + φ.vars.length`.
3. For every `k ≥ 3`, `TwoSATBounded k` is `NL`-complete under logarithmic-space many-one
   reductions (`twoSATBounded_logSpaceComplete`).

## Main definitions

* `PaperLib.Computability.TwoSATBounded`: satisfiable `2CNF` formulas with at most `k` literal
  occurrences per variable.
* `PaperLib.Computability.TwoSATThree`: `TwoSATBounded 3` (`2SAT_3`).
* `PaperLib.Computability.isTwoCNF`, `PaperLib.Computability.hasNoEmptyClause`,
  `PaperLib.Computability.isTwoCNFBounded`: Boolean syntax predicates computable in logarithmic
  space.
* `PaperLib.Computability.nextOcc`, `PaperLib.Computability.replacedClauses`,
  `PaperLib.Computability.cycleClauses`, `PaperLib.Computability.splitTwoSAT`: logarithmic-space
  occurrence splitting into `2CNF_3`.

## Main results

* `PaperLib.Computability.computableInLogSpace_vars`,
  `PaperLib.Computability.computableInLogSpace_numVars`: variable-occurrence lists and distinct
  variable counts in logarithmic space.
* `PaperLib.Computability.computableInLogSpace_isTwoCNF`,
  `PaperLib.Computability.computableInLogSpace_hasNoEmptyClause`,
  `PaperLib.Computability.computableInLogSpace_isTwoCNFBounded`: syntactic guards in logarithmic
  space.
* `PaperLib.Computability.computableInLogSpace_splitTwoSAT`: `splitTwoSAT` is computable in
  logarithmic space on `encCNF`.
* `PaperLib.Computability.splitTwoSAT_mem_TwoSATThree_iff`: `splitTwoSAT φ ∈ TwoSATThree ↔
  φ ∈ TwoSAT`.
* `PaperLib.Computability.numVars_splitTwoSAT`, `PaperLib.Computability.length_splitTwoSAT`,
  `PaperLib.Computability.length_vars_le_mul_numVars`: exact variable and clause counts of
  `splitTwoSAT` and occurrence-bounded variable-to-literal bounds.
* `PaperLib.Computability.twoSATBounded_mem_NL`,
  `PaperLib.Computability.twoSATBounded_logSpaceHard`,
  `PaperLib.Computability.twoSATBounded_logSpaceComplete`: `NL`-completeness of `2SAT_k` for
  every `k ≥ 3`.

## References

* C. H. Papadimitriou, *Computational Complexity*, Addison-Wesley, 1994, Proposition 9.3 and
  Theorem 16.3 (`ISBN 978-0-201-53082-7`).
* N. D. Jones, Y. E. Lien, and W. T. Laaser, "New problems complete for nondeterministic log
  space", *Mathematical Systems Theory* 10 (1976), 1–17 (`doi:10.1007/BF01683259`).
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

/-! ### 1. Bounded-Occurrence `2SAT` -/

/-- **`2SAT_k`**: satisfiable `2CNF` formulas over `ℕ` in which every variable has at most `k`
total literal occurrences (counting both positive and negative literals, with multiplicity). -/
def TwoSATBounded (k : ℕ) : Set (CNF ℕ) :=
  {φ | (∀ c ∈ φ, c.length ≤ 2) ∧ (∀ v, φ.vars.count v ≤ k) ∧ φ.Satisfiable}

/-- **`2SAT_3`**: satisfiable `2CNF` formulas in which every variable occurs at most `3` times. -/
abbrev TwoSATThree : Set (CNF ℕ) := TwoSATBounded 3

theorem mem_TwoSATBounded {k : ℕ} {φ : CNF ℕ} :
    φ ∈ TwoSATBounded k ↔
      (∀ c ∈ φ, c.length ≤ 2) ∧ (∀ v, φ.vars.count v ≤ k) ∧ φ.Satisfiable :=
  Iff.rfl

theorem twoSATBounded_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    TwoSATBounded k₁ ⊆ TwoSATBounded k₂ :=
  fun _ ⟨hw, ho, hs⟩ ↦ ⟨hw, fun v ↦ (ho v).trans h, hs⟩

theorem twoSATBounded_subset_TwoSAT (k : ℕ) : TwoSATBounded k ⊆ TwoSAT :=
  fun _ ⟨hw, _, hs⟩ ↦ ⟨hw, hs⟩

/-- In any formula where every variable occurs at most `k` times, the total number of literal
occurrences is at most `k * φ.numVars`. -/
theorem length_vars_le_mul_numVars {k : ℕ} {φ : CNF ℕ} (h : ∀ v, φ.vars.count v ≤ k) :
    φ.vars.length ≤ k * φ.numVars := by
  have hp : φ.distinctVars.Perm φ.vars.dedup :=
    (List.perm_ext_iff_of_nodup (CNF.nodup_distinctVars φ) (List.nodup_dedup _)).2
      fun v ↦ by simp [CNF.mem_distinctVars]
  have hsum : (φ.distinctVars.map fun v ↦ φ.vars.count v).sum = φ.vars.length := by
    rw [(hp.map _).sum_eq, List.sum_map_count_dedup_eq_length]
  rw [← hsum, ← CNF.length_distinctVars]
  calc (φ.distinctVars.map fun v ↦ φ.vars.count v).sum
      ≤ (φ.distinctVars.map fun _ ↦ k).sum :=
        List.sum_le_sum fun v _ ↦ h v
    _ = k * φ.distinctVars.length := by simp [Nat.mul_comm]

/-- In any formula without the empty clause, the number of clauses is at most the number of
literal occurrences `φ.vars.length`. -/
theorem length_le_length_vars_of_nil_notMem {φ : CNF ℕ} (hnil : [] ∉ φ) :
    φ.length ≤ φ.vars.length := by
  rw [CNF.length_vars]
  calc φ.length
      = (φ.map fun _ ↦ 1).sum := by simp
    _ ≤ (φ.map List.length).sum := by
        refine List.sum_le_sum fun c hc ↦ ?_
        exact List.length_pos_iff.mpr fun he ↦ hnil (he ▸ hc)

/-! ### 2. Logarithmic-Space Formula Queries and Size Parameters -/

/-- Encoding of a literal `(v, b) : Literal ℕ` matching `Cslib.Complexity.encCNF`. -/
abbrev encLiteral : Literal ℕ ↪ List Bool := encPair encNat encBool

/-- Encoding of a clause `Clause ℕ` matching `Cslib.Complexity.encCNF`. -/
abbrev encClause : Clause ℕ ↪ List Bool := encList encLiteral

private lemma map_range_getElem?_getD {α : Type*} (l : List α) (d : α) :
    ((List.range l.length).map fun i ↦ (l[i]?).getD d) = l :=
  List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
    have hi : i < l.length := by simpa using hi₁
    simp [List.getElem?_eq_getElem hi]

/-- Flattening a `CNF ℕ` formula into its list of literal occurrences is computable in logarithmic
space. -/
theorem computableInLogSpace_flattenCNF :
    ComputableInLogSpace (List.flatten (α := Literal ℕ)) encCNF (encList encLiteral) := by
  have hcl : ComputableInLogSpace (fun p : CNF ℕ × ℕ ↦ (p.1[p.2]?).getD [])
      (encPair encCNF encUnary) encClause :=
    (ComputableInLogSpace.optionGetD []).comp (ComputableInLogSpace.getElem? encClause)
  refine (computableInLogSpace_flatMap_range ComputableInLogSpace.listLength hcl).congr_fun
    fun φ ↦ ?_
  rw [List.flatMap_def, map_range_getElem?_getD φ []]

/-- Computing the variable-occurrence list `φ.vars` of a `CNF ℕ` formula in logarithmic space. -/
theorem computableInLogSpace_vars :
    ComputableInLogSpace (CNF.vars (V := ℕ)) encCNF (encList encNat) := by
  have hlitVar : ComputableInLogSpace
      (fun p : List (Literal ℕ) × ℕ ↦ ((p.1[p.2]?).getD (0, false)).1)
      (encPair (encList encLiteral) encUnary) encNat :=
    (ComputableInLogSpace.fst encNat encBool).comp
      ((ComputableInLogSpace.optionGetD (0, false)).comp
        (ComputableInLogSpace.getElem? encLiteral))
  have hmap : ComputableInLogSpace (List.map Prod.fst) (encList encLiteral) (encList encNat) :=
    (computableInLogSpace_map_range ComputableInLogSpace.listLength hlitVar).congr_fun fun ls ↦ by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hi : i < ls.length := by simpa using hi₁
      simp [List.getElem?_eq_getElem hi]
  exact hmap.comp computableInLogSpace_flattenCNF

private def isFirstOccAt (vs : List ℕ) (i : ℕ) : Bool :=
  (List.range i).all fun j ↦ !decide ((vs[j]?).getD 0 = (vs[i]?).getD 0)

private lemma countP_isFirstOccAt_eq_card_toFinset (vs : List ℕ) :
    (List.range vs.length).countP (isFirstOccAt vs) = vs.toFinset.card := by
  classical
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  refine Finset.card_bij (fun i _ ↦ (vs[i]?).getD 0) (fun i hi ↦ ?_)
    (fun i₁ h₁ i₂ h₂ heq ↦ ?_) fun v hv ↦ ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi ⊢
    rw [List.getElem?_eq_getElem hi.1]
    exact List.getElem_mem hi.1
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, isFirstOccAt,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h₁ h₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (h₂.2 i₁ hlt)
    · rfl
    · exact absurd heq.symm (h₁.2 i₂ hgt)
  · simp only [List.mem_toFinset] at hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    have hex : ∃ i, i < vs.length ∧ (vs[i]?).getD 0 = vs[idx] :=
      ⟨idx, hidx, by simp [List.getElem?_eq_getElem hidx]⟩
    set i₀ := Nat.find hex
    obtain ⟨hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex
    refine ⟨i₀, ?_, hi₀_eq⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, isFirstOccAt,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨hi₀_lt, fun j hj hjeq ↦ ?_⟩
    exact Nat.find_min hex hj ⟨lt_trans hj hi₀_lt, hjeq.trans hi₀_eq⟩

/-- Computing the number of distinct variables `φ.numVars` of a `CNF ℕ` formula in unary
(`encUnary`) in logarithmic space. -/
theorem computableInLogSpace_numVars :
    ComputableInLogSpace (CNF.numVars (V := ℕ)) encCNF encUnary := by
  have hlookup : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ (p.1[p.2]?).getD 0)
      (encPair (encList encNat) encUnary) encNat :=
    (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem? encNat)
  have hq_vs := (ComputableInLogSpace.fst (encList encNat) encUnary).comp
    (ComputableInLogSpace.fst (encPair (encList encNat) encUnary) encUnary)
  have hq_i := (ComputableInLogSpace.snd (encList encNat) encUnary).comp
    (ComputableInLogSpace.fst (encPair (encList encNat) encUnary) encUnary)
  have hq_j := ComputableInLogSpace.snd (encPair (encList encNat) encUnary) encUnary
  have hneq : ComputableInLogSpace
      (fun q : (List ℕ × ℕ) × ℕ ↦
        !decide (((q.1.1[q.2]?).getD 0) = ((q.1.1[q.1.2]?).getD 0)))
      (encPair (encPair (encList encNat) encUnary) encUnary) encBool :=
    (ComputableInLogSpace.of_finite (encIn := encBool) Bool.not).comp
      (computableInLogSpace_decideEq
        (hlookup.comp (ComputableInLogSpace.pair hq_vs hq_j))
        (hlookup.comp (ComputableInLogSpace.pair hq_vs hq_i)))
  have hfirst : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ isFirstOccAt p.1 p.2)
      (encPair (encList encNat) encUnary) encBool :=
    computableInLogSpace_all_range (ComputableInLogSpace.snd (encList encNat) encUnary) hneq
  have hcount : ComputableInLogSpace (fun vs : List ℕ ↦ vs.toFinset.card)
      (encList encNat) encUnary :=
    (computableInLogSpace_countP_range ComputableInLogSpace.listLength hfirst).congr_fun
      fun vs ↦ (countP_isFirstOccAt_eq_card_toFinset vs).symm
  exact hcount.comp computableInLogSpace_vars

/-- Boolean test checking whether every clause of `φ` has width at most `2`. -/
def isTwoCNF (φ : CNF ℕ) : Bool :=
  (List.range φ.length).all fun i ↦ decide (((φ[i]?).getD []).length ≤ 2)

@[simp]
theorem isTwoCNF_nil : isTwoCNF [] = true := by
  rfl

theorem isTwoCNF_eq_true_iff {φ : CNF ℕ} :
    isTwoCNF φ = true ↔ ∀ c ∈ φ, c.length ≤ 2 := by
  simp only [isTwoCNF, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h c hc ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    simpa [List.getElem?_eq_getElem hi] using h i hi
  · rw [List.getElem?_eq_getElem hi]
    exact h φ[i] (List.getElem_mem hi)

/-- `isTwoCNF` is computable in logarithmic space on `encCNF`. -/
theorem computableInLogSpace_isTwoCNF :
    ComputableInLogSpace isTwoCNF encCNF encBool := by
  have hcl : ComputableInLogSpace (fun p : CNF ℕ × ℕ ↦ (p.1[p.2]?).getD [])
      (encPair encCNF encUnary) encClause :=
    (ComputableInLogSpace.optionGetD []).comp (ComputableInLogSpace.getElem? encClause)
  exact computableInLogSpace_all_range ComputableInLogSpace.listLength
    (ComputableInLogSpace.unaryLeConst 2 (ComputableInLogSpace.listLength.comp hcl))

/-- Boolean test checking that `φ` does not contain the empty clause `[]`. -/
def hasNoEmptyClause (φ : CNF ℕ) : Bool :=
  (List.range φ.length).all fun i ↦ decide (1 ≤ ((φ[i]?).getD []).length)

@[simp]
theorem hasNoEmptyClause_nil : hasNoEmptyClause [] = true := by
  rfl

theorem hasNoEmptyClause_eq_true_iff {φ : CNF ℕ} :
    hasNoEmptyClause φ = true ↔ [] ∉ φ := by
  simp only [hasNoEmptyClause, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h hnil ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hnil
    have := h i hi
    simp [List.getElem?_eq_getElem hi, heq] at this
  · rw [List.getElem?_eq_getElem hi]
    exact List.length_pos_iff.mpr fun he ↦ h (he ▸ List.getElem_mem hi)

/-- `hasNoEmptyClause` is computable in logarithmic space on `encCNF`. -/
theorem computableInLogSpace_hasNoEmptyClause :
    ComputableInLogSpace hasNoEmptyClause encCNF encBool := by
  have hcl : ComputableInLogSpace (fun p : CNF ℕ × ℕ ↦ (p.1[p.2]?).getD [])
      (encPair encCNF encUnary) encClause :=
    (ComputableInLogSpace.optionGetD []).comp (ComputableInLogSpace.getElem? encClause)
  exact computableInLogSpace_all_range ComputableInLogSpace.listLength
    (ComputableInLogSpace.unaryLe (ComputableInLogSpace.const 1)
      (ComputableInLogSpace.listLength.comp hcl))

/-- Boolean test checking whether `φ` is a `2CNF` formula in which every variable has at most `k`
total literal occurrences. -/
def isTwoCNFBounded (k : ℕ) (φ : CNF ℕ) : Bool :=
  isTwoCNF φ &&
    (List.range φ.vars.length).all fun i ↦
      decide (((List.range φ.vars.length).countP fun j ↦
        decide ((φ.vars[j]?).getD 0 = (φ.vars[i]?).getD 0)) ≤ k)

private lemma countP_range_eq_count (vs : List ℕ) (v : ℕ) :
    ((List.range vs.length).countP fun j ↦ decide ((vs[j]?).getD 0 = v)) = vs.count v := by
  conv_rhs => rw [← map_range_getElem?_getD vs 0]
  rw [List.count_eq_countP, List.countP_map]
  congr 1

theorem isTwoCNFBounded_eq_true_iff {k : ℕ} {φ : CNF ℕ} :
    isTwoCNFBounded k φ = true ↔ (∀ c ∈ φ, c.length ≤ 2) ∧ ∀ v, φ.vars.count v ≤ k := by
  simp only [isTwoCNFBounded, Bool.and_eq_true, isTwoCNF_eq_true_iff, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h i hi ↦ ?_⟩
  · by_cases hv : v ∈ φ.vars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hi' := h i hi
      rwa [List.getElem?_eq_getElem hi, Option.getD_some, countP_range_eq_count] at hi'
    · simp [List.count_eq_zero.mpr hv]
  · rw [countP_range_eq_count]
    exact h _

/-- `isTwoCNFBounded k` is computable in logarithmic space for every `k : ℕ`. -/
theorem computableInLogSpace_isTwoCNFBounded (k : ℕ) :
    ComputableInLogSpace (isTwoCNFBounded k) encCNF encBool := by
  have hlookup : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ (p.1[p.2]?).getD 0)
      (encPair (encList encNat) encUnary) encNat :=
    (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem? encNat)
  have hq_φ := (ComputableInLogSpace.fst encCNF encUnary).comp
    (ComputableInLogSpace.fst (encPair encCNF encUnary) encUnary)
  have hq_i := (ComputableInLogSpace.snd encCNF encUnary).comp
    (ComputableInLogSpace.fst (encPair encCNF encUnary) encUnary)
  have hq_j := ComputableInLogSpace.snd (encPair encCNF encUnary) encUnary
  have hvars_q := computableInLogSpace_vars.comp hq_φ
  have heq : ComputableInLogSpace
      (fun q : (CNF ℕ × ℕ) × ℕ ↦
        decide ((((q.1.1).vars[q.2]?).getD 0) = (((q.1.1).vars[q.1.2]?).getD 0)))
      (encPair (encPair encCNF encUnary) encUnary) encBool :=
    computableInLogSpace_decideEq
      (hlookup.comp (ComputableInLogSpace.pair hvars_q hq_j))
      (hlookup.comp (ComputableInLogSpace.pair hvars_q hq_i))
  have hcnt : ComputableInLogSpace
      (fun p : CNF ℕ × ℕ ↦
        (List.range p.1.vars.length).countP fun j ↦
          decide ((p.1.vars[j]?).getD 0 = (p.1.vars[p.2]?).getD 0))
      (encPair encCNF encUnary) encUnary :=
    computableInLogSpace_countP_range
      (ComputableInLogSpace.listLength.comp
        (computableInLogSpace_vars.comp (ComputableInLogSpace.fst encCNF encUnary)))
      heq
  have hall := computableInLogSpace_all_range
    (ComputableInLogSpace.listLength.comp computableInLogSpace_vars)
    (ComputableInLogSpace.unaryLeConst k hcnt)
  exact ComputableInLogSpace.bool_and computableInLogSpace_isTwoCNF hall

/-! ### 3. Logarithmic-Space Occurrence Splitting into `2SAT_3` -/

private def occAfter (vs : List ℕ) (i : ℕ) : List ℕ :=
  (List.range vs.length).filter fun j ↦
    decide (i < j) && decide ((vs[j]?).getD 0 = (vs[i]?).getD 0)

private def occAll (vs : List ℕ) (i : ℕ) : List ℕ :=
  (List.range vs.length).filter fun j ↦ decide ((vs[j]?).getD 0 = (vs[i]?).getD 0)

/-- Cyclic successor of occurrence index `i < vs.length` among all positions sharing the variable
`(vs[i]?).getD 0`: the next occurrence strictly after `i`,
  or the first occurrence when `i` is last. -/
def nextOcc (vs : List ℕ) (i : ℕ) : ℕ :=
  if (occAfter vs i).isEmpty then (occAll vs i).headD i else (occAfter vs i).headD i

private lemma headD_mem_of_not_isEmpty {l : List ℕ} {d : ℕ} (h : l.isEmpty = false) :
    l.headD d ∈ l := by
  cases l with
  | nil => simp at h
  | cons a rest => simp

private lemma headD_le_of_mem_filter_range {n d x : ℕ} {p : ℕ → Bool}
    (hx : x ∈ (List.range n).filter p) :
    ((List.range n).filter p).headD d ≤ x := by
  have hpw : ((List.range n).filter p).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter p
  cases h : (List.range n).filter p with
  | nil => rw [h] at hx; cases hx
  | cons a rest =>
    rw [h] at hpw hx
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpw).1 x hmem |>.le

private lemma nextOcc_lt_and_eq {vs : List ℕ} {i : ℕ} (hi : i < vs.length) :
    nextOcc vs i < vs.length ∧ (vs[nextOcc vs i]?).getD 0 = (vs[i]?).getD 0 := by
  unfold nextOcc
  by_cases hemp : (occAfter vs i).isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hi_mem : i ∈ occAll vs i := by
      simp [occAll, hi]
    have hne : (occAll vs i).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr fun hnil ↦ by simp [hnil] at hi_mem
    have hmem := headD_mem_of_not_isEmpty (d := i) hne
    simp only [occAll, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    exact hmem
  · have hne : (occAfter vs i).isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hmem := headD_mem_of_not_isEmpty (d := i) hne
    simp only [occAfter, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hmem
    exact ⟨hmem.1, hmem.2.2⟩

private lemma nextOcc_injOn_range (vs : List ℕ) :
    ∀ i₁ ∈ List.range vs.length, ∀ i₂ ∈ List.range vs.length,
      nextOcc vs i₁ = nextOcc vs i₂ → i₁ = i₂ := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [List.mem_range] at hi₁ hi₂
  have h₁ := nextOcc_lt_and_eq hi₁
  have h₂ := nextOcc_lt_and_eq hi₂
  have hv : (vs[i₁]?).getD 0 = (vs[i₂]?).getD 0 := by
    rw [← h₁.2, heq, h₂.2]
  have step_contradiction {a b : ℕ} (ha : a < vs.length) (hb : b < vs.length)
      (hab : a < b) (hvab : (vs[a]?).getD 0 = (vs[b]?).getD 0)
      (hn : nextOcc vs a = nextOcc vs b) : False := by
    have hb_after : b ∈ occAfter vs a := by
      simp [occAfter, hb, hab, hvab]
    have hne_a : (occAfter vs a).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr fun hnil ↦ by simp [hnil] at hb_after
    have hna_eq : nextOcc vs a = (occAfter vs a).headD a := by
      simp [nextOcc, hne_a]
    have hna_mem : nextOcc vs a ∈ occAfter vs a := by
      rw [hna_eq]
      exact headD_mem_of_not_isEmpty hne_a
    have hna_gt : a < nextOcc vs a := by
      simp only [occAfter, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hna_mem
      exact hna_mem.2.1
    have hna_le : nextOcc vs a ≤ b := by
      rw [hna_eq]
      exact headD_le_of_mem_filter_range hb_after
    by_cases hemp_b : (occAfter vs b).isEmpty = true
    · have hnb_eq : nextOcc vs b = (occAll vs b).headD b := by simp [nextOcc, hemp_b]
      have ha_all : a ∈ occAll vs b := by
        rw [occAll, List.mem_filter]
        exact ⟨List.mem_range.mpr ha, decide_eq_true hvab⟩
      have hnb_le : (occAll vs b).headD b ≤ a := headD_le_of_mem_filter_range ha_all
      rw [hn, hnb_eq] at hna_gt
      omega
    · have hne_b : (occAfter vs b).isEmpty = false := Bool.eq_false_iff.mpr hemp_b
      have hnb_eq : nextOcc vs b = (occAfter vs b).headD b := by simp [nextOcc, hne_b]
      have hnb_gt : b < (occAfter vs b).headD b := by
        have hm := headD_mem_of_not_isEmpty (d := b) hne_b
        rw [occAfter, List.mem_filter] at hm
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hm.2).1
      rw [hn, hnb_eq] at hna_le
      omega
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact False.elim (step_contradiction hi₁ hi₂ hlt hv heq)
  · rfl
  · exact False.elim (step_contradiction hi₂ hi₁ hgt hv.symm heq.symm)

/-- Total number of literal occurrences in the first `i` clauses of `φ`. -/
def prefixLitCount (φ : CNF ℕ) (i : ℕ) : ℕ :=
  ((List.range i).flatMap fun i' ↦ (φ[i']?).getD []).length

private lemma prefixLitCount_eq_take (φ : CNF ℕ) {i : ℕ} (hi : i ≤ φ.length) :
    prefixLitCount φ i = (CNF.vars (φ.take i)).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi_lt : i < φ.length := Nat.lt_of_succ_le hi
    have htake : φ.take (i + 1) = φ.take i ++ [φ[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt]
      rfl
    rw [prefixLitCount, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, List.getElem?_eq_getElem hi_lt, Option.getD_some,
      show ((List.range i).flatMap fun i' ↦ (φ[i']?).getD []).length = prefixLitCount φ i from rfl,
      ih hi_lt.le, htake, CNF.vars_append, List.length_append]
    simp [CNF.vars]

/-- Clause `i` of `φ` with its literals replaced by fresh variables `prefixLitCount φ i + j`. -/
def replacedClause (φ : CNF ℕ) (i : ℕ) : Clause ℕ :=
  let c := (φ[i]?).getD []
  (List.range c.length).map fun j ↦ (prefixLitCount φ i + j, ((c[j]?).getD (0, false)).2)

/-- All clauses of `φ` with each literal occurrence assigned its flat index `0, …, |φ.vars| - 1`. -/
def replacedClauses (φ : CNF ℕ) : CNF ℕ :=
  (List.range φ.length).map (replacedClause φ)

/-- Binary implication clauses `(i → nextOcc vs i)` linking all occurrences of each variable. -/
def cycleClauses (vs : List ℕ) : CNF ℕ :=
  (List.range vs.length).map fun i ↦ [(i, false), (nextOcc vs i, true)]

/-- Unchecked occurrence-splitting core `replacedClauses φ ++ cycleClauses φ.vars`. -/
def splitTwoSATCore (φ : CNF ℕ) : CNF ℕ :=
  replacedClauses φ ++ cycleClauses φ.vars

/-- Total logarithmic-space reduction from `TwoSAT` to `TwoSATThree`: non-`2CNF` inputs map to
`[[]]`, and `2CNF` inputs have their literal occurrences split via `splitTwoSATCore φ`. -/
def splitTwoSAT (φ : CNF ℕ) : CNF ℕ :=
  if isTwoCNF φ then splitTwoSATCore φ else [[]]

@[simp]
theorem splitTwoSAT_nil : splitTwoSAT [] = [] := by
  rfl

private lemma length_replacedClauses (φ : CNF ℕ) :
    (replacedClauses φ).length = φ.length := by
  simp [replacedClauses]

private lemma relabel_replacedClauses (φ : CNF ℕ) :
    (replacedClauses φ).relabel (fun idx ↦ (φ.vars[idx]?).getD 0) = φ := by
  refine List.ext_getElem (by simp [CNF.relabel, replacedClauses]) fun i hi₁ hi₂ ↦ ?_
  simp only [CNF.relabel, replacedClauses, List.getElem_map, List.getElem_range]
  have hpre : prefixLitCount φ i = (CNF.vars (φ.take i)).length := prefixLitCount_eq_take φ hi₂.le
  have hsplit : φ.vars =
      CNF.vars (φ.take i) ++ φ[i].map Prod.fst ++ CNF.vars (φ.drop (i + 1)) := by
    have hphi : φ = φ.take i ++ [φ[i]] ++ φ.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i φ, List.drop_eq_getElem_cons hi₂]
      simp
    conv_lhs => rw [hphi]
    rw [CNF.vars_append, CNF.vars_append]
    simp [CNF.vars]
  refine List.ext_getElem (by simp [Clause.relabel, replacedClause, List.getElem?_eq_getElem hi₂])
    fun j hj₁ hj₂ ↦ ?_
  simp only [Clause.relabel, replacedClause, List.getElem?_eq_getElem hi₂, Option.getD_some,
    List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hj₂, Prod.map_apply, id_eq]
  have hvar : φ.vars[prefixLitCount φ i + j]? = some (φ[i][j]).1 := by
    rw [hsplit, hpre, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hj₂])]
    simp [List.getElem?_eq_getElem hj₂]
  rw [hvar]
  exact Prod.eta _

private lemma vars_replacedClauses (φ : CNF ℕ) :
    (replacedClauses φ).vars = List.range φ.vars.length := by
  induction φ using List.reverseRecOn with
  | nil => rfl
  | append_singleton φ c ih =>
    have hsplit : replacedClauses (φ ++ [c]) =
        replacedClauses φ ++ [replacedClause (φ ++ [c]) φ.length] := by
      simp only [replacedClauses, List.length_append, List.length_singleton, List.range_succ,
        List.map_append, List.map_singleton]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have hi_lt : i < φ.length := List.mem_range.mp hi
      have hp : prefixLitCount (φ ++ [c]) i = prefixLitCount φ i := by
        rw [prefixLitCount_eq_take _ (by simp; omega), prefixLitCount_eq_take _ hi_lt.le,
          List.take_append_of_le_length hi_lt.le]
      simp [replacedClause, List.getElem?_append_left hi_lt, hp]
    have hlast : (replacedClause (φ ++ [c]) φ.length).map Prod.fst =
        (List.range c.length).map ((CNF.vars φ).length + ·) := by
      have hp : prefixLitCount (φ ++ [c]) φ.length = (CNF.vars φ).length := by
        rw [prefixLitCount_eq_take _ (by simp), List.take_append_of_le_length le_rfl,
          List.take_length]
      simp [replacedClause, hp, Function.comp_def]
    have hsingle : CNF.vars [replacedClause (φ ++ [c]) φ.length] =
        (replacedClause (φ ++ [c]) φ.length).map Prod.fst := by
      simp [CNF.vars]
    have hvars_app : (CNF.vars (φ ++ [c])).length = (CNF.vars φ).length + c.length := by
      simp [CNF.vars]
    rw [hsplit, CNF.vars_append, ih, hsingle, hlast, hvars_app, List.range_add]

private lemma count_vars_cycleClauses (vs : List ℕ) (x : ℕ) :
    (cycleClauses vs).vars.count x = if x < vs.length then 2 else 0 := by
  have hvars_eq : (cycleClauses vs).vars =
      (List.range vs.length).flatMap fun i ↦ [i, nextOcc vs i] := by
    unfold cycleClauses CNF.vars
    induction (List.range vs.length) with
    | nil => rfl
    | cons i is ih => simp [List.flatMap_cons, ← ih]
  have hcount_sum : ((List.range vs.length).flatMap fun i ↦ [i, nextOcc vs i]).count x =
      (List.range vs.length).count x + ((List.range vs.length).map (nextOcc vs)).count x := by
    induction (List.range vs.length) with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.count_append, ih, List.map_cons]
      simp only [List.count_cons, List.count_nil]
      omega
  rw [hvars_eq, hcount_sum]
  have hnodup_map : ((List.range vs.length).map (nextOcc vs)).Nodup :=
    (List.nodup_range).map_on (nextOcc_injOn_range vs)
  by_cases hx : x < vs.length
  · simp only [hx, ↓reduceIte]
    have h1 : (List.range vs.length).count x = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hx)
    have hsurj : x ∈ (List.range vs.length).map (nextOcc vs) := by
      classical
      let f : Fin vs.length → Fin vs.length := fun a ↦
        ⟨nextOcc vs a.1, (nextOcc_lt_and_eq a.2).1⟩
      have hfinj : Function.Injective f := fun a b hab ↦
        Fin.ext (nextOcc_injOn_range vs a.1 (List.mem_range.mpr a.2)
          b.1 (List.mem_range.mpr b.2) (congrArg Fin.val hab))
      obtain ⟨a, ha⟩ := Finite.surjective_of_injective hfinj ⟨x, hx⟩
      exact List.mem_map.mpr ⟨a.1, List.mem_range.mpr a.2, congrArg Fin.val ha⟩
    have h2 : ((List.range vs.length).map (nextOcc vs)).count x = 1 :=
      List.count_eq_one_of_mem hnodup_map hsurj
    omega
  · simp only [hx, ↓reduceIte]
    have h1 : (List.range vs.length).count x = 0 :=
      List.count_eq_zero.mpr (by simp [hx])
    have h2 : ((List.range vs.length).map (nextOcc vs)).count x = 0 := by
      refine List.count_eq_zero.mpr fun hmem ↦ hx ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      exact (nextOcc_lt_and_eq (List.mem_range.mp hi)).1
    omega

private lemma count_vars_splitTwoSATCore (φ : CNF ℕ) (x : ℕ) :
    (splitTwoSATCore φ).vars.count x = if x < φ.vars.length then 3 else 0 := by
  rw [splitTwoSATCore, CNF.vars_append, List.count_append, vars_replacedClauses,
    count_vars_cycleClauses]
  by_cases hx : x < φ.vars.length
  · have h1 : (List.range φ.vars.length).count x = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hx)
    simp [hx, h1]
  · have h1 : (List.range φ.vars.length).count x = 0 :=
      List.count_eq_zero.mpr (by simp [hx])
    simp [hx, h1]

private lemma eval_cycleClauses_agree {vs : List ℕ} {τ : ℕ → Bool}
    (hτ : (cycleClauses vs).eval τ = true) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < vs.length) (hi₂ : i₂ < vs.length)
    (hv : (vs[i₁]?).getD 0 = (vs[i₂]?).getD 0) :
    τ i₁ = τ i₂ := by
  have hstep : ∀ i < vs.length, τ i = true → τ (nextOcc vs i) = true := by
    intro i hi hti
    have hcl := (CNF.eval_eq_true_iff τ (cycleClauses vs)).mp hτ
      [(i, false), (nextOcc vs i, true)]
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simpa [Clause.eval, Literal.eval, hti] using hcl
  have hmono : ∀ d a b, b - a = d → a ≤ b → b < vs.length →
      (vs[a]?).getD 0 = (vs[b]?).getD 0 → τ a = true → τ b = true := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b hd hab hb hvab hta
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hta
      · have hb_after : b ∈ occAfter vs a := by
          simp [occAfter, hb, hlt, hvab]
        have hne : (occAfter vs a).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr fun hnil ↦ by simp [hnil] at hb_after
        have hna_eq : nextOcc vs a = (occAfter vs a).headD a := by simp [nextOcc, hne]
        have hna_mem : nextOcc vs a ∈ occAfter vs a := by
          rw [hna_eq]; exact headD_mem_of_not_isEmpty hne
        have hna_gt : a < nextOcc vs a := by
          simp only [occAfter, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hna_mem
          exact hna_mem.2.1
        have hna_le : nextOcc vs a ≤ b := by
          rw [hna_eq]; exact headD_le_of_mem_filter_range hb_after
        have ha_lt : a < vs.length := lt_trans hlt hb
        have hna_v := (nextOcc_lt_and_eq ha_lt).2
        exact ih (b - nextOcc vs a) (by omega) (nextOcc vs a) b rfl hna_le hb
          (hna_v.trans hvab) (hstep a ha_lt hta)
  have hex_last : ∀ d a, vs.length - a = d → a < vs.length →
      ∃ m < vs.length, a ≤ m ∧ (vs[m]?).getD 0 = (vs[a]?).getD 0 ∧
        (occAfter vs m).isEmpty = true := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a hd ha
      by_cases hemp : (occAfter vs a).isEmpty = true
      · exact ⟨a, ha, le_rfl, rfl, hemp⟩
      · have hne : (occAfter vs a).isEmpty = false := Bool.eq_false_iff.mpr hemp
        have hmem := headD_mem_of_not_isEmpty (d := a) hne
        set j := (occAfter vs a).headD a
        simp only [occAfter, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hmem
        obtain ⟨m, hm_lt, hjm, hvm, hemp_m⟩ :=
          ih (vs.length - j) (by omega) j rfl hmem.1
        exact ⟨m, hm_lt, le_trans hmem.2.1.le hjm, hvm.trans hmem.2.2, hemp_m⟩
  have himp : ∀ a b, a < vs.length → b < vs.length →
      (vs[a]?).getD 0 = (vs[b]?).getD 0 → τ a = true → τ b = true := by
    intro a b ha hb hvab hta
    obtain ⟨m, hm_lt, ham, hvm, hemp_m⟩ := hex_last (vs.length - a) a rfl ha
    have htm : τ m = true := hmono (m - a) a m rfl ham hm_lt hvm.symm hta
    have hnm_eq : nextOcc vs m = (occAll vs m).headD m := by simp [nextOcc, hemp_m]
    have hb_all : b ∈ occAll vs m := by
      rw [occAll, List.mem_filter]
      exact ⟨List.mem_range.mpr hb, decide_eq_true (hvab.symm.trans hvm.symm)⟩
    have hnm_le : nextOcc vs m ≤ b := by
      rw [hnm_eq]; exact headD_le_of_mem_filter_range hb_all
    have htnm : τ (nextOcc vs m) = true := hstep m hm_lt htm
    have hvnm : (vs[nextOcc vs m]?).getD 0 = (vs[b]?).getD 0 :=
      ((nextOcc_lt_and_eq hm_lt).2).trans (hvm.trans hvab)
    exact hmono (b - nextOcc vs m) (nextOcc vs m) b rfl hnm_le hb hvnm htnm
  exact Bool.eq_iff_iff.mpr ⟨himp i₁ i₂ hi₁ hi₂ hv, himp i₂ i₁ hi₂ hi₁ hv.symm⟩

private lemma satisfiable_splitTwoSATCore_iff (φ : CNF ℕ) :
    (splitTwoSATCore φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    rw [splitTwoSATCore, CNF.eval_append, Bool.and_eq_true] at hτ
    classical
    let σ : ℕ → Bool := fun v ↦
      if h : ∃ i < φ.vars.length, (φ.vars[i]?).getD 0 = v then τ (Classical.choose h) else false
    refine ⟨σ, ?_⟩
    have hrel := relabel_replacedClauses φ
    rw [← hrel, CNF.eval_relabel]
    refine (CNF.eval_congr fun idx hidx ↦ ?_).trans hτ.1
    rw [vars_replacedClauses, List.mem_range] at hidx
    have hex : ∃ i < φ.vars.length, (φ.vars[i]?).getD 0 = (φ.vars[idx]?).getD 0 :=
      ⟨idx, hidx, rfl⟩
    change σ ((φ.vars[idx]?).getD 0) = τ idx
    simp only [σ, dite_eq_left hex]
    exact eval_cycleClauses_agree hτ.2 (Classical.choose_spec hex).1 hidx
      (Classical.choose_spec hex).2
  · rintro ⟨σ, hσ⟩
    let τ : ℕ → Bool := fun idx ↦ σ ((φ.vars[idx]?).getD 0)
    refine ⟨τ, ?_⟩
    rw [splitTwoSATCore, CNF.eval_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have hrel := relabel_replacedClauses φ
      have heval : (replacedClauses φ).eval τ = φ.eval σ := by
        conv_rhs => rw [← hrel]
        rw [CNF.eval_relabel]
        rfl
      exact heval.trans hσ
    · rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hi
      have hnxt := nextOcc_lt_and_eq hi
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval, τ, hnxt.2]
      cases σ ((φ.vars[i]?).getD 0) <;> rfl

/-- `splitTwoSAT φ` belongs to `TwoSATThree` if and only if `φ` belongs to `TwoSAT`. -/
theorem splitTwoSAT_mem_TwoSATThree_iff (φ : CNF ℕ) :
    splitTwoSAT φ ∈ TwoSATThree ↔ φ ∈ TwoSAT := by
  unfold splitTwoSAT
  by_cases hw : isTwoCNF φ = true
  · simp only [hw, ↓reduceIte]
    have hw' : ∀ c ∈ φ, c.length ≤ 2 := isTwoCNF_eq_true_iff.mp hw
    have hw_out : ∀ c ∈ splitTwoSATCore φ, c.length ≤ 2 := by
      intro c hc
      rcases List.mem_append.mp hc with hc₁ | hc₂
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc₁
        rw [List.mem_range] at hi
        simpa [replacedClause, List.getElem?_eq_getElem hi] using hw' φ[i] (List.getElem_mem hi)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc₂
        simp
    have ho_out : ∀ v, (splitTwoSATCore φ).vars.count v ≤ 3 := by
      intro v
      rw [count_vars_splitTwoSATCore]
      split_ifs <;> omega
    exact ⟨fun ⟨_, _, hs⟩ ↦ ⟨hw', (satisfiable_splitTwoSATCore_iff φ).mp hs⟩,
           fun ⟨_, hs⟩ ↦ ⟨hw_out, ho_out, (satisfiable_splitTwoSATCore_iff φ).mpr hs⟩⟩
  · have hw_false : isTwoCNF φ = false := Bool.eq_false_iff.mpr hw
    simp only [hw_false, Bool.false_eq_true, ↓reduceIte]
    have hnot_two : φ ∉ TwoSAT := fun h ↦ hw (isTwoCNF_eq_true_iff.mpr h.1)
    have hnot_three : ([[]] : CNF ℕ) ∉ TwoSATThree :=
      fun h ↦ CNF.not_satisfiable_of_nil_mem (by simp) h.2.2
    simp [hnot_two, hnot_three]

/-- For every `2CNF` formula `φ`, `splitTwoSAT φ` has `φ.vars.length` distinct variables. -/
theorem numVars_splitTwoSAT {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) :
    (splitTwoSAT φ).numVars = φ.vars.length := by
  rw [splitTwoSAT, ite_eq_left (isTwoCNF_eq_true_iff.mpr hφ)]
  have hfinset : (splitTwoSATCore φ).vars.toFinset = Finset.range φ.vars.length := by
    ext x
    simp only [List.mem_toFinset, ← List.count_pos_iff, count_vars_splitTwoSATCore,
      Finset.mem_range]
    split_ifs with hx <;> omega
  rw [CNF.numVars, hfinset, Finset.card_range]

/-- For non-`2CNF` formulas, `splitTwoSAT φ = [[]]` has `0` variables. -/
theorem numVars_splitTwoSAT_le (φ : CNF ℕ) :
    (splitTwoSAT φ).numVars ≤ φ.vars.length := by
  by_cases hφ : ∀ c ∈ φ, c.length ≤ 2
  · exact (numVars_splitTwoSAT hφ).le
  · have hw : isTwoCNF φ = false :=
      Bool.eq_false_iff.mpr fun h ↦ hφ (isTwoCNF_eq_true_iff.mp h)
    simp [splitTwoSAT, hw, CNF.numVars, CNF.vars]

/-- For every `2CNF` formula `φ`, `splitTwoSAT φ` has `φ.length + φ.vars.length` clauses. -/
theorem length_splitTwoSAT {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) :
    (splitTwoSAT φ).length = φ.length + φ.vars.length := by
  rw [splitTwoSAT, ite_eq_left (isTwoCNF_eq_true_iff.mpr hφ), splitTwoSATCore, List.length_append,
    length_replacedClauses]
  simp [cycleClauses]

private lemma computableInLogSpace_nextOcc :
    ComputableInLogSpace (fun p : List ℕ × ℕ ↦ nextOcc p.1 p.2)
      (encPair (encList encNat) encUnary) encUnary := by
  have hlookup : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ (p.1[p.2]?).getD 0)
      (encPair (encList encNat) encUnary) encNat :=
    (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem? encNat)
  have hq_vs := (ComputableInLogSpace.fst (encList encNat) encUnary).comp
    (ComputableInLogSpace.fst (encPair (encList encNat) encUnary) encUnary)
  have hq_i := (ComputableInLogSpace.snd (encList encNat) encUnary).comp
    (ComputableInLogSpace.fst (encPair (encList encNat) encUnary) encUnary)
  have hq_j := ComputableInLogSpace.snd (encPair (encList encNat) encUnary) encUnary
  have heq_ji := computableInLogSpace_decideEq
    (hlookup.comp (ComputableInLogSpace.pair hq_vs hq_j))
    (hlookup.comp (ComputableInLogSpace.pair hq_vs hq_i))
  have hlt_ij := ComputableInLogSpace.unaryLt hq_i hq_j
  have hlen_p := ComputableInLogSpace.listLength.comp
    (ComputableInLogSpace.fst (encList encNat) encUnary)
  have hafter : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ occAfter p.1 p.2)
      (encPair (encList encNat) encUnary) (encList encUnary) :=
    computableInLogSpace_filter_range hlen_p (ComputableInLogSpace.bool_and hlt_ij heq_ji)
  have hall : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ occAll p.1 p.2)
      (encPair (encList encNat) encUnary) (encList encUnary) :=
    computableInLogSpace_filter_range hlen_p heq_ji
  have hisEmpty : ComputableInLogSpace (List.isEmpty (α := ℕ)) (encList encUnary) encBool :=
    (ComputableInLogSpace.unaryEq ComputableInLogSpace.listLength
      (ComputableInLogSpace.const 0)).congr_fun fun l ↦ by cases l <;> rfl
  have hemp : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ (occAfter p.1 p.2).isEmpty)
      (encPair (encList encNat) encUnary) encBool :=
    hisEmpty.comp hafter
  have hheadD_var : ComputableInLogSpace (fun r : List ℕ × ℕ ↦ r.1.headD r.2)
      (encPair (encList encUnary) encUnary) encUnary :=
    (ComputableInLogSpace.ite
      (hisEmpty.comp (ComputableInLogSpace.fst (encList encUnary) encUnary))
      (ComputableInLogSpace.snd (encList encUnary) encUnary)
      ((ComputableInLogSpace.listHeadD 0).comp
        (ComputableInLogSpace.fst (encList encUnary) encUnary))).congr_fun
      fun ⟨l, _⟩ ↦ by cases l <;> rfl
  have hp_i := ComputableInLogSpace.snd (encList encNat) encUnary
  exact (ComputableInLogSpace.ite hemp
    (hheadD_var.comp (ComputableInLogSpace.pair hall hp_i))
    (hheadD_var.comp (ComputableInLogSpace.pair hafter hp_i))).congr_fun fun ⟨vs, i⟩ ↦ by
      unfold nextOcc
      cases h1 : occAfter vs i <;> cases h2 : occAll vs i <;> simp [h1, h2]

/-- `splitTwoSAT` is computable in logarithmic space (`ComputableInLogSpace splitTwoSAT encCNF
encCNF`). -/
theorem computableInLogSpace_splitTwoSAT :
    ComputableInLogSpace splitTwoSAT encCNF encCNF := by
  have hcl : ComputableInLogSpace (fun p : CNF ℕ × ℕ ↦ (p.1[p.2]?).getD [])
      (encPair encCNF encUnary) encClause :=
    (ComputableInLogSpace.optionGetD []).comp (ComputableInLogSpace.getElem? encClause)
  have hpre : ComputableInLogSpace (fun p : CNF ℕ × ℕ ↦ prefixLitCount p.1 p.2)
      (encPair encCNF encUnary) encUnary := by
    have hinner := hcl.comp (ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst encCNF encUnary).comp
        (ComputableInLogSpace.fst (encPair encCNF encUnary) encUnary))
      (ComputableInLogSpace.snd (encPair encCNF encUnary) encUnary))
    exact (ComputableInLogSpace.listLength.comp
      (computableInLogSpace_flatMap_range
        (ComputableInLogSpace.snd encCNF encUnary) hinner)).congr_fun fun _ ↦ rfl
  have hrepCl : ComputableInLogSpace (fun p : CNF ℕ × ℕ ↦ replacedClause p.1 p.2)
      (encPair encCNF encUnary) encClause := by
    have hq_p := ComputableInLogSpace.fst (encPair encCNF encUnary) encUnary
    have hq_j := ComputableInLogSpace.snd (encPair encCNF encUnary) encUnary
    have hvar := ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryAdd (hpre.comp hq_p) hq_j)
    have hlit_opt := (ComputableInLogSpace.getElem? encLiteral).comp
      (ComputableInLogSpace.pair (hcl.comp hq_p) hq_j)
    have hlit := (ComputableInLogSpace.optionGetD ((0, false) : Literal ℕ)).comp hlit_opt
    have hsgn := (ComputableInLogSpace.snd encNat encBool).comp hlit
    exact computableInLogSpace_map_range (ComputableInLogSpace.listLength.comp hcl)
      ((ComputableInLogSpace.pair hvar hsgn).congr_fun fun _ ↦ rfl)
  have hrepAll : ComputableInLogSpace replacedClauses encCNF encCNF :=
    computableInLogSpace_map_range ComputableInLogSpace.listLength hrepCl
  have hcyc : ComputableInLogSpace (fun vs : List ℕ ↦ cycleClauses vs)
      (encList encNat) encCNF := by
    have hi_bin : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ p.2)
        (encPair (encList encNat) encUnary) encNat :=
      ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.snd (encList encNat) encUnary)
    have hnxt_bin : ComputableInLogSpace (fun p : List ℕ × ℕ ↦ nextOcc p.1 p.2)
        (encPair (encList encNat) encUnary) encNat :=
      ComputableInLogSpace.unaryToBinary computableInLogSpace_nextOcc
    have hlit1 := ComputableInLogSpace.pair hi_bin (ComputableInLogSpace.const (encMid :=
      encBool) false)
    have hlit2 := ComputableInLogSpace.pair hnxt_bin (ComputableInLogSpace.const (encMid :=
      encBool) true)
    have htwoCl : ComputableInLogSpace
        (fun p : List ℕ × ℕ ↦ [(p.2, false), (nextOcc p.1 p.2, true)])
        (encPair (encList encNat) encUnary) encClause :=
      ComputableInLogSpace.listCons hlit1 (ComputableInLogSpace.listSingleton.comp hlit2)
    exact computableInLogSpace_map_range ComputableInLogSpace.listLength htwoCl
  have hcore : ComputableInLogSpace splitTwoSATCore encCNF encCNF :=
    ComputableInLogSpace.listAppend hrepAll (hcyc.comp computableInLogSpace_vars)
  exact ComputableInLogSpace.ite computableInLogSpace_isTwoCNF hcore
    (ComputableInLogSpace.const [[]])

/-! ### 4. `NL`-Completeness of `2SAT_k` for `k ≥ 3` -/

/-- For every `k : ℕ`, `TwoSATBounded k` reduces to `TwoSAT` in logarithmic space. -/
theorem logSpaceReducible_TwoSATBounded_TwoSAT (k : ℕ) :
    LogSpaceReducible encCNF encCNF (TwoSATBounded k) TwoSAT := by
  refine ⟨fun φ ↦ if isTwoCNFBounded k φ then φ else [[]],
    ComputableInLogSpace.ite (computableInLogSpace_isTwoCNFBounded k)
      ComputableInLogSpace.id (ComputableInLogSpace.const [[]]), fun φ ↦ ?_⟩
  by_cases hb : isTwoCNFBounded k φ = true
  · obtain ⟨hw, ho⟩ := isTwoCNFBounded_eq_true_iff.mp hb
    simp only [hb, ↓reduceIte]
    exact ⟨fun ⟨_, _, hs⟩ ↦ ⟨hw, hs⟩, fun ⟨_, hs⟩ ↦ ⟨hw, ho, hs⟩⟩
  · have hbf : isTwoCNFBounded k φ = false := Bool.eq_false_iff.mpr hb
    have hnot : φ ∉ TwoSATBounded k :=
      fun ⟨hw, ho, _⟩ ↦ hb (isTwoCNFBounded_eq_true_iff.mpr ⟨hw, ho⟩)
    have hnil : ([[]] : CNF ℕ) ∉ TwoSAT :=
      fun ⟨_, hs⟩ ↦ CNF.not_satisfiable_of_nil_mem (by simp) hs
    simp [hbf, hnot, hnil]

/-- **`TwoSATBounded k ∈ NL`** for every `k : ℕ`. -/
theorem twoSATBounded_mem_NL (k : ℕ) : TwoSATBounded k ∈ NL encCNF :=
  (logSpaceReducible_TwoSATBounded_TwoSAT k).mem_NL TwoSAT.mem_NL

/-- `TwoSAT` reduces to `TwoSATBounded k` in logarithmic space for every `k ≥ 3`. -/
theorem logSpaceReducible_TwoSAT_TwoSATBounded {k : ℕ} (hk : 3 ≤ k) :
    LogSpaceReducible encCNF encCNF TwoSAT (TwoSATBounded k) := by
  refine ⟨splitTwoSAT, computableInLogSpace_splitTwoSAT, fun φ ↦ ?_⟩
  constructor
  · intro hφ
    exact twoSATBounded_mono hk ((splitTwoSAT_mem_TwoSATThree_iff φ).mpr hφ)
  · intro hsplit
    by_cases hw : ∀ c ∈ φ, c.length ≤ 2
    · have h3 : splitTwoSAT φ ∈ TwoSATThree := by
        refine ⟨hsplit.1, fun v ↦ ?_, hsplit.2.2⟩
        rw [splitTwoSAT, ite_eq_left (isTwoCNF_eq_true_iff.mpr hw), count_vars_splitTwoSATCore]
        split_ifs <;> omega
      exact (splitTwoSAT_mem_TwoSATThree_iff φ).mp h3
    · have hwf : isTwoCNF φ = false :=
        Bool.eq_false_iff.mpr fun h ↦ hw (isTwoCNF_eq_true_iff.mp h)
      rw [splitTwoSAT, hwf] at hsplit
      exact False.elim (CNF.not_satisfiable_of_nil_mem (by simp) hsplit.2.2)

/-- **`TwoSATBounded k` is `NL`-hard** for every `k ≥ 3`. -/
theorem twoSATBounded_logSpaceHard {k : ℕ} (hk : 3 ≤ k) :
    LogSpaceHard NL encCNF (TwoSATBounded k) :=
  TwoSAT.logSpaceHard.trans (logSpaceReducible_TwoSAT_TwoSATBounded hk)

/-- **`TwoSATBounded k` is `NL`-complete** under logarithmic-space many-one reductions for every
`k ≥ 3`. -/
theorem twoSATBounded_logSpaceComplete {k : ℕ} (hk : 3 ≤ k) :
    LogSpaceComplete NL encCNF (TwoSATBounded k) :=
  ⟨twoSATBounded_mem_NL k, twoSATBounded_logSpaceHard hk⟩

end PaperLib.Computability
