module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.BooleanCSPComplexity

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tractable Boolean CSP Classes: Constant-Valid, Horn, and Dual-Horn Solvers

This module defines the six Schaefer tractable Boolean constraint language predicates and proves
polynomial-time solvability (`InP (encodeBoolCSP L) (cspLanguage L)`) for `0`-valid, `1`-valid,
Horn, and dual-Horn languages under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.IsZeroValidLang`,
  `PaperLib.Computability.SchaeferHolantKernel.IsOneValidLang`,
  `PaperLib.Computability.SchaeferHolantKernel.IsHornLang`,
  `PaperLib.Computability.SchaeferHolantKernel.IsDualHornLang`,
  `PaperLib.Computability.SchaeferHolantKernel.IsBijunctiveLang`,
  `PaperLib.Computability.SchaeferHolantKernel.IsAffineLang`: the six Schaefer tractable classes.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.inP_cspLanguage_of_isZeroValid`,
  `PaperLib.Computability.SchaeferHolantKernel.inP_cspLanguage_of_isOneValid`: trivial solvability
  for constant-valid languages.
- `PaperLib.Computability.SchaeferHolantKernel.inP_cspLanguage_of_isHorn`,
  `PaperLib.Computability.SchaeferHolantKernel.inP_cspLanguage_of_isDualHorn`: monotone fixpoint
  propagation for Horn languages and complementation reduction for dual-Horn languages.

## References

- T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978), 216–226,
  doi:10.1145/800133.804350.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 2, ISBN 978-0-521-42426-4.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: The Six Schaefer Tractable Language Predicates -/

/-- `L` is `0`-valid: every constraint relation accepts the all-`false` tuple. -/
def IsZeroValidLang (L : BoolCSPLang) : Prop :=
  ∀ g ∈ L, g.2 (fun _ ↦ false) = true

lemma isZeroValidLang_def (L : BoolCSPLang) :
    IsZeroValidLang L = ∀ g ∈ L, g.2 (fun _ ↦ false) = true := by rfl

@[grind =] lemma isZeroValidLang_iff {L : BoolCSPLang} :
    IsZeroValidLang L ↔ ∀ g ∈ L, g.2 (fun _ ↦ false) = true := by rfl

/-- `L` is `1`-valid: every constraint relation accepts the all-`true` tuple. -/
def IsOneValidLang (L : BoolCSPLang) : Prop :=
  ∀ g ∈ L, g.2 (fun _ ↦ true) = true

lemma isOneValidLang_def (L : BoolCSPLang) :
    IsOneValidLang L = ∀ g ∈ L, g.2 (fun _ ↦ true) = true := by rfl

@[grind =] lemma isOneValidLang_iff {L : BoolCSPLang} :
    IsOneValidLang L ↔ ∀ g ∈ L, g.2 (fun _ ↦ true) = true := by rfl

/-- `L` is Horn (weakly negative): every constraint relation is closed under coordinatewise `&&`. -/
def IsHornLang (L : BoolCSPLang) : Prop :=
  ∀ g ∈ L, ∀ x y : Fin g.1 → Bool,
    g.2 x = true → g.2 y = true → g.2 (fun t ↦ x t && y t) = true

lemma isHornLang_def (L : BoolCSPLang) :
    IsHornLang L =
      ∀ g ∈ L, ∀ x y : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 (fun t ↦ x t && y t) = true := by rfl

@[grind =] lemma isHornLang_iff {L : BoolCSPLang} :
    IsHornLang L ↔
      ∀ g ∈ L, ∀ x y : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 (fun t ↦ x t && y t) = true := by rfl

/-- `L` is dual-Horn (weakly positive): every constraint relation is closed under `||`. -/
def IsDualHornLang (L : BoolCSPLang) : Prop :=
  ∀ g ∈ L, ∀ x y : Fin g.1 → Bool,
    g.2 x = true → g.2 y = true → g.2 (fun t ↦ x t || y t) = true

lemma isDualHornLang_def (L : BoolCSPLang) :
    IsDualHornLang L =
      ∀ g ∈ L, ∀ x y : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 (fun t ↦ x t || y t) = true := by rfl

@[grind =] lemma isDualHornLang_iff {L : BoolCSPLang} :
    IsDualHornLang L ↔
      ∀ g ∈ L, ∀ x y : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 (fun t ↦ x t || y t) = true := by rfl

/-- `L` is bijunctive: every constraint relation is closed under coordinatewise ternary majority. -/
def IsBijunctiveLang (L : BoolCSPLang) : Prop :=
  ∀ g ∈ L, ∀ x y z : Fin g.1 → Bool,
    g.2 x = true → g.2 y = true → g.2 z = true →
    g.2 (fun t ↦ (x t && y t) || (x t && z t) || (y t && z t)) = true

lemma isBijunctiveLang_def (L : BoolCSPLang) :
    IsBijunctiveLang L =
      ∀ g ∈ L, ∀ x y z : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 z = true →
        g.2 (fun t ↦ (x t && y t) || (x t && z t) || (y t && z t)) = true := by rfl

@[grind =] lemma isBijunctiveLang_iff {L : BoolCSPLang} :
    IsBijunctiveLang L ↔
      ∀ g ∈ L, ∀ x y z : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 z = true →
        g.2 (fun t ↦ (x t && y t) || (x t && z t) || (y t && z t)) = true := by rfl

/-- `L` is affine: every constraint relation is closed under ternary parity `x ⊕ y ⊕ z`. -/
def IsAffineLang (L : BoolCSPLang) : Prop :=
  ∀ g ∈ L, ∀ x y z : Fin g.1 → Bool,
    g.2 x = true → g.2 y = true → g.2 z = true →
    g.2 (fun t ↦ xor (xor (x t) (y t)) (z t)) = true

lemma isAffineLang_def (L : BoolCSPLang) :
    IsAffineLang L =
      ∀ g ∈ L, ∀ x y z : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 z = true →
        g.2 (fun t ↦ xor (xor (x t) (y t)) (z t)) = true := by rfl

@[grind =] lemma isAffineLang_iff {L : BoolCSPLang} :
    IsAffineLang L ↔
      ∀ g ∈ L, ∀ x y z : Fin g.1 → Bool,
        g.2 x = true → g.2 y = true → g.2 z = true →
        g.2 (fun t ↦ xor (xor (x t) (y t)) (z t)) = true := by rfl

/-! ### Section 2: Shared Finite-List Combinators and Trivial `0`- and `1`-Valid Cases -/

private def allBoolFuns : (r : ℕ) → List (Fin r → Bool)
  | 0 => [Fin.elim0]
  | r + 1 => (allBoolFuns r).map (Fin.cons false) ++ (allBoolFuns r).map (Fin.cons true)

private lemma mem_allBoolFuns : ∀ {r : ℕ} (f : Fin r → Bool), f ∈ allBoolFuns r
  | 0, f => by
    simp only [allBoolFuns, List.mem_singleton]
    exact funext fun i ↦ Fin.elim0 i
  | r + 1, f => by
    have hcons : f = Fin.cons (f 0) (fun i : Fin r ↦ f i.succ) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons]
    simp only [allBoolFuns, List.mem_append, List.mem_map]
    cases f 0
    · exact Or.inl ⟨fun i ↦ f i.succ, mem_allBoolFuns _, rfl⟩
    · exact Or.inr ⟨fun i ↦ f i.succ, mem_allBoolFuns _, rfl⟩

private lemma computableInPolyTime_all_fixed {α αΓ ι : Type} [Finite αΓ]
    {ea : α → List αΓ} (xs : List ι) (P : ι → α → Bool)
    (hP : ∀ i ∈ xs, ComputableInPolyTime ea encodeBool (P i)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.all fun i ↦ P i x) := by
  induction xs with
  | nil => exact computableInPolyTime_const ea encodeBool true
  | cons i is ih =>
    have hi := hP i (List.mem_cons_self)
    have his := ih fun j hj ↦ hP j (List.mem_cons_of_mem i hj)
    exact (hi.and his).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_any_fixed {α αΓ ι : Type} [Finite αΓ]
    {ea : α → List αΓ} (xs : List ι) (P : ι → α → Bool)
    (hP : ∀ i ∈ xs, ComputableInPolyTime ea encodeBool (P i)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.any fun i ↦ P i x) := by
  induction xs with
  | nil => exact computableInPolyTime_const ea encodeBool false
  | cons i is ih =>
    have hi := hP i (List.mem_cons_self)
    have his := ih fun j hj ↦ hP j (List.mem_cons_of_mem i hj)
    exact (hi.or his).of_eq fun _ ↦ rfl

/-- Polynomial-time solvability for `0`-valid constraint languages. -/
theorem inP_cspLanguage_of_isZeroValid {L : BoolCSPLang} (hL : IsZeroValidLang L) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  have huniv : cspLanguage L = Set.univ := by
    ext Φ
    simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
      BoolCSPInstance.satisfies_def, Set.mem_univ, iff_true]
    exact ⟨fun _ ↦ false, fun c _ ↦ hL L[c.1] (List.getElem_mem c.1.isLt)⟩
  rw [huniv]
  exact InP.univ (encodeBoolCSP L)

/-- Polynomial-time solvability for `1`-valid constraint languages. -/
theorem inP_cspLanguage_of_isOneValid {L : BoolCSPLang} (hL : IsOneValidLang L) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  have huniv : cspLanguage L = Set.univ := by
    ext Φ
    simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
      BoolCSPInstance.satisfies_def, Set.mem_univ, iff_true]
    exact ⟨fun _ ↦ true, fun c _ ↦ hL L[c.1] (List.getElem_mem c.1.isLt)⟩
  rw [huniv]
  exact InP.univ (encodeBoolCSP L)

/-! ### Section 3: Horn Propagation Solver and Dual-Horn Reduction -/

private def hornForcesVar (L : BoolCSPLang) (Φ : BoolCSPInstance L) (w : List Bool) (v : ℕ) :
    Bool :=
  (List.range Φ.clauses.length).any fun j ↦
    (List.finRange L.length).any fun i ↦
      decide (Φ.clauseRelIdx j = i.1) &&
        (List.finRange L[i].1).any fun t ↦
          decide (Φ.clauseArg j t.1 = v) &&
            (allBoolFuns L[i].1).all fun a ↦
              !((List.finRange L[i].1).all (fun s ↦
                  !(w.getD (Φ.clauseArg j s.1) false) || a s) && L[i].2 a) || a t

private def hornStep (L : BoolCSPLang) (Φ : BoolCSPInstance L) (w : List Bool) : List Bool :=
  (List.range Φ.numVars).map fun v ↦ w.getD v false || hornForcesVar L Φ w v

private def hornAssign (L : BoolCSPLang) (Φ : BoolCSPInstance L) : List Bool :=
  iterUnary (fun q ↦ hornStep L q.1.1 q.2) (fun Φ ↦ List.replicate Φ.numVars false) Φ Φ.numVars

private def hornDecider (L : BoolCSPLang) (Φ : BoolCSPInstance L) : Bool :=
  (List.range Φ.clauses.length).all fun j ↦ evalCSPClauseBool L Φ (hornAssign L Φ) j

private lemma length_hornAssign_aux (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    ∀ k, (iterUnary (fun q ↦ hornStep L q.1.1 q.2)
      (fun Φ ↦ List.replicate Φ.numVars false) Φ k).length = Φ.numVars
  | 0 => by simp [iterUnary_zero]
  | k + 1 => by simp [iterUnary_succ, hornStep]

private lemma hornForcesVar_eq_true_iff {L : BoolCSPLang} {Φ : BoolCSPInstance L}
    {w : List Bool} {v : ℕ} :
    hornForcesVar L Φ w v = true ↔
      ∃ (j : ℕ) (hj : j < Φ.clauses.length),
        let c := Φ.clauses[j]'hj
        ∃ t : Fin L[c.1].1, (c.2 t).1 = v ∧
          ∀ a : Fin L[c.1].1 → Bool,
            (∀ s, w.getD (c.2 s).1 false = true → a s = true) → L[c.1].2 a = true → a t = true := by
  simp only [hornForcesVar, List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, not_and]
  constructor
  · rintro ⟨j, hj, i, hrel, t, harg, ha⟩
    rw [BoolCSPInstance.clauseRelIdx_def] at hrel
    simp only [hj, ↓reduceDIte] at hrel
    have hi : i = (Φ.clauses[j]'hj).1 := (Fin.ext hrel).symm
    subst hi
    refine ⟨j, hj, t, ?_, fun a hsub hsat ↦ ?_⟩
    · rw [BoolCSPInstance.clauseArg_def] at harg
      simpa [hj, t.isLt] using harg
    · have h := ha a (mem_allBoolFuns a)
      rcases h with hnot | hat
      · exfalso
        refine hnot (fun s _ ↦ ?_) hsat
        by_cases hb : w.getD (Φ.clauseArg j s.1) false = true
        · right; apply hsub s
          rw [BoolCSPInstance.clauseArg_def] at hb
          simpa [hj, s.isLt] using hb
        · left; exact hb
      · exact hat
  · rintro ⟨j, hj, t, ht, ha⟩
    refine ⟨j, hj, (Φ.clauses[j]'hj).1, by rw [BoolCSPInstance.clauseRelIdx_def]; simp [hj], t,
      by rw [BoolCSPInstance.clauseArg_def]; simp [hj, ht], fun a _ ↦ ?_⟩
    by_cases h1 : (List.finRange L[(Φ.clauses[j]'hj).1].1).all
        (fun s ↦ !(w.getD (Φ.clauseArg j s.1) false) || a s) = true
    · by_cases h2 : L[(Φ.clauses[j]'hj).1].2 a = true
      · right
        refine ha a (fun s hs ↦ ?_) h2
        have hm := (List.all_eq_true.mp h1) s (List.mem_finRange s)
        rw [BoolCSPInstance.clauseArg_def] at hm
        simp only [hj, ↓reduceDIte, s.isLt] at hm
        cases hb : w.getD ((Φ.clauses[j]'hj).2 s).1 false <;> simp_all
      · left; intro _ h2'; exact h2 h2'
    · left; intro h1' _
      refine h1 (List.all_eq_true.mpr fun s _ ↦ ?_)
      rcases h1' s trivial with h | h
      · have hf : w.getD (Φ.clauseArg j s.1) false = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.not_false, Bool.true_or]
      · simp only [h, Bool.or_true]

private lemma foldAnd_spec {r : ℕ} (xs : List (Fin r → Bool)) (x₀ : Fin r → Bool) (t : Fin r) :
    (xs.foldr (fun a b s ↦ a s && b s) x₀) t = true ↔
      (∀ a ∈ xs, a t = true) ∧ x₀ t = true := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Bool.and_eq_true, and_assoc]

private lemma foldAnd_horn {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hhorn : ∀ x y, g x = true → g y = true → g (fun t ↦ x t && y t) = true)
    (xs : List (Fin r → Bool)) (hxs : ∀ a ∈ xs, g a = true) {x₀ : Fin r → Bool}
    (hx₀ : g x₀ = true) :
    g (xs.foldr (fun a b s ↦ a s && b s) x₀) = true := by
  induction xs with
  | nil => exact hx₀
  | cons a xs ih =>
    exact hhorn a _ (hxs a List.mem_cons_self) (ih fun b hb ↦ hxs b (List.mem_cons_of_mem a hb))

private lemma trueCount_lt_of_step {n : ℕ} {w w' : List Bool} (_hw : w.length = n)
    (_hw' : w'.length = n) (hmono : ∀ v < n, w.getD v false = true → w'.getD v false = true)
    {v₀ : ℕ} (hv₀ : v₀ < n) (h0 : w.getD v₀ false = false) (h1 : w'.getD v₀ false = true) :
    ((List.range n).filter fun v ↦ w.getD v false).length + 1 ≤
      ((List.range n).filter fun v ↦ w'.getD v false).length := by
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ w.getD v.1 false = true
  let S' : Finset (Fin n) := Finset.univ.filter fun v ↦ w'.getD v.1 false = true
  have hsub : S ⊂ S' := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
    · simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hmono v.1 v.isLt hv
    · have hm : (⟨v₀, hv₀⟩ : Fin n) ∈ S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [← heq] at hm
      have hm' := (Finset.mem_filter.mp hm).2
      exact Bool.false_ne_true (h0.symm.trans hm')
  have hcard : ∀ (u : List Bool),
      ((List.range n).filter fun v ↦ u.getD v false).length =
        (Finset.univ.filter fun v : Fin n ↦ u.getD v.1 false = true).card := by
    intro u
    have hmap : List.map Fin.val (List.finRange n) = List.range n :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [← hmap, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    congr 1; ext v; simp
  rw [hcard w, hcard w']
  exact Finset.card_lt_card hsub

private lemma all_true_of_filter_length_ge {n : ℕ} {w : List Bool}
    (hlen : ((List.range n).filter fun v ↦ w.getD v false).length ≥ n) :
    ∀ v < n, w.getD v false = true := by
  intro v hv
  by_contra hf
  have hf' : w.getD v false = false := Bool.eq_false_iff.mpr hf
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ w.getD u.1 false = true
  have hcard : ((List.range n).filter fun u ↦ w.getD u false).length = S.card := by
    have hmap : List.map Fin.val (List.finRange n) = List.range n :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [← hmap, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    congr 1; ext u; simp [S]
  have hsub : S ⊂ Finset.univ := by
    refine Finset.ssubset_univ_iff.mpr fun heq ↦ ?_
    have hm : (⟨v, hv⟩ : Fin n) ∈ S := by rw [heq]; exact Finset.mem_univ _
    have hm' := (Finset.mem_filter.mp hm).2
    exact Bool.false_ne_true (hf'.symm.trans hm')
  have hlt := Finset.card_lt_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hlt
  omega

private lemma computableInPolyTime_hornForcesVar (L : BoolCSPLang) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBoolCSP L) (id : List Bool → List Bool)) unaryUnit)
      encodeBool (fun q ↦ hornForcesVar L q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList (encodeBoolCSP L) (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hΦ : ComputableInPolyTime enc2 (encodeBoolCSP L)
      (fun q : ((BoolCSPInstance L × List Bool) × ℕ) × ℕ ↦ q.1.1.1) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_fst _ _)
  have hw : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : ((BoolCSPInstance L × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_snd _ _)
  have hv : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((BoolCSPInstance L × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hj : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((BoolCSPInstance L × List Bool) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hrel := (hΦ.prodMk hj).comp (computableInPolyTime_clauseRelIdx L)
  have hbound : ComputableInPolyTime enc1 unaryUnit
      (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ q.1.1.clauses.length) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_numClauses_csp L)
  refine (hbound.exists_lt (P := fun p ↦
      (List.finRange L.length).any fun i ↦
        decide (p.1.1.1.clauseRelIdx p.2 = i.1) &&
          (List.finRange L[i].1).any fun t ↦
            decide (p.1.1.1.clauseArg p.2 t.1 = p.1.2) &&
              (allBoolFuns L[i].1).all fun a ↦
                !((List.finRange L[i].1).all (fun s ↦
                    !(p.1.1.2.getD (p.1.1.1.clauseArg p.2 s.1) false) || a s) && L[i].2 a) || a t)
      ?_).of_eq fun q ↦ rfl
  refine computableInPolyTime_any_fixed (List.finRange L.length) _ fun i _ ↦ ?_
  have heqi := (hrel.prodMk (computableInPolyTime_const enc2 unaryUnit i.1)).comp
    computableInPolyTime_eq_unary
  refine heqi.and (computableInPolyTime_any_fixed (List.finRange L[i].1) _ fun t _ ↦ ?_)
  have hargt := (hΦ.prodMk hj).comp (computableInPolyTime_clauseArg L t.1)
  have heqv := (hargt.prodMk hv).comp computableInPolyTime_eq_unary
  refine heqv.and (computableInPolyTime_all_fixed (allBoolFuns L[i].1) _ fun a _ ↦ ?_)
  have hall : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ (List.finRange L[i].1).all fun s ↦
        !(q.1.1.2.getD (q.1.1.1.clauseArg q.2 s.1) false) || a s) := by
    refine computableInPolyTime_all_fixed (List.finRange L[i].1) _ fun s _ ↦ ?_
    have hbit := (hw.prodMk ((hΦ.prodMk hj).comp (computableInPolyTime_clauseArg L s.1))).comp
      computableInPolyTime_list_getD
    exact hbit.not.or (computableInPolyTime_const enc2 encodeBool (a s))
  exact (hall.and (computableInPolyTime_const enc2 encodeBool (L[i].2 a))).not.or
    (computableInPolyTime_const enc2 encodeBool (a t))

/-- Polynomial-time solvability for Horn constraint languages (`IsHornLang L`). -/
theorem inP_cspLanguage_of_isHorn {L : BoolCSPLang} (hL : IsHornLang L) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  let step : (BoolCSPInstance L × ℕ) × List Bool → List Bool := fun q ↦ hornStep L q.1.1 q.2
  let init : BoolCSPInstance L → List Bool := fun Φ ↦ List.replicate Φ.numVars false
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc :=
      encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) (id : List Bool → List Bool)
    have hbound : ComputableInPolyTime enc unaryUnit
        (fun q : (BoolCSPInstance L × ℕ) × List Bool ↦ q.1.1.numVars) :=
      (computableInPolyTime_fst _ _).comp
        ((computableInPolyTime_fst _ _).comp (computableInPolyTime_numVars_csp L))
    refine hbound.build_bool_list (f := fun p ↦ p.1.2.getD p.2 false ||
        hornForcesVar L p.1.1.1 p.1.2 p.2) ?_
    let enc' := encodeProdList enc unaryUnit
    have hΦ : ComputableInPolyTime enc' (encodeBoolCSP L) (fun p ↦ p.1.1.1) :=
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
        (computableInPolyTime_fst _ _)
    have hw : ComputableInPolyTime enc' (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
      (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
    have hv : ComputableInPolyTime enc' unaryUnit (fun p ↦ p.2) :=
      computableInPolyTime_snd _ _
    have hbit := (hw.prodMk hv).comp computableInPolyTime_list_getD
    have hforce := ((hΦ.prodMk hw).prodMk hv).comp (computableInPolyTime_hornForcesVar L)
    exact hbit.or hforce
  have hinit : ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool) init :=
    ((computableInPolyTime_numVars_csp L).prodMk
      (computableInPolyTime_const (encodeBoolCSP L) encodeBool false)).comp
      computableInPolyTime_list_replicate
  have hassign : ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool)
      (hornAssign L) :=
    (computableInPolyTime_numVars_csp L).iterate_unary hinit hstep Polynomial.X fun Φ k _ ↦ by
      rw [length_hornAssign_aux, Polynomial.eval_X]
      exact length_encodeBoolCSP_ge_vars L Φ
  have hdec : ComputableInPolyTime (encodeBoolCSP L) encodeBool (hornDecider L) :=
    (computableInPolyTime_numClauses_csp L).forall_lt
      (((computableInPolyTime_fst _ _).prodMk ((computableInPolyTime_fst _ _).comp hassign)).prodMk
        (computableInPolyTime_snd _ _) |>.comp (computableInPolyTime_evalCSPClauseBool L))
  refine inP_iff.mpr ⟨hornDecider L, fun Φ ↦ ?_, hdec⟩
  simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
    BoolCSPInstance.satisfies_def, hornDecider, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨τ, hτ⟩
    have hle : ∀ k, ∀ v : Fin Φ.numVars,
        (iterUnary step init Φ k).getD v.1 false = true → τ v = true := by
      intro k; induction k with
      | zero =>
        intro v hv
        simp [iterUnary_zero, init, List.getD_eq_getElem?_getD, v.isLt] at hv
      | succ k ih =>
        intro v hv
        rw [iterUnary_succ] at hv
        dsimp only [step, hornStep] at hv
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [List.length_range]; exact v.isLt),
          List.getElem_range, Option.map_some, Option.getD_some, Bool.or_eq_true] at hv
        rcases hv with h0 | h1
        · exact ih v h0
        · rcases hornForcesVar_eq_true_iff.mp h1 with ⟨j, hj, t, ht, ha⟩
          have hsub : ∀ s, (iterUnary step init Φ k).getD ((Φ.clauses[j]'hj).2 s).1 false = true →
              τ ((Φ.clauses[j]'hj).2 s) = true := fun s hs ↦ ih _ hs
          have hsat := hτ _ (List.getElem_mem hj)
          have hres := ha (τ ∘ (Φ.clauses[j]'hj).2) hsub hsat
          have heqv : ((Φ.clauses[j]'hj).2 t) = v := Fin.ext ht
          simpa [heqv] using hres
    have hinv : ∀ k, (∀ c ∈ Φ.clauses,
        L[c.1].2 (fun t ↦ (iterUnary step init Φ k).getD (c.2 t).1 false) = true) ∨
        ((List.range Φ.numVars).filter fun v ↦
          (iterUnary step init Φ k).getD v false).length ≥ k := by
      intro k; induction k with
      | zero => exact Or.inr (Nat.zero_le _)
      | succ k ih =>
        let wk := iterUnary step init Φ k
        have hwk_len : wk.length = Φ.numVars := length_hornAssign_aux L Φ k
        have hfix_of_sat : (∀ c ∈ Φ.clauses,
            L[c.1].2 (fun t ↦ wk.getD (c.2 t).1 false) = true) →
            hornStep L Φ wk = wk := by
          intro hsat
          refine List.ext_getElem (by simp [hornStep, hwk_len]) fun v hv _ ↦ ?_
          simp only [hornStep, List.length_map, List.length_range] at hv
          have hget : wk.getD v false = wk[v]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [hornStep, List.getElem_map, List.getElem_range]
          by_cases hwv : wk.getD v false = true
          · rw [hwv, Bool.true_or, ← hget, hwv]
          · have hf : wk.getD v false = false := Bool.eq_false_iff.mpr hwv
            simp only [hf, Bool.false_or]
            rw [← hget, hf]
            by_contra hfor
            have hfor' : hornForcesVar L Φ wk v = true := Bool.eq_true_of_not_eq_false hfor
            rcases hornForcesVar_eq_true_iff.mp hfor' with ⟨j, hj, t, ht, ha⟩
            have hcj := hsat _ (List.getElem_mem hj)
            have hres := ha (fun s ↦ wk.getD ((Φ.clauses[j]'hj).2 s).1 false) (fun _ h ↦ h) hcj
            rw [ht, hf] at hres
            exact Bool.false_ne_true hres
        rcases ih with hsat | hcnt
        · left
          rw [iterUnary_succ]; dsimp only [step]; rw [hfix_of_sat hsat]; exact hsat
        · by_cases hsat : ∀ c ∈ Φ.clauses,
              L[c.1].2 (fun t ↦ wk.getD (c.2 t).1 false) = true
          · left
            rw [iterUnary_succ]; dsimp only [step]; rw [hfix_of_sat hsat]; exact hsat
          · right
            push Not at hsat
            rcases hsat with ⟨c, hc, hbad⟩
            rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
            let c := Φ.clauses[j]'hj
            let wloc : Fin L[c.1].1 → Bool := fun s ↦ wk.getD (c.2 s).1 false
            let cand := (allBoolFuns L[c.1].1).filter fun a ↦
              (List.finRange L[c.1].1).all (fun s ↦ !(wloc s) || a s) && L[c.1].2 a
            let x₀ : Fin L[c.1].1 → Bool := τ ∘ c.2
            let m : Fin L[c.1].1 → Bool := cand.foldr (fun a b s ↦ a s && b s) x₀
            have hx₀Sat : L[c.1].2 x₀ = true := hτ c (List.getElem_mem hj)
            have hmSat : L[c.1].2 m = true := foldAnd_horn
              (hL L[c.1] (List.getElem_mem c.1.isLt)) cand
              (fun a ha ↦ by
                simp only [cand, List.mem_filter, Bool.and_eq_true] at ha
                exact ha.2.2)
              hx₀Sat
            have hne : m ≠ wloc := fun h ↦ hbad (by change L[c.1].2 wloc = true; rwa [← h])
            have hle_m : ∀ s, wloc s = true → m s = true := fun s hs ↦ by
              refine (foldAnd_spec cand x₀ s).mpr ⟨fun a ha ↦ ?_, hle k (c.2 s) hs⟩
              simp only [cand, List.mem_filter, List.all_eq_true, List.mem_finRange,
                Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
              rcases ha.2.1 s trivial with hs' | has
              · exact False.elim (Bool.false_ne_true (hs' ▸ hs))
              · exact has
            have hex : ∃ t : Fin L[c.1].1, wloc t = false ∧ m t = true := by
              by_contra hnone; push Not at hnone
              apply hne; funext t
              cases hw : wloc t
              · exact Bool.eq_false_iff.mpr (hnone t hw)
              · exact hle_m t hw
            rcases hex with ⟨t, hwt, hmt⟩
            have hforce : hornForcesVar L Φ wk (c.2 t).1 = true := by
              refine hornForcesVar_eq_true_iff.mpr ⟨j, hj, t, rfl, fun a hsub hsat ↦ ?_⟩
              have haCand : a ∈ cand := by
                simp only [cand, List.mem_filter, mem_allBoolFuns, true_and, Bool.and_eq_true,
                  List.all_eq_true, List.mem_finRange]
                refine ⟨fun s _ ↦ ?_, hsat⟩
                cases hw : wloc s
                · simp
                · simp [hsub s hw]
              exact ((foldAnd_spec cand x₀ t).mp hmt).1 a haCand
            have hstepMono : ∀ v < Φ.numVars,
                wk.getD v false = true → (hornStep L Φ wk).getD v false = true := by
              intro v hv hget
              rw [hornStep, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [List.length_range]; exact hv),
                List.getElem_range, Option.map_some, Option.getD_some, Bool.or_eq_true]
              exact Or.inl hget
            have hstepOne : (hornStep L Φ wk).getD (c.2 t).1 false = true := by
              rw [hornStep, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [List.length_range]; exact (c.2 t).isLt),
                List.getElem_range, Option.map_some, Option.getD_some, Bool.or_eq_true]
              exact Or.inr hforce
            have hlt := trueCount_lt_of_step hwk_len
              (by simp [hornStep]) hstepMono (c.2 t).isLt hwt hstepOne
            have hcnt' : ((List.range Φ.numVars).filter fun v ↦ wk.getD v false).length ≥ k := hcnt
            rw [iterUnary_succ]
            change ((List.range Φ.numVars).filter fun v ↦
              (hornStep L Φ wk).getD v false).length ≥ k + 1
            omega
    have hsatFinal : ∀ c ∈ Φ.clauses,
        L[c.1].2 (fun t ↦ (hornAssign L Φ).getD (c.2 t).1 false) = true := by
      rcases hinv Φ.numVars with hsat | hcnt
      · exact hsat
      · have hall := all_true_of_filter_length_ge hcnt
        have heqτ : (fun v : Fin Φ.numVars ↦ (hornAssign L Φ).getD v.1 false) = τ :=
          funext fun v ↦ (hall v.1 v.isLt).trans (hle Φ.numVars v (hall v.1 v.isLt)).symm
        intro c hc
        have hcτ := hτ c hc
        rwa [show (fun t ↦ (hornAssign L Φ).getD (c.2 t).1 false) = τ ∘ c.2 from
          funext fun t ↦ congrFun heqτ (c.2 t)]
    intro j hj
    exact (evalCSPClauseBool_eq_true_iff hj).mpr (hsatFinal _ (List.getElem_mem hj))
  · intro h
    refine ⟨fun v ↦ (hornAssign L Φ).getD v.1 false, fun c hc ↦ ?_⟩
    rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
    exact (evalCSPClauseBool_eq_true_iff hj).mp (h j hj)

private def dualLang (L : BoolCSPLang) : BoolCSPLang :=
  L.map fun g ↦ ⟨g.1, fun x ↦ g.2 (fun t ↦ !(x t))⟩

private lemma maxArity_dualLang (L : BoolCSPLang) : (dualLang L).maxArity = L.maxArity := by
  rw [BoolCSPLang.maxArity_def, BoolCSPLang.maxArity_def]
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [dualLang, List.map_cons, List.foldr_cons]
    exact congrArg (max a.1) ih

private lemma dualLang_getElem_fst :
    ∀ (L : BoolCSPLang) (i : ℕ) (hi : i < L.length) (hi' : i < (dualLang L).length),
      ((dualLang L)[i]'hi').1 = (L[i]'hi).1
  | _ :: _, 0, _, _ => rfl
  | _ :: as, i + 1, hi, hi' =>
    dualLang_getElem_fst as i (Nat.lt_of_succ_lt_succ hi)
      (by simp only [dualLang, List.length_map] at hi' ⊢; exact Nat.lt_of_succ_lt_succ hi')

private lemma dualLang_getElem_snd :
    ∀ (L : BoolCSPLang) (i : ℕ) (hi : i < L.length) (hi' : i < (dualLang L).length)
      (x : Fin ((dualLang L)[i]'hi').1 → Bool),
      ((dualLang L)[i]'hi').2 x =
        (L[i]'hi).2 (fun t ↦ !(x (Fin.cast (by simp [dualLang]) t)))
  | _ :: _, 0, _, _, _ => rfl
  | _ :: as, i + 1, hi, hi', x =>
    dualLang_getElem_snd as i (Nat.lt_of_succ_lt_succ hi)
      (by simp only [dualLang, List.length_map] at hi' ⊢; exact Nat.lt_of_succ_lt_succ hi') x

private def dualInst {L : BoolCSPLang} (Φ : BoolCSPInstance L) : BoolCSPInstance (dualLang L) where
  numVars := Φ.numVars
  clauses := Φ.clauses.map fun c ↦
    ⟨⟨c.1.1, by simp [dualLang]⟩, fun t ↦ c.2 (Fin.cast (by simp [dualLang]) t)⟩

private lemma encodeBoolCSP_dualInst {L : BoolCSPLang} (Φ : BoolCSPInstance L) :
    encodeBoolCSP (dualLang L) (dualInst Φ) = encodeBoolCSP L Φ := by
  rw [encodeBoolCSP_def, encodeBoolCSP_def, maxArity_dualLang]
  simp only [dualInst, List.length_map, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun c _ ↦ ?_
  congr 1
  refine List.flatMap_congr fun t _ ↦ ?_
  have hget : ((dualLang L)[(⟨c.1.1, by simp [dualLang]⟩ : Fin (dualLang L).length)]).1 =
      L[c.1].1 :=
    dualLang_getElem_fst L c.1.1 c.1.isLt (by simp [dualLang])
  by_cases ht : t.1 < L[c.1].1
  · have ht' : t.1 <
        ((dualLang L)[(⟨c.1.1, by simp [dualLang]⟩ : Fin (dualLang L).length)]).1 :=
      hget ▸ ht
    simp only [ht', ht, ↓reduceDIte]; rfl
  · have ht' : ¬ t.1 <
        ((dualLang L)[(⟨c.1.1, by simp [dualLang]⟩ : Fin (dualLang L).length)]).1 :=
      hget ▸ ht
    simp only [ht', ht, ↓reduceDIte]

/-- Polynomial-time solvability for dual-Horn constraint languages (`IsDualHornLang L`). -/
theorem inP_cspLanguage_of_isDualHorn {L : BoolCSPLang} (hL : IsDualHornLang L) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  have hHorn : IsHornLang (dualLang L) := by
    intro g hg x y hx hy
    simp only [dualLang, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    dsimp only at hx hy ⊢
    have hdual := hL g₀ hg₀ (fun t ↦ !(x t)) (fun t ↦ !(y t)) hx hy
    convert hdual using 2; funext t; cases x t <;> cases y t <;> rfl
  have hred : PolyTimeManyOneReducible (encodeBoolCSP L) (encodeBoolCSP (dualLang L))
      (cspLanguage L) (cspLanguage (dualLang L)) := by
    refine polyTimeManyOneReducible_iff.mpr ⟨dualInst,
      (computableInPolyTime_id (id : List Bool → List Bool)).reencode encodeBoolCSP_dualInst,
      fun Φ ↦ ?_⟩
    simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
      BoolCSPInstance.satisfies_def, dualInst, List.mem_map]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨fun v ↦ !(τ v), ?_⟩
      rintro c' ⟨c, hc, rfl⟩
      have hc' := hτ c hc
      change ((dualLang L)[c.1.1]'(by simp [dualLang])).2
        (fun t ↦ !(τ (c.2 (Fin.cast (by simp [dualLang]) t)))) = true
      rw [dualLang_getElem_snd L c.1.1 c.1.isLt]
      convert hc' using 2; funext t; simp
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v ↦ !(σ v), fun c hc ↦ ?_⟩
      have hs := hσ _ ⟨c, hc, rfl⟩
      change ((dualLang L)[c.1.1]'(by simp [dualLang])).2
        (fun t ↦ σ (c.2 (Fin.cast (by simp [dualLang]) t))) = true at hs
      rw [dualLang_getElem_snd L c.1.1 c.1.isLt] at hs
      convert hs using 2; funext t; simp
  exact (inP_cspLanguage_of_isHorn hHorn).of_manyOneReducible hred


end PaperLib.Computability.SchaeferHolantKernel
