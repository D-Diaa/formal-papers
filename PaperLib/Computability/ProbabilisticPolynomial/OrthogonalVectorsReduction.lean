module

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.ProbabilisticPolynomial.GridNearestNeighbor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-and-List CNF-SAT Reduction to Orthogonal Vectors and Bichromatic Hamming Closest Pair

This module establishes the canonical bounded-variable CNF satisfiability and Bichromatic Hamming
Closest Pair carriers with injective prefix-free bit-string encodings, bridges them to
`Computability.CNFFormula` and `Computability.ThreeSATInstance`, and proves the split-and-list
reduction from $n$-variable, $m$-clause CNF-SAT to Bichromatic Orthogonal Vectors on
$N = 2^{\lceil n / 2 \rceil}$ points in $\{0, 1\}^m$, together with the $(m + 1)^2$ weight-shell
reductions to Bichromatic Hamming Furthest Pair and Bichromatic Hamming Closest Pair.

## Main declarations

- `Computability.BoundedCNFInstance`, `Computability.BoundedCNFInstance.Satisfies`,
  `Computability.BoundedCNFInstance.IsSatisfiable`, `Computability.clauseWidth`,
  `Computability.cnfSATLanguage`, `Computability.kSATSet`, and `Computability.linearClauseCNFSet`:
  canonical bounded-variable CNF carrier, width and linear-clause strata, and non-vacuity witnesses.
- `Computability.BoundedCNFInstance.ofCNFFormula`,
  `Computability.BoundedCNFInstance.satisfies_ofCNFFormula_iff`,
  `Computability.BoundedCNFInstance.ofThreeSAT`,
  `Computability.BoundedCNFInstance.isSatisfiable_ofThreeSAT_iff`,
  `Computability.encodeBoundedCNF`, and `Computability.encodeBoundedCNF_injective`: bridges to
  `CNFFormula` and `ThreeSATInstance` and injective prefix-free bit-string encoding.
- `Computability.BichromaticHammingInstance`,
  `Computability.BichromaticHammingInstance.HasClosePair`,
  `Computability.bichromaticClosestPairLanguage`, `Computability.encodeBichromaticHamming`, and
  `Computability.encodeBichromaticHamming_injective`: canonical Bichromatic Hamming Closest Pair
  decision carrier and injective prefix-free bit-string encoding.
- `Computability.cnfRedVec`, `Computability.cnfBlueVec`,
  `Computability.isSatisfiable_iff_exists_orthogonal_split`,
  `Computability.isSatisfiable_iff_weight_buckets_furthestPair`,
  `Computability.isSatisfiable_iff_weight_buckets_closestPair`,
  `Computability.cnfTaggedBucketInstance`, and
  `Computability.isSatisfiable_iff_exists_taggedBucket_hasClosePair`: split-and-list reduction to
  Orthogonal Vectors and $(m + 1)^2$ weight-shell reductions to Furthest/Closest Pair.
-/

@[expose] public section

namespace Computability

/-! ### 1. Canonical Bounded-Variable CNF Carrier, Bridges, and Prefix-Free Encoding -/

/-- Canonical CNF instance over `numVars` Boolean variables: each clause maps every variable
`v : Fin numVars` to its literal-incidence pair `(hasPos, hasNeg) : Bool × Bool`. -/
structure BoundedCNFInstance where
  /-- Number of Boolean variables `x_0, ..., x_{numVars - 1}`. -/
  numVars : ℕ
  /-- Clause list represented by literal-incidence maps `Fin numVars → Bool × Bool`. -/
  clauses : List (Fin numVars → Bool × Bool)

/-- Extensionality for `BoundedCNFInstance`. -/
@[ext]
theorem BoundedCNFInstance.ext {Φ₁ Φ₂ : BoundedCNFInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

/-- Number of literals occurring positively or negatively in clause `c : Fin n → Bool × Bool`. -/
def clauseWidth {n : ℕ} (c : Fin n → Bool × Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun v ↦ (c v).1).card +
    ((Finset.univ : Finset (Fin n)).filter fun v ↦ (c v).2).card

/-- Definitional unfolding of `Computability.clauseWidth`. -/
lemma clauseWidth_def {n : ℕ} (c : Fin n → Bool × Bool) :
    clauseWidth c =
      ((Finset.univ : Finset (Fin n)).filter fun v ↦ (c v).1).card +
        ((Finset.univ : Finset (Fin n)).filter fun v ↦ (c v).2).card := rfl

namespace BoundedCNFInstance

/-- Satisfaction of a single incidence clause `c` under assignment `τ : Fin n → Bool`. -/
def ClauseSatisfies {n : ℕ} (τ : Fin n → Bool) (c : Fin n → Bool × Bool) : Prop :=
  ∃ v : Fin n, (τ v = true ∧ (c v).1 = true) ∨ (τ v = false ∧ (c v).2 = true)

/-- Definitional unfolding of `BoundedCNFInstance.ClauseSatisfies`. -/
lemma clauseSatisfies_def {n : ℕ} (τ : Fin n → Bool) (c : Fin n → Bool × Bool) :
    ClauseSatisfies τ c =
      (∃ v : Fin n, (τ v = true ∧ (c v).1 = true) ∨ (τ v = false ∧ (c v).2 = true)) := rfl

/-- Characterization of `BoundedCNFInstance.ClauseSatisfies`. -/
@[simp, grind =]
lemma clauseSatisfies_iff {n : ℕ} {τ : Fin n → Bool} {c : Fin n → Bool × Bool} :
    ClauseSatisfies τ c ↔
      ∃ v : Fin n, (τ v = true ∧ (c v).1 = true) ∨ (τ v = false ∧ (c v).2 = true) := Iff.rfl

/-- Decidability of `BoundedCNFInstance.ClauseSatisfies`. -/
instance instDecidableClauseSatisfies {n : ℕ} (τ : Fin n → Bool) (c : Fin n → Bool × Bool) :
    Decidable (ClauseSatisfies τ c) :=
  inferInstanceAs (Decidable (∃ v : Fin n, (τ v = true ∧ (c v).1 = true) ∨
    (τ v = false ∧ (c v).2 = true)))

/-- Truth assignment `τ : Fin Φ.numVars → Bool` satisfies `Φ` iff it satisfies every clause. -/
def Satisfies (Φ : BoundedCNFInstance) (τ : Fin Φ.numVars → Bool) : Prop :=
  ∀ c ∈ Φ.clauses, ClauseSatisfies τ c

/-- Definitional unfolding of `BoundedCNFInstance.Satisfies`. -/
lemma satisfies_def (Φ : BoundedCNFInstance) (τ : Fin Φ.numVars → Bool) :
    Φ.Satisfies τ = (∀ c ∈ Φ.clauses, ClauseSatisfies τ c) := rfl

/-- Characterization of `BoundedCNFInstance.Satisfies`. -/
@[simp, grind =]
lemma satisfies_iff {Φ : BoundedCNFInstance} {τ : Fin Φ.numVars → Bool} :
    Φ.Satisfies τ ↔ ∀ c ∈ Φ.clauses, ClauseSatisfies τ c := Iff.rfl

/-- Decidability of `BoundedCNFInstance.Satisfies`. -/
instance instDecidableSatisfies (Φ : BoundedCNFInstance) (τ : Fin Φ.numVars → Bool) :
    Decidable (Φ.Satisfies τ) :=
  inferInstanceAs (Decidable (∀ c ∈ Φ.clauses, ClauseSatisfies τ c))

/-- Satisfiability of a `BoundedCNFInstance`. -/
def IsSatisfiable (Φ : BoundedCNFInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, Φ.Satisfies τ

/-- Definitional unfolding of `BoundedCNFInstance.IsSatisfiable`. -/
lemma isSatisfiable_def (Φ : BoundedCNFInstance) :
    Φ.IsSatisfiable = (∃ τ : Fin Φ.numVars → Bool, Φ.Satisfies τ) := rfl

/-- Characterization of `BoundedCNFInstance.IsSatisfiable`. -/
@[simp, grind =]
lemma isSatisfiable_iff {Φ : BoundedCNFInstance} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, Φ.Satisfies τ := Iff.rfl

/-- Decidability of `BoundedCNFInstance.IsSatisfiable`. -/
instance instDecidableIsSatisfiable (Φ : BoundedCNFInstance) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, Φ.Satisfies τ))

/-- Converts a syntactic `Clause` (`List (ℕ × Bool)`) into an incidence map over `Fin n`. -/
def ofClause (n : ℕ) (C : Clause) : Fin n → Bool × Bool :=
  fun v ↦ (decide ((v.val, true) ∈ C), decide ((v.val, false) ∈ C))

/-- Converts a syntactic `CNFFormula` on variables `< n` into a `BoundedCNFInstance`. -/
def ofCNFFormula (n : ℕ) (φ : CNFFormula) : BoundedCNFInstance :=
  ⟨n, φ.map (ofClause n)⟩

/-- Exact semantic agreement between `BoundedCNFInstance.ofCNFFormula` and `CNFFormula.Satisfies`
whenever all variable indices occurring in `φ` are strictly less than `n`. -/
theorem satisfies_ofCNFFormula_iff {n : ℕ} {φ : CNFFormula}
    (hvars : ∀ C ∈ φ, ∀ lit ∈ C, lit.1 < n) (σ : ℕ → Bool) :
    (ofCNFFormula n φ).Satisfies (fun v ↦ σ v.val) ↔ CNFFormula.Satisfies σ φ := by
  simp only [ofCNFFormula, satisfies_iff, List.mem_map, CNFFormula.satisfies_iff]
  constructor
  · intro h C hC
    rcases h (ofClause n C) ⟨C, hC, rfl⟩ with ⟨v, hv⟩
    dsimp only [ofClause] at hv
    rcases hv with ⟨ht, hmem⟩ | ⟨hf, hmem⟩
    · exact Clause.satisfies_iff.mpr ⟨(v.val, true), of_decide_eq_true hmem,
        Literal.satisfies_iff.mpr ht⟩
    · exact Clause.satisfies_iff.mpr ⟨(v.val, false), of_decide_eq_true hmem,
        Literal.satisfies_iff.mpr hf⟩
  · intro h c hc
    rcases hc with ⟨C, hC, rfl⟩
    rcases Clause.satisfies_iff.mp (h C hC) with ⟨⟨idx, pol⟩, hmem, hsat⟩
    have hlt : idx < n := hvars C hC (idx, pol) hmem
    have hpol : σ idx = pol := Literal.satisfies_iff.mp hsat
    refine ⟨⟨idx, hlt⟩, ?_⟩
    dsimp only [ofClause]
    cases pol
    · exact Or.inr ⟨hpol, decide_eq_true hmem⟩
    · exact Or.inl ⟨hpol, decide_eq_true hmem⟩

/-- Computable deduplication of literal-incidence clause lists over `Fin n`. -/
def dedupClauses {n : ℕ} : List (Fin n → Bool × Bool) → List (Fin n → Bool × Bool)
  | [] => []
  | c :: cs =>
    let rest := dedupClauses cs
    if (rest.any fun c' ↦ decide (∀ v : Fin n, c v = c' v)) then rest else c :: rest

/-- `dedupClauses` preserves clause membership. -/
@[simp]
lemma mem_dedupClauses_iff {n : ℕ} {cs : List (Fin n → Bool × Bool)}
    {d : Fin n → Bool × Bool} : d ∈ dedupClauses cs ↔ d ∈ cs := by
  induction cs with
  | nil => simp [dedupClauses]
  | cons c cs' ih =>
    dsimp only [dedupClauses]
    by_cases hany : ((dedupClauses cs').any fun c' ↦ decide (∀ v : Fin n, c v = c' v)) = true
    · simp only [hany, ↓reduceIte, ih, List.mem_cons]
      refine ⟨Or.inr, fun h ↦ h.elim (fun hdc ↦ ?_) id⟩
      rcases List.any_eq_true.mp hany with ⟨c', hc', heq⟩
      have hcc' : c = c' := funext (of_decide_eq_true heq)
      subst hdc; subst hcc'
      exact ih.mp hc'
    · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-- `dedupClauses cs` contains no duplicate clauses. -/
lemma nodup_dedupClauses {n : ℕ} (cs : List (Fin n → Bool × Bool)) :
    (dedupClauses cs).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c cs' ih =>
    dsimp only [dedupClauses]
    by_cases hany : ((dedupClauses cs').any fun c' ↦ decide (∀ v : Fin n, c v = c' v)) = true
    · simp only [hany, ↓reduceIte]; exact ih
    · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem ↦ hany (List.any_eq_true.mpr ⟨c, hmem, decide_eq_true (fun _ ↦ rfl)⟩), ih⟩

/-- Canonical embedding of `ThreeSATInstance` into `BoundedCNFInstance` (with duplicate clauses
removed so the resulting clause set is duplicate-free). -/
def ofThreeSAT (Φ : ThreeSATInstance) : BoundedCNFInstance where
  numVars := Φ.numVars
  clauses := dedupClauses <| Φ.clauses.map fun c v ↦
    (decide ((c.1.1 = v ∧ c.1.2 = true) ∨ (c.2.1.1 = v ∧ c.2.1.2 = true) ∨
       (c.2.2.1 = v ∧ c.2.2.2 = true)),
     decide ((c.1.1 = v ∧ c.1.2 = false) ∨ (c.2.1.1 = v ∧ c.2.1.2 = false) ∨
       (c.2.2.1 = v ∧ c.2.2.2 = false)))

/-- `ofThreeSAT Φ` is satisfiable if and only if `Φ` is satisfiable. -/
theorem isSatisfiable_ofThreeSAT_iff (Φ : ThreeSATInstance) :
    (ofThreeSAT Φ).IsSatisfiable ↔ Φ.IsSatisfiable := by
  simp only [ofThreeSAT, isSatisfiable_iff, satisfies_iff, mem_dedupClauses_iff, List.mem_map,
    ThreeSATInstance.isSatisfiable_iff]
  refine exists_congr fun τ ↦ ⟨fun h c hc ↦ ?_, fun h c' hc' ↦ ?_⟩
  · rcases h _ ⟨c, hc, rfl⟩ with ⟨v, ⟨ht, hp⟩ | ⟨hf, hn⟩⟩
    · rcases of_decide_eq_true hp with ⟨rfl, hp1⟩ | ⟨rfl, hp2⟩ | ⟨rfl, hp3⟩
      · exact ThreeSATClause.satisfies_iff.mpr (Or.inl (ht.trans hp1.symm))
      · exact ThreeSATClause.satisfies_iff.mpr (Or.inr (Or.inl (ht.trans hp2.symm)))
      · exact ThreeSATClause.satisfies_iff.mpr (Or.inr (Or.inr (ht.trans hp3.symm)))
    · rcases of_decide_eq_true hn with ⟨rfl, hn1⟩ | ⟨rfl, hn2⟩ | ⟨rfl, hn3⟩
      · exact ThreeSATClause.satisfies_iff.mpr (Or.inl (hf.trans hn1.symm))
      · exact ThreeSATClause.satisfies_iff.mpr (Or.inr (Or.inl (hf.trans hn2.symm)))
      · exact ThreeSATClause.satisfies_iff.mpr (Or.inr (Or.inr (hf.trans hn3.symm)))
  · rcases hc' with ⟨c, hc, rfl⟩
    rcases ThreeSATClause.satisfies_iff.mp (h c hc) with h1 | h2 | h3
    · refine ⟨c.1.1, ?_⟩
      cases hb : c.1.2
      · exact Or.inr ⟨h1.trans hb, decide_eq_true (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inl ⟨h1.trans hb, decide_eq_true (Or.inl ⟨rfl, rfl⟩)⟩
    · refine ⟨c.2.1.1, ?_⟩
      cases hb : c.2.1.2
      · exact Or.inr ⟨h2.trans hb, decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact Or.inl ⟨h2.trans hb, decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · refine ⟨c.2.2.1, ?_⟩
      cases hb : c.2.2.2
      · exact Or.inr ⟨h3.trans hb, decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      · exact Or.inl ⟨h3.trans hb, decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

end BoundedCNFInstance

/-- Canonical CNF-SAT decision language over `BoundedCNFInstance`. -/
def cnfSATLanguage : Set BoundedCNFInstance := {Φ | Φ.IsSatisfiable}

/-- Definitional unfolding of `Computability.cnfSATLanguage`. -/
lemma cnfSATLanguage_def : cnfSATLanguage = {Φ : BoundedCNFInstance | Φ.IsSatisfiable} := rfl

/-- Membership in `Computability.cnfSATLanguage`. -/
@[simp, grind =]
lemma mem_cnfSATLanguage_iff {Φ : BoundedCNFInstance} :
    Φ ∈ cnfSATLanguage ↔ Φ.IsSatisfiable := Iff.rfl

/-- Stratum of duplicate-free $k$-CNF instances (`Φ.clauses.Nodup` and `clauseWidth c ≤ k` for
every clause `c ∈ Φ.clauses`). -/
def kSATSet (k : ℕ) : Set BoundedCNFInstance :=
  {Φ | Φ.clauses.Nodup ∧ ∀ c ∈ Φ.clauses, clauseWidth c ≤ k}

/-- Definitional unfolding of `Computability.kSATSet`. -/
lemma kSATSet_def (k : ℕ) :
    kSATSet k = {Φ : BoundedCNFInstance | Φ.clauses.Nodup ∧ ∀ c ∈ Φ.clauses, clauseWidth c ≤ k} :=
  rfl

/-- Membership in `Computability.kSATSet k`. -/
@[simp, grind =]
lemma mem_kSATSet_iff {k : ℕ} {Φ : BoundedCNFInstance} :
    Φ ∈ kSATSet k ↔ Φ.clauses.Nodup ∧ ∀ c ∈ Φ.clauses, clauseWidth c ≤ k := Iff.rfl

/-- Every instance in `kSATSet 0` has at most one clause (`[]` or `[fun _ ↦ (false, false)]`). -/
lemma clauses_length_le_one_of_mem_kSATSet_zero {Φ : BoundedCNFInstance} (hΦ : Φ ∈ kSATSet 0) :
    Φ.clauses.length ≤ 1 := by
  rcases mem_kSATSet_iff.mp hΦ with ⟨hnodup, hw⟩
  have hall_eq : ∀ c ∈ Φ.clauses, c = fun _ ↦ (false, false) := fun c hc ↦ by
    have h0 := hw c hc
    rw [clauseWidth_def] at h0
    have hp : (Finset.univ.filter fun v : Fin Φ.numVars ↦ (c v).1) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hn : (Finset.univ.filter fun v : Fin Φ.numVars ↦ (c v).2) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    funext v
    have hvp : (c v).1 = false := by
      cases h1 : (c v).1
      · rfl
      · exact False.elim
          (Finset.notMem_empty v (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩))
    have hvn : (c v).2 = false := by
      cases h2 : (c v).2
      · rfl
      · exact False.elim
          (Finset.notMem_empty v (hn ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩))
    exact Prod.ext hvp hvn
  rcases hcs : Φ.clauses with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
  · simp
  · simp
  · rw [hcs] at hnodup
    have hc1 := hall_eq c₁ (hcs ▸ List.mem_cons_self ..)
    have hc2 := hall_eq c₂ (hcs ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne : c₁ ≠ c₂ := fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self ..)
    exact absurd (hc1.trans hc2.symm) hne

/-- Stratum of linear-clause CNF instances (`Φ.clauses.length ≤ c * Φ.numVars`). -/
def linearClauseCNFSet (c : ℕ) : Set BoundedCNFInstance :=
  {Φ | Φ.clauses.length ≤ c * Φ.numVars}

/-- Definitional unfolding of `Computability.linearClauseCNFSet`. -/
lemma linearClauseCNFSet_def (c : ℕ) :
    linearClauseCNFSet c = {Φ : BoundedCNFInstance | Φ.clauses.length ≤ c * Φ.numVars} := rfl

/-- Membership in `Computability.linearClauseCNFSet c`. -/
@[simp, grind =]
lemma mem_linearClauseCNFSet_iff {c : ℕ} {Φ : BoundedCNFInstance} :
    Φ ∈ linearClauseCNFSet c ↔ Φ.clauses.length ≤ c * Φ.numVars := Iff.rfl

/-- Every converted `ThreeSATInstance` lies in `kSATSet 3`. -/
theorem ofThreeSAT_mem_kSATSet_three (Φ : ThreeSATInstance) :
    BoundedCNFInstance.ofThreeSAT Φ ∈ kSATSet 3 := by
  simp only [mem_kSATSet_iff, BoundedCNFInstance.ofThreeSAT]
  refine ⟨BoundedCNFInstance.nodup_dedupClauses _, fun c' hc' ↦ ?_⟩
  rw [BoundedCNFInstance.mem_dedupClauses_iff] at hc'
  rcases List.mem_map.mp hc' with ⟨c, _, rfl⟩
  rw [clauseWidth_def]
  let S : Finset (Fin Φ.numVars × Bool) := {c.1, c.2.1, c.2.2}
  have hcard_S : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  let fPos : Fin Φ.numVars ↪ Fin Φ.numVars × Bool :=
    ⟨fun v ↦ (v, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let fNeg : Fin Φ.numVars ↪ Fin Φ.numVars × Bool :=
    ⟨fun v ↦ (v, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hsub :
      (Finset.univ.filter fun v : Fin Φ.numVars ↦
        decide ((c.1.1 = v ∧ c.1.2 = true) ∨ (c.2.1.1 = v ∧ c.2.1.2 = true) ∨
          (c.2.2.1 = v ∧ c.2.2.2 = true))).map fPos ∪
      (Finset.univ.filter fun v : Fin Φ.numVars ↦
        decide ((c.1.1 = v ∧ c.1.2 = false) ∨ (c.2.1.1 = v ∧ c.2.1.2 = false) ∨
          (c.2.2.1 = v ∧ c.2.2.2 = false))).map fNeg ⊆ S := by
    intro vp hvp
    rcases Finset.mem_union.mp hvp with hp | hn
    · rcases Finset.mem_map.mp hp with ⟨v, hv, rfl⟩
      rcases of_decide_eq_true (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1.symm h2.symm))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inl (Prod.ext h1.symm h2.symm))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (Prod.ext h1.symm h2.symm)))))
    · rcases Finset.mem_map.mp hn with ⟨v, hv, rfl⟩
      rcases of_decide_eq_true (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1.symm h2.symm))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inl (Prod.ext h1.symm h2.symm))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (Prod.ext h1.symm h2.symm)))))
  have hdisj : Disjoint
      ((Finset.univ.filter fun v : Fin Φ.numVars ↦
        decide ((c.1.1 = v ∧ c.1.2 = true) ∨ (c.2.1.1 = v ∧ c.2.1.2 = true) ∨
          (c.2.2.1 = v ∧ c.2.2.2 = true))).map fPos)
      ((Finset.univ.filter fun v : Fin Φ.numVars ↦
        decide ((c.1.1 = v ∧ c.1.2 = false) ∨ (c.2.1.1 = v ∧ c.2.1.2 = false) ∨
          (c.2.2.1 = v ∧ c.2.2.2 = false))).map fNeg) := by
    rw [Finset.disjoint_left]
    intro vp hp hn
    rcases Finset.mem_map.mp hp with ⟨v₁, _, heq₁⟩
    rcases Finset.mem_map.mp hn with ⟨v₂, _, heq₂⟩
    have : (true : Bool) = false := (Prod.mk.inj (heq₁.trans heq₂.symm)).2
    exact Bool.noConfusion this
  calc _ = ((Finset.univ.filter _).map fPos).card + ((Finset.univ.filter _).map fNeg).card := by
          rw [Finset.card_map, Finset.card_map]
    _ = ((Finset.univ.filter _).map fPos ∪ (Finset.univ.filter _).map fNeg).card :=
          (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 3 := hcard_S

/-- Concrete satisfiable 1-variable, 1-clause `BoundedCNFInstance` witness. -/
def satWitnessBoundedCNF : BoundedCNFInstance :=
  ⟨1, [fun _ ↦ (true, false)]⟩

/-- Concrete unsatisfiable 1-variable, 2-clause `BoundedCNFInstance` witness. -/
def unsatWitnessBoundedCNF : BoundedCNFInstance :=
  ⟨1, [fun _ ↦ (true, false), fun _ ↦ (false, true)]⟩

/-- Non-vacuity: `cnfSATLanguage` contains both satisfiable and unsatisfiable instances. -/
theorem exists_mem_and_not_mem_cnfSATLanguage :
    ∃ Φ₁ Φ₂ : BoundedCNFInstance, Φ₁ ∈ cnfSATLanguage ∧ Φ₂ ∉ cnfSATLanguage := by
  refine ⟨satWitnessBoundedCNF, unsatWitnessBoundedCNF, ?_, ?_⟩
  · simp only [mem_cnfSATLanguage_iff, BoundedCNFInstance.isSatisfiable_iff,
      BoundedCNFInstance.satisfies_iff]
    dsimp only [satWitnessBoundedCNF]
    refine ⟨fun _ ↦ true, fun c hc ↦ ?_⟩
    rcases List.mem_singleton.mp hc with rfl
    exact ⟨⟨0, Nat.zero_lt_one⟩, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [mem_cnfSATLanguage_iff, BoundedCNFInstance.isSatisfiable_iff,
      BoundedCNFInstance.satisfies_iff]
    dsimp only [unsatWitnessBoundedCNF]
    rintro ⟨τ, hτ⟩
    rcases hτ _ (List.mem_cons_self ..) with ⟨v₁, ⟨ht, _⟩ | ⟨_, hfalse⟩⟩
    · rcases hτ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨v₂, ⟨_, hfalse⟩ | ⟨hf, _⟩⟩
      · exact Bool.noConfusion hfalse
      · have hv : v₁ = v₂ := Fin.ext (by omega)
        rw [hv] at ht
        exact Bool.noConfusion (ht.symm.trans hf)
    · exact Bool.noConfusion hfalse

/-- Bit-list encoding of a single incidence clause `c : Fin n → Bool × Bool` as `2 * n` bits
`[(c 0).1, (c 0).2, ..., (c (n - 1)).1, (c (n - 1)).2]`. -/
def encodeClauseBits {n : ℕ} (c : Fin n → Bool × Bool) : List Bool :=
  (List.finRange n).flatMap fun v ↦ [(c v).1, (c v).2]

/-- Definitional unfolding of `Computability.encodeClauseBits`. -/
lemma encodeClauseBits_def {n : ℕ} (c : Fin n → Bool × Bool) :
    encodeClauseBits c = (List.finRange n).flatMap fun v ↦ [(c v).1, (c v).2] := rfl

/-- Exact bit-length `(encodeClauseBits c).length = 2 * n`. -/
lemma length_encodeClauseBits {n : ℕ} (c : Fin n → Bool × Bool) :
    (encodeClauseBits c).length = 2 * n := by
  simp [encodeClauseBits, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- Direct index lookup of the positive and negative literal bits of variable `v` in
`encodeClauseBits c`. -/
lemma getElem?_encodeClauseBits {n : ℕ} (c : Fin n → Bool × Bool) (v : Fin n) :
    (encodeClauseBits c)[2 * v.val]? = some (c v).1 ∧
    (encodeClauseBits c)[2 * v.val + 1]? = some (c v).2 := by
  have h1 : ∀ (L : List (Fin n)) (idx : ℕ) (hlt : idx < L.length),
      (L.flatMap fun u ↦ [(c u).1, (c u).2])[2 * idx]? = some (c (L[idx]'hlt)).1 ∧
      (L.flatMap fun u ↦ [(c u).1, (c u).2])[2 * idx + 1]? = some (c (L[idx]'hlt)).2 := by
    intro L
    induction L with
    | nil => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | cons u us ih =>
      intro idx hlt
      cases idx with
      | zero => simp
      | succ k =>
        have hk : k < us.length := Nat.lt_of_succ_lt_succ hlt
        have hcons2 : ∀ (a b : Bool) (M : List Bool) (p : ℕ), (a :: b :: M)[p + 2]? = M[p]? :=
          fun _ _ _ _ ↦ rfl
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, hcons2, hcons2]
        exact ih k hk
  simpa [encodeClauseBits] using h1 (List.finRange n) v.val (by simp [v.isLt])

/-- Prefix-free bit-string encoding of `Φ : BoundedCNFInstance`: `encodeUnaryNat Φ.numVars` followed
by `encodeUnaryNat Φ.clauses.length`, followed by `2 * Φ.numVars` literal-incidence bits per
clause. -/
def encodeBoundedCNF (Φ : BoundedCNFInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ encodeUnaryNat Φ.clauses.length ++
    Φ.clauses.flatMap encodeClauseBits

/-- Definitional unfolding of `Computability.encodeBoundedCNF`. -/
lemma encodeBoundedCNF_def (Φ : BoundedCNFInstance) :
    encodeBoundedCNF Φ = encodeUnaryNat Φ.numVars ++ encodeUnaryNat Φ.clauses.length ++
      Φ.clauses.flatMap encodeClauseBits := rfl

/-- Exact bit-length `(encodeBoundedCNF Φ).length = Φ.numVars + Φ.clauses.length + 2 +
2 * Φ.numVars * Φ.clauses.length`. -/
theorem length_encodeBoundedCNF (Φ : BoundedCNFInstance) :
    (encodeBoundedCNF Φ).length =
      Φ.numVars + Φ.clauses.length + 2 + 2 * Φ.numVars * Φ.clauses.length := by
  have hfl : (Φ.clauses.flatMap encodeClauseBits).length = 2 * Φ.numVars * Φ.clauses.length := by
    induction Φ.clauses with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, length_encodeClauseBits, ih,
        List.length_cons]
      ring
  simp only [encodeBoundedCNF, List.length_append, encodeUnaryNat_def, List.length_replicate,
    List.length_singleton, hfl]
  ring

/-- Polynomial bit-length upper bound on `linearClauseCNFSet c`:
`(encodeBoundedCNF Φ).length ≤ (2 * c + 2) * (Φ.numVars + 1) ^ 2`. -/
theorem length_encodeBoundedCNF_le_of_linear {c : ℕ} {Φ : BoundedCNFInstance}
    (hΦ : Φ ∈ linearClauseCNFSet c) :
    (encodeBoundedCNF Φ).length ≤ (2 * c + 2) * (Φ.numVars + 1) ^ 2 := by
  rw [mem_linearClauseCNFSet_iff] at hΦ
  rw [length_encodeBoundedCNF]
  have hmul : 2 * Φ.numVars * Φ.clauses.length ≤ 2 * c * Φ.numVars ^ 2 := by
    calc 2 * Φ.numVars * Φ.clauses.length
        ≤ 2 * Φ.numVars * (c * Φ.numVars) := Nat.mul_le_mul_left _ hΦ
      _ = 2 * c * Φ.numVars ^ 2 := by ring
  nlinarith

private lemma append_inj_of_encodeUnaryNat {n₁ n₂ : ℕ} {u₁ u₂ : List Bool}
    (h : encodeUnaryNat n₁ ++ u₁ = encodeUnaryNat n₂ ++ u₂) : n₁ = n₂ ∧ u₁ = u₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => simpa [encodeUnaryNat_def] using h
    | succ k => simp [encodeUnaryNat_def, List.replicate_succ] at h
  | succ k ih =>
    cases n₂ with
    | zero => simp [encodeUnaryNat_def, List.replicate_succ] at h
    | succ k' =>
      simp only [encodeUnaryNat_def, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      rcases ih (by simpa [encodeUnaryNat_def] using h) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma flatMap_fixed_len_inj {α : Type*} {f : α → List Bool} {k : ℕ}
    (hlen : ∀ a, (f a).length = k) (hinj : Function.Injective f) :
    ∀ {L₁ L₂ : List α}, L₁.length = L₂.length → L₁.flatMap f = L₂.flatMap f → L₁ = L₂
  | [], [], _, _ => rfl
  | a₁ :: L₁, a₂ :: L₂, hL, hflat => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    simp only [List.flatMap_cons] at hflat
    have htake := congrArg (List.take k) hflat
    have hdrop := congrArg (List.drop k) hflat
    rw [List.take_append_of_le_length (by rw [hlen]), List.take_append_of_le_length (by rw [hlen]),
      List.take_of_length_le (by rw [hlen]), List.take_of_length_le (by rw [hlen])] at htake
    rw [List.drop_append_of_le_length (by rw [hlen]), List.drop_append_of_le_length (by rw [hlen]),
      List.drop_eq_nil_of_le (by rw [hlen]), List.drop_eq_nil_of_le (by rw [hlen]),
      List.nil_append, List.nil_append] at hdrop
    rw [hinj htake, flatMap_fixed_len_inj hlen hinj hL hdrop]

/-- `encodeBoundedCNF` is injective on `BoundedCNFInstance`. -/
theorem encodeBoundedCNF_injective : Function.Injective encodeBoundedCNF := by
  intro ⟨n₁, cs₁⟩ ⟨n₂, cs₂⟩ heq
  simp only [encodeBoundedCNF, List.append_assoc] at heq
  rcases append_inj_of_encodeUnaryNat heq with ⟨rfl, heq₂⟩
  rcases append_inj_of_encodeUnaryNat heq₂ with ⟨hlen, hflat⟩
  congr 1
  refine flatMap_fixed_len_inj (fun c ↦ length_encodeClauseBits c) (fun c₁ c₂ hc ↦ ?_) hlen hflat
  funext v
  have g1 := getElem?_encodeClauseBits c₁ v
  have g2 := getElem?_encodeClauseBits c₂ v
  rw [hc] at g1
  exact Prod.ext (Option.some.inj (g1.1.symm.trans g2.1)) (Option.some.inj (g1.2.symm.trans g2.2))

/-! ### 2. Canonical Bichromatic Hamming Closest Pair Carrier and Prefix-Free Encoding -/

/-- Canonical decision instance of Bichromatic Hamming Closest Pair: `numPoints` red and blue
points in `{0, 1}^dim` tested against Hamming distance threshold `threshold`. -/
structure BichromaticHammingInstance where
  /-- Number of red points and number of blue points (`N`). -/
  numPoints : ℕ
  /-- Ambient hypercube dimension (`d`). -/
  dim : ℕ
  /-- Target Hamming distance upper bound (`k`). -/
  threshold : ℕ
  /-- Boolean coordinates of the `N` red and `N` blue vectors. -/
  points : BlockVar numPoints numPoints dim → Bool

/-- Extensionality for `BichromaticHammingInstance`. -/
@[ext]
theorem BichromaticHammingInstance.ext {I₁ I₂ : BichromaticHammingInstance}
    (hN : I₁.numPoints = I₂.numPoints) (hd : I₁.dim = I₂.dim) (hk : I₁.threshold = I₂.threshold)
    (hp : HEq I₁.points I₂.points) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hN hd hk hp; subst hN hd hk; cases hp; rfl

/-- `inst.HasClosePair` holds iff some red-blue pair in `inst` has Hamming distance at most
`inst.threshold`. -/
def BichromaticHammingInstance.HasClosePair (inst : BichromaticHammingInstance) : Prop :=
  bichromaticHammingClosestPairBool inst.dim inst.threshold inst.numPoints inst.points = true

/-- Definitional unfolding of `BichromaticHammingInstance.HasClosePair`. -/
lemma BichromaticHammingInstance.hasClosePair_def (inst : BichromaticHammingInstance) :
    inst.HasClosePair =
      (bichromaticHammingClosestPairBool inst.dim inst.threshold inst.numPoints inst.points =
        true) := rfl

/-- Characterization of `BichromaticHammingInstance.HasClosePair`. -/
@[simp, grind =]
lemma BichromaticHammingInstance.hasClosePair_iff {inst : BichromaticHammingInstance} :
    inst.HasClosePair ↔
      ∃ i j : Fin inst.numPoints,
        hammingCubeDist (fun r ↦ inst.points (Sum.inl (i, r)))
          (fun r ↦ inst.points (Sum.inr (j, r))) ≤ inst.threshold := by
  rw [BichromaticHammingInstance.hasClosePair_def, bichromaticHammingClosestPairBool_eq_blockDisj,
    hammingBlockDisjBool_eq_true_iff]

/-- Decidability of `BichromaticHammingInstance.HasClosePair`. -/
instance BichromaticHammingInstance.instDecidableHasClosePair
    (inst : BichromaticHammingInstance) : Decidable inst.HasClosePair :=
  inferInstanceAs (Decidable
    (bichromaticHammingClosestPairBool inst.dim inst.threshold inst.numPoints inst.points = true))

/-- Canonical decision language for Bichromatic Hamming Closest Pair. -/
def bichromaticClosestPairLanguage : Set BichromaticHammingInstance :=
  {inst | inst.HasClosePair}

/-- Definitional unfolding of `Computability.bichromaticClosestPairLanguage`. -/
lemma bichromaticClosestPairLanguage_def :
    bichromaticClosestPairLanguage = {inst : BichromaticHammingInstance | inst.HasClosePair} := rfl

/-- Membership in `Computability.bichromaticClosestPairLanguage`. -/
@[simp, grind =]
lemma mem_bichromaticClosestPairLanguage_iff {inst : BichromaticHammingInstance} :
    inst ∈ bichromaticClosestPairLanguage ↔ inst.HasClosePair := Iff.rfl

/-- Row-major concatenation of `N` Boolean vectors in `{0, 1}^d`. -/
def encodeVecFamily (N d : ℕ) (V : Fin N → Fin d → Bool) : List Bool :=
  (List.finRange N).flatMap fun i ↦ (List.finRange d).map fun r ↦ V i r

/-- Definitional unfolding of `Computability.encodeVecFamily`. -/
lemma encodeVecFamily_def (N d : ℕ) (V : Fin N → Fin d → Bool) :
    encodeVecFamily N d V =
      (List.finRange N).flatMap fun i ↦ (List.finRange d).map fun r ↦ V i r := rfl

/-- Exact bit-length `(encodeVecFamily N d V).length = N * d`. -/
lemma length_encodeVecFamily (N d : ℕ) (V : Fin N → Fin d → Bool) :
    (encodeVecFamily N d V).length = N * d := by
  simp [encodeVecFamily, List.length_flatMap, List.map_const', List.sum_replicate]

private lemma encodeVecFamily_injective (N d : ℕ) :
    Function.Injective (encodeVecFamily N d) := by
  intro V₁ V₂ h
  have hrow_inj : Function.Injective (fun (u : Fin d → Bool) ↦ (List.finRange d).map u) := by
    intro u₁ u₂ hu
    funext r
    have hget : ((List.finRange d).map u₁)[r.val]? = ((List.finRange d).map u₂)[r.val]? :=
      congrArg (fun L ↦ L[r.val]?) hu
    rw [List.getElem?_eq_getElem (by simp [r.isLt]),
        List.getElem?_eq_getElem (by simp [r.isLt])] at hget
    simpa using hget
  have hmap_eq : (List.finRange N).map V₁ = (List.finRange N).map V₂ := by
    apply flatMap_fixed_len_inj (k := d) (f := fun u : Fin d → Bool ↦ (List.finRange d).map u)
      (fun _ ↦ by simp) hrow_inj (by simp)
    simpa [encodeVecFamily, List.flatMap_map] using h
  funext i r
  have hi : ((List.finRange N).map V₁)[i.val]? = ((List.finRange N).map V₂)[i.val]? :=
    congrArg (fun L ↦ L[i.val]?) hmap_eq
  rw [List.getElem?_eq_getElem (by simp [i.isLt]),
      List.getElem?_eq_getElem (by simp [i.isLt])] at hi
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Option.some.injEq] at hi
  exact congrFun hi r

/-- Prefix-free bit-string encoding of `inst : BichromaticHammingInstance`. -/
def encodeBichromaticHamming (inst : BichromaticHammingInstance) : List Bool :=
  encodeUnaryNat inst.numPoints ++ encodeUnaryNat inst.dim ++ encodeUnaryNat inst.threshold ++
    encodeVecFamily inst.numPoints inst.dim (fun i r ↦ inst.points (Sum.inl (i, r))) ++
    encodeVecFamily inst.numPoints inst.dim (fun j r ↦ inst.points (Sum.inr (j, r)))

/-- Definitional unfolding of `Computability.encodeBichromaticHamming`. -/
lemma encodeBichromaticHamming_def (inst : BichromaticHammingInstance) :
    encodeBichromaticHamming inst =
      encodeUnaryNat inst.numPoints ++ encodeUnaryNat inst.dim ++ encodeUnaryNat inst.threshold ++
        encodeVecFamily inst.numPoints inst.dim (fun i r ↦ inst.points (Sum.inl (i, r))) ++
        encodeVecFamily inst.numPoints inst.dim (fun j r ↦ inst.points (Sum.inr (j, r))) := rfl

/-- Exact bit-length of `encodeBichromaticHamming inst`. -/
theorem length_encodeBichromaticHamming (inst : BichromaticHammingInstance) :
    (encodeBichromaticHamming inst).length =
      inst.numPoints + inst.dim + inst.threshold + 3 + 2 * inst.numPoints * inst.dim := by
  simp only [encodeBichromaticHamming, List.length_append, encodeUnaryNat_def,
    List.length_replicate, List.length_singleton, length_encodeVecFamily]
  ring

/-- `encodeBichromaticHamming` is injective on `BichromaticHammingInstance`. -/
theorem encodeBichromaticHamming_injective : Function.Injective encodeBichromaticHamming := by
  intro ⟨N₁, d₁, k₁, p₁⟩ ⟨N₂, d₂, k₂, p₂⟩ heq
  simp only [encodeBichromaticHamming, List.append_assoc] at heq
  rcases append_inj_of_encodeUnaryNat heq with ⟨rfl, heq₂⟩
  rcases append_inj_of_encodeUnaryNat heq₂ with ⟨rfl, heq₃⟩
  rcases append_inj_of_encodeUnaryNat heq₃ with ⟨rfl, heq₄⟩
  have htake := congrArg (List.take (N₁ * d₁)) heq₄
  have hdrop := congrArg (List.drop (N₁ * d₁)) heq₄
  rw [List.take_append_of_le_length (by rw [length_encodeVecFamily]),
    List.take_append_of_le_length (by rw [length_encodeVecFamily]),
    List.take_of_length_le (by rw [length_encodeVecFamily]),
    List.take_of_length_le (by rw [length_encodeVecFamily])] at htake
  rw [List.drop_append_of_le_length (by rw [length_encodeVecFamily]),
    List.drop_append_of_le_length (by rw [length_encodeVecFamily]),
    List.drop_eq_nil_of_le (by rw [length_encodeVecFamily]),
    List.drop_eq_nil_of_le (by rw [length_encodeVecFamily]),
    List.nil_append, List.nil_append] at hdrop
  have hred := encodeVecFamily_injective N₁ d₁ htake
  have hblue := encodeVecFamily_injective N₁ d₁ hdrop
  congr 1
  funext w
  rcases w with ⟨i, r⟩ | ⟨j, r⟩
  · exact congrFun (congrFun hred i) r
  · exact congrFun (congrFun hblue j) r

/-! ### 3. Split-and-List Reduction and $(m + 1)^2$ Weight-Shell Reductions -/

/-- Little-endian binary bit `r` of natural number `k`: `decide ((k / 2 ^ r.val) % 2 = 1)`. -/
def natBitVec (B k : ℕ) (r : Fin B) : Bool :=
  decide ((k / 2 ^ r.val) % 2 = 1)

/-- Definitional unfolding of `Computability.natBitVec`. -/
lemma natBitVec_def (B k : ℕ) (r : Fin B) :
    natBitVec B k r = decide ((k / 2 ^ r.val) % 2 = 1) := rfl

/-- Little-endian evaluation `(Fin B → Bool) → ℕ` right-inverse to `natBitVec B`. -/
def natOfBitVec : {B : ℕ} → (Fin B → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, u => (if u 0 then 1 else 0) + 2 * natOfBitVec (u ∘ Fin.succ)

/-- `natOfBitVec u < 2 ^ B` for every `u : Fin B → Bool`. -/
lemma natOfBitVec_lt : ∀ {B : ℕ} (u : Fin B → Bool), natOfBitVec u < 2 ^ B
  | 0, _ => by simp [natOfBitVec]
  | B + 1, u => by
    have ih := natOfBitVec_lt (u ∘ Fin.succ)
    dsimp only [natOfBitVec]
    rw [pow_succ']
    cases u 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Right-inverse law `natBitVec B (natOfBitVec u) = u` for every `u : Fin B → Bool`. -/
@[simp]
lemma natBitVec_natOfBitVec : ∀ {B : ℕ} (u : Fin B → Bool), natBitVec B (natOfBitVec u) = u
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | B + 1, u => by
    funext r
    cases r using Fin.cases with
    | zero =>
      dsimp only [natBitVec, natOfBitVec, Fin.val_zero, pow_zero, Nat.div_one]
      cases h0 : u 0 <;> simp
    | succ r' =>
      have hdiv : ((if u 0 then 1 else 0) + 2 * natOfBitVec (u ∘ Fin.succ)) / 2 ^ (r'.val + 1) =
          natOfBitVec (u ∘ Fin.succ) / 2 ^ r'.val := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1
        cases u 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      simp only [natBitVec, natOfBitVec, Fin.val_succ, hdiv]
      exact congrFun (natBitVec_natOfBitVec (u ∘ Fin.succ)) r'

/-- Little-endian `B`-bit list representation `(List.finRange B).map (natBitVec B k)`. -/
def natBitList (B k : ℕ) : List Bool :=
  (List.finRange B).map (natBitVec B k)

/-- Definitional unfolding of `Computability.natBitList`. -/
lemma natBitList_def (B k : ℕ) :
    natBitList B k = (List.finRange B).map (natBitVec B k) := rfl

/-- `natBitList B 0` is `List.replicate B false`. -/
@[simp]
lemma natBitList_zero (B : ℕ) : natBitList B 0 = List.replicate B false := by
  refine List.ext_getElem (by simp [natBitList]) fun r hr1 hr2 ↦ ?_
  simp [natBitList, natBitVec]

/-- Cons decomposition `natBitList (B + 1) k = decide (k % 2 = 1) :: natBitList B (k / 2)`. -/
lemma natBitList_succ (B k : ℕ) :
    natBitList (B + 1) k = decide (k % 2 = 1) :: natBitList B (k / 2) := by
  refine List.ext_getElem (by simp [natBitList]) fun r hr1 hr2 ↦ ?_
  cases r with
  | zero => simp [natBitList, natBitVec]
  | succ r' =>
    simp only [natBitList, List.getElem_map, List.getElem_finRange, List.getElem_cons_succ,
      natBitVec, Fin.val_cast, pow_succ', ← Nat.div_div_eq_div_mul]

/-- Ripple-carry increment on a little-endian Boolean list, returning `(nextBits, carryOut)`. -/
def incLittleEndian : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: bs => (true :: bs, false)
  | true :: bs =>
    let p := incLittleEndian bs
    (false :: p.1, p.2)

/-- Exact binary-counter stepping law for `incLittleEndian` on `natBitList B k` (`k < 2 ^ B`). -/
theorem incLittleEndian_natBitList :
    ∀ (B k : ℕ), k < 2 ^ B →
      incLittleEndian (natBitList B k) =
        if k + 1 < 2 ^ B then (natBitList B (k + 1), false) else (natBitList B 0, true)
  | 0, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [natBitList, incLittleEndian]
  | B + 1, k, hk => by
    rw [pow_succ'] at hk
    rw [natBitList_succ]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk1 : k + 1 < 2 ^ (B + 1) := by rw [pow_succ']; omega
      have hmod1 : (k + 1) % 2 = 1 := by omega
      have hdiv1 : (k + 1) / 2 = k / 2 := by omega
      simp [h0, hk1, incLittleEndian, natBitList_succ, hmod1, hdiv1]
    · have hdiv_lt : k / 2 < 2 ^ B := by omega
      have ih := incLittleEndian_natBitList B (k / 2) hdiv_lt
      have hmod1 : (k + 1) % 2 = 0 := by omega
      have hdiv1 : (k + 1) / 2 = k / 2 + 1 := by omega
      by_cases hlt : k / 2 + 1 < 2 ^ B
      · have hk1 : k + 1 < 2 ^ (B + 1) := by rw [pow_succ']; omega
        simp [h1, incLittleEndian, ih, hlt, hk1, natBitList_succ, hmod1, hdiv1]
      · have hnk1 : ¬ (k + 1 < 2 ^ (B + 1)) := by rw [pow_succ']; omega
        simp [h1, incLittleEndian, ih, hlt, hnk1, natBitList_succ]

/-- Left variable-block size $\lceil n / 2 \rceil = (n + 1) / 2$. -/
def cnfSplitLeftLen (n : ℕ) : ℕ := (n + 1) / 2

/-- Definitional unfolding of `Computability.cnfSplitLeftLen`. -/
lemma cnfSplitLeftLen_def (n : ℕ) : cnfSplitLeftLen n = (n + 1) / 2 := rfl

/-- Right variable-block size $\lfloor n / 2 \rfloor = n - (n + 1) / 2$. -/
def cnfSplitRightLen (n : ℕ) : ℕ := n - (n + 1) / 2

/-- Definitional unfolding of `Computability.cnfSplitRightLen`. -/
lemma cnfSplitRightLen_def (n : ℕ) : cnfSplitRightLen n = n - (n + 1) / 2 := rfl

/-- `cnfSplitRightLen n ≤ cnfSplitLeftLen n` for all `n : ℕ`. -/
lemma cnfSplitRightLen_le_leftLen (n : ℕ) : cnfSplitRightLen n ≤ cnfSplitLeftLen n := by
  dsimp only [cnfSplitLeftLen, cnfSplitRightLen]; omega

/-- `cnfSplitLeftLen n ≤ n` for all `n : ℕ`. -/
lemma cnfSplitLeftLen_le (n : ℕ) : cnfSplitLeftLen n ≤ n := by
  dsimp only [cnfSplitLeftLen]; omega

/-- Exact partition sum `cnfSplitLeftLen n + cnfSplitRightLen n = n`. -/
lemma cnfSplitLeftLen_add_rightLen (n : ℕ) :
    cnfSplitLeftLen n + cnfSplitRightLen n = n := by
  dsimp only [cnfSplitLeftLen, cnfSplitRightLen]; omega

/-- Index bound `v.val < n` for `v : Fin (cnfSplitLeftLen n)`. -/
lemma leftIdx_lt {n : ℕ} (v : Fin (cnfSplitLeftLen n)) : v.val < n :=
  lt_of_lt_of_le v.isLt (cnfSplitLeftLen_le n)

/-- Index bound `r.val < cnfSplitLeftLen n` for `r : Fin (cnfSplitRightLen n)`. -/
lemma rightIdx_lt_left {n : ℕ} (r : Fin (cnfSplitRightLen n)) :
    r.val < cnfSplitLeftLen n :=
  lt_of_lt_of_le r.isLt (cnfSplitRightLen_le_leftLen n)

/-- Index bound `cnfSplitLeftLen n + v.val < n` for `v : Fin (cnfSplitRightLen n)`. -/
lemma addRightIdx_lt {n : ℕ} (v : Fin (cnfSplitRightLen n)) :
    cnfSplitLeftLen n + v.val < n := by
  have hv := v.isLt
  have hsum := cnfSplitLeftLen_add_rightLen n
  omega

/-- Index bound `x.val - cnfSplitLeftLen n < cnfSplitRightLen n` when
`¬ x.val < cnfSplitLeftLen n`. -/
lemma sub_leftLen_lt_rightLen {n : ℕ} (x : Fin n) (hx : ¬ x.val < cnfSplitLeftLen n) :
    x.val - cnfSplitLeftLen n < cnfSplitRightLen n := by
  have hlt := x.isLt
  have hsum := cnfSplitLeftLen_add_rightLen n
  omega

/-- Left partial assignment indexed by `i : Fin (2 ^ cnfSplitLeftLen n)`. -/
def cnfLeftAssign (n : ℕ) (i : Fin (2 ^ cnfSplitLeftLen n)) :
    Fin (cnfSplitLeftLen n) → Bool :=
  natBitVec (cnfSplitLeftLen n) i.val

/-- Definitional unfolding of `Computability.cnfLeftAssign`. -/
lemma cnfLeftAssign_def (n : ℕ) (i : Fin (2 ^ cnfSplitLeftLen n)) :
    cnfLeftAssign n i = natBitVec (cnfSplitLeftLen n) i.val := rfl

/-- Right partial assignment indexed by `j : Fin (2 ^ cnfSplitLeftLen n)` (padded when $n$ is
odd since `cnfSplitRightLen n ≤ cnfSplitLeftLen n`). -/
def cnfRightAssign (n : ℕ) (j : Fin (2 ^ cnfSplitLeftLen n)) :
    Fin (cnfSplitRightLen n) → Bool :=
  fun r ↦ natBitVec (cnfSplitLeftLen n) j.val ⟨r.val, rightIdx_lt_left r⟩

/-- Definitional unfolding of `Computability.cnfRightAssign`. -/
lemma cnfRightAssign_def (n : ℕ) (j : Fin (2 ^ cnfSplitLeftLen n)) (r : Fin (cnfSplitRightLen n)) :
    cnfRightAssign n j r =
      natBitVec (cnfSplitLeftLen n) j.val ⟨r.val, rightIdx_lt_left r⟩ := rfl

/-- Glues a left assignment `u` and a right assignment `v` into a full truth assignment
`Fin n → Bool`. -/
def glueSplitAssign {n : ℕ} (u : Fin (cnfSplitLeftLen n) → Bool)
    (v : Fin (cnfSplitRightLen n) → Bool) (x : Fin n) : Bool :=
  if hx : x.val < cnfSplitLeftLen n then
    u ⟨x.val, hx⟩
  else
    v ⟨x.val - cnfSplitLeftLen n, sub_leftLen_lt_rightLen x hx⟩

/-- Red vector $u_i \in \{0, 1\}^m$ in the split-and-list reduction: coordinate `r` is
`true` iff `cnfLeftAssign` fails every literal of clause `r` on the left variable block. -/
def cnfRedVec (Φ : BoundedCNFInstance)
    (i : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) (r : Fin Φ.clauses.length) : Bool :=
  let c := Φ.clauses[r.val]'r.isLt
  let u := cnfLeftAssign Φ.numVars i
  !decide (∃ v : Fin (cnfSplitLeftLen Φ.numVars),
    let v' : Fin Φ.numVars := ⟨v.val, leftIdx_lt v⟩
    (u v = true ∧ (c v').1 = true) ∨ (u v = false ∧ (c v').2 = true))

/-- Definitional unfolding of `Computability.cnfRedVec`. -/
lemma cnfRedVec_def (Φ : BoundedCNFInstance)
    (i : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) (r : Fin Φ.clauses.length) :
    cnfRedVec Φ i r =
      !decide (∃ v : Fin (cnfSplitLeftLen Φ.numVars),
        let v' : Fin Φ.numVars := ⟨v.val, leftIdx_lt v⟩
        let c := Φ.clauses[r.val]'r.isLt
        (cnfLeftAssign Φ.numVars i v = true ∧ (c v').1 = true) ∨
        (cnfLeftAssign Φ.numVars i v = false ∧ (c v').2 = true)) := rfl

/-- Blue vector $v_j \in \{0, 1\}^m$ in the split-and-list reduction: coordinate `r` is
`true` iff `cnfRightAssign` fails every literal of clause `r` on the right variable block. -/
def cnfBlueVec (Φ : BoundedCNFInstance)
    (j : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) (r : Fin Φ.clauses.length) : Bool :=
  let c := Φ.clauses[r.val]'r.isLt
  let w := cnfRightAssign Φ.numVars j
  !decide (∃ v : Fin (cnfSplitRightLen Φ.numVars),
    let v' : Fin Φ.numVars := ⟨cnfSplitLeftLen Φ.numVars + v.val, addRightIdx_lt v⟩
    (w v = true ∧ (c v').1 = true) ∨ (w v = false ∧ (c v').2 = true))

/-- Definitional unfolding of `Computability.cnfBlueVec`. -/
lemma cnfBlueVec_def (Φ : BoundedCNFInstance)
    (j : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) (r : Fin Φ.clauses.length) :
    cnfBlueVec Φ j r =
      !decide (∃ v : Fin (cnfSplitRightLen Φ.numVars),
        let v' : Fin Φ.numVars := ⟨cnfSplitLeftLen Φ.numVars + v.val, addRightIdx_lt v⟩
        let c := Φ.clauses[r.val]'r.isLt
        (cnfRightAssign Φ.numVars j v = true ∧ (c v').1 = true) ∨
        (cnfRightAssign Φ.numVars j v = false ∧ (c v').2 = true)) := rfl

private lemma clauseSatisfies_glue_iff {n : ℕ} (u : Fin (cnfSplitLeftLen n) → Bool)
    (v : Fin (cnfSplitRightLen n) → Bool) (c : Fin n → Bool × Bool) :
    BoundedCNFInstance.ClauseSatisfies (glueSplitAssign u v) c ↔
      (∃ a : Fin (cnfSplitLeftLen n),
        let a' : Fin n := ⟨a.val, leftIdx_lt a⟩
        (u a = true ∧ (c a').1 = true) ∨ (u a = false ∧ (c a').2 = true)) ∨
      (∃ b : Fin (cnfSplitRightLen n),
        let b' : Fin n := ⟨cnfSplitLeftLen n + b.val, addRightIdx_lt b⟩
        (v b = true ∧ (c b').1 = true) ∨ (v b = false ∧ (c b').2 = true)) := by
  rw [BoundedCNFInstance.clauseSatisfies_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hlt : x.val < cnfSplitLeftLen n
    · left
      refine ⟨⟨x.val, hlt⟩, ?_⟩
      simpa [glueSplitAssign, hlt] using hx
    · right
      refine ⟨⟨x.val - cnfSplitLeftLen n, sub_leftLen_lt_rightLen x hlt⟩, ?_⟩
      have hx_eq : (⟨cnfSplitLeftLen n + (x.val - cnfSplitLeftLen n),
          addRightIdx_lt ⟨x.val - cnfSplitLeftLen n,
            sub_leftLen_lt_rightLen x hlt⟩⟩ : Fin n) = x := by
        apply Fin.ext; dsimp only; omega
      rw [hx_eq]
      simpa [glueSplitAssign, hlt] using hx
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · refine ⟨⟨a.val, leftIdx_lt a⟩, ?_⟩
      simpa [glueSplitAssign, a.isLt] using ha
    · refine ⟨⟨cnfSplitLeftLen n + b.val, addRightIdx_lt b⟩, ?_⟩
      have hnot : ¬ (cnfSplitLeftLen n + b.val < cnfSplitLeftLen n) := by omega
      have hb_eq : (⟨cnfSplitLeftLen n + b.val - cnfSplitLeftLen n,
          sub_leftLen_lt_rightLen ⟨cnfSplitLeftLen n + b.val, addRightIdx_lt b⟩ hnot⟩ :
          Fin (cnfSplitRightLen n)) = b := by
        apply Fin.ext; dsimp only; omega
      have hglue_eq : glueSplitAssign u v ⟨cnfSplitLeftLen n + b.val, addRightIdx_lt b⟩ = v b := by
        dsimp only [glueSplitAssign]
        split_ifs
        exact congrArg v hb_eq
      rw [hglue_eq]
      exact hb

private lemma boolInnerProd_eq_zero_iff_forall {m : ℕ} (u v : Fin m → Bool) :
    boolInnerProd u v = 0 ↔ ∀ r : Fin m, u r = false ∨ v r = false := by
  have hid := hammingCubeDist_add_two_mul_boolInnerProd u v
  rw [hammingCubeDist_eq_card_filter, BooleanCircuit.hammingWeight_def,
    BooleanCircuit.hammingWeight_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter] at hid
  have hpt : ∀ r : Fin m,
      (if u r ≠ v r then 1 else 0) + 2 * (if u r = true ∧ v r = true then 1 else 0) =
        (if u r = true then 1 else 0) + (if v r = true then 1 else 0) :=
    fun r ↦ by cases u r <;> cases v r <;> simp
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl fun r _ ↦ hpt r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have heq : boolInnerProd u v =
      ∑ r : Fin m, if u r = true ∧ v r = true then 1 else 0 := by omega
  rw [heq, Finset.sum_eq_zero_iff]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ ?_⟩
  · have hr := h r (Finset.mem_univ r)
    cases h1 : u r <;> cases h2 : v r
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [h1, h2] at hr
  · rcases h r with hu | hv
    · simp [hu]
    · simp [hv]

/-- **Split-and-List Orthogonal Vectors Reduction**: a `BoundedCNFInstance` $\Phi$ on $n$ variables
and $m$ clauses is satisfiable if and only if there exist indices
$i, j \in \mathrm{Fin}(2^{\lceil n / 2 \rceil})$ such that `cnfRedVec Φ i` and `cnfBlueVec Φ j`
are orthogonal in $\{0, 1\}^m$. -/
theorem isSatisfiable_iff_exists_orthogonal_split (Φ : BoundedCNFInstance) :
    Φ.IsSatisfiable ↔
      ∃ i j : Fin (2 ^ cnfSplitLeftLen Φ.numVars),
        boolInnerProd (cnfRedVec Φ i) (cnfBlueVec Φ j) = 0 := by
  let n := Φ.numVars
  constructor
  · rintro ⟨τ, hτ⟩
    let u₀ : Fin (cnfSplitLeftLen n) → Bool := fun a ↦ τ ⟨a.val, leftIdx_lt a⟩
    let v₀_pad : Fin (cnfSplitLeftLen n) → Bool := fun a ↦
      if ha : a.val < cnfSplitRightLen n then
        τ ⟨cnfSplitLeftLen n + a.val, addRightIdx_lt ⟨a.val, ha⟩⟩
      else false
    let i : Fin (2 ^ cnfSplitLeftLen n) := ⟨natOfBitVec u₀, natOfBitVec_lt u₀⟩
    let j : Fin (2 ^ cnfSplitLeftLen n) := ⟨natOfBitVec v₀_pad, natOfBitVec_lt v₀_pad⟩
    have hu : cnfLeftAssign n i = u₀ := natBitVec_natOfBitVec u₀
    have hv : cnfRightAssign n j = fun b ↦ τ ⟨cnfSplitLeftLen n + b.val, addRightIdx_lt b⟩ := by
      funext b
      dsimp only [cnfRightAssign, j]
      have hval := congrFun (natBitVec_natOfBitVec v₀_pad) ⟨b.val, rightIdx_lt_left b⟩
      rw [hval]
      simp only [v₀_pad, b.isLt, ↓reduceDIte]
    have hglue : glueSplitAssign (cnfLeftAssign n i) (cnfRightAssign n j) = τ := by
      funext x
      rw [hu, hv]
      dsimp only [glueSplitAssign, u₀]
      split_ifs with hlt
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    refine ⟨i, j, (boolInnerProd_eq_zero_iff_forall _ _).mpr fun r ↦ ?_⟩
    have hcr := hτ (Φ.clauses[r.val]'r.isLt) (List.getElem_mem r.isLt)
    rw [← hglue, clauseSatisfies_glue_iff] at hcr
    rcases hcr with hL | hR
    · left; simp only [cnfRedVec, Bool.not_eq_false', decide_eq_true_eq]; exact hL
    · right; simp only [cnfBlueVec, Bool.not_eq_false', decide_eq_true_eq]; exact hR
  · rintro ⟨i, j, horth⟩
    refine ⟨glueSplitAssign (cnfLeftAssign n i) (cnfRightAssign n j), fun c hc ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hc with ⟨r, hr, rfl⟩
    rw [clauseSatisfies_glue_iff]
    rcases (boolInnerProd_eq_zero_iff_forall _ _).mp horth ⟨r, hr⟩ with hL | hR
    · left
      simp only [cnfRedVec, Bool.not_eq_false', decide_eq_true_eq] at hL
      exact hL
    · right
      simp only [cnfBlueVec, Bool.not_eq_false', decide_eq_true_eq] at hR
      exact hR

/-- **Weight-Bucket Reduction from CNF-SAT to Bichromatic Hamming Furthest Pair** (unchanged
dimension $m = |\Phi.\mathrm{clauses}|$ and $(m + 1)^2$ weight shells $I, J \in \{0, \dots, m\}$):
$\Phi$ is satisfiable iff some weight bucket $(I, J)$ contains a pair at Hamming distance at least
$I + J$. -/
theorem isSatisfiable_iff_weight_buckets_furthestPair (Φ : BoundedCNFInstance) :
    Φ.IsSatisfiable ↔
      ∃ I J : Fin (Φ.clauses.length + 1),
        ∃ i j : Fin (2 ^ cnfSplitLeftLen Φ.numVars),
          BooleanCircuit.hammingWeight (cnfRedVec Φ i) = I.val ∧
          BooleanCircuit.hammingWeight (cnfBlueVec Φ j) = J.val ∧
          I.val + J.val ≤ hammingCubeDist (cnfRedVec Φ i) (cnfBlueVec Φ j) := by
  rw [isSatisfiable_iff_exists_orthogonal_split]
  constructor
  · rintro ⟨i, j, horth⟩
    have hwi : BooleanCircuit.hammingWeight (cnfRedVec Φ i) < Φ.clauses.length + 1 :=
      Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin _))
    have hwj : BooleanCircuit.hammingWeight (cnfBlueVec Φ j) < Φ.clauses.length + 1 :=
      Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin _))
    have hid := hammingCubeDist_add_two_mul_boolInnerProd (cnfRedVec Φ i) (cnfBlueVec Φ j)
    refine ⟨⟨_, hwi⟩, ⟨_, hwj⟩, i, j, rfl, rfl, ?_⟩
    dsimp only
    omega
  · rintro ⟨I, J, i, j, hwi, hwj, hdist⟩
    have hid := hammingCubeDist_add_two_mul_boolInnerProd (cnfRedVec Φ i) (cnfBlueVec Φ j)
    exact ⟨i, j, by omega⟩

/-- **Weight-Bucket Reduction from CNF-SAT to Bichromatic Hamming Closest Pair** (unchanged
dimension $m = |\Phi.\mathrm{clauses}|$ via bitwise complementation of the blue vectors): $\Phi$ is
satisfiable iff for some weight pair $I, J \in \mathrm{Fin}(m + 1)$ with $I + J \le m$, there exist
$i, j$ of weights $I, J$ such that $H(u_i, \overline{v_j}) \le m - (I + J)$. -/
theorem isSatisfiable_iff_weight_buckets_closestPair (Φ : BoundedCNFInstance) :
    Φ.IsSatisfiable ↔
      ∃ I J : Fin (Φ.clauses.length + 1), I.val + J.val ≤ Φ.clauses.length ∧
        ∃ i j : Fin (2 ^ cnfSplitLeftLen Φ.numVars),
          BooleanCircuit.hammingWeight (cnfRedVec Φ i) = I.val ∧
          BooleanCircuit.hammingWeight (cnfBlueVec Φ j) = J.val ∧
          hammingCubeDist (cnfRedVec Φ i) (fun r ↦ !(cnfBlueVec Φ j r)) ≤
            Φ.clauses.length - (I.val + J.val) := by
  rw [isSatisfiable_iff_weight_buckets_furthestPair]
  refine exists_congr fun I ↦ exists_congr fun J ↦ ?_
  constructor
  · rintro ⟨i, j, hwi, hwj, hdist⟩
    have hmax := (hammingCubeDist_le_card (cnfRedVec Φ i) (cnfBlueVec Φ j)).trans_eq
      (Fintype.card_fin Φ.clauses.length)
    have hIJ : I.val + J.val ≤ Φ.clauses.length := hdist.trans hmax
    have hcompl := hammingCubeDist_compl_right (cnfRedVec Φ i) (cnfBlueVec Φ j)
    exact ⟨hIJ, i, j, hwi, hwj, by omega⟩
  · rintro ⟨hIJ, i, j, hwi, hwj, hclose⟩
    have hcompl := hammingCubeDist_compl_right (cnfRedVec Φ i) (cnfBlueVec Φ j)
    exact ⟨i, j, hwi, hwj, by omega⟩

/-- Exact-$N$ local-tag `BichromaticHammingInstance` for weight bucket `(I, J)` of `Φ`: has
`numPoints = 2 ^ cnfSplitLeftLen Φ.numVars` and `dim = 3 * Φ.clauses.length + 2`, requiring zero
filtering or variable-length subset padding. -/
def cnfTaggedBucketInstance (Φ : BoundedCNFInstance) (I J : ℕ) :
    BichromaticHammingInstance where
  numPoints := 2 ^ cnfSplitLeftLen Φ.numVars
  dim := 3 * Φ.clauses.length + 2
  threshold := Φ.clauses.length - (I + J)
  points w :=
    let m := Φ.clauses.length
    match w with
    | Sum.inl (i, idx) =>
      let x := cnfRedVec Φ i
      let act := decide (BooleanCircuit.hammingWeight x = I)
      if h1 : idx.val < m then act && x ⟨idx.val, h1⟩
      else if idx.val < 2 * m + 1 then !act
      else false
    | Sum.inr (j, idx) =>
      let y_orig := cnfBlueVec Φ j
      let act := decide (BooleanCircuit.hammingWeight y_orig = J)
      if h1 : idx.val < m then act && !(y_orig ⟨idx.val, h1⟩)
      else if idx.val < 2 * m + 1 then false
      else !act

/-- Point count of `cnfTaggedBucketInstance Φ I J`. -/
@[simp]
lemma cnfTaggedBucketInstance_numPoints (Φ : BoundedCNFInstance) (I J : ℕ) :
    (cnfTaggedBucketInstance Φ I J).numPoints = 2 ^ cnfSplitLeftLen Φ.numVars := rfl

/-- Ambient dimension of `cnfTaggedBucketInstance Φ I J`. -/
@[simp]
lemma cnfTaggedBucketInstance_dim (Φ : BoundedCNFInstance) (I J : ℕ) :
    (cnfTaggedBucketInstance Φ I J).dim = 3 * Φ.clauses.length + 2 := rfl

/-- Threshold of `cnfTaggedBucketInstance Φ I J`. -/
@[simp]
lemma cnfTaggedBucketInstance_threshold (Φ : BoundedCNFInstance) (I J : ℕ) :
    (cnfTaggedBucketInstance Φ I J).threshold = Φ.clauses.length - (I + J) := rfl

private lemma map_three_blocks {m : ℕ} (g : Fin m → Bool) (c₁ c₂ : Bool) :
    (List.finRange (3 * m + 2)).map (fun idx : Fin (3 * m + 2) ↦
      if h1 : idx.val < m then g ⟨idx.val, h1⟩
      else if idx.val < 2 * m + 1 then c₁
      else c₂) =
      (List.finRange m).map g ++ List.replicate (m + 1) c₁ ++ List.replicate (m + 1) c₂ := by
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  split_ifs with hlt1 hlt2
  · have hlt_ab : k < ((List.finRange m).map g ++ List.replicate (m + 1) c₁).length := by
      simp; omega
    have hlt_a : k < ((List.finRange m).map g).length := by simp [hlt1]
    rw [List.getElem_append_left hlt_ab, List.getElem_append_left hlt_a]
    simp
  · have hlt_ab : k < ((List.finRange m).map g ++ List.replicate (m + 1) c₁).length := by
      simp; omega
    have hge_a : ((List.finRange m).map g).length ≤ k := by simp; omega
    rw [List.getElem_append_left hlt_ab, List.getElem_append_right hge_a]
    simp
  · have hge_ab : ((List.finRange m).map g ++ List.replicate (m + 1) c₁).length ≤ k := by
      simp; omega
    rw [List.getElem_append_right hge_ab]
    simp

/-- Exact `(3 * m + 2)`-bit list representation of red point `i` in
`cnfTaggedBucketInstance Φ I J`. -/
lemma map_finRange_cnfTaggedBucket_inl (Φ : BoundedCNFInstance) (I J : ℕ)
    (i : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) :
    (List.finRange (3 * Φ.clauses.length + 2)).map
      (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inl (i, idx))) =
      ((List.finRange Φ.clauses.length).map (fun r ↦
        decide (BooleanCircuit.hammingWeight (cnfRedVec Φ i) = I) && cnfRedVec Φ i r) ++
        List.replicate (Φ.clauses.length + 1)
          (!decide (BooleanCircuit.hammingWeight (cnfRedVec Φ i) = I))) ++
        List.replicate (Φ.clauses.length + 1) false := by
  dsimp only [cnfTaggedBucketInstance]
  exact map_three_blocks (m := Φ.clauses.length)
    (fun r ↦ decide (BooleanCircuit.hammingWeight (cnfRedVec Φ i) = I) && cnfRedVec Φ i r)
    (!decide (BooleanCircuit.hammingWeight (cnfRedVec Φ i) = I)) false

/-- Exact `(3 * m + 2)`-bit list representation of blue point `j` in
`cnfTaggedBucketInstance Φ I J`. -/
lemma map_finRange_cnfTaggedBucket_inr (Φ : BoundedCNFInstance) (I J : ℕ)
    (j : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) :
    (List.finRange (3 * Φ.clauses.length + 2)).map
      (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inr (j, idx))) =
      ((List.finRange Φ.clauses.length).map (fun r ↦
        decide (BooleanCircuit.hammingWeight (cnfBlueVec Φ j) = J) && !(cnfBlueVec Φ j r)) ++
        List.replicate (Φ.clauses.length + 1) false) ++
        List.replicate (Φ.clauses.length + 1)
          (!decide (BooleanCircuit.hammingWeight (cnfBlueVec Φ j) = J)) := by
  dsimp only [cnfTaggedBucketInstance]
  exact map_three_blocks (m := Φ.clauses.length)
    (fun r ↦ decide (BooleanCircuit.hammingWeight (cnfBlueVec Φ j) = J) && !(cnfBlueVec Φ j r))
    false (!decide (BooleanCircuit.hammingWeight (cnfBlueVec Φ j) = J))

/-- Exact equivalence between satisfiability of `Φ` and existence of a weight pair
`I, J : Fin (Φ.clauses.length + 1)` with `I + J ≤ Φ.clauses.length` such that
`cnfTaggedBucketInstance Φ I.val J.val` belongs to `bichromaticClosestPairLanguage`. -/
theorem isSatisfiable_iff_exists_taggedBucket_hasClosePair (Φ : BoundedCNFInstance) :
    Φ.IsSatisfiable ↔
      ∃ I J : Fin (Φ.clauses.length + 1), I.val + J.val ≤ Φ.clauses.length ∧
        (cnfTaggedBucketInstance Φ I.val J.val).HasClosePair := by
  rw [isSatisfiable_iff_weight_buckets_closestPair]
  refine exists_congr fun I ↦ exists_congr fun J ↦ and_congr_right fun hIJ ↦ ?_
  rw [BichromaticHammingInstance.hasClosePair_iff]
  dsimp only [cnfTaggedBucketInstance]
  refine exists_congr fun i ↦ exists_congr fun j ↦ ?_
  let m := Φ.clauses.length
  let x := cnfRedVec Φ i
  let y_orig := cnfBlueVec Φ j
  let actR := decide (BooleanCircuit.hammingWeight x = I.val)
  let actB := decide (BooleanCircuit.hammingWeight y_orig = J.val)
  let u_tag : Fin (3 * m + 2) → Bool := fun idx ↦
    if h1 : idx.val < m then actR && x ⟨idx.val, h1⟩
    else if idx.val < 2 * m + 1 then !actR
    else false
  let v_tag : Fin (3 * m + 2) → Bool := fun idx ↦
    if h1 : idx.val < m then actB && !(y_orig ⟨idx.val, h1⟩)
    else if idx.val < 2 * m + 1 then false
    else !actB
  let eqTag : Fin m ⊕ (Fin (m + 1) ⊕ Fin (m + 1)) ≃ Fin (3 * m + 2) :=
    ((Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by omega))
  have hpull : hammingCubeDist u_tag v_tag =
      hammingCubeDist (u_tag ∘ eqTag) (v_tag ∘ eqTag) := by
    rw [hammingCubeDist_eq_card_filter, hammingCubeDist_eq_card_filter]
    refine Finset.card_bij (fun idx _ ↦ eqTag.symm idx) ?_ ?_ ?_
    · intro idx hidx; simpa [Function.comp_apply] using (Finset.mem_filter.mp hidx).2
    · intro a _ b _ h; exact eqTag.symm.injective h
    · intro w hw
      refine ⟨eqTag w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqTag.symm_apply_apply w⟩
      simpa [Function.comp_apply] using (Finset.mem_filter.mp hw).2
  have hdecomp : hammingCubeDist u_tag v_tag =
      hammingCubeDist (fun r : Fin m ↦ actR && x r) (fun r : Fin m ↦ actB && !(y_orig r)) +
      (if BooleanCircuit.hammingWeight x = I.val then 0 else m + 1) +
      (if BooleanCircuit.hammingWeight y_orig = J.val then 0 else m + 1) := by
    rw [hpull, hammingCubeDist_eq_card_filter, Finset.card_filter, Fintype.sum_sum_type,
      Fintype.sum_sum_type, add_assoc]
    congr 1
    · rw [hammingCubeDist_eq_card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [u_tag, v_tag, eqTag, Function.comp_apply, r.isLt]
    · congr 1
      · have hmid : ∀ a : Fin (m + 1), ¬ ((eqTag (Sum.inr (Sum.inl a))).val < m) ∧
            (eqTag (Sum.inr (Sum.inl a))).val < 2 * m + 1 := fun a ↦ by
          have ha := a.isLt
          simp only [eqTag, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
            Fin.val_natAdd, Fin.val_castAdd]
          exact ⟨by omega, by omega⟩
        have hsum_mid : (∑ a : Fin (m + 1),
            if (u_tag ∘ eqTag) (Sum.inr (Sum.inl a)) ≠ (v_tag ∘ eqTag) (Sum.inr (Sum.inl a))
            then 1 else 0) =
            ∑ a : Fin (m + 1), if BooleanCircuit.hammingWeight x = I.val then 0 else 1 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hm1 := (hmid a).1
          have hm2 := (hmid a).2
          have hu_a : (u_tag ∘ eqTag) (Sum.inr (Sum.inl a)) = !actR := by
            dsimp only [Function.comp_apply, u_tag]; simp only [hm1, hm2, ↓reduceDIte, ↓reduceIte]
          have hv_a : (v_tag ∘ eqTag) (Sum.inr (Sum.inl a)) = false := by
            dsimp only [Function.comp_apply, v_tag]; simp only [hm1, hm2, ↓reduceDIte, ↓reduceIte]
          rw [hu_a, hv_a]
          by_cases hx : BooleanCircuit.hammingWeight x = I.val <;> simp [actR, hx]
        rw [hsum_mid]
        by_cases hx : BooleanCircuit.hammingWeight x = I.val <;> simp [hx]
      · have hhi : ∀ b : Fin (m + 1), ¬ ((eqTag (Sum.inr (Sum.inr b))).val < m) ∧
            ¬ ((eqTag (Sum.inr (Sum.inr b))).val < 2 * m + 1) := fun b ↦ by
          have hb := b.isLt
          simp only [eqTag, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
            finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          exact ⟨by omega, by omega⟩
        have hsum_hi : (∑ b : Fin (m + 1),
            if (u_tag ∘ eqTag) (Sum.inr (Sum.inr b)) ≠ (v_tag ∘ eqTag) (Sum.inr (Sum.inr b))
            then 1 else 0) =
            ∑ b : Fin (m + 1), if BooleanCircuit.hammingWeight y_orig = J.val then 0 else 1 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hh1 := (hhi b).1
          have hh2 := (hhi b).2
          have hu_b : (u_tag ∘ eqTag) (Sum.inr (Sum.inr b)) = false := by
            dsimp only [Function.comp_apply, u_tag]; simp only [hh1, hh2, ↓reduceDIte, ↓reduceIte]
          have hv_b : (v_tag ∘ eqTag) (Sum.inr (Sum.inr b)) = !actB := by
            dsimp only [Function.comp_apply, v_tag]; simp only [hh1, hh2, ↓reduceDIte, ↓reduceIte]
          rw [hu_b, hv_b]
          by_cases hy : BooleanCircuit.hammingWeight y_orig = J.val <;> simp [actB, hy]
        rw [hsum_hi]
        by_cases hy : BooleanCircuit.hammingWeight y_orig = J.val <;> simp [hy]
  change (BooleanCircuit.hammingWeight x = I.val ∧ BooleanCircuit.hammingWeight y_orig = J.val ∧
    hammingCubeDist x (fun r ↦ !(y_orig r)) ≤ m - (I.val + J.val)) ↔
      hammingCubeDist u_tag v_tag ≤ m - (I.val + J.val)
  rw [hdecomp]
  by_cases hx : BooleanCircuit.hammingWeight x = I.val <;>
    by_cases hy : BooleanCircuit.hammingWeight y_orig = J.val
  · simp only [actR, actB, hx, hy, decide_true, ↓reduceIte, Bool.true_and, true_and, add_zero]
    have heq : hammingCubeDist (fun r ↦ x r) (fun r ↦ !(y_orig r)) =
        hammingCubeDist x (fun r ↦ !(y_orig r)) := rfl
    rw [heq]
  · simp only [hx, hy, ↓reduceIte, true_and, false_and, false_iff]
    omega
  · simp only [hx, hy, ↓reduceIte, false_and, false_iff]
    omega
  · simp only [hx, hy, ↓reduceIte, false_and, false_iff]
    omega

end Computability
