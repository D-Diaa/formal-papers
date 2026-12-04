module

public import PaperLib.Algebra.Hyperstructure.Defs
public import PaperLib.Topology.UniformSpace.FuzzyTopology.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fuzzy n-ary Hyperoperations and Canonical F^m-Hypergroups

This module develops unit-interval valued $n$-ary fuzzy hyperoperations ($F^n$-hyperoperations),
their fuzzy-subset evaluation calculus, associativity, commutativity, single-valued
$F^n$-operations, iterated $l$-fold compositions $f_{(l)}$, and canonical $F^m$-hypergroups:

1. **Supports and fuzzy-subset evaluation (`supp`, `fuzzySetOfSet`, `eval`)**: crisp support of a
   `FuzzySet.LFuzzySet unitInterval G`, constant-level sets $H_t$ (`fuzzySetOfSet`), extension of
   an $F^n$-hyperoperation to `Fin n → FuzzySet.LFuzzySet unitInterval G` via pointwise suprema,
   support monotonicity, and singleton/subset evaluation laws.
2. **Associativity, commutativity, and iterated compositions (`IsAssoc`, `IsComm`, `iterOp`)**:
   n-ary associativity across $(2n - 1)$-tuples, full fuzzy-subset associativity, $\mathbb{S}_n$
   permutation invariance, single-valuedness (`IsSingleValued`), and $l$-fold iterated
   compositions `iterOp`.
3. **Semihypergroups and canonical $F^m$-hypergroups (`FSemihypergroup`, `FSemigroup`,
   `CanonicalFHypergroup`)**: axioms and derived arithmetic ($e^{-1} = e$, inverse uniqueness,
   involution $(a^{-1})^{-1} = a$, binary hyperaddition reduction to `AddCanonicalHypergroup`, and
   sign-reversal law $y \in \mathrm{supp}(f(a)) \implies y^{-1} \in \mathrm{supp}(f(a^{-1}))$).
4. **Canonical additive-group embedding (`DiscreteAddFHyper`)**: every abelian group $(G, +, 0, -)$
   with level parameter $t \in (0, 1]$ yields a canonical $F^m$-hypergroup for every $m \ge 2$.

## Main declarations

- `FuzzyHyperstructure.supp`, `FuzzyHyperstructure.fuzzySetOfSet`, `FuzzyHyperstructure.eval`,
  `FuzzyHyperstructure.eval_mono`, `FuzzyHyperstructure.iterOp`: fuzzy support, constant-level
  subsets, $n$-ary evaluation, support monotonicity, and $l$-fold iterated composition.
- `FuzzyHyperstructure.IsAssoc`, `FuzzyHyperstructure.IsComm`,
  `FuzzyHyperstructure.IsSingleValued`, `FuzzyHyperstructure.assocTerm`: associativity,
  commutativity, and single-valuedness predicates.
- `FuzzyHyperstructure.FSemihypergroup`, `FuzzyHyperstructure.FSemigroup`,
  `FuzzyHyperstructure.CanonicalFHypergroup`: core typeclasses for $n$-ary fuzzy semihypergroups,
  $F^n$-semigroups, and canonical $F^m$-hypergroups.
- `FuzzyHyperstructure.CanonicalFHypergroup.toAddCanonicalHypergroup`,
  `FuzzyHyperstructure.CanonicalFHypergroup.inv_hadd_mem_iff`,
  `FuzzyHyperstructure.DiscreteAddFHyper`: binary canonical hypergroup reduction, inverse
  preservation over $m$-ary hyperaddition, and discrete abelian-group instances.
-/

public section

namespace FuzzyHyperstructure

open FuzzySet FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet

section SupportAndLevelSets

variable {G : Type*}

/-- The crisp support $\{a \in G \mid \mu(a) \neq 0\}$ of a unit-interval fuzzy set $\mu$. -/
@[expose] def supp (μ : LFuzzySet unitInterval G) : Set G :=
  μ.strictCut ⊥

/-- Definitional unfolding of `FuzzyHyperstructure.supp`. -/
lemma supp_def (μ : LFuzzySet unitInterval G) : supp μ = μ.strictCut ⊥ := rfl

/-- Membership in `supp μ` is equivalent to `0 < μ a`. -/
lemma mem_supp_iff_pos {μ : LFuzzySet unitInterval G} {a : G} :
    a ∈ supp μ ↔ (0 : unitInterval) < μ a := Iff.rfl

/-- Membership in `supp μ` is equivalent to `μ a ≠ 0`. -/
@[simp, grind =] lemma mem_supp_iff {μ : LFuzzySet unitInterval G} {a : G} :
    a ∈ supp μ ↔ μ a ≠ 0 := by
  change (0 : unitInterval) < μ a ↔ μ a ≠ 0
  exact unitInterval.pos_iff_ne_zero

/-- A unit-interval fuzzy set has nonempty support iff it is not `⊥`. -/
lemma supp_nonempty_iff {μ : LFuzzySet unitInterval G} :
    (supp μ).Nonempty ↔ μ ≠ ⊥ := by
  constructor
  · rintro ⟨a, ha⟩ hbot
    rw [hbot] at ha
    exact (mem_supp_iff.mp ha) rfl
  · intro hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne
    refine LFuzzySet.ext (funext fun a ↦ ?_)
    by_contra ha
    have hmem : a ∈ supp μ := mem_supp_iff.mpr ha
    rw [hemp] at hmem
    exact hmem

/-- A nonzero fuzzy set has nonempty support. -/
lemma supp_nonempty {μ : LFuzzySet unitInterval G} (hμ : μ ≠ ⊥) : (supp μ).Nonempty :=
  supp_nonempty_iff.mpr hμ

/-- Support of a crisp indicator fuzzy set `crisp s` equals `s`. -/
@[simp, grind =] lemma supp_crisp (s : Set G) : supp (crisp s) = s := by
  classical
  ext a
  simp [mem_supp_iff, crisp_apply]

/-- A crisp indicator fuzzy set is nonzero iff its underlying set is nonempty. -/
@[simp, grind =] lemma crisp_ne_bot_iff {s : Set G} : crisp s ≠ ⊥ ↔ s.Nonempty := by
  rw [← supp_nonempty_iff, supp_crisp]

/-- Support of a fuzzy point `p.toFuzzySet` is the singleton `{p.support}`. -/
@[simp, grind =] lemma supp_fuzzyPoint (p : PaperLib.FuzzyTopology.FuzzyPoint G) :
    supp p.toFuzzySet = {p.support} := by
  classical
  ext a
  simp only [mem_supp_iff, PaperLib.FuzzyTopology.FuzzyPoint.toFuzzySet_apply,
    Set.mem_singleton_iff]
  split_ifs with h
  · simp [h, ne_of_gt p.val_pos]
  · simp [h]

/-- A fuzzy point viewed as a fuzzy set is nonzero. -/
@[simp] lemma fuzzyPoint_toFuzzySet_ne_bot (p : PaperLib.FuzzyTopology.FuzzyPoint G) :
    p.toFuzzySet ≠ ⊥ := by
  rw [← supp_nonempty_iff, supp_fuzzyPoint]
  exact Set.singleton_nonempty p.support

/-- Support of a set supremum of unit-interval fuzzy sets is the union of their supports. -/
lemma supp_sSup (S : Set (LFuzzySet unitInterval G)) :
    supp (sSup S) = ⋃ μ ∈ S, supp μ := by
  ext a
  simp only [mem_supp_iff_pos, LFuzzySet.sSup_apply, Set.mem_iUnion, exists_prop]
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    have hle : sSup ((fun μ : LFuzzySet unitInterval G ↦ μ a) '' S) ≤ 0 := by
      refine sSup_le ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact hnone μ hμ
    exact (not_le_of_gt hlt) hle
  · rintro ⟨μ, hμ, ha⟩
    exact lt_of_lt_of_le ha (le_sSup ⟨μ, hμ, rfl⟩)

/-- Support of an indexed supremum of unit-interval fuzzy sets is the union of their supports. -/
@[simp, grind =] lemma supp_iSup {ι : Sort*} (μ : ι → LFuzzySet unitInterval G) :
    supp (⨆ i, μ i) = ⋃ i, supp (μ i) := by
  rw [iSup, supp_sSup]
  ext a
  simp

/-- Support of a binary join is the union of supports. -/
@[simp, grind =] lemma supp_sup (μ ν : LFuzzySet unitInterval G) :
    supp (μ ⊔ ν) = supp μ ∪ supp ν := by
  ext a
  simp only [mem_supp_iff_pos, sup_apply, Set.mem_union, lt_sup_iff]

/-- Constant-level fuzzy set $H_t$ taking value `t` on `H` and `0` outside `H`. -/
@[expose] noncomputable def fuzzySetOfSet (H : Set G) (t : unitInterval) :
    LFuzzySet unitInterval G :=
  levelSet t H

/-- Definitional unfolding of `FuzzyHyperstructure.fuzzySetOfSet`. -/
lemma fuzzySetOfSet_def (H : Set G) (t : unitInterval) :
    fuzzySetOfSet H t = levelSet t H := rfl

/-- Evaluation of `fuzzySetOfSet H t` at `a`. -/
@[simp, grind =] lemma fuzzySetOfSet_apply (H : Set G) (t : unitInterval) (a : G) :
    fuzzySetOfSet H t a = by classical exact if a ∈ H then t else 0 := by
  classical
  by_cases ha : a ∈ H
  · simp [fuzzySetOfSet_def, ha]
  · simp only [fuzzySetOfSet_def, ha, ↓reduceIte]
    rw [levelSet_apply_of_notMem t ha]
    rfl

/-- When `t = 1`, `fuzzySetOfSet H 1` equals `crisp H`. -/
lemma fuzzySetOfSet_one (H : Set G) : fuzzySetOfSet H 1 = crisp H := by
  classical
  ext a
  simp [fuzzySetOfSet_apply, crisp_apply]

/-- Support of `fuzzySetOfSet H t` when `0 < t`. -/
lemma supp_fuzzySetOfSet {H : Set G} {t : unitInterval} (ht : 0 < t) :
    supp (fuzzySetOfSet H t) = H := by
  classical
  ext a
  simp only [mem_supp_iff, fuzzySetOfSet_apply]
  split_ifs with ha
  · exact iff_of_true (ne_of_gt ht) ha
  · exact iff_of_false (not_not.mpr rfl) ha

/-- `fuzzySetOfSet H t` is nonzero when `H` is nonempty and `0 < t`. -/
lemma fuzzySetOfSet_ne_bot {H : Set G} {t : unitInterval} (hH : H.Nonempty) (ht : 0 < t) :
    fuzzySetOfSet H t ≠ ⊥ := by
  rw [← supp_nonempty_iff, supp_fuzzySetOfSet ht]
  exact hH

end SupportAndLevelSets

section EvaluationAndVectors

variable {G : Type*}

/-- Tuple `Fin m → G` equal to `a` at index `i` and `e` at all other indices. -/
@[expose] def singleVec {m : ℕ} (i : Fin m) (a e : G) : Fin m → G :=
  Function.update (fun _ ↦ e) i a

/-- Definitional unfolding of `FuzzyHyperstructure.singleVec`. -/
lemma singleVec_def {m : ℕ} (i : Fin m) (a e : G) :
    singleVec i a e = Function.update (fun _ ↦ e) i a := rfl

/-- Evaluation of `singleVec i a e` at index `i`. -/
@[simp, grind =] lemma singleVec_self {m : ℕ} (i : Fin m) (a e : G) :
    singleVec i a e i = a := by simp [singleVec_def]

/-- Evaluation of `singleVec i a e` away from index `i`. -/
@[simp] lemma singleVec_of_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) (a e : G) :
    singleVec i a e j = e := by simp [singleVec_def, h]

/-- Tuple `Fin m → G` equal to `a` at index `0`, `b` at index `1`, and `e` elsewhere
(used when `2 ≤ m`). -/
@[expose] def pairVec {m : ℕ} (a b e : G) : Fin m → G :=
  fun k ↦ if k.val = 0 then a else if k.val = 1 then b else e

/-- Definitional unfolding of `FuzzyHyperstructure.pairVec`. -/
lemma pairVec_def {m : ℕ} (a b e : G) :
    pairVec a b e = fun k : Fin m ↦ if k.val = 0 then a else if k.val = 1 then b else e := rfl

/-- Evaluation of `pairVec a b e` at index `0`. -/
@[simp] lemma pairVec_zero {m : ℕ} [NeZero m] (a b e : G) :
    (pairVec a b e : Fin m → G) 0 = a := rfl

/-- Evaluation of `pairVec a b e` at index `⟨1, hm⟩` for `2 ≤ m`. -/
@[simp] lemma pairVec_one {m : ℕ} (hm : 2 ≤ m) (a b e : G) :
    (pairVec a b e : Fin m → G) ⟨1, hm⟩ = b := rfl

/-- Evaluation of `pairVec a b e` at indices `k` with `2 ≤ k.val`. -/
lemma pairVec_of_two_le {m : ℕ} {k : Fin m} (hk : 2 ≤ k.val) (a b e : G) :
    pairVec a b e k = e := by
  have h0 : k.val ≠ 0 := by omega
  have h1 : k.val ≠ 1 := by omega
  simp [pairVec_def, h0, h1]

/-- Tuple of fuzzy sets `Fin m → LFuzzySet unitInterval G` equal to `μ₁` at `0`, `μ₂` at `1`,
and `crisp {e}` elsewhere. -/
@[expose] noncomputable def pairFuzzyVec {m : ℕ} (μ₁ μ₂ : LFuzzySet unitInterval G) (e : G) :
    Fin m → LFuzzySet unitInterval G :=
  fun k ↦ if k.val = 0 then μ₁ else if k.val = 1 then μ₂ else crisp {e}

/-- Definitional unfolding of `FuzzyHyperstructure.pairFuzzyVec`. -/
lemma pairFuzzyVec_def {m : ℕ} (μ₁ μ₂ : LFuzzySet unitInterval G) (e : G) :
    pairFuzzyVec μ₁ μ₂ e =
      fun k : Fin m ↦ if k.val = 0 then μ₁ else if k.val = 1 then μ₂ else crisp {e} := rfl

/-- Evaluation of `pairFuzzyVec` at index `0`. -/
@[simp] lemma pairFuzzyVec_zero {m : ℕ} [NeZero m] (μ₁ μ₂ : LFuzzySet unitInterval G) (e : G) :
    (pairFuzzyVec μ₁ μ₂ e : Fin m → LFuzzySet unitInterval G) 0 = μ₁ := rfl

/-- Evaluation of `pairFuzzyVec` at index `⟨1, hm⟩` for `2 ≤ m`. -/
@[simp] lemma pairFuzzyVec_one {m : ℕ} (hm : 2 ≤ m) (μ₁ μ₂ : LFuzzySet unitInterval G) (e : G) :
    (pairFuzzyVec μ₁ μ₂ e : Fin m → LFuzzySet unitInterval G) ⟨1, hm⟩ = μ₂ := rfl

/-- Evaluation of `pairFuzzyVec` at indices `k` with `2 ≤ k.val`. -/
lemma pairFuzzyVec_of_two_le {m : ℕ} {k : Fin m} (hk : 2 ≤ k.val)
    (μ₁ μ₂ : LFuzzySet unitInterval G) (e : G) : pairFuzzyVec μ₁ μ₂ e k = crisp {e} := by
  have h0 : k.val ≠ 0 := by omega
  have h1 : k.val ≠ 1 := by omega
  simp [pairFuzzyVec_def, h0, h1]

/-- Extension of an $n$-ary fuzzy hyperoperation `op : (Fin n → G) → LFuzzySet unitInterval G`
to tuples of unit-interval fuzzy sets `μ : Fin n → LFuzzySet unitInterval G`. -/
@[expose] noncomputable def eval {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (μ : Fin n → LFuzzySet unitInterval G) : LFuzzySet unitInterval G :=
  ⨆ (a : Fin n → G) (_ : ∀ i, a i ∈ supp (μ i)), op a

/-- Definitional unfolding of `FuzzyHyperstructure.eval`. -/
lemma eval_def {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (μ : Fin n → LFuzzySet unitInterval G) :
    eval op μ = ⨆ (a : Fin n → G) (_ : ∀ i, a i ∈ supp (μ i)), op a := rfl

/-- Support of `eval op μ` is the union of `supp (op a)` over `a` with `∀ i, a i ∈ supp (μ i)`. -/
theorem supp_eval {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (μ : Fin n → LFuzzySet unitInterval G) :
    supp (eval op μ) = ⋃ (a : Fin n → G) (_ : ∀ i, a i ∈ supp (μ i)), supp (op a) := by
  simp only [eval_def, supp_iSup]

/-- Membership characterization for `supp (eval op μ)`. -/
@[grind =] theorem mem_supp_eval_iff {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (μ : Fin n → LFuzzySet unitInterval G) (z : G) :
    z ∈ supp (eval op μ) ↔ ∃ a : Fin n → G, (∀ i, a i ∈ supp (μ i)) ∧ z ∈ supp (op a) := by
  simp [supp_eval]

/-- Monotonicity of `eval op` in the supports of the inputs (Farshi-Davvaz Proposition 3.2). -/
theorem eval_mono {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    {μ ν : Fin n → LFuzzySet unitInterval G} (h : ∀ i, supp (μ i) ⊆ supp (ν i)) :
    supp (eval op μ) ⊆ supp (eval op ν) := by
  intro z hz
  rcases (mem_supp_eval_iff op μ z).mp hz with ⟨a, ha, hza⟩
  exact (mem_supp_eval_iff op ν z).mpr ⟨a, fun i ↦ h i (ha i), hza⟩

/-- Pointwise order monotonicity of `eval op`: if `∀ i, μ i ≤ ν i`, then `eval op μ ≤ eval op ν`. -/
theorem eval_le_eval {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    {μ ν : Fin n → LFuzzySet unitInterval G} (h : ∀ i, μ i ≤ ν i) :
    eval op μ ≤ eval op ν := by
  rw [eval_def, eval_def]
  refine iSup₂_le fun a ha ↦ le_iSup₂_of_le a (fun i ↦ ?_) le_rfl
  exact lt_of_lt_of_le (ha i) (h i (a i))

/-- Evaluating `eval op` on nonzero fuzzy sets yields a nonzero fuzzy set when `op` is total. -/
theorem eval_ne_bot {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (hop : ∀ a, op a ≠ ⊥) {μ : Fin n → LFuzzySet unitInterval G} (hμ : ∀ i, μ i ≠ ⊥) :
    eval op μ ≠ ⊥ := by
  have ha : ∀ i, ∃ x, x ∈ supp (μ i) := fun i ↦ supp_nonempty (hμ i)
  choose a ha using ha
  obtain ⟨z, hz⟩ := supp_nonempty (hop a)
  exact supp_nonempty_iff.mp ⟨z, (mem_supp_eval_iff op μ z).mpr ⟨a, ha, hz⟩⟩

/-- Evaluating `eval op` on crisp singleton fuzzy sets recovers `op a`. -/
@[simp] theorem eval_crisp_singleton {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (a : Fin n → G) : eval op (fun i ↦ crisp {a i}) = op a := by
  rw [eval_def]
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) ?_
  · have hba : b = a := funext fun i ↦ by
      have := hb i
      rwa [supp_crisp, Set.mem_singleton_iff] at this
    rw [hba]
  · refine le_iSup₂_of_le a (fun i ↦ ?_) le_rfl
    simp

/-- Evaluating `eval op` on a `pairFuzzyVec` of crisp singletons `a, b, e` recovers
`op (pairVec a b e)`. -/
@[simp] theorem eval_pairFuzzyVec_singleton {m : ℕ}
    (op : (Fin m → G) → LFuzzySet unitInterval G) (a b e : G) :
    eval op (pairFuzzyVec (crisp {a}) (crisp {b}) e) = op (pairVec a b e) := by
  have hvec : pairFuzzyVec (crisp {a}) (crisp {b}) e = fun k : Fin m ↦ crisp {pairVec a b e k} := by
    ext k x
    simp only [pairFuzzyVec_def, pairVec_def]
    split_ifs <;> rfl
  rw [hvec, eval_crisp_singleton]

/-- Evaluation at `pairFuzzyVec` commutes with `supp` via `pairVec`. -/
lemma mem_supp_eval_pairFuzzyVec {m : ℕ} (hm : 2 ≤ m)
    (op : (Fin m → G) → LFuzzySet unitInterval G)
    (μ₁ μ₂ : LFuzzySet unitInterval G) (e z : G) :
    z ∈ supp (eval op (pairFuzzyVec μ₁ μ₂ e)) ↔
      ∃ x₁ ∈ supp μ₁, ∃ x₂ ∈ supp μ₂, z ∈ supp (op (pairVec x₁ x₂ e)) := by
  rw [mem_supp_eval_iff]
  constructor
  · rintro ⟨a, ha, hza⟩
    have h0 : a ⟨0, by omega⟩ ∈ supp μ₁ := by simpa [pairFuzzyVec_def] using ha ⟨0, by omega⟩
    have h1 : a ⟨1, hm⟩ ∈ supp μ₂ := by simpa [pairFuzzyVec_def] using ha ⟨1, hm⟩
    refine ⟨a ⟨0, by omega⟩, h0, a ⟨1, hm⟩, h1, ?_⟩
    have heq : a = pairVec (a ⟨0, by omega⟩) (a ⟨1, hm⟩) e := by
      ext k
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        simp [hk, pairVec_def]
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
          simp [hk]
        · have hge : 2 ≤ k.val := by omega
          have hk := ha k
          rw [pairFuzzyVec_of_two_le hge, supp_crisp, Set.mem_singleton_iff] at hk
          rw [pairVec_of_two_le hge, hk]
    rwa [← heq]
  · rintro ⟨x₁, hx₁, x₂, hx₂, hz⟩
    refine ⟨pairVec x₁ x₂ e, fun k ↦ ?_, hz⟩
    by_cases hk0 : k.val = 0
    · simp [pairFuzzyVec_def, pairVec_def, hk0, hx₁]
    · by_cases hk1 : k.val = 1
      · simp [pairFuzzyVec_def, pairVec_def, hk1, hx₂]
      · have hge : 2 ≤ k.val := by omega
        rw [pairFuzzyVec_of_two_le hge, pairVec_of_two_le hge, supp_crisp, Set.mem_singleton_iff]

/-- The $l$-fold iterated composition `iterOp op k` on `Fin ((k + 1) * (n - 1) + 1) → G`
(representing `f_{(k+1)}`, where `k = 0` is `op` itself). -/
@[expose] noncomputable def iterOp {n : ℕ} (hn : 1 ≤ n)
    (op : (Fin n → G) → LFuzzySet unitInterval G) :
    (k : ℕ) → (Fin ((k + 1) * (n - 1) + 1) → G) → LFuzzySet unitInterval G
  | 0, x => op (fun i : Fin n ↦ x ⟨i.val, by omega⟩)
  | k + 1, x =>
    eval op fun i : Fin n ↦
      if i.val = 0 then
        iterOp hn op k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
          have hj := j.isLt
          have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
          omega⟩)
      else
        crisp {x ⟨(k + 1) * (n - 1) + i.val, by
          have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
          have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
          omega⟩}

/-- Base case `k = 0` (`f_{(1)}`) of `iterOp` reduces to `op`. -/
lemma iterOp_zero {n : ℕ} (hn : 1 ≤ n) (op : (Fin n → G) → LFuzzySet unitInterval G)
    (x : Fin (1 * (n - 1) + 1) → G) :
    iterOp hn op 0 x = op (fun i : Fin n ↦ x ⟨i.val, by omega⟩) := rfl

/-- Step equation for `iterOp op (k + 1)`. -/
lemma iterOp_succ {n : ℕ} (hn : 1 ≤ n) (op : (Fin n → G) → LFuzzySet unitInterval G)
    (k : ℕ) (x : Fin ((k + 2) * (n - 1) + 1) → G) :
    iterOp hn op (k + 1) x = eval op fun i : Fin n ↦
      if i.val = 0 then
        iterOp hn op k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
          have hj := j.isLt
          have hmul : (k + 2) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
          omega⟩)
      else
        crisp {x ⟨(k + 1) * (n - 1) + i.val, by
          have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
          have hmul : (k + 2) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
          omega⟩} := rfl

/-- Every iterated composition `iterOp` of a total $F^n$-hyperoperation is nonzero. -/
theorem iterOp_ne_bot {n : ℕ} (hn : 1 ≤ n) (op : (Fin n → G) → LFuzzySet unitInterval G)
    (hop : ∀ a, op a ≠ ⊥) : ∀ (k : ℕ) (x : Fin ((k + 1) * (n - 1) + 1) → G),
    iterOp hn op k x ≠ ⊥
  | 0, x => hop _
  | k + 1, x => by
    rw [iterOp_succ]
    refine eval_ne_bot op hop fun i ↦ ?_
    split_ifs
    · exact iterOp_ne_bot hn op hop k _
    · simp

end EvaluationAndVectors

section AssociativityCommutativitySingleValued

variable {G : Type*}

/-- Inner slice `Fin n → G` extracted at position `i` from a $(2n - 1)$-tuple. -/
@[expose] def innerSlice {n : ℕ} (i : Fin n) (a : Fin (2 * n - 1) → G) : Fin n → G :=
  fun r ↦ a ⟨i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩

/-- Definitional unfolding of `FuzzyHyperstructure.innerSlice`. -/
lemma innerSlice_def {n : ℕ} (i : Fin n) (a : Fin (2 * n - 1) → G) :
    innerSlice i a = fun r ↦ a ⟨i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩ := rfl

/-- The associative nesting term `op(a_1^{i-1}, op(a_i^{n+i-1}), a_{n+i}^{2n-1})`
at slot `i : Fin n` on crisp points `a : Fin (2 * n - 1) → G`. -/
@[expose] noncomputable def assocTerm {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (i : Fin n) (a : Fin (2 * n - 1) → G) : LFuzzySet unitInterval G :=
  eval op fun k : Fin n ↦
    if k < i then crisp {a ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩}
    else if k = i then op (innerSlice i a)
    else crisp {a ⟨n - 1 + k.val, by have := k.isLt; omega⟩}

/-- Definitional unfolding of `FuzzyHyperstructure.assocTerm`. -/
lemma assocTerm_def {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (i : Fin n) (a : Fin (2 * n - 1) → G) :
    assocTerm op i a = eval op fun k : Fin n ↦
      if k < i then crisp {a ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩}
      else if k = i then op (innerSlice i a)
      else crisp {a ⟨n - 1 + k.val, by have := k.isLt; omega⟩} := rfl

/-- The fuzzy-set associative nesting term
`op(μ_1^{i-1}, eval op (μ_i^{n+i-1}), μ_{n+i}^{2n-1})` at slot `i : Fin n`. -/
@[expose] noncomputable def assocTermFuzzy {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (i : Fin n) (μ : Fin (2 * n - 1) → LFuzzySet unitInterval G) : LFuzzySet unitInterval G :=
  eval op fun k : Fin n ↦
    if k < i then μ ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
    else if k = i then eval op (fun r : Fin n ↦ μ ⟨i.val + r.val, by
      have := i.isLt; have := r.isLt; omega⟩)
    else μ ⟨n - 1 + k.val, by have := k.isLt; omega⟩

/-- Definitional unfolding of `FuzzyHyperstructure.assocTermFuzzy`. -/
lemma assocTermFuzzy_def {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G)
    (i : Fin n) (μ : Fin (2 * n - 1) → LFuzzySet unitInterval G) :
    assocTermFuzzy op i μ = eval op fun k : Fin n ↦
      if k < i then μ ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
      else if k = i then eval op (fun r : Fin n ↦ μ ⟨i.val + r.val, by
        have := i.isLt; have := r.isLt; omega⟩)
      else μ ⟨n - 1 + k.val, by have := k.isLt; omega⟩ := rfl

/-- An $n$-ary fuzzy hyperoperation is associative if all slots `i, j : Fin n` agree on
$(2n - 1)$-tuples. -/
@[expose] def IsAssoc {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G) : Prop :=
  ∀ (i j : Fin n) (a : Fin (2 * n - 1) → G), assocTerm op i a = assocTerm op j a

/-- Definitional unfolding of `FuzzyHyperstructure.IsAssoc`. -/
lemma isAssoc_def {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G) :
    IsAssoc op = ∀ (i j : Fin n) (a : Fin (2 * n - 1) → G),
      assocTerm op i a = assocTerm op j a := rfl

/-- Characterization of `FuzzyHyperstructure.IsAssoc`. -/
@[simp, grind =] lemma isAssoc_iff {n : ℕ} {op : (Fin n → G) → LFuzzySet unitInterval G} :
    IsAssoc op ↔ ∀ (i j : Fin n) (a : Fin (2 * n - 1) → G),
      assocTerm op i a = assocTerm op j a := Iff.rfl

private lemma assocTermFuzzy_eq_iSup {n : ℕ}
    (op : (Fin n → G) → LFuzzySet unitInterval G) (i : Fin n)
    (μ : Fin (2 * n - 1) → LFuzzySet unitInterval G) :
    assocTermFuzzy op i μ =
      ⨆ (a : Fin (2 * n - 1) → G) (_ : ∀ p, a p ∈ supp (μ p)), assocTerm op i a := by
  refine LFuzzySet.ext (funext fun z ↦ ?_)
  rw [assocTermFuzzy_def, eval_def]
  simp_rw [LFuzzySet.iSup_apply]
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · have hbi := hb i
    have hlt : ¬ i < i := lt_irrefl i
    simp only [hlt, ↓reduceIte, mem_supp_eval_iff] at hbi
    rcases hbi with ⟨c, hc, hcb⟩
    let a' : Fin (2 * n - 1) → G := fun p ↦
      if hp1 : p.val < i.val then b ⟨p.val, by omega⟩
      else if hp2 : p.val < i.val + n then c ⟨p.val - i.val, by omega⟩
      else b ⟨p.val - (n - 1), by have := p.isLt; have := i.isLt; omega⟩
    have ha' : ∀ p, a' p ∈ supp (μ p) := by
      intro p
      dsimp only [a']
      split_ifs with hp1 hp2
      · have hk := hb ⟨p.val, by omega⟩
        have hltp : (⟨p.val, by omega⟩ : Fin n) < i := hp1
        simpa [hltp] using hk
      · have h := hc ⟨p.val - i.val, by omega⟩
        have hid : i.val + (p.val - i.val) = p.val := by omega
        simpa [hid] using h
      · have hk := hb ⟨p.val - (n - 1), by have := p.isLt; have := i.isLt; omega⟩
        have hnotlt : ¬ (⟨p.val - (n - 1), by
          have := p.isLt; have := i.isLt; omega⟩ : Fin n) < i := by
          change ¬ (p.val - (n - 1) < i.val); omega
        have hnotEq : (⟨p.val - (n - 1), by
          have := p.isLt; have := i.isLt; omega⟩ : Fin n) ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hid : n - 1 + (p.val - (n - 1)) = p.val := by omega
        simpa [hnotlt, hnotEq, hid] using hk
    refine le_iSup₂_of_le a' ha' ?_
    rw [assocTerm_def, eval_def]
    simp_rw [LFuzzySet.iSup_apply]
    refine le_iSup₂_of_le b (fun k ↦ ?_) le_rfl
    by_cases hk1 : k < i
    · have hklt : k.val < i.val := hk1
      simp [a', hk1, hklt]
    · by_cases hk2 : k = i
      · subst hk2
        simp only [lt_irrefl, ↓reduceIte, mem_supp_iff_pos] at hcb ⊢
        have hslice : innerSlice k a' = c := by
          ext r
          simp only [innerSlice_def, a']
          have h1 : ¬ (k.val + r.val < k.val) := by omega
          have h2 : k.val + r.val < k.val + n := by have := r.isLt; omega
          simp [h1, h2]
        rwa [hslice]
      · have hkgt : i.val < k.val :=
          lt_of_le_of_ne (Nat.not_lt.mp hk1) (fun h ↦ hk2 (Fin.ext h).symm)
        have hn1 : ¬ (n - 1 + k.val < i.val) := by omega
        have hn2 : ¬ (n - 1 + k.val < i.val + n) := by omega
        have hsub : n - 1 + k.val - (n - 1) = k.val := by omega
        simp [a', hk1, hk2, hn1, hn2, hsub]
  · rw [assocTerm_def, eval_def]
    simp_rw [LFuzzySet.iSup_apply]
    refine iSup₂_le fun b hb ↦ le_iSup₂_of_le b (fun k ↦ ?_) le_rfl
    have hbk := hb k
    by_cases hk1 : k < i
    · simp only [hk1, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
      simp only [hk1, ↓reduceIte]
      rw [hbk]
      exact ha _
    · by_cases hk2 : k = i
      · subst hk2
        simp only [lt_irrefl, ↓reduceIte] at hbk ⊢
        refine (mem_supp_eval_iff op _ _).mpr ⟨innerSlice k a, fun r ↦ ha _, hbk⟩
      · simp only [hk1, hk2, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk
        simp only [hk1, hk2, ↓reduceIte]
        rw [hbk]
        exact ha _

/-- Pointwise associativity of `op` lifts to arbitrary fuzzy-set tuples `μ`. -/
theorem IsAssoc.eval_assocTermFuzzy {n : ℕ} {op : (Fin n → G) → LFuzzySet unitInterval G}
    (hop : IsAssoc op) (i j : Fin n) (μ : Fin (2 * n - 1) → LFuzzySet unitInterval G) :
    assocTermFuzzy op i μ = assocTermFuzzy op j μ := by
  rw [assocTermFuzzy_eq_iSup, assocTermFuzzy_eq_iSup]
  refine iSup_congr fun a ↦ iSup_congr fun _ ↦ hop i j a

/-- An $n$-ary fuzzy hyperoperation is commutative if it is invariant under all permutations
$\sigma \in \mathbb{S}_n$. -/
@[expose] def IsComm {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G) : Prop :=
  ∀ (a : Fin n → G) (σ : Equiv.Perm (Fin n)), op (a ∘ σ) = op a

/-- Definitional unfolding of `FuzzyHyperstructure.IsComm`. -/
lemma isComm_def {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G) :
    IsComm op = ∀ (a : Fin n → G) (σ : Equiv.Perm (Fin n)), op (a ∘ σ) = op a := rfl

/-- Characterization of `FuzzyHyperstructure.IsComm`. -/
@[simp, grind =] lemma isComm_iff {n : ℕ} {op : (Fin n → G) → LFuzzySet unitInterval G} :
    IsComm op ↔ ∀ (a : Fin n → G) (σ : Equiv.Perm (Fin n)), op (a ∘ σ) = op a := Iff.rfl

/-- Commutativity of `op` lifts to `eval op` on fuzzy-set tuples. -/
theorem IsComm.eval_perm {n : ℕ} {op : (Fin n → G) → LFuzzySet unitInterval G}
    (hop : IsComm op) (μ : Fin n → LFuzzySet unitInterval G) (σ : Equiv.Perm (Fin n)) :
    eval op (μ ∘ σ) = eval op μ := by
  refine LFuzzySet.ext (funext fun z ↦ ?_)
  simp only [eval_def, LFuzzySet.iSup_apply]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · refine le_iSup₂_of_le (a ∘ σ.symm) (fun i ↦ ?_) ?_
    · simpa using ha (σ.symm i)
    · have := hop (a ∘ σ.symm) σ
      have hid : (a ∘ σ.symm) ∘ σ = a := by ext k; simp
      rw [hid] at this
      rw [← this]
  · refine le_iSup₂_of_le (a ∘ σ) (fun i ↦ ha (σ i)) ?_
    rw [hop a σ]

/-- An $F^n$-hyperoperation is an $F^n$-operation (single-valued) if `supp (op a)` is
a subsingleton (hence singleton when `op` is total) for every input `a`. -/
@[expose] def IsSingleValued {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G) : Prop :=
  ∀ a : Fin n → G, (supp (op a)).Subsingleton

/-- Definitional unfolding of `FuzzyHyperstructure.IsSingleValued`. -/
lemma isSingleValued_def {n : ℕ} (op : (Fin n → G) → LFuzzySet unitInterval G) :
    IsSingleValued op = ∀ a : Fin n → G, (supp (op a)).Subsingleton := rfl

/-- Characterization of `FuzzyHyperstructure.IsSingleValued`. -/
@[simp, grind =] lemma isSingleValued_iff {n : ℕ}
    {op : (Fin n → G) → LFuzzySet unitInterval G} :
    IsSingleValued op ↔ ∀ a : Fin n → G, (supp (op a)).Subsingleton := Iff.rfl

end AssociativityCommutativitySingleValued

section Typeclasses

/-- An $F^n$-semihypergroup: a nonempty associative $n$-ary fuzzy hyperoperation. -/
class FSemihypergroup (n : ℕ) (G : Type*) where
  /-- The $n$-ary fuzzy hyperoperation $f : G^n \to L^G_*$. -/
  fhop : (Fin n → G) → LFuzzySet unitInterval G
  /-- Non-nullness of every fuzzy hyperproduct. -/
  fhop_ne_bot : ∀ a, fhop a ≠ ⊥
  /-- Positive arity `1 ≤ n`. -/
  one_le : 1 ≤ n
  /-- Associativity of `fhop`. -/
  fhop_assoc : IsAssoc fhop

/-- An $F^n$-semigroup: an $F^n$-semihypergroup whose operation is single-valued
($F^n$-operation). -/
class FSemigroup (n : ℕ) (G : Type*) extends FSemihypergroup n G where
  /-- Every value `fhop a` has singleton support. -/
  fhop_singleValued : IsSingleValued fhop

/-- A canonical $F^m$-hypergroup `(G, f, e, ⁻¹)` for `2 ≤ m`. -/
class CanonicalFHypergroup (m : ℕ) (G : Type*) where
  /-- The $m$-ary fuzzy hyperaddition $f : G^m \to L^G_*$. -/
  hadd : (Fin m → G) → LFuzzySet unitInterval G
  /-- Non-nullness of every fuzzy hypersum. -/
  hadd_ne_bot : ∀ a, hadd a ≠ ⊥
  /-- Arity `2 ≤ m`. -/
  two_le_add : 2 ≤ m
  /-- Associativity of fuzzy hyperaddition. -/
  hadd_assoc : IsAssoc hadd
  /-- Commutativity of fuzzy hyperaddition under $\mathbb{S}_m$. -/
  hadd_comm : IsComm hadd
  /-- Distinguished $F$-identity element `e`. -/
  zero : G
  /-- Unary inverse operation `⁻¹ : G → G`. -/
  inv : G → G
  /-- Scalar $F$-identity axiom: $\mathrm{supp}(f(a, e^{(m-1)})) = \{a\}$. -/
  supp_hadd_zero : ∀ a : G, supp (hadd (singleVec ⟨0, by omega⟩ a zero)) = {a}
  /-- Inverse existence: $e \in \mathrm{supp}(f(a, a^{-1}, e^{(m-2)}))$. -/
  zero_mem_hadd_inv : ∀ a : G, zero ∈ supp (hadd (pairVec a (inv a) zero))
  /-- Reversibility axiom: $a \in \mathrm{supp}(f(a_1^m)) \implies a_i \in
  \mathrm{supp}(f(a_1^{-1},\dots,a_{i-1}^{-1},a,a_{i+1}^{-1},\dots,a_m^{-1}))$. -/
  hadd_rev : ∀ (a : Fin m → G) (y : G) (i : Fin m),
    y ∈ supp (hadd a) → a i ∈ supp (hadd (Function.update (fun j ↦ inv (a j)) i y))

namespace CanonicalFHypergroup

/-- Binary hyperaddition $a \oplus b := \mathrm{supp}(f(a, b, e^{(m-2)}))$ on `G`. -/
@[expose] def badd (m : ℕ) {G : Type*} [CanonicalFHypergroup m G] (a b : G) : Set G :=
  supp (hadd (pairVec (m := m) a b (zero m)))

/-- Definitional unfolding of `CanonicalFHypergroup.badd`. -/
lemma badd_def (m : ℕ) {G : Type*} [CanonicalFHypergroup m G] (a b : G) :
    badd m a b = supp (hadd (pairVec (m := m) a b (zero m))) := rfl

section WithCanonical

variable {m : ℕ} {G : Type*} [CanonicalFHypergroup m G]

/-- Every `CanonicalFHypergroup m G` induces an `FSemihypergroup m G` under `hadd`. -/
@[expose, instance_reducible] def toFSemihypergroup : FSemihypergroup m G where
  fhop := hadd
  fhop_ne_bot := hadd_ne_bot
  one_le := Nat.le_of_succ_le (two_le_add G)
  fhop_assoc := hadd_assoc

/-- `singleVec i a (zero m)` has support `{a}` for every slot `i : Fin m`. -/
@[simp] theorem supp_hadd_singleVec_zero (i : Fin m) (a : G) :
    supp (hadd (singleVec i a (zero m))) = {a} := by
  have hm : 2 ≤ m := two_le_add G
  let i₀ : Fin m := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i
  have hvec : singleVec i₀ a (zero m) ∘ σ = singleVec i a (zero m) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [σ]
    · have hk0 : σ k ≠ i₀ := by
        intro h
        exact hk (σ.injective (by simpa [σ] using h))
      simp [singleVec_of_ne hk, singleVec_of_ne hk0]
  rw [← hvec, hadd_comm]
  exact supp_hadd_zero a

/-- Permuting `pairVec` swaps its first two arguments under `hadd`. -/
theorem hadd_pairVec_comm (a b e : G) :
    hadd (pairVec (m := m) a b e) = hadd (pairVec (m := m) b a e) := by
  have hm : 2 ≤ m := two_le_add G
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  have hvec : pairVec (m := m) b a e ∘ σ = pairVec (m := m) a b e := by
    ext k
    by_cases hk0 : k = i₀
    · subst hk0
      have : σ i₀ = i₁ := Equiv.swap_apply_left i₀ i₁
      simp [this, i₀, i₁, pairVec_def]
    · by_cases hk1 : k = i₁
      · subst hk1
        have : σ i₁ = i₀ := Equiv.swap_apply_right i₀ i₁
        simp [this, i₀, i₁, pairVec_def]
      · have hσ : σ k = k := Equiv.swap_apply_of_ne_of_ne hk0 hk1
        have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        simp [hσ, pairVec_def, hk0v, hk1v]
  rw [← hvec]
  exact hadd_comm (pairVec (m := m) b a e) σ

/-- Right identity law for binary hyperaddition `badd`. -/
lemma badd_zero_eq (a : G) : badd m a (zero m) = {a} := by
  have hm : 2 ≤ m := two_le_add G
  have hvec : pairVec (m := m) a (zero m) (zero m) =
      singleVec ⟨0, by omega⟩ a (zero m) := by
    ext k
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      simp [hk, pairVec_def, singleVec_self]
    · have hk : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      simp [pairVec_def, singleVec_of_ne hk, hk0]
  rw [badd_def, hvec, supp_hadd_zero]

/-- Commutativity of binary hyperaddition `badd`. -/
lemma badd_comm_set (a b : G) : badd m a b = badd m b a := by
  rw [badd_def, hadd_pairVec_comm, ← badd_def]

/-- Left identity law for binary hyperaddition `badd`. -/
lemma zero_badd_eq (a : G) : badd m (zero m) a = {a} := by
  rw [badd_comm_set, badd_zero_eq]

/-- The $F$-identity element satisfies `inv m (zero m) = zero m`. -/
@[simp] theorem inv_zero : inv m (zero m : G) = zero m := by
  have h := zero_mem_hadd_inv (m := m) (zero m : G)
  rw [← badd_def, zero_badd_eq, Set.mem_singleton_iff] at h
  exact h.symm

/-- Reversibility law for binary hyperaddition `badd`. -/
lemma mem_badd_rev {a b c : G} (hc : c ∈ badd m a b) :
    a ∈ badd m c (inv m b) ∧ b ∈ badd m (inv m a) c := by
  have hm : 2 ≤ m := two_le_add G
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  rw [badd_def] at hc
  have hrev0 := hadd_rev (pairVec (m := m) a b (zero m)) c i₀ hc
  have hrev1 := hadd_rev (pairVec (m := m) a b (zero m)) c i₁ hc
  have h0 : Function.update (fun j : Fin m ↦ inv m (pairVec (m := m) a b (zero m) j)) i₀ c =
      pairVec (m := m) c (inv m b) (zero m) := by
    ext k
    by_cases hk0 : k = i₀
    · subst hk0; simp [pairVec_def, i₀]
    · by_cases hk1 : k = i₁
      · subst hk1
        have hk0v : i₁.val ≠ 0 := by simp [i₁]
        simp [hk0, pairVec_def, hk0v, i₁]
      · have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        simp [Function.update_of_ne hk0, pairVec_def, hk0v, hk1v, inv_zero]
  have h1 : Function.update (fun j : Fin m ↦ inv m (pairVec (m := m) a b (zero m) j)) i₁ c =
      pairVec (m := m) (inv m a) c (zero m) := by
    ext k
    by_cases hk1 : k = i₁
    · subst hk1; simp [pairVec_def, i₁]
    · by_cases hk0 : k = i₀
      · subst hk0
        simp [hk1, pairVec_def, i₀]
      · have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        simp [Function.update_of_ne hk1, pairVec_def, hk0v, hk1v, inv_zero]
  rw [h0] at hrev0
  rw [h1] at hrev1
  simpa [badd_def, i₀, i₁, pairVec_def] using And.intro hrev0 hrev1

/-- Uniqueness of the additive inverse in a canonical $F^m$-hypergroup. -/
theorem eq_inv_of_zero_mem {a b : G}
    (h : zero m ∈ supp (hadd (pairVec (m := m) a b (zero m)))) : b = inv m a := by
  have hb : b ∈ badd m (inv m a) (zero m) := (mem_badd_rev h).2
  rwa [badd_zero_eq, Set.mem_singleton_iff] at hb

/-- Involution law for the additive inverse: `(a⁻¹)⁻¹ = a`. -/
@[simp] theorem inv_inv (a : G) : inv m (inv m a) = a := by
  have h : zero m ∈ supp (hadd (pairVec (m := m) (inv m a) a (zero m))) := by
    rw [hadd_pairVec_comm]
    exact zero_mem_hadd_inv a
  exact (eq_inv_of_zero_mem h).symm

private lemma hadd_last_zero_eq (u v : G) :
    hadd (fun k : Fin m ↦ if k.val = 0 then u else if k.val = m - 1 then v else zero m) =
      hadd (pairVec (m := m) u v (zero m)) := by
  have hm : 2 ≤ m := two_le_add G
  let i₁ : Fin m := ⟨1, hm⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₁ im
  have hvec : pairVec (m := m) u v (zero m) ∘ σ =
      fun k : Fin m ↦ if k.val = 0 then u else if k.val = m - 1 then v else zero m := by
    ext k
    change pairVec (m := m) u v (zero m) (σ k) = _
    by_cases hk0 : k.val = 0
    · have hk1 : k ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁, hk0])
      have hkm : k ≠ im := Fin.ne_of_val_ne (by simp [im]; omega)
      have hσ : σ k = k := Equiv.swap_apply_of_ne_of_ne hk1 hkm
      rw [hσ]
      simp only [pairVec_def, hk0, ↓reduceIte]
    · by_cases hkm : k = im
      · subst hkm
        have hσ : σ im = i₁ := Equiv.swap_apply_right i₁ im
        have himv : im.val = m - 1 := rfl
        have hm0 : m - 1 ≠ 0 := by omega
        rw [hσ, pairVec_one hm]
        simp [hm0, himv]
      · by_cases hk1 : k = i₁
        · subst hk1
          have hσ : σ i₁ = im := Equiv.swap_apply_left i₁ im
          by_cases hm2 : m = 2
          · exact absurd (Fin.ext (by simp [i₁, im, hm2])) hkm
          · have h2m : 2 ≤ im.val := by simp [im]; omega
            have hi1v : i₁.val ≠ m - 1 := by simp [i₁]; omega
            rw [hσ, pairVec_of_two_le h2m]
            simp [hk0, hi1v]
        · have hσ : σ k = k := Equiv.swap_apply_of_ne_of_ne hk1 hkm
          have hk1v : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
          have hkmv : k.val ≠ m - 1 := fun h ↦ hkm (Fin.ext h)
          rw [hσ]
          simp [pairVec_def, hk0, hk1v, hkmv]
  rw [← hvec]
  exact hadd_comm (pairVec (m := m) u v (zero m)) σ

/-- Associativity law for binary hyperaddition `badd`. -/
lemma badd_assoc_eval (a b c : G) :
    Hyperop.hopRight (badd m) (badd m a b) c = Hyperop.hopLeft (badd m) a (badd m b c) := by
  have hm : 2 ≤ m := two_le_add G
  let vec : Fin (2 * m - 1) → G := fun p ↦
    if p.val = 0 then a
    else if p.val = 1 then b
    else if p.val = m then c
    else zero m
  have ha := hadd_assoc ⟨0, by omega⟩ ⟨1, hm⟩ vec
  have hL : supp (assocTerm hadd ⟨0, by omega⟩ vec) =
      Hyperop.hopRight (badd m) (badd m a b) c := by
    ext z
    simp only [assocTerm_def, mem_supp_eval_iff, Hyperop.mem_hopRight_iff, badd_def]
    have hinner : innerSlice ⟨0, by omega⟩ vec = pairVec (m := m) a b (zero m) := by
      ext r
      simp only [innerSlice_def, pairVec_def, vec]
      have hr : r.val < m := r.isLt
      by_cases hr0 : r.val = 0 <;> by_cases hr1 : r.val = 1 <;>
        simp [hr0, hr1, Nat.ne_of_lt hr]
    constructor
    · rintro ⟨w, hw, hzw⟩
      have hw0 : w ⟨0, by omega⟩ ∈ supp (hadd (pairVec (m := m) a b (zero m))) := by
        simpa [hinner] using hw ⟨0, by omega⟩
      have hw1 : w ⟨1, hm⟩ = c := by
        have := hw ⟨1, hm⟩
        have hgt : ¬ (⟨1, hm⟩ : Fin m) < ⟨0, by omega⟩ := by change ¬ (1 < 0); omega
        have hne : (⟨1, hm⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp only [hgt, hne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at this
        have hm1 : m - 1 + 1 = m := by omega
        simpa [vec, hm1, show m ≠ 0 by omega, show m ≠ 1 by omega] using this
      refine ⟨w ⟨0, by omega⟩, hw0, ?_⟩
      have hwvec : w = pairVec (m := m) (w ⟨0, by omega⟩) c (zero m) := by
        ext k
        by_cases hk0 : k.val = 0
        · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
          simp [hk, pairVec_def]
        · by_cases hk1 : k.val = 1
          · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
            simp [hk, hw1]
          · have hge : 2 ≤ k.val := by omega
            have := hw k
            have hlt : ¬ k < ⟨0, by omega⟩ := by change ¬ (k.val < 0); omega
            have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
            simp only [hlt, hne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at this
            have hm0 : m - 1 + k.val ≠ 0 := by omega
            have hm1 : m - 1 + k.val ≠ 1 := by omega
            have hmm : m - 1 + k.val ≠ m := by omega
            simp only [vec, hm0, hm1, hmm, ↓reduceIte] at this
            rw [pairVec_of_two_le hge, this]
      rwa [← hwvec]
    · rintro ⟨u, hu, hzu⟩
      refine ⟨pairVec (m := m) u c (zero m), fun k ↦ ?_, hzu⟩
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk]
        simpa [pairVec_def, hinner] using hu
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
          have hlt : ¬ (⟨1, hm⟩ : Fin m) < ⟨0, by omega⟩ := by change ¬ (1 < 0); omega
          have hne : (⟨1, hm⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          have hm1 : m - 1 + 1 = m := by omega
          rw [hk]
          simp [hlt, hne, pairVec_one hm, vec, hm1, show m ≠ 0 by omega, show m ≠ 1 by omega]
        · have hge : 2 ≤ k.val := by omega
          have hlt : ¬ k < ⟨0, by omega⟩ := by change ¬ (k.val < 0); omega
          have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          have hm0 : m - 1 + k.val ≠ 0 := by omega
          have hm1 : m - 1 + k.val ≠ 1 := by omega
          have hmm : m - 1 + k.val ≠ m := by omega
          simp only [hlt, hne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff,
            pairVec_of_two_le hge, vec, hm0, hm1, hmm]
  have hR : supp (assocTerm hadd ⟨1, hm⟩ vec) =
      Hyperop.hopLeft (badd m) a (badd m b c) := by
    ext z
    simp only [assocTerm_def, mem_supp_eval_iff, Hyperop.mem_hopLeft_iff, badd_def]
    have hinner : hadd (innerSlice ⟨1, hm⟩ vec) = hadd (pairVec (m := m) b c (zero m)) := by
      have heq : innerSlice ⟨1, hm⟩ vec =
          fun r : Fin m ↦ if r.val = 0 then b else if r.val = m - 1 then c else zero m := by
        ext r
        simp only [innerSlice_def, vec]
        have hr : r.val < m := r.isLt
        split_ifs <;> first | rfl | omega
      rw [heq, hadd_last_zero_eq]
    constructor
    · rintro ⟨w, hw, hzw⟩
      have hw0 : w ⟨0, by omega⟩ = a := by
        have := hw ⟨0, by omega⟩
        have hlt : (⟨0, by omega⟩ : Fin m) < ⟨1, hm⟩ := by change 0 < 1; omega
        simpa [hlt, vec] using this
      have hw1 : w ⟨1, hm⟩ ∈ supp (hadd (pairVec (m := m) b c (zero m))) := by
        have := hw ⟨1, hm⟩
        have hlt : ¬ (⟨1, hm⟩ : Fin m) < ⟨1, hm⟩ := lt_irrefl _
        simpa [hlt, hinner] using this
      refine ⟨w ⟨1, hm⟩, hw1, ?_⟩
      have hwvec : w = pairVec (m := m) a (w ⟨1, hm⟩) (zero m) := by
        ext k
        by_cases hk0 : k.val = 0
        · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
          simp [hk, pairVec_def, hw0]
        · by_cases hk1 : k.val = 1
          · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
            simp [hk]
          · have hge : 2 ≤ k.val := by omega
            have := hw k
            have hlt : ¬ k < ⟨1, hm⟩ := by change ¬ (k.val < 1); omega
            have hne : k ≠ ⟨1, hm⟩ := fun h ↦ hk1 (congrArg Fin.val h)
            simp only [hlt, hne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at this
            have hm0 : m - 1 + k.val ≠ 0 := by omega
            have hm1 : m - 1 + k.val ≠ 1 := by omega
            have hmm : m - 1 + k.val ≠ m := by omega
            simp only [vec, hm0, hm1, hmm, ↓reduceIte] at this
            rw [pairVec_of_two_le hge, this]
      rwa [← hwvec]
    · rintro ⟨v, hv, hzv⟩
      refine ⟨pairVec (m := m) a v (zero m), fun k ↦ ?_, hzv⟩
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        have hlt : (⟨0, by omega⟩ : Fin m) < ⟨1, hm⟩ := by change 0 < 1; omega
        rw [hk]
        simp [hlt, pairVec_def, vec]
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
          have hlt : ¬ (⟨1, hm⟩ : Fin m) < ⟨1, hm⟩ := lt_irrefl _
          rw [hk]
          simpa [hlt, hinner, pairVec_one hm] using hv
        · have hge : 2 ≤ k.val := by omega
          have hlt : ¬ k < ⟨1, hm⟩ := by change ¬ (k.val < 1); omega
          have hne : k ≠ ⟨1, hm⟩ := fun h ↦ hk1 (congrArg Fin.val h)
          simp only [hlt, hne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff,
            pairVec_of_two_le hge, vec]
          split_ifs <;> first | rfl | omega
  rw [← hL, ← hR, ha]

end WithCanonical

/-- Every canonical $F^m$-hypergroup induces an `AddCanonicalHypergroup` structure via
`x + y = supp (f (x, y, e^{(m-2)}))`. -/
@[expose, instance_reducible] def toAddCanonicalHypergroup (m : ℕ) (G : Type*)
    [CanonicalFHypergroup m G] : AddCanonicalHypergroup G where
  hadd := badd m
  hadd_nonempty a b := by
    rw [badd_def]
    exact supp_nonempty (hadd_ne_bot _)
  hadd_assoc := badd_assoc_eval
  zero := zero m
  zero_hadd := zero_badd_eq
  hadd_zero := badd_zero_eq
  neg := inv m
  mem_hadd_rev hc := mem_badd_rev hc
  hadd_comm := badd_comm_set

section WithCanonicalDeriv

variable {m : ℕ} {G : Type*} [CanonicalFHypergroup m G]

private lemma mem_badd_inv_iff {a b c : G} :
    c ∈ badd m a b ↔ inv m c ∈ badd m (inv m a) (inv m b) := by
  constructor
  · intro hc
    have h1 : a ∈ badd m c (inv m b) := (mem_badd_rev hc).1
    have h2 : inv m b ∈ badd m (inv m c) a := (mem_badd_rev h1).2
    have h3 : inv m c ∈ badd m (inv m b) (inv m a) := (mem_badd_rev h2).1
    rwa [badd_comm_set] at h3
  · intro hc
    have h1 : inv m a ∈ badd m (inv m c) (inv m (inv m b)) := (mem_badd_rev hc).1
    rw [inv_inv] at h1
    have h2 : b ∈ badd m (inv m (inv m c)) (inv m a) := (mem_badd_rev h1).2
    rw [inv_inv] at h2
    have h3 : c ∈ badd m b (inv m (inv m a)) := (mem_badd_rev h2).1
    rw [inv_inv] at h3
    rwa [badd_comm_set] at h3

private lemma hadd_lastTwo_zero_eq (u v : G) :
    hadd (fun k : Fin m ↦ if k.val = m - 2 then u else if k.val = m - 1 then v else zero m) =
      hadd (pairVec (m := m) u v (zero m)) := by
  have hm : 2 ≤ m := two_le_add G
  let σ : Equiv.Perm (Fin m) := Fin.revPerm
  have hvec : pairVec (m := m) v u (zero m) ∘ σ =
      fun k : Fin m ↦ if k.val = m - 2 then u else if k.val = m - 1 then v else zero m := by
    ext k
    change pairVec (m := m) v u (zero m) k.rev = _
    have hk : k.val < m := k.isLt
    have hrev : k.rev.val = m - (k.val + 1) := Fin.val_rev k
    dsimp only [pairVec_def]
    split_ifs <;> first | rfl | omega
  rw [← hvec, hadd_comm, hadd_pairVec_comm]

private lemma supp_hadd_shift_step (a : Fin m → G) :
    supp (hadd a) = Hyperop.hopRight (badd m)
      (supp (hadd (fun k : Fin m ↦ if k.val = 0 then zero m
        else a ⟨k.val - 1, by have := k.isLt; omega⟩)))
      (a ⟨m - 1, by have : 2 ≤ m := two_le_add G; omega⟩) := by
  have hm : 2 ≤ m := two_le_add G
  let im2 : Fin m := ⟨m - 2, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let vec : Fin (2 * m - 1) → G := fun p ↦
    if hp : p.val < m - 1 then zero m else a ⟨p.val - (m - 1), by have := p.isLt; omega⟩
  have ha := hadd_assoc im2 im1 vec
  have hinner_m1 : innerSlice im1 vec = a := by
    ext r
    simp only [innerSlice_def, vec]
    have hge : ¬ (m - 1 + r.val < m - 1) := by omega
    simp [im1, hge]
  have hsupp_m1 : supp (assocTerm hadd im1 vec) = supp (hadd a) := by
    ext z
    simp only [assocTerm_def, mem_supp_eval_iff]
    constructor
    · rintro ⟨b, hb, hzb⟩
      have hsingle : b = singleVec im1 (b im1) (zero m) := by
        ext k
        by_cases hk : k = im1
        · subst hk; simp
        · have := hb k
          have hlt : k < im1 := Nat.lt_of_le_of_ne
            (by have := k.isLt; change k.val ≤ m - 1; omega) (fun h ↦ hk (Fin.ext h))
          simp only [hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec] at this
          split_ifs at this with hp
          · rw [singleVec_of_ne hk, this]
          · exact absurd (show k.val < m - 1 from hlt) hp
      rw [hsingle] at hzb
      have hz_eq : z = b im1 := by
        have hmem : z ∈ supp (hadd (singleVec im1 (b im1) (zero m))) := hzb
        rwa [supp_hadd_singleVec_zero, Set.mem_singleton_iff] at hmem
      have hbim1 := hb im1
      have hlt : ¬ im1 < im1 := lt_irrefl _
      simp only [hlt, ↓reduceIte, hinner_m1] at hbim1
      rwa [hz_eq]
    · intro hz
      refine ⟨singleVec im1 z (zero m), fun k ↦ ?_, ?_⟩
      · by_cases hk : k = im1
        · subst hk
          have hlt : ¬ im1 < im1 := lt_irrefl _
          simpa [hlt, hinner_m1] using hz
        · have hlt : k < im1 := Nat.lt_of_le_of_ne
            (by have := k.isLt; change k.val ≤ m - 1; omega) (fun h ↦ hk (Fin.ext h))
          have hltv : k.val < m - 1 := hlt
          simp [hlt, singleVec_of_ne hk, vec, hltv]
      · rw [supp_hadd_singleVec_zero, Set.mem_singleton_iff]
  have hinner_m2 : innerSlice im2 vec =
      (fun k : Fin m ↦ if k.val = 0 then zero m
        else a ⟨k.val - 1, by have := k.isLt; omega⟩) := by
    ext k
    dsimp only [innerSlice_def, vec]
    split_ifs with hp hk0 hk0
    · rfl
    · have him2 : im2.val = m - 2 := rfl; omega
    · have him2 : im2.val = m - 2 := rfl; omega
    · congr 1; ext; change m - 2 + k.val - (m - 1) = k.val - 1; omega
  have hsupp_m2 : supp (assocTerm hadd im2 vec) = Hyperop.hopRight (badd m)
      (supp (hadd (fun k : Fin m ↦ if k.val = 0 then zero m
        else a ⟨k.val - 1, by have := k.isLt; omega⟩)))
      (a im1) := by
    ext z
    simp only [assocTerm_def, mem_supp_eval_iff, Hyperop.mem_hopRight_iff, badd_def]
    constructor
    · rintro ⟨b, hb, hzb⟩
      have hbm2 := hb im2
      have hlt2 : ¬ im2 < im2 := lt_irrefl _
      simp only [hlt2, ↓reduceIte, hinner_m2] at hbm2
      have hbm1 : b im1 = a im1 := by
        have := hb im1
        have hlt1 : ¬ im1 < im2 := by change ¬ (m - 1 < m - 2); omega
        have hne1 : im1 ≠ im2 := Fin.ne_of_val_ne (by simp [im1, im2]; omega)
        simp only [hlt1, hne1, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec] at this
        have hge : ¬ (m - 1 + (m - 1) < m - 1) := by omega
        have hsub : m - 1 + (m - 1) - (m - 1) = m - 1 := by omega
        simpa [im1, hge, hsub] using this
      refine ⟨b im2, hbm2, ?_⟩
      have hb_eq : b = fun k : Fin m ↦
          if k.val = m - 2 then b im2 else if k.val = m - 1 then a im1 else zero m := by
        ext k
        by_cases hk2 : k.val = m - 2
        · have hk : k = im2 := Fin.ext hk2
          subst hk; simp [im2]
        · by_cases hk1 : k.val = m - 1
          · have hk : k = im1 := Fin.ext hk1
            subst hk
            have hne2 : m - 1 ≠ m - 2 := by omega
            simp [im1, hbm1, hne2]
          · have hlt : k < im2 := show k.val < im2.val from
              Nat.lt_of_le_of_ne (by change k.val ≤ m - 2; have := k.isLt; omega)
                (by change k.val ≠ m - 2; exact hk2)
            have hltv : k.val < m - 1 := by change k.val < m - 2 at hlt; omega
            have := hb k
            simp only [hlt, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec, hltv] at this
            simp [hk1, hk2, this]
      rw [hb_eq, hadd_lastTwo_zero_eq] at hzb
      exact hzb
    · rintro ⟨u, hu, hzu⟩
      refine ⟨fun k : Fin m ↦
        if k.val = m - 2 then u else if k.val = m - 1 then a im1 else zero m, fun k ↦ ?_, ?_⟩
      · by_cases hk2 : k.val = m - 2
        · have hk : k = im2 := Fin.ext hk2
          subst hk
          have hlt2 : ¬ im2 < im2 := lt_irrefl _
          simp only [im2, ↓reduceIte, hlt2, hinner_m2]
          exact hu
        · by_cases hk1 : k.val = m - 1
          · have hk : k = im1 := Fin.ext hk1
            subst hk
            have hlt1 : ¬ im1 < im2 := by change ¬ (m - 1 < m - 2); omega
            have hne1 : im1 ≠ im2 := Fin.ne_of_val_ne (by simp [im1, im2]; omega)
            have hne2 : m - 1 ≠ m - 2 := by omega
            have hge : ¬ (m - 1 + (m - 1) < m - 1) := by omega
            have hsub : m - 1 + (m - 1) - (m - 1) = m - 1 := by omega
            simp only [im1, hne2, ↓reduceIte, hlt1, hne1, supp_crisp, Set.mem_singleton_iff, vec]
            simp [hge, hsub]
          · have hlt : k < im2 := show k.val < im2.val from
              Nat.lt_of_le_of_ne (by change k.val ≤ m - 2; have := k.isLt; omega)
                (by change k.val ≠ m - 2; exact hk2)
            have hltv : k.val < m - 1 := by change k.val < m - 2 at hlt; omega
            simp [hk1, hk2, hlt, vec, hltv]
      · rwa [hadd_lastTwo_zero_eq]
  rw [← hsupp_m1, ← ha, hsupp_m2]

private lemma inv_hadd_mem_of_suffix :
    ∀ (d : ℕ) (a : Fin m → G),
      (∀ i : Fin m, i.val + d < m - 1 → a i = zero m) →
      ∀ y : G, y ∈ supp (hadd a) → inv m y ∈ supp (hadd (fun j ↦ inv m (a j))) := by
  intro d
  have hm : 2 ≤ m := two_le_add G
  induction d with
  | zero =>
    intro a ha y hy
    have ha_single : a = singleVec ⟨m - 1, by omega⟩ (a ⟨m - 1, by omega⟩) (zero m) := by
      ext i
      by_cases him : i.val = m - 1
      · have hi : i = ⟨m - 1, by omega⟩ := Fin.ext him
        simp [hi]
      · have hilt : i.val + 0 < m - 1 := by have := i.isLt; omega
        have hi : i ≠ ⟨m - 1, by omega⟩ := fun h ↦ him (congrArg Fin.val h)
        rw [singleVec_of_ne hi, ha i hilt]
    have hy_eq : y = a ⟨m - 1, by omega⟩ := by
      rw [ha_single, supp_hadd_singleVec_zero, Set.mem_singleton_iff] at hy
      exact hy
    have hinv_single : (fun j ↦ inv m (a j)) =
        singleVec ⟨m - 1, by omega⟩ (inv m (a ⟨m - 1, by omega⟩)) (zero m) := by
      ext j
      rw [ha_single]
      by_cases hj : j = ⟨m - 1, by omega⟩
      · subst hj; simp
      · simp [singleVec_of_ne hj, inv_zero]
    rw [hinv_single, supp_hadd_singleVec_zero, Set.mem_singleton_iff, hy_eq]
  | succ d ih =>
    intro a ha y hy
    let a' : Fin m → G := fun i ↦
      if i.val = 0 then zero m else a ⟨i.val - 1, by have := i.isLt; omega⟩
    have ha' : ∀ i : Fin m, i.val + d < m - 1 → a' i = zero m := by
      intro i hi
      dsimp only [a']
      split_ifs with hi0
      · rfl
      · exact ha ⟨i.val - 1, by have := i.isLt; omega⟩ (by dsimp; omega)
    have hshift := supp_hadd_shift_step a
    rw [hshift, Hyperop.mem_hopRight_iff] at hy
    rcases hy with ⟨u, hu, hzu⟩
    have hu' := ih a' ha' u hu
    have hinv_z := (mem_badd_inv_iff).mp hzu
    have hshift_inv := supp_hadd_shift_step (fun j ↦ inv m (a j))
    have ha'_inv : (fun i : Fin m ↦ if i.val = 0 then zero m else
        inv m (a ⟨i.val - 1, by have := i.isLt; omega⟩)) = (fun j ↦ inv m (a' j)) := by
      ext i
      dsimp only [a']
      split_ifs <;> simp [inv_zero]
    rw [ha'_inv] at hshift_inv
    rw [hshift_inv, Hyperop.mem_hopRight_iff]
    exact ⟨inv m u, hu', hinv_z⟩

/-- Sign-reversal law for $m$-ary hyperaddition:
`y ∈ supp (hadd a) ↔ inv m y ∈ supp (hadd (inv m ∘ a))`. -/
theorem inv_hadd_mem_iff (a : Fin m → G) (y : G) :
    y ∈ supp (hadd a) ↔ inv m y ∈ supp (hadd (fun j ↦ inv m (a j))) := by
  have hm : 2 ≤ m := two_le_add G
  constructor
  · exact inv_hadd_mem_of_suffix (m - 1) a (fun _ h ↦ absurd h (by omega)) y
  · intro hy
    have h := inv_hadd_mem_of_suffix (m - 1) (fun j ↦ inv m (a j))
      (fun _ h ↦ absurd h (by omega)) (inv m y) hy
    simpa [inv_inv] using h

end WithCanonicalDeriv

end CanonicalFHypergroup

section DiscreteAddFHyper

/-- Associative nesting of a singleton-supported constant-level operation
`b ↦ fuzzySetOfSet {val b} t` (`0 < t`) collapses to a single evaluation of `val`. -/
theorem assocTerm_fuzzySetOfSet_singleton {G : Type*} {n : ℕ} (t : unitInterval) (ht : 0 < t)
    (val : (Fin n → G) → G) (i : Fin n) (a : Fin (2 * n - 1) → G) :
    assocTerm (fun b : Fin n → G ↦ fuzzySetOfSet {val b} t) i a =
      fuzzySetOfSet {(val fun r ↦
        if r < i then a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩
        else if r = i then val (innerSlice i a)
        else a ⟨n - 1 + r.val, by have := r.isLt; omega⟩)} t := by
  let op : (Fin n → G) → LFuzzySet unitInterval G := fun b ↦ fuzzySetOfSet {val b} t
  let w : Fin n → G := fun r ↦
    if r < i then a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩
    else if r = i then val (innerSlice i a)
    else a ⟨n - 1 + r.val, by have := r.isLt; omega⟩
  have hw : ∀ r, w r ∈ supp (if r < i then
      crisp {a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩}
      else if r = i then op (innerSlice i a)
      else crisp {a ⟨n - 1 + r.val, by have := r.isLt; omega⟩}) := by
    intro r
    dsimp only [w, op]
    split_ifs <;> simp [supp_fuzzySetOfSet ht]
  have huniq : ∀ b : Fin n → G,
      (∀ r, b r ∈ supp (if r < i then
          crisp {a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩}
        else if r = i then op (innerSlice i a)
        else crisp {a ⟨n - 1 + r.val, by have := r.isLt; omega⟩})) → b = w := by
    intro b hb
    ext r
    have hbr := hb r
    dsimp only [w, op] at hbr ⊢
    split_ifs at hbr ⊢ <;> simp_all [supp_fuzzySetOfSet ht]
  refine LFuzzySet.ext (funext fun z ↦ ?_)
  rw [assocTerm_def, eval_def]
  simp_rw [LFuzzySet.iSup_apply]
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (le_iSup₂_of_le w hw le_rfl)
  rw [huniq b hb]

/-- Partition identity for associative `Fin`-indexed products over `(2 * n - 1)` elements. -/
@[to_additive
  /-- Partition identity for associative `Fin`-indexed sums over `(2 * n - 1)` elements. -/]
theorem prod_assocTerm_vec {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (a : Fin (2 * n - 1) → M) :
    (∏ r : Fin n,
      if r < k then a ⟨r.val, by have := r.isLt; have := k.isLt; omega⟩
      else if r = k then ∏ s : Fin n, innerSlice k a s
      else a ⟨n - 1 + r.val, by have := r.isLt; omega⟩) =
      ∏ p : Fin (2 * n - 1), a p := by
  let w : Fin n → M := fun r ↦
    if r < k then a ⟨r.val, by have := r.isLt; have := k.isLt; omega⟩
    else if r = k then ∏ s : Fin n, innerSlice k a s
    else a ⟨n - 1 + r.val, by have := r.isLt; omega⟩
  let wExt : ℕ → M := fun r ↦ if hr : r < n then w ⟨r, hr⟩ else 1
  let aExt : ℕ → M := fun p ↦ if hp : p < 2 * n - 1 then a ⟨p, hp⟩ else 1
  have hk : k.val < n := k.isLt
  have hm_eq : n = k.val + 1 + (n - 1 - k.val) := by omega
  have h2m_eq : 2 * n - 1 = k.val + n + (n - 1 - k.val) := by omega
  have hw_range : ∏ r : Fin n, w r = ∏ r ∈ Finset.range n, wExt r := by
    rw [Finset.prod_range wExt]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [wExt, r.isLt]
  have ha_range : ∏ p : Fin (2 * n - 1), a p = ∏ p ∈ Finset.range (2 * n - 1), aExt p := by
    rw [Finset.prod_range aExt]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [aExt, p.isLt]
  have hL : ∏ r ∈ Finset.range n, wExt r =
      (∏ r ∈ Finset.range k.val, wExt r) * wExt k.val *
        ∏ i ∈ Finset.range (n - 1 - k.val), wExt (k.val + 1 + i) := by
    conv_lhs => rw [hm_eq]
    rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hR : ∏ p ∈ Finset.range (2 * n - 1), aExt p =
      (∏ p ∈ Finset.range k.val, aExt p) * (∏ s ∈ Finset.range n, aExt (k.val + s)) *
        ∏ i ∈ Finset.range (n - 1 - k.val), aExt (k.val + n + i) := by
    conv_lhs => rw [h2m_eq]
    rw [Finset.prod_range_add, Finset.prod_range_add]
  have h1 : ∏ r ∈ Finset.range k.val, wExt r = ∏ p ∈ Finset.range k.val, aExt p := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrk : r < k.val := Finset.mem_range.mp hr
    have hrn : r < n := by omega
    have hr2 : r < 2 * n - 1 := by omega
    have hlt : (⟨r, hrn⟩ : Fin n) < k := hrk
    simp [wExt, w, aExt, hrn, hr2, hlt]
  have h2 : wExt k.val = ∏ s ∈ Finset.range n, aExt (k.val + s) := by
    have hk_eq : wExt k.val = ∏ s : Fin n, innerSlice k a s := by
      simp [wExt, w, hk]
    rw [hk_eq, Finset.prod_range (fun s ↦ aExt (k.val + s))]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hks : k.val + s.val < 2 * n - 1 := by have := s.isLt; omega
    simp [innerSlice_def, aExt, hks]
  have h3 : ∏ i ∈ Finset.range (n - 1 - k.val), wExt (k.val + 1 + i) =
      ∏ i ∈ Finset.range (n - 1 - k.val), aExt (k.val + n + i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n - 1 - k.val := Finset.mem_range.mp hi
    have hrn : k.val + 1 + i < n := by omega
    have hlt : ¬ (⟨k.val + 1 + i, hrn⟩ : Fin n) < k := by
      change ¬ (k.val + 1 + i < k.val); omega
    have hne : (⟨k.val + 1 + i, hrn⟩ : Fin n) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hid : n - 1 + (k.val + 1 + i) = k.val + n + i := by omega
    have h2n : k.val + n + i < 2 * n - 1 := by omega
    simp [wExt, w, hrn, hlt, hne, aExt, h2n, hid]
  rw [hw_range, ha_range, hL, hR, h1, h2, h3]

/-- Constant-level discrete $F^m$-hypergroup on an additive commutative group `(G, +, 0, -)`
with level parameter `t : unitInterval` (`0 < t`), where
$f(a_1,\dots,a_m) = \{a_1 + \dots + a_m\}_t$. -/
@[expose, instance_reducible] noncomputable def DiscreteAddFHyper {m : ℕ} (hm : 2 ≤ m)
    {G : Type*} [AddCommGroup G] (t : unitInterval) (ht : 0 < t) :
    CanonicalFHypergroup m G where
  hadd a := fuzzySetOfSet {∑ i : Fin m, a i} t
  hadd_ne_bot a := fuzzySetOfSet_ne_bot (Set.singleton_nonempty _) ht
  two_le_add := hm
  hadd_assoc := by
    intro i j a
    have hterm : ∀ k : Fin m, assocTerm (fun b : Fin m → G ↦ fuzzySetOfSet {∑ r, b r} t) k a =
        fuzzySetOfSet {∑ p : Fin (2 * m - 1), a p} t := by
      intro k
      rw [assocTerm_fuzzySetOfSet_singleton t ht (fun b : Fin m → G ↦ ∑ r, b r) k a]
      rw [sum_assocTerm_vec (by omega) k a]
    rw [hterm i, hterm j]
  hadd_comm := by
    intro a σ
    change fuzzySetOfSet {∑ i : Fin m, a (σ i)} t = fuzzySetOfSet {∑ i : Fin m, a i} t
    rw [Equiv.sum_comp σ]
  zero := 0
  inv := Neg.neg
  supp_hadd_zero a := by
    rw [supp_fuzzySetOfSet ht, Set.singleton_eq_singleton_iff]
    rw [Fintype.sum_eq_single ⟨0, by omega⟩ (fun k hk ↦ by simp [singleVec_of_ne hk])]
    simp
  zero_mem_hadd_inv a := by
    rw [supp_fuzzySetOfSet ht, Set.mem_singleton_iff]
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, hm⟩
    have hsplit : ∑ k : Fin m, pairVec a (-a) (0 : G) k = a + (-a) := by
      have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
      have hi1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1]
      have hzero : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, pairVec a (-a) (0 : G) k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk0 : k.val ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
        have hk1 : k.val ≠ 1 := fun h ↦ hk.1 (Fin.ext h)
        exact pairVec_of_two_le (by omega) a (-a) 0
      rw [hzero, add_zero]
      rfl
    exact hsplit.symm ▸ (add_neg_cancel a).symm
  hadd_rev a y i hy := by
    rw [supp_fuzzySetOfSet ht, Set.mem_singleton_iff] at hy ⊢
    have hsplit : y = a i + ∑ j ∈ Finset.univ.erase i, a j := by
      rw [hy, Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]
    have hupd : ∑ j : Fin m, Function.update (fun k ↦ -a k) i y j =
        y + ∑ j ∈ Finset.univ.erase i, (-a j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hupd, hsplit, Finset.sum_neg_distrib]
    abel

/-- Hyperaddition in `DiscreteAddFHyper`. -/
@[simp] lemma discreteAddFHyper_hadd {m : ℕ} (hm : 2 ≤ m) {G : Type*} [AddCommGroup G]
    (t : unitInterval) (ht : 0 < t) (a : Fin m → G) :
    (DiscreteAddFHyper hm t ht).hadd a = fuzzySetOfSet {∑ i : Fin m, a i} t := rfl

/-- Zero element in `DiscreteAddFHyper`. -/
@[simp] lemma discreteAddFHyper_zero {m : ℕ} (hm : 2 ≤ m) {G : Type*} [AddCommGroup G]
    (t : unitInterval) (ht : 0 < t) :
    (DiscreteAddFHyper hm t ht).zero = (0 : G) := rfl

/-- Inverse map in `DiscreteAddFHyper`. -/
@[simp] lemma discreteAddFHyper_inv {m : ℕ} (hm : 2 ≤ m) {G : Type*} [AddCommGroup G]
    (t : unitInterval) (ht : 0 < t) (a : G) :
    (DiscreteAddFHyper hm t ht).inv a = -a := rfl

/-- Nontrivial witness for `CanonicalFHypergroup`: the integers `ℤ` with ternary fuzzy addition
at level `1` form a nontrivial canonical $F^3$-hypergroup. -/
theorem exists_nontrivial_canonicalFHypergroup :
    ∃ (G : Type) (_ : Nontrivial G), Nonempty (CanonicalFHypergroup 3 G) :=
  ⟨ℤ, inferInstance, ⟨DiscreteAddFHyper (by omega) 1 zero_lt_one⟩⟩

end DiscreteAddFHyper

end Typeclasses

end FuzzyHyperstructure

