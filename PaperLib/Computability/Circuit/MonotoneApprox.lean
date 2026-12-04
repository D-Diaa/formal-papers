module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone DNF/CNF Semantics, Bernoulli Subset Weights, and Razborov Sunflower Plucking

This module provides the combinatorial and probabilistic infrastructure for the approximation
method on monotone Boolean circuits:

1. **Characteristic assignments and monotone DNF/CNF semantics**: `indicator`, `complIndicator`,
   `dnfEval`, `cnfEval`, their monotonicity, union laws, and cross-intersection dominance
   (`dnfEval_le_cnfEval_of_inter_nonempty`).
2. **Bernoulli product weights on finite subsets**: `bernoulliWeight p E` on `Finset α` together
   with exact normalization (`sum_bernoulliWeight`), upward-cone mass
   (`sum_bernoulliWeight_filter_subset`), disjointness mass (`sum_bernoulliWeight_filter_disjoint`),
   and multiplicative hitting probabilities for pairwise disjoint petal families.
3. **Razborov sunflower plucking**: built directly on the Erdős--Rado sunflower lemma
   (`PaperLib.Combinatorics.SetFamily.Sunflower`), establishing the per-step Bernoulli
   false-positive upper bound `bernoulliWeight_sunflower_step_le` ($\le (r q)^p$) and iterated
   plucking termination `exists_sunflowerPluck` ($\le (p - 1)^r r!$ terms, upward monotone).

## Main declarations

- `BooleanCircuit.indicator`, `BooleanCircuit.complIndicator`, `BooleanCircuit.dnfEval`,
  `BooleanCircuit.cnfEval`, `BooleanCircuit.dnfEval_le_cnfEval_of_inter_nonempty`: subset
  indicator assignments and monotone DNF/CNF evaluation.
- `BooleanCircuit.bernoulliWeight`, `BooleanCircuit.sum_bernoulliWeight`,
  `BooleanCircuit.sum_bernoulliWeight_filter_subset`,
  `BooleanCircuit.sum_bernoulliWeight_filter_disjoint`: finite Bernoulli product measure identities.
- `BooleanCircuit.bernoulliWeight_sunflower_step_le`, `BooleanCircuit.exists_sunflowerPluck`:
  Razborov's sunflower plucking primitive and per-step false-positive probability bound.
-/

@[expose] public section

namespace BooleanCircuit

/-! ### Indicator Assignments and Monotone DNF/CNF Semantics -/

section IndicatorsAndDNF

variable {α : Type*}

/-- Characteristic Boolean assignment of a finite subset `A : Finset α`: sends `i` to `true` iff
`i ∈ A`. -/
def indicator [DecidableEq α] (A : Finset α) (i : α) : Bool :=
  decide (i ∈ A)

/-- Definitional unfolding of `indicator`. -/
lemma indicator_def [DecidableEq α] (A : Finset α) (i : α) :
    indicator A i = decide (i ∈ A) := rfl

/-- `indicator A i = true` iff `i ∈ A`. -/
@[simp, grind =] lemma indicator_eq_true_iff [DecidableEq α] {A : Finset α} {i : α} :
    indicator A i = true ↔ i ∈ A := decide_eq_true_iff

/-- `indicator A i = false` iff `i ∉ A`. -/
@[simp, grind =] lemma indicator_eq_false_iff [DecidableEq α] {A : Finset α} {i : α} :
    indicator A i = false ↔ i ∉ A := decide_eq_false_iff_not

/-- Complement characteristic assignment of a zero-set `E : Finset α`: sends `i` to `true` iff
`i ∉ E`. -/
def complIndicator [DecidableEq α] (E : Finset α) (i : α) : Bool :=
  decide (i ∉ E)

/-- Definitional unfolding of `complIndicator`. -/
lemma complIndicator_def [DecidableEq α] (E : Finset α) (i : α) :
    complIndicator E i = decide (i ∉ E) := rfl

/-- `complIndicator E i = true` iff `i ∉ E`. -/
@[simp, grind =] lemma complIndicator_eq_true_iff [DecidableEq α] {E : Finset α} {i : α} :
    complIndicator E i = true ↔ i ∉ E := decide_eq_true_iff

/-- `complIndicator E i = false` iff `i ∈ E`. -/
@[simp, grind =] lemma complIndicator_eq_false_iff [DecidableEq α] {E : Finset α} {i : α} :
    complIndicator E i = false ↔ i ∈ E := by
  rw [complIndicator, decide_eq_false_iff_not, not_not]

/-- Monotone DNF evaluation of a finite family `𝒜 : Finset (Finset α)` of positive conjunctions:
outputs `true` iff some term `A ∈ 𝒜` has all coordinates set to `true`. -/
def dnfEval (𝒜 : Finset (Finset α)) (x : α → Bool) : Bool :=
  decide (∃ A ∈ 𝒜, ∀ i ∈ A, x i = true)

/-- Definitional unfolding of `dnfEval`. -/
lemma dnfEval_def (𝒜 : Finset (Finset α)) (x : α → Bool) :
    dnfEval 𝒜 x = decide (∃ A ∈ 𝒜, ∀ i ∈ A, x i = true) := rfl

/-- `dnfEval 𝒜 x = true` iff some term `A ∈ 𝒜` is satisfied by `x`. -/
@[simp, grind =] lemma dnfEval_eq_true_iff {𝒜 : Finset (Finset α)} {x : α → Bool} :
    dnfEval 𝒜 x = true ↔ ∃ A ∈ 𝒜, ∀ i ∈ A, x i = true := decide_eq_true_iff

/-- `dnfEval 𝒜 x = false` iff every term `A ∈ 𝒜` contains a `false` coordinate of `x`. -/
@[simp, grind =] lemma dnfEval_eq_false_iff {𝒜 : Finset (Finset α)} {x : α → Bool} :
    dnfEval 𝒜 x = false ↔ ∀ A ∈ 𝒜, ∃ i ∈ A, x i = false := by
  rw [dnfEval, decide_eq_false_iff_not]
  push Not
  simp only [Bool.not_eq_true]

/-- The empty DNF evaluates to `false`. -/
@[simp, grind =] lemma dnfEval_empty (x : α → Bool) :
    dnfEval (∅ : Finset (Finset α)) x = false := by
  simp [dnfEval]

/-- The DNF `{∅}` evaluates to `true`. -/
@[simp, grind =] lemma dnfEval_singleton_empty (x : α → Bool) :
    dnfEval ({∅} : Finset (Finset α)) x = true := by
  simp [dnfEval]

/-- The singleton-variable DNF `{{i}}` evaluates to `x i`. -/
@[simp, grind =] lemma dnfEval_singleton_singleton (i : α) (x : α → Bool) :
    dnfEval ({{i}} : Finset (Finset α)) x = x i := by
  cases hx : x i <;> simp [dnfEval, hx]

/-- Union of DNFs corresponds to Boolean disjunction. -/
@[simp, grind =] lemma dnfEval_union [DecidableEq α] (𝒜₁ 𝒜₂ : Finset (Finset α)) (x : α → Bool) :
    dnfEval (𝒜₁ ∪ 𝒜₂) x = (dnfEval 𝒜₁ x || dnfEval 𝒜₂ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dnfEval_eq_true_iff, Bool.or_eq_true, Finset.mem_union]
  constructor
  · rintro ⟨A, hA | hA, hsat⟩
    · exact Or.inl ⟨A, hA, hsat⟩
    · exact Or.inr ⟨A, hA, hsat⟩
  · rintro (⟨A, hA, hsat⟩ | ⟨A, hA, hsat⟩)
    · exact ⟨A, Or.inl hA, hsat⟩
    · exact ⟨A, Or.inr hA, hsat⟩

/-- Evaluating `dnfEval 𝒜` on `indicator X` tests whether some `A ∈ 𝒜` satisfies `A ⊆ X`. -/
lemma dnfEval_indicator_eq_true_iff [DecidableEq α]
    {𝒜 : Finset (Finset α)} {X : Finset α} :
    dnfEval 𝒜 (indicator X) = true ↔ ∃ A ∈ 𝒜, A ⊆ X := by
  simp only [dnfEval_eq_true_iff, indicator_eq_true_iff, Finset.subset_iff]

/-- Evaluating `dnfEval 𝒜` on `complIndicator E` gives `false` iff `E` hits every `A ∈ 𝒜`. -/
lemma dnfEval_complIndicator_eq_false_iff [DecidableEq α]
    {𝒜 : Finset (Finset α)} {E : Finset α} :
    dnfEval 𝒜 (complIndicator E) = false ↔ ∀ A ∈ 𝒜, (E ∩ A).Nonempty := by
  simp only [dnfEval_eq_false_iff, complIndicator_eq_false_iff]
  constructor
  · intro h A hA
    obtain ⟨i, hiA, hiE⟩ := h A hA
    exact ⟨i, Finset.mem_inter.mpr ⟨hiE, hiA⟩⟩
  · intro h A hA
    obtain ⟨i, hi⟩ := h A hA
    rcases Finset.mem_inter.mp hi with ⟨hiE, hiA⟩
    exact ⟨i, hiA, hiE⟩

/-- Every monotone DNF evaluates to a pointwise monotone Boolean function. -/
lemma monotone_dnfEval (𝒜 : Finset (Finset α)) : Monotone (dnfEval 𝒜) := by
  intro x y hxy
  cases hx : dnfEval 𝒜 x with
  | false => exact Bool.false_le _
  | true =>
    obtain ⟨A, hA, hsat⟩ := dnfEval_eq_true_iff.mp hx
    rw [dnfEval_eq_true_iff.mpr
      ⟨A, hA, fun i hi ↦ eq_top_iff.mpr ((hsat i hi).symm.le.trans (hxy i))⟩]

/-- Monotone CNF evaluation of a finite family `ℬ : Finset (Finset α)` of positive clauses:
outputs `true` iff every clause `B ∈ ℬ` contains a coordinate set to `true`. -/
def cnfEval (ℬ : Finset (Finset α)) (x : α → Bool) : Bool :=
  decide (∀ B ∈ ℬ, ∃ i ∈ B, x i = true)

/-- Definitional unfolding of `cnfEval`. -/
lemma cnfEval_def (ℬ : Finset (Finset α)) (x : α → Bool) :
    cnfEval ℬ x = decide (∀ B ∈ ℬ, ∃ i ∈ B, x i = true) := rfl

/-- `cnfEval ℬ x = true` iff every clause `B ∈ ℬ` contains a `true` coordinate. -/
@[simp, grind =] lemma cnfEval_eq_true_iff {ℬ : Finset (Finset α)} {x : α → Bool} :
    cnfEval ℬ x = true ↔ ∀ B ∈ ℬ, ∃ i ∈ B, x i = true := decide_eq_true_iff

/-- `cnfEval ℬ x = false` iff some clause `B ∈ ℬ` has all coordinates set to `false`. -/
@[simp, grind =] lemma cnfEval_eq_false_iff {ℬ : Finset (Finset α)} {x : α → Bool} :
    cnfEval ℬ x = false ↔ ∃ B ∈ ℬ, ∀ i ∈ B, x i = false := by
  rw [cnfEval, decide_eq_false_iff_not]
  push Not
  simp only [Bool.not_eq_true]

/-- The empty CNF evaluates to `true`. -/
@[simp, grind =] lemma cnfEval_empty (x : α → Bool) : cnfEval (∅ : Finset (Finset α)) x = true := by
  simp [cnfEval]

/-- The CNF `{∅}` evaluates to `false`. -/
@[simp, grind =] lemma cnfEval_singleton_empty (x : α → Bool) :
    cnfEval ({∅} : Finset (Finset α)) x = false := by
  simp [cnfEval]

/-- The singleton-variable CNF `{{i}}` evaluates to `x i`. -/
@[simp, grind =] lemma cnfEval_singleton_singleton (i : α) (x : α → Bool) :
    cnfEval ({{i}} : Finset (Finset α)) x = x i := by
  cases hx : x i <;> simp [cnfEval, hx]

/-- Union of CNFs corresponds to Boolean conjunction. -/
@[simp, grind =] lemma cnfEval_union [DecidableEq α] (ℬ₁ ℬ₂ : Finset (Finset α)) (x : α → Bool) :
    cnfEval (ℬ₁ ∪ ℬ₂) x = (cnfEval ℬ₁ x && cnfEval ℬ₂ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cnfEval_eq_true_iff, Bool.and_eq_true, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun B hB ↦ h B (Or.inl hB), fun B hB ↦ h B (Or.inr hB)⟩
  · rintro ⟨h1, h2⟩ B (hB | hB)
    · exact h1 B hB
    · exact h2 B hB

/-- Evaluating `cnfEval ℬ` on `indicator X` gives `true` iff `X` hits every `B ∈ ℬ`. -/
lemma cnfEval_indicator_eq_true_iff [DecidableEq α]
    {ℬ : Finset (Finset α)} {X : Finset α} :
    cnfEval ℬ (indicator X) = true ↔ ∀ B ∈ ℬ, (X ∩ B).Nonempty := by
  simp only [cnfEval_eq_true_iff, indicator_eq_true_iff]
  constructor
  · intro h B hB
    obtain ⟨i, hiB, hiX⟩ := h B hB
    exact ⟨i, Finset.mem_inter.mpr ⟨hiX, hiB⟩⟩
  · intro h B hB
    obtain ⟨i, hi⟩ := h B hB
    rcases Finset.mem_inter.mp hi with ⟨hiX, hiB⟩
    exact ⟨i, hiB, hiX⟩

/-- Evaluating `cnfEval ℬ` on `complIndicator E` gives `false` iff some `B ∈ ℬ` satisfies
`B ⊆ E`. -/
lemma cnfEval_complIndicator_eq_false_iff [DecidableEq α]
    {ℬ : Finset (Finset α)} {E : Finset α} :
    cnfEval ℬ (complIndicator E) = false ↔ ∃ B ∈ ℬ, B ⊆ E := by
  simp only [cnfEval_eq_false_iff, complIndicator_eq_false_iff, Finset.subset_iff]

/-- If every DNF term in `𝒜` intersects every CNF clause in `ℬ`, then `dnfEval 𝒜 ≤ cnfEval ℬ`. -/
lemma dnfEval_le_cnfEval_of_inter_nonempty [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).Nonempty) (x : α → Bool) :
    dnfEval 𝒜 x ≤ cnfEval ℬ x := by
  cases hd : dnfEval 𝒜 x with
  | false => exact Bool.false_le _
  | true =>
    obtain ⟨A, hA, hsat⟩ := dnfEval_eq_true_iff.mp hd
    rw [cnfEval_eq_true_iff.mpr fun B hB ↦ ?_]
    obtain ⟨i, hi⟩ := h A hA B hB
    rcases Finset.mem_inter.mp hi with ⟨hiA, hiB⟩
    exact ⟨i, hiB, hsat i hiA⟩

end IndicatorsAndDNF

/-! ### Bernoulli Product Weight on Finite Subsets and Razborov Sunflower Plucking -/

section BernoulliAndPlucking

variable {α : Type*}

/-- Finite Bernoulli product weight $p^{|E|} (1 - p)^{|\alpha| - |E|}$ on `E : Finset α`. -/
def bernoulliWeight [Fintype α] (p : ℝ) (E : Finset α) : ℝ :=
  p ^ E.card * (1 - p) ^ (Fintype.card α - E.card)

/-- Definitional unfolding of `bernoulliWeight`. -/
lemma bernoulliWeight_def [Fintype α] (p : ℝ) (E : Finset α) :
    bernoulliWeight p E = p ^ E.card * (1 - p) ^ (Fintype.card α - E.card) := rfl

/-- `bernoulliWeight p E` is nonnegative whenever `0 ≤ p ≤ 1`. -/
lemma bernoulliWeight_nonneg [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset α) :
    0 ≤ bernoulliWeight p E := by
  rw [bernoulliWeight_def]
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- Inductive Bernoulli normalization over the powerset of any finite set `S`. -/
private lemma sum_powerset_bernoulli (S : Finset α) (p : ℝ) :
    ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ (S.card - E.card) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ ((insert x S).card - E.card) =
          (1 - p) * ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ (S.card - E.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        have hle : E.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
        rw [Finset.card_insert_of_notMem hx, Nat.succ_sub hle, pow_succ]
        ring
      have hinj : Set.InjOn (insert x) (S.powerset : Set (Finset α)) := by
        intro E₁ hE₁ E₂ hE₂ heq
        have hx₁ : x ∉ E₁ := fun h ↦ hx (Finset.mem_powerset.mp hE₁ h)
        have hx₂ : x ∉ E₂ := fun h ↦ hx (Finset.mem_powerset.mp hE₂ h)
        rw [← Finset.erase_insert hx₁, heq, Finset.erase_insert hx₂]
      have h2 : ∑ E ∈ S.powerset.image (insert x),
            p ^ E.card * (1 - p) ^ ((insert x S).card - E.card) =
          p * ∑ E ∈ S.powerset, p ^ E.card * (1 - p) ^ (S.card - E.card) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        have hxE : x ∉ E := fun h ↦ hx (Finset.mem_powerset.mp hE h)
        rw [Finset.card_insert_of_notMem hxE, Finset.card_insert_of_notMem hx,
          Nat.succ_sub_succ_eq_sub, pow_succ]
        ring
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro E hES hEimg
      obtain ⟨E', _, rfl⟩ := Finset.mem_image.mp hEimg
      exact hx (Finset.mem_powerset.mp hES (Finset.mem_insert_self x E'))

/-- Exact Bernoulli probability that `E` contains a fixed subset `T`: equals `p ^ T.card`. -/
lemma sum_bernoulliWeight_filter_subset [Fintype α] [DecidableEq α] (p : ℝ) (T : Finset α) :
    ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), bernoulliWeight p E = p ^ T.card := by
  have hbij : ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), bernoulliWeight p E =
      ∑ E' ∈ (Finset.univ \ T).powerset, bernoulliWeight p (T ∪ E') := by
    symm
    refine Finset.sum_nbij (fun E' ↦ T ∪ E') ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro E' _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have hd₁ : Disjoint T E₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hE₁)
      have hd₂ : Disjoint T E₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hE₂)
      have h1 : (T ∪ E₁) \ T = E₁ := Finset.union_sdiff_cancel_left hd₁
      have h2 : (T ∪ E₂) \ T = E₂ := Finset.union_sdiff_cancel_left hd₂
      exact h1.symm.trans ((congrArg (· \ T) heq).trans h2)
    · intro E hE
      have hTE : T ⊆ E := (Finset.mem_filter.mp hE).2
      refine ⟨E \ T, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hTE⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  rw [hbij]
  have hfactor : ∑ E' ∈ (Finset.univ \ T).powerset, bernoulliWeight p (T ∪ E') =
      p ^ T.card * ∑ E' ∈ (Finset.univ \ T).powerset,
        p ^ E'.card * (1 - p) ^ ((Finset.univ \ T).card - E'.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E' hE' ↦ ?_
    have hd : Disjoint T E' := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hE')
    have hcard_sdiff : (Finset.univ \ T).card = Fintype.card α - T.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T), Finset.card_univ]
    rw [bernoulliWeight_def, Finset.card_union_of_disjoint hd, pow_add, hcard_sdiff, Nat.sub_sub]
    ring
  rw [hfactor, sum_powerset_bernoulli, mul_one]

/-- Total Bernoulli weight over all `E : Finset α` equals `1`. -/
lemma sum_bernoulliWeight [Fintype α] (p : ℝ) :
    ∑ E : Finset α, bernoulliWeight p E = 1 := by
  classical
  have h := sum_bernoulliWeight_filter_subset (α := α) p ∅
  simpa only [Finset.empty_subset, Finset.filter_true, Finset.card_empty, pow_zero] using h

/-- Exact Bernoulli probability that `E` is disjoint from a fixed subset `A`:
equals `(1 - p) ^ A.card`. -/
lemma sum_bernoulliWeight_filter_disjoint [Fintype α] [DecidableEq α] (p : ℝ) (A : Finset α) :
    ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ Disjoint A E), bernoulliWeight p E =
      (1 - p) ^ A.card := by
  have hfilt : Finset.univ.filter (fun E : Finset α ↦ Disjoint A E) =
      (Finset.univ \ A).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_sdiff, Finset.subset_univ, true_and, disjoint_comm]
  rw [hfilt]
  have hcard_sdiff : (Finset.univ \ A).card = Fintype.card α - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A), Finset.card_univ]
  have hfactor : ∑ E ∈ (Finset.univ \ A).powerset, bernoulliWeight p E =
      (1 - p) ^ A.card * ∑ E ∈ (Finset.univ \ A).powerset,
        p ^ E.card * (1 - p) ^ ((Finset.univ \ A).card - E.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hEsub : E ⊆ Finset.univ \ A := Finset.mem_powerset.mp hE
    have hEcard : E.card ≤ Fintype.card α - A.card :=
      (Finset.card_le_card hEsub).trans_eq hcard_sdiff
    have hAcard : A.card ≤ Fintype.card α := Finset.card_le_univ A
    have hexp : Fintype.card α - E.card = A.card + ((Finset.univ \ A).card - E.card) := by
      rw [hcard_sdiff]; omega
    rw [bernoulliWeight_def, hexp, pow_add]
    ring
  rw [hfactor, sum_powerset_bernoulli, mul_one]

/-- Exact multiplicative factorization of the Bernoulli probability that a random subset of `S`
intersects every member of a pairwise disjoint family `ℋ` of subsets of `S`. -/
private lemma sum_powerset_bernoulli_hitting_disjoint [DecidableEq α] (q : ℝ)
    {S : Finset α} {ℋ : Finset (Finset α)} (hsub : ∀ P ∈ ℋ, P ⊆ S)
    (hdisj : (ℋ : Set (Finset α)).Pairwise Disjoint) :
    ∑ E ∈ S.powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty),
        q ^ E.card * (1 - q) ^ (S.card - E.card) =
      ∏ P ∈ ℋ, (1 - (1 - q) ^ P.card) := by
  induction ℋ using Finset.induction_on generalizing S with
  | empty =>
    simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.prod_empty] using sum_powerset_bernoulli S q
  | insert P₀ ℋ hP₀ ih =>
    have hP₀S : P₀ ⊆ S := hsub P₀ (Finset.mem_insert_self P₀ ℋ)
    have hdisj_P₀ : ∀ P ∈ ℋ, Disjoint P₀ P := fun P hP ↦
      hdisj (Finset.mem_insert_self P₀ ℋ) (Finset.mem_insert_of_mem hP)
        (fun heq ↦ hP₀ (heq ▸ hP))
    have hsub' : ∀ P ∈ ℋ, P ⊆ S \ P₀ := fun P hP ↦
      Finset.subset_sdiff.mpr ⟨hsub P (Finset.mem_insert_of_mem hP), (hdisj_P₀ P hP).symm⟩
    have hdisj' : (ℋ : Set (Finset α)).Pairwise Disjoint :=
      hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert P₀ ℋ))
    let A₁ := P₀.powerset.filter Finset.Nonempty
    let A₂ := (S \ P₀).powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty)
    have hbij :
        ∑ E ∈ S.powerset.filter (fun E ↦ ∀ P ∈ insert P₀ ℋ, (P ∩ E).Nonempty),
          q ^ E.card * (1 - q) ^ (S.card - E.card) =
        ∑ p ∈ A₁ ×ˢ A₂,
          (q ^ p.1.card * (1 - q) ^ (P₀.card - p.1.card)) *
            (q ^ p.2.card * (1 - q) ^ ((S \ P₀).card - p.2.card)) := by
      symm
      refine Finset.sum_nbij (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hp1sub, hp1ne⟩
        rcases Finset.mem_filter.mp hp2 with ⟨hp2sub, hp2hit⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun P hP ↦ ?_⟩
        · exact Finset.union_subset ((Finset.mem_powerset.mp hp1sub).trans hP₀S)
            ((Finset.mem_powerset.mp hp2sub).trans Finset.sdiff_subset)
        · rcases Finset.mem_insert.mp hP with rfl | hP'
          · obtain ⟨x, hx⟩ := hp1ne
            exact ⟨x, Finset.mem_inter.mpr
              ⟨Finset.mem_powerset.mp hp1sub hx, Finset.mem_union_left p.2 hx⟩⟩
          · obtain ⟨x, hx⟩ := hp2hit P hP'
            rcases Finset.mem_inter.mp hx with ⟨hxP, hx2⟩
            exact ⟨x, Finset.mem_inter.mpr ⟨hxP, Finset.mem_union_right p.1 hx2⟩⟩
      · intro p hp q' hq' heq
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq' with ⟨hq1, hq2⟩
        have h1s : p.1 ⊆ P₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
        have h2s : p.2 ⊆ S \ P₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
        have h3s : q'.1 ⊆ P₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hq1).1
        have h4s : q'.2 ⊆ S \ P₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hq2).1
        have hp_inter : (p.1 ∪ p.2) ∩ P₀ = p.1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hxP⟩ ↦ h.elim id fun hx2 ↦ absurd hxP (Finset.mem_sdiff.mp (h2s hx2)).2,
            fun hx1 ↦ ⟨Or.inl hx1, h1s hx1⟩⟩
        have hq_inter : (q'.1 ∪ q'.2) ∩ P₀ = q'.1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hxP⟩ ↦ h.elim id fun hx2 ↦ absurd hxP (Finset.mem_sdiff.mp (h4s hx2)).2,
            fun hx1 ↦ ⟨Or.inl hx1, h3s hx1⟩⟩
        have hp_sdiff : (p.1 ∪ p.2) \ P₀ = p.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hxP⟩ ↦ h.elim (fun hx1 ↦ absurd (h1s hx1) hxP) id,
            fun hx2 ↦ ⟨Or.inr hx2, (Finset.mem_sdiff.mp (h2s hx2)).2⟩⟩
        have hq_sdiff : (q'.1 ∪ q'.2) \ P₀ = q'.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hxP⟩ ↦ h.elim (fun hx1 ↦ absurd (h3s hx1) hxP) id,
            fun hx2 ↦ ⟨Or.inr hx2, (Finset.mem_sdiff.mp (h4s hx2)).2⟩⟩
        exact Prod.ext (hp_inter.symm.trans ((congrArg (· ∩ P₀) heq).trans hq_inter))
          (hp_sdiff.symm.trans ((congrArg (· \ P₀) heq).trans hq_sdiff))
      · intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hES, hEhit⟩
        have hEsub : E ⊆ S := Finset.mem_powerset.mp hES
        refine ⟨(E ∩ P₀, E \ P₀), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
          obtain ⟨x, hx⟩ := hEhit P₀ (Finset.mem_insert_self P₀ ℋ)
          rcases Finset.mem_inter.mp hx with ⟨hxP, hxE⟩
          exact ⟨x, Finset.mem_inter.mpr ⟨hxE, hxP⟩⟩
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hEsub le_rfl), fun P hP ↦ ?_⟩
          obtain ⟨x, hx⟩ := hEhit P (Finset.mem_insert_of_mem hP)
          rcases Finset.mem_inter.mp hx with ⟨hxP, hxE⟩
          have hxnotP₀ : x ∉ P₀ := Finset.disjoint_right.mp (hdisj_P₀ P hP) hxP
          exact ⟨x, Finset.mem_inter.mpr ⟨hxP, Finset.mem_sdiff.mpr ⟨hxE, hxnotP₀⟩⟩⟩
        · ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1s : p.1 ⊆ P₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
        have h2s : p.2 ⊆ S \ P₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
        have hd : Disjoint p.1 p.2 := Finset.disjoint_sdiff.mono h1s h2s
        have hc1 : p.1.card ≤ P₀.card := Finset.card_le_card h1s
        have hc2 : p.2.card ≤ (S \ P₀).card := Finset.card_le_card h2s
        have hScard : S.card = P₀.card + (S \ P₀).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP₀S]
          have := Finset.card_le_card hP₀S
          omega
        have hexp : S.card - (p.1 ∪ p.2).card =
            (P₀.card - p.1.card) + ((S \ P₀).card - p.2.card) := by
          rw [Finset.card_union_of_disjoint hd, hScard]; omega
        rw [hexp, Finset.card_union_of_disjoint hd, pow_add, pow_add]
        ring
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ih hsub' hdisj', Finset.prod_insert hP₀]
    congr 1
    have hsplit : P₀.powerset = insert ∅ A₁ := by
      ext E
      simp only [A₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset,
        Finset.nonempty_iff_ne_empty]
      constructor
      · intro h
        exact if hE : E = ∅ then Or.inl hE else Or.inr ⟨h, hE⟩
      · rintro (rfl | ⟨h, _⟩)
        · exact Finset.empty_subset P₀
        · exact h
    have hsum_all := sum_powerset_bernoulli P₀ q
    rw [hsplit, Finset.sum_insert] at hsum_all
    · simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hsum_all
      linarith
    · simp [A₁]

/-- Bernoulli's inequality in complement form: for `0 ≤ q ≤ 1` and `m : ℕ`,
`1 - (1 - q) ^ m ≤ m * q`. -/
private lemma one_sub_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (1 - q) ^ m ≤ (m : ℝ) * q := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have hpow_le : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- **Razborov Sunflower Step Error Bound**: let `𝒮` be a `p`-sunflower with core `C` whose
members have size at most `r` (with `2 ≤ p`). Under the Bernoulli product weight `bernoulliWeight q`
on zero-sets `E` (representing `x = complIndicator E`), the total weight of inputs `x` on which
replacing `𝒮` by its core `{C}` introduces a false positive (`dnfEval {C} x = true` and
`dnfEval 𝒮 x = false`) is at most `((r : ℝ) * q) ^ p`. -/
theorem bernoulliWeight_sunflower_step_le [Fintype α] [DecidableEq α]
    {𝒮 : Finset (Finset α)} {C : Finset α} {p r : ℕ} {q : ℝ}
    (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcard : 𝒮.card = p) (hwidth : ∀ A ∈ 𝒮, A.card ≤ r)
    (hsun : PaperLib.Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α))) :
    ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦
        dnfEval {C} (complIndicator E) = true ∧ dnfEval 𝒮 (complIndicator E) = false),
        bernoulliWeight q E ≤ ((r : ℝ) * q) ^ p := by
  have hnt : (𝒮 : Set (Finset α)).Nontrivial := by
    have h1 : 1 < 𝒮.card := by omega
    obtain ⟨A₁, A₂, hA₁, hA₂, hne⟩ := Finset.one_lt_card_iff.mp h1
    exact ⟨A₁, hA₁, A₂, hA₂, hne⟩
  have hCsub : ∀ A ∈ 𝒮, C ⊆ A := fun A hA ↦ hsun.core_le_of_nontrivial hnt hA
  have hpetals_disj : (𝒮 : Set (Finset α)).Pairwise fun A B ↦ Disjoint (A \ C) (B \ C) :=
    (PaperLib.Sunflower.isSunflowerWithCore_iff_pairwise_disjoint_sdiff hCsub).mp hsun
  let ℋ : Finset (Finset α) := 𝒮.image (· \ C)
  have hℋ_disj : (ℋ : Set (Finset α)).Pairwise Disjoint := by
    intro X hX Y hY hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    exact hpetals_disj hA hB (fun h ↦ hne (congrArg (· \ C) h))
  have hcard_eq : ℋ.card = p := by
    rw [← hcard]
    refine Finset.card_image_of_injOn fun A hA B hB heq ↦ ?_
    have h1 : A = C ∪ (A \ C) := (Finset.union_sdiff_of_subset (hCsub A hA)).symm
    have h2 : B = C ∪ (B \ C) := (Finset.union_sdiff_of_subset (hCsub B hB)).symm
    rw [h1, heq, ← h2]
  have hfilt_sub :
      Finset.univ.filter (fun E : Finset α ↦
        dnfEval {C} (complIndicator E) = true ∧ dnfEval 𝒮 (complIndicator E) = false) ⊆
      (Finset.univ : Finset α).powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨_, hCtrue, hSfalse⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ E), fun P hP ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    have hCdisj : Disjoint C E := by
      rw [Finset.disjoint_left]
      intro i hiC hiE
      obtain ⟨A', hA', hsat⟩ := dnfEval_eq_true_iff.mp hCtrue
      rw [Finset.mem_singleton.mp hA'] at hsat
      exact (complIndicator_eq_true_iff.mp (hsat i hiC)) hiE
    obtain ⟨i, hiA, hiE⟩ := (dnfEval_eq_false_iff.mp hSfalse) A hA
    have hiE' : i ∈ E := complIndicator_eq_false_iff.mp hiE
    have hinotC : i ∉ C := Finset.disjoint_right.mp hCdisj hiE'
    exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiA, hinotC⟩, hiE'⟩⟩
  have hsum_le :
      ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦
          dnfEval {C} (complIndicator E) = true ∧ dnfEval 𝒮 (complIndicator E) = false),
          bernoulliWeight q E ≤
        ∑ E ∈ (Finset.univ : Finset α).powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty),
          bernoulliWeight q E :=
    Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun E _ _ ↦ bernoulliWeight_nonneg hq0 hq1 E
  refine hsum_le.trans ?_
  have hrew :
      ∑ E ∈ (Finset.univ : Finset α).powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty),
          bernoulliWeight q E =
        ∑ E ∈ (Finset.univ : Finset α).powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty),
          q ^ E.card * (1 - q) ^ ((Finset.univ : Finset α).card - E.card) :=
    Finset.sum_congr rfl fun E _ ↦ by rw [bernoulliWeight_def, Finset.card_univ]
  rw [hrew]
  have hhit :
      ∑ E ∈ (Finset.univ : Finset α).powerset.filter (fun E ↦ ∀ P ∈ ℋ, (P ∩ E).Nonempty),
          q ^ E.card * (1 - q) ^ ((Finset.univ : Finset α).card - E.card) =
        ∏ P ∈ ℋ, (1 - (1 - q) ^ P.card) := by
    convert sum_powerset_bernoulli_hitting_disjoint q
      (S := (Finset.univ : Finset α)) (fun _ _ ↦ Finset.subset_univ _) hℋ_disj
  rw [hhit]
  calc ∏ P ∈ ℋ, (1 - (1 - q) ^ P.card)
    _ ≤ ∏ _P ∈ ℋ, ((r : ℝ) * q) := by
      refine Finset.prod_le_prod₀ (fun P _ ↦ ?_) (fun P hP ↦ ?_)
      · have hle : (1 - q) ^ P.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hPcard : (A \ C).card ≤ r :=
          (Finset.card_le_card Finset.sdiff_subset).trans (hwidth A hA)
        have h1 := one_sub_one_sub_pow_le hq0 hq1 (A \ C).card
        have h2 : ((A \ C).card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hPcard
        nlinarith
    _ = ((r : ℝ) * q) ^ p := by rw [Finset.prod_const, hcard_eq]

/-- **Razborov's Sunflower Plucking Theorem**: given `2 ≤ p`, width bound `r`, Bernoulli parameter
`0 ≤ q ≤ 1`, and any family `ℱ : Finset (Finset α)` whose members have size at most `r`, iterating
Erdős--Rado sunflower plucking terminates at a family `ℱ'` with:
1. every `A ∈ ℱ'` has `A.card ≤ r`,
2. `ℱ'.card ≤ ℱ.card` and `ℱ'.card ≤ (p - 1) ^ r * r.factorial`,
3. `dnfEval ℱ x ≤ dnfEval ℱ' x` for every assignment `x : α → Bool`, and
4. the total Bernoulli weight of introduced false positives (`dnfEval ℱ' (complIndicator E) = true`
   while `dnfEval ℱ (complIndicator E) = false`) is at most
   `((ℱ.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * ((r : ℝ) * q) ^ p`. -/
theorem exists_sunflowerPluck [Fintype α] [DecidableEq α] {p r : ℕ} {q : ℝ}
    (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ℱ : Finset (Finset α)) (hwidth : ∀ A ∈ ℱ, A.card ≤ r) :
    ∃ ℱ' : Finset (Finset α),
      (∀ A ∈ ℱ', A.card ≤ r) ∧
      ℱ'.card ≤ ℱ.card ∧
      ℱ'.card ≤ (p - 1) ^ r * r.factorial ∧
      (∀ x : α → Bool, dnfEval ℱ x ≤ dnfEval ℱ' x) ∧
      ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦
          dnfEval ℱ' (complIndicator E) = true ∧ dnfEval ℱ (complIndicator E) = false),
          bernoulliWeight q E ≤
        ((ℱ.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * ((r : ℝ) * q) ^ p := by
  induction hn : ℱ.card using Nat.strongRecOn generalizing ℱ with
  | ind n ih =>
    subst hn
    by_cases hcard : ℱ.card ≤ (p - 1) ^ r * r.factorial
    · refine ⟨ℱ, hwidth, le_rfl, hcard, fun _ ↦ le_rfl, ?_⟩
      have hempty : Finset.univ.filter (fun E : Finset α ↦
          dnfEval ℱ (complIndicator E) = true ∧ dnfEval ℱ (complIndicator E) = false) = ∅ := by
        ext E
        simp
      rw [hempty, Finset.sum_empty, Nat.sub_self, Nat.cast_zero, zero_div, zero_mul]
    · have hlt : (p - 1) ^ r * r.factorial < ℱ.card := Nat.lt_of_not_ge hcard
      obtain ⟨𝒮, h𝒮sub, h𝒮card, h𝒮sun⟩ := PaperLib.Finset.exists_sunflower_of_card_lt hwidth hlt
      rw [PaperLib.Sunflower.isSunflower_def] at h𝒮sun
      obtain ⟨C, hCsun⟩ := h𝒮sun
      have hnt : (𝒮 : Set (Finset α)).Nontrivial := by
        have h1 : 1 < 𝒮.card := by omega
        obtain ⟨A₁, A₂, hA₁, hA₂, hne⟩ := Finset.one_lt_card_iff.mp h1
        exact ⟨A₁, hA₁, A₂, hA₂, hne⟩
      obtain ⟨A₀, hA₀⟩ := hnt.nonempty
      have hCsub : C ⊆ A₀ := hCsun.core_le_of_nontrivial hnt hA₀
      let ℱ₁ : Finset (Finset α) := insert C (ℱ \ 𝒮)
      have hℱ₁_gap : ℱ₁.card + (p - 1) ≤ ℱ.card := by
        have hsdiff : (ℱ \ 𝒮).card = ℱ.card - 𝒮.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h𝒮sub]
        have hins : ℱ₁.card ≤ (ℱ \ 𝒮).card + 1 := Finset.card_insert_le C (ℱ \ 𝒮)
        have h𝒮le : 𝒮.card ≤ ℱ.card := Finset.card_le_card h𝒮sub
        omega
      have hℱ₁_lt : ℱ₁.card < ℱ.card := by omega
      have hℱ₁_width : ∀ A ∈ ℱ₁, A.card ≤ r := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · exact (Finset.card_le_card hCsub).trans (hwidth A₀ (h𝒮sub hA₀))
        · exact hwidth A (Finset.mem_sdiff.mp hA').1
      obtain ⟨ℱ', hℱ'_width, hℱ'_le_ℱ₁, hℱ'_card, hℱ'_mono, hℱ'_err⟩ :=
        ih ℱ₁.card hℱ₁_lt ℱ₁ hℱ₁_width rfl
      have hstep_mono : ∀ x : α → Bool, dnfEval ℱ x ≤ dnfEval ℱ₁ x := fun x ↦ by
        cases hx : dnfEval ℱ x with
        | false => exact Bool.false_le _
        | true =>
          obtain ⟨A, hAℱ, hsat⟩ := dnfEval_eq_true_iff.mp hx
          rw [dnfEval_eq_true_iff.mpr ?_]
          by_cases hA𝒮 : A ∈ 𝒮
          · refine ⟨C, Finset.mem_insert_self C _, fun i hiC ↦
              hsat i (hCsun.core_le_of_nontrivial hnt hA𝒮 hiC)⟩
          · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAℱ, hA𝒮⟩), hsat⟩
      refine ⟨ℱ', hℱ'_width, hℱ'_le_ℱ₁.trans (by omega), hℱ'_card,
        fun x ↦ (hstep_mono x).trans (hℱ'_mono x), ?_⟩
      let badAll := Finset.univ.filter (fun E : Finset α ↦
        dnfEval ℱ' (complIndicator E) = true ∧ dnfEval ℱ (complIndicator E) = false)
      let badRest := Finset.univ.filter (fun E : Finset α ↦
        dnfEval ℱ' (complIndicator E) = true ∧ dnfEval ℱ₁ (complIndicator E) = false)
      let badStep := Finset.univ.filter (fun E : Finset α ↦
        dnfEval {C} (complIndicator E) = true ∧ dnfEval 𝒮 (complIndicator E) = false)
      have hsub_union : badAll ⊆ badRest ∪ badStep := by
        intro E hE
        rcases Finset.mem_filter.mp hE with ⟨_, hℱ't, hℱf⟩
        cases h₁ : dnfEval ℱ₁ (complIndicator E) with
        | false =>
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ E, hℱ't, h₁⟩)
        | true =>
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ E, ?_, ?_⟩)
          · obtain ⟨A, hA₁, hsat⟩ := dnfEval_eq_true_iff.mp h₁
            rcases Finset.mem_insert.mp hA₁ with hAC | hAdiff
            · rw [hAC] at hsat
              exact dnfEval_eq_true_iff.mpr ⟨C, Finset.mem_singleton_self C, hsat⟩
            · have hAℱ : A ∈ ℱ := (Finset.mem_sdiff.mp hAdiff).1
              have hℱt : dnfEval ℱ (complIndicator E) = true :=
                dnfEval_eq_true_iff.mpr ⟨A, hAℱ, hsat⟩
              rw [hℱt] at hℱf
              cases hℱf
          · exact dnfEval_eq_false_iff.mpr fun A hA𝒮 ↦
              (dnfEval_eq_false_iff.mp hℱf) A (h𝒮sub hA𝒮)
      have hsum_union :
          ∑ E ∈ badAll, bernoulliWeight q E ≤
            ∑ E ∈ badRest, bernoulliWeight q E + ∑ E ∈ badStep, bernoulliWeight q E := by
        have h1 : ∑ E ∈ badAll, bernoulliWeight q E ≤
            ∑ E ∈ badRest ∪ badStep, bernoulliWeight q E :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun E _ _ ↦
            bernoulliWeight_nonneg hq0 hq1 E
        have h2 : ∑ E ∈ badRest ∪ badStep, bernoulliWeight q E ≤
            ∑ E ∈ badRest, bernoulliWeight q E + ∑ E ∈ badStep, bernoulliWeight q E := by
          have hinter := Finset.sum_union_inter (s₁ := badRest) (s₂ := badStep)
            (f := bernoulliWeight q)
          have hnonneg : 0 ≤ ∑ E ∈ badRest ∩ badStep, bernoulliWeight q E :=
            Finset.sum_nonneg fun E _ ↦ bernoulliWeight_nonneg hq0 hq1 E
          linarith
        exact h1.trans h2
      have hstep_err : ∑ E ∈ badStep, bernoulliWeight q E ≤ ((r : ℝ) * q) ^ p :=
        bernoulliWeight_sunflower_step_le hp hq0 hq1 h𝒮card
          (fun A hA ↦ hwidth A (h𝒮sub hA)) hCsun
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < p - 1)
      have hcoeff_le :
          ((ℱ₁.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) + 1 ≤
            ((ℱ.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [div_add_one (ne_of_gt hp1_pos), div_le_div_iff_of_pos_right hp1_pos]
        have hnat : (ℱ₁.card - ℱ'.card) + (p - 1) ≤ ℱ.card - ℱ'.card := by omega
        have hcast : ((ℱ₁.card - ℱ'.card : ℕ) : ℝ) + ((p - 1 : ℕ) : ℝ) ≤
            ((ℱ.card - ℱ'.card : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_nonneg : 0 ≤ ((r : ℝ) * q) ^ p := by positivity
      calc ∑ E ∈ badAll, bernoulliWeight q E
        _ ≤ ∑ E ∈ badRest, bernoulliWeight q E + ∑ E ∈ badStep, bernoulliWeight q E := hsum_union
        _ ≤ ((ℱ₁.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * ((r : ℝ) * q) ^ p +
            ((r : ℝ) * q) ^ p := add_le_add hℱ'_err hstep_err
        _ = (((ℱ₁.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) + 1) * ((r : ℝ) * q) ^ p := by
            ring
        _ ≤ ((ℱ.card - ℱ'.card : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * ((r : ℝ) * q) ^ p :=
            mul_le_mul_of_nonneg_right hcoeff_le hpow_nonneg

end BernoulliAndPlucking

end BooleanCircuit
