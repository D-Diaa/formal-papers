module

public import PaperLib.Data.Nat.Repdigit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Repunit Interval Sums and Base-`a` Residual Tuples

This module develops monotonicity and interval-sum identities for base-`a` repunits
`Nat.repunit a n` together with the combinatorics and colexicographic order theory of base-`a`
residual `r`-tuples `α : Fin r → ℕ`, proved under standard Lean axioms.

A tuple `α : Fin r → ℕ` is a base-`a` residual `r`-tuple (`Nat.IsResidualTuple a α`) if `α i ≤ a`
for all `i` and whenever `α j = a`, all earlier entries `α i` (`i < j`) vanish. The finite set
`Nat.residualTuples a r` has cardinality `Nat.repunit a (r + 1)`, and the weighted sum
`Nat.repunitEval a α = ∑ j : Fin r, α j * Nat.repunit a (j.1 + 1)` induces an order isomorphism
`Nat.residualTupleOrderIso a r` from `{α : Colex (Fin r → ℕ) // Nat.IsResidualTuple a (ofColex α)}`
onto `Fin (Nat.repunit a (r + 1))`.

## Main declarations

- `Nat.sub_one_mul_repunit_add_one`, `Nat.repunit_strictMono`, `Nat.repunit_eq_sum_Ico`:
  non-truncated geometric-sum identity, strict monotonicity, and interval-sum identity for
  `Nat.repunit`.
- `Nat.IsResidualTuple`, `Nat.isResidualTuple_def`, `Nat.isResidualTuple_iff`,
  `Nat.isResidualTuple_zero`, `Nat.isResidualTuple_zero_fun`, `Nat.isResidualTuple_snoc_iff`,
  `Nat.isResidualTuple_castSucc`, `Nat.isResidualTuple_take`: base-`a` residual `r`-tuples and
  prefix/snoc characterizations.
- `Nat.residualTuples`, `Nat.residualTuples_zero`, `Nat.mem_residualTuples_iff`,
  `Nat.card_residualTuples`, `Nat.sum_residualTuples_succ`: explicit `Finset` of base-`a` residual
  `r`-tuples, cardinality `Nat.repunit a (r + 1)`, and recursive summation identity.
- `Nat.sum_residualTuple_lt`, `Nat.toColex_lt_iff_sum_lt`, `Nat.toColex_le_iff_sum_le`: weighted
  upper bound and colexicographic order equivalence for arbitrary super-base weights.
- `Nat.repunitEval`, `Nat.repunitEval_lt_repunit`, `Nat.toColex_lt_iff_repunitEval_lt`,
  `Nat.toColex_le_iff_repunitEval_le`, `Nat.injOn_repunitEval_residualTuples`,
  `Nat.image_repunitEval_residualTuples`, `Nat.existsUnique_repunitEval_eq`,
  `Nat.card_residualTuples_le_colex`, `Nat.residualTupleOrderIso`: repunit evaluation, unique
  representation of `0 ≤ t < Nat.repunit a (r + 1)`, colexicographic initial-segment cardinality
  `1 + Nat.repunitEval a α`, and order isomorphism onto `Fin (Nat.repunit a (r + 1))`.
- `Nat.two_mul_sum_residualTuples_coord`: coordinate sum identity
  `2 * ∑ α ∈ Nat.residualTuples a r, α j = a ^ (r + 1) + a ^ (r - j.1)`.
-/

public section

namespace Nat

section RepunitIdentities

/-- Non-truncated geometric-sum identity `(a - 1) * repunit a n + 1 = a ^ n` for `1 ≤ a`. -/
theorem sub_one_mul_repunit_add_one {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (a - 1) * repunit a n + 1 = a ^ n := by
  have hpow : 1 ≤ a ^ n := Nat.one_le_pow n a ha
  rw [sub_one_mul_repunit, Nat.sub_add_cancel hpow]

/-- For `1 ≤ a`, `repunit a` is strictly increasing. -/
theorem repunit_strictMono {a : ℕ} (ha : 1 ≤ a) : StrictMono (repunit a) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [repunit_succ]
    exact Nat.lt_add_of_pos_left (Nat.pow_pos ha)

/-- Interval-sum identity expressing `repunit a n` in terms of
`∑ j ∈ Finset.Ico m n, repunit a j` for `1 ≤ a` and `m ≤ n`. -/
theorem repunit_eq_sum_Ico {a : ℕ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    repunit a n =
      (a - 1) * ∑ j ∈ Finset.Ico m n, repunit a j + repunit a m + (n - m) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have ha1 : a * repunit a n = (a - 1) * repunit a n + repunit a n := by
        calc
          a * repunit a n = (a - 1 + 1) * repunit a n := by rw [Nat.sub_add_cancel ha]
          _ = (a - 1) * repunit a n + repunit a n := by ring
      rw [Finset.sum_Ico_succ_top hle]
      calc
        repunit a (n + 1) = 1 + a * repunit a n := repunit_succ' a n
        _ = 1 + (a - 1) * repunit a n + repunit a n := by rw [ha1, add_assoc]
        _ = 1 + (a - 1) * repunit a n +
              ((a - 1) * ∑ j ∈ Finset.Ico m n, repunit a j + repunit a m + (n - m)) := by
            nth_rw 2 [ih hle]
        _ = (a - 1) * (∑ j ∈ Finset.Ico m n, repunit a j + repunit a n) +
              repunit a m + (n + 1 - m) := by
            rw [Nat.succ_sub hle, Nat.succ_eq_add_one]
            ring

end RepunitIdentities

section IsResidualTuple

/-- A tuple `α : Fin r → ℕ` is a base-`a` residual `r`-tuple (`Nat.IsResidualTuple a α`) if
`α i ≤ a` for all `i` and whenever `α j = a`, every earlier coordinate `α i` (`i < j`) vanishes.
-/
def IsResidualTuple (a : ℕ) {r : ℕ} (α : Fin r → ℕ) : Prop :=
  (∀ i, α i ≤ a) ∧ ∀ ⦃i j : Fin r⦄, i < j → α j = a → α i = 0

/-- Unfolded definition of `Nat.IsResidualTuple`. -/
theorem isResidualTuple_def (a : ℕ) {r : ℕ} (α : Fin r → ℕ) :
    IsResidualTuple a α =
      ((∀ i, α i ≤ a) ∧ ∀ ⦃i j : Fin r⦄, i < j → α j = a → α i = 0) := by
  rfl

/-- Characterization of `Nat.IsResidualTuple`. -/
theorem isResidualTuple_iff {a r : ℕ} {α : Fin r → ℕ} :
    IsResidualTuple a α ↔
      (∀ i, α i ≤ a) ∧ ∀ ⦃i j : Fin r⦄, i < j → α j = a → α i = 0 :=
  Iff.rfl

/-- Every `0`-tuple `α : Fin 0 → ℕ` is vacuously a base-`a` residual tuple. -/
@[grind .]
theorem isResidualTuple_zero (a : ℕ) (α : Fin 0 → ℕ) : IsResidualTuple a α :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- The zero tuple `0 : Fin r → ℕ` is a base-`a` residual tuple for all `a, r : ℕ`. -/
theorem isResidualTuple_zero_fun (a r : ℕ) : IsResidualTuple a (0 : Fin r → ℕ) :=
  ⟨fun _ ↦ Nat.zero_le a, fun _ _ _ _ ↦ rfl⟩

/-- Recursive characterization of `Nat.IsResidualTuple` under `Fin.snoc`: appending `c` to `β`
yields a residual tuple if and only if either `c < a` and `β` is residual, or `c = a` and
`β = 0`. -/
theorem isResidualTuple_snoc_iff {a r : ℕ} {β : Fin r → ℕ} {c : ℕ} :
    IsResidualTuple a (Fin.snoc β c) ↔ (c < a ∧ IsResidualTuple a β) ∨ (c = a ∧ β = 0) := by
  rw [isResidualTuple_iff]
  constructor
  · rintro ⟨hle, hzero⟩
    rcases lt_or_eq_of_le (by simpa using hle (Fin.last r)) with hc | hc
    · refine Or.inl ⟨hc, isResidualTuple_iff.mpr ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩⟩
      · simpa using hle i.castSucc
      · have hij' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
        simpa using hzero hij' (by simpa using hj)
    · refine Or.inr ⟨hc, funext fun i ↦ ?_⟩
      simpa using hzero (Fin.castSucc_lt_last i) (by simpa using hc)
  · rintro (⟨hc, hβ⟩ | ⟨rfl, rfl⟩)
    · rw [isResidualTuple_iff] at hβ
      refine ⟨Fin.lastCases (by simpa using hc.le) (fun i ↦ by simpa using hβ.1 i), ?_⟩
      intro i j hij hj
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at hj
        exact absurd hj hc.ne
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact absurd hij (Fin.castSucc_lt_last j).asymm
        | cast i =>
          simp only [Fin.snoc_castSucc] at hj ⊢
          exact hβ.2 (Fin.castSucc_lt_castSucc_iff.mp hij) hj
    · refine ⟨Fin.lastCases (by simp) (fun i ↦ by simp), fun i j hij _ ↦ ?_⟩
      cases i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
      | cast i => simp

/-- Taking the prefix of length `r` preserves `Nat.IsResidualTuple`. -/
theorem isResidualTuple_castSucc {a r : ℕ} {α : Fin (r + 1) → ℕ} (hα : IsResidualTuple a α) :
    IsResidualTuple a (α ∘ Fin.castSucc) :=
  ⟨fun i ↦ hα.1 i.castSucc, fun _ _ hij hj ↦ hα.2 (Fin.castSucc_lt_castSucc_iff.mpr hij) hj⟩

/-- Taking any prefix of length `m ≤ r` preserves `Nat.IsResidualTuple`. -/
theorem isResidualTuple_take {a r : ℕ} {α : Fin r → ℕ} (hα : IsResidualTuple a α)
    {m : ℕ} (hm : m ≤ r) :
    IsResidualTuple a (fun i : Fin m ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) :=
  ⟨fun i ↦ hα.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, fun _ _ hij hj ↦ hα.2 hij hj⟩

private def snocEmbedding (r c : ℕ) : (Fin r → ℕ) ↪ (Fin (r + 1) → ℕ) :=
  ⟨fun β ↦ Fin.snoc (α := fun _ : Fin (r + 1) ↦ ℕ) β c,
    Fin.snoc_left_injective (α := fun _ : Fin (r + 1) ↦ ℕ) c⟩

private lemma residualTuplesStep_pairwiseDisjoint (a r : ℕ) (S : Finset (Fin r → ℕ)) :
    (Finset.range a : Set ℕ).PairwiseDisjoint (fun c ↦ S.map (snocEmbedding r c)) := by
  intro c₁ _ c₂ _ hne
  refine Finset.disjoint_left.mpr fun α h1 h2 ↦ ?_
  rcases Finset.mem_map.mp h1 with ⟨β₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨β₂, _, heq⟩
  exact hne (by simpa [snocEmbedding] using (congrArg (· (Fin.last r)) heq).symm)

private lemma residualTuplesStep_notMem (a r : ℕ) (S : Finset (Fin r → ℕ)) :
    Fin.snoc (α := fun _ : Fin (r + 1) ↦ ℕ) 0 a ∉
      (Finset.range a).disjiUnion (fun c ↦ S.map (snocEmbedding r c))
        (residualTuplesStep_pairwiseDisjoint a r S) := by
  intro hmem
  rcases Finset.mem_disjiUnion.mp hmem with ⟨c, hc, hmap⟩
  rcases Finset.mem_map.mp hmap with ⟨β, _, heq⟩
  have hca : c = a := by simpa [snocEmbedding] using congrArg (· (Fin.last r)) heq
  exact (Finset.mem_range.mp hc).ne hca

private def residualTuplesStep (a r : ℕ) (S : Finset (Fin r → ℕ)) :
    Finset (Fin (r + 1) → ℕ) :=
  Finset.cons (Fin.snoc (α := fun _ : Fin (r + 1) ↦ ℕ) 0 a)
    ((Finset.range a).disjiUnion (fun c ↦ S.map (snocEmbedding r c))
      (residualTuplesStep_pairwiseDisjoint a r S))
    (residualTuplesStep_notMem a r S)

/-- The finite set of all base-`a` residual `r`-tuples `α : Fin r → ℕ`. -/
def residualTuples (a : ℕ) : ∀ r : ℕ, Finset (Fin r → ℕ)
  | 0 => {0}
  | r + 1 => residualTuplesStep a r (residualTuples a r)

/-- At length `0`, `Nat.residualTuples a 0` is the singleton `{0}`. -/
@[simp]
theorem residualTuples_zero (a : ℕ) : residualTuples a 0 = {0} := by
  rw [residualTuples]

/-- Membership in `Nat.residualTuples a r` is equivalent to `Nat.IsResidualTuple a`. -/
@[simp, grind =]
theorem mem_residualTuples_iff {a r : ℕ} {α : Fin r → ℕ} :
    α ∈ residualTuples a r ↔ IsResidualTuple a α := by
  induction r with
  | zero =>
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    simp only [residualTuples_zero, Finset.mem_singleton, true_iff]
    exact isResidualTuple_zero a 0
  | succ r ih =>
    rw [← Fin.snoc_init_self α]
    simp only [residualTuples, residualTuplesStep, snocEmbedding, Finset.mem_cons,
      Finset.mem_disjiUnion, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Fin.snoc_inj, isResidualTuple_snoc_iff, ih]
    constructor
    · rintro (⟨hinit, hlast⟩ | ⟨c, hc, β, hβ, hinit, hlast⟩)
      · exact Or.inr ⟨hlast, hinit⟩
      · exact Or.inl ⟨hlast ▸ hc, hinit ▸ hβ⟩
    · rintro (⟨hlast, hinit⟩ | ⟨hlast, hinit⟩)
      · exact Or.inr ⟨α (Fin.last r), hlast, Fin.init α, hinit, rfl, rfl⟩
      · exact Or.inl ⟨hinit, hlast⟩

/-- The cardinality of `Nat.residualTuples a r` equals `Nat.repunit a (r + 1)`. -/
@[simp]
theorem card_residualTuples (a r : ℕ) : (residualTuples a r).card = repunit a (r + 1) := by
  induction r with
  | zero => simp [residualTuples]
  | succ r ih =>
    rw [residualTuples, residualTuplesStep, Finset.card_cons, Finset.card_disjiUnion]
    simp only [Finset.sum_const, Finset.card_range, Finset.card_map, ih, smul_eq_mul,
      repunit_succ']
    ring

/-- Recursive summation formula over `Nat.residualTuples a (r + 1)` via `Fin.snoc`. -/
theorem sum_residualTuples_succ {M : Type*} [AddCommMonoid M] (a r : ℕ)
    (f : (Fin (r + 1) → ℕ) → M) :
    ∑ α ∈ residualTuples a (r + 1), f α =
      f (Fin.snoc 0 a) + ∑ c ∈ Finset.range a, ∑ β ∈ residualTuples a r, f (Fin.snoc β c) := by
  rw [residualTuples, residualTuplesStep, Finset.sum_cons, Finset.sum_disjiUnion]
  simp [Finset.sum_map, snocEmbedding]

end IsResidualTuple

section WeightedResidualSums

/-- Weighted upper bound: for any super-base weight sequence `w : ℕ → ℕ` with `0 < w 0` and
`∀ j, a * w j < w (j + 1)`, every base-`a` residual `r`-tuple `α` satisfies
`∑ j : Fin r, α j * w j.1 < w r`. -/
theorem sum_residualTuple_lt {a : ℕ} {w : ℕ → ℕ} (hw0 : 0 < w 0)
    (hw : ∀ j, a * w j < w (j + 1)) {r : ℕ} {α : Fin r → ℕ} (hα : IsResidualTuple a α) :
    ∑ j : Fin r, α j * w j.1 < w r := by
  induction r with
  | zero => simpa using hw0
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hsnoc : IsResidualTuple a (Fin.snoc (Fin.init α) (α (Fin.last r))) := by
      simpa [Fin.snoc_init_self] using hα
    rcases isResidualTuple_snoc_iff.mp hsnoc with ⟨hlast, hinit⟩ | ⟨hlast, hinit⟩
    · have hih := ih hinit
      have hmul : (α (Fin.last r) + 1) * w r ≤ a * w r :=
        Nat.mul_le_mul_right (w r) hlast
      simp only [Fin.val_castSucc, Fin.val_last]
      calc
        (∑ i : Fin r, α i.castSucc * w i.1) + α (Fin.last r) * w r
          = (∑ i : Fin r, Fin.init α i * w i.1) + α (Fin.last r) * w r := rfl
        _ < w r + α (Fin.last r) * w r := Nat.add_lt_add_right hih _
        _ = (α (Fin.last r) + 1) * w r := by ring
        _ ≤ a * w r := hmul
        _ < w (r + 1) := hw r
    · have hzero : (∑ i : Fin r, α i.castSucc * w i.1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hi : α i.castSucc = 0 := congrFun hinit i
          simp [hi]
      simp only [Fin.val_castSucc, Fin.val_last, hzero, zero_add, hlast]
      exact hw r

private lemma toColex_snoc_lt_snoc_iff {r : ℕ} {α β : Fin r → ℕ} {c₁ c₂ : ℕ} :
    toColex (Fin.snoc (α := fun _ ↦ ℕ) α c₁) < toColex (Fin.snoc (α := fun _ ↦ ℕ) β c₂) ↔
      c₁ < c₂ ∨ (c₁ = c₂ ∧ toColex α < toColex β) := by
  constructor
  · rintro ⟨t, ht, hlt⟩
    cases t using Fin.lastCases with
    | last => exact Or.inl (by simpa using hlt)
    | cast t =>
      have hc : c₁ = c₂ := by simpa using ht (Fin.last r) (Fin.castSucc_lt_last t)
      refine Or.inr ⟨hc, t, fun j hj ↦ ?_, by simpa using hlt⟩
      simpa using ht j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · rintro (hc | ⟨rfl, t, ht, hlt⟩)
    · refine ⟨Fin.last r, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j)), by simpa using hc⟩
    · refine ⟨t.castSucc, fun j hj ↦ ?_, by simpa using hlt⟩
      cases j using Fin.lastCases with
      | last => simp
      | cast j => simpa using ht j (Fin.castSucc_lt_castSucc_iff.mp hj)

/-- General colexicographic order equivalence for super-base weights: for any `w : ℕ → ℕ` with
`0 < w 0` and `∀ j, a * w j < w (j + 1)`, and any base-`a` residual `r`-tuples `α, β`,
`toColex α < toColex β` if and only if `∑ j : Fin r, α j * w j.1 < ∑ j : Fin r, β j * w j.1`. -/
theorem toColex_lt_iff_sum_lt {a : ℕ} {w : ℕ → ℕ} (hw0 : 0 < w 0)
    (hw : ∀ j, a * w j < w (j + 1)) {r : ℕ} {α β : Fin r → ℕ}
    (hα : IsResidualTuple a α) (hβ : IsResidualTuple a β) :
    toColex α < toColex β ↔ ∑ j : Fin r, α j * w j.1 < ∑ j : Fin r, β j * w j.1 := by
  induction r with
  | zero =>
    have hα0 : α = 0 := Subsingleton.elim α 0
    have hβ0 : β = 0 := Subsingleton.elim β 0
    subst hα0 hβ0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false, iff_false]
    exact lt_irrefl _
  | succ r ih =>
    have hα' : IsResidualTuple a (Fin.init α) := isResidualTuple_castSucc hα
    have hβ' : IsResidualTuple a (Fin.init β) := isResidualTuple_castSucc hβ
    have hltα : ∑ j : Fin r, Fin.init α j * w j.1 < w r := sum_residualTuple_lt hw0 hw hα'
    have hltβ : ∑ j : Fin r, Fin.init β j * w j.1 < w r := sum_residualTuple_lt hw0 hw hβ'
    have hstep_lt : ∀ {γ δ : Fin r → ℕ} {c₁ c₂ : ℕ},
        (∑ j : Fin r, γ j * w j.1) < w r → c₁ < c₂ →
          (∑ j : Fin r, γ j * w j.1) + c₁ * w r <
            (∑ j : Fin r, δ j * w j.1) + c₂ * w r := by
      intro γ δ c₁ c₂ hltγ hc
      calc
        (∑ j : Fin r, γ j * w j.1) + c₁ * w r
          < w r + c₁ * w r := Nat.add_lt_add_right hltγ _
        _ = (c₁ + 1) * w r := by ring
        _ ≤ c₂ * w r := Nat.mul_le_mul_right (w r) hc
        _ ≤ (∑ j : Fin r, δ j * w j.1) + c₂ * w r := Nat.le_add_left _ _
    conv_lhs =>
      rw [← Fin.snoc_init_self α, ← Fin.snoc_init_self β, toColex_snoc_lt_snoc_iff]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases lt_trichotomy (α (Fin.last r)) (β (Fin.last r)) with hc | hc | hc
    · exact iff_of_true (Or.inl hc) (hstep_lt hltα hc)
    · rw [hc]
      simp only [lt_self_iff_false, false_or, true_and, Nat.add_lt_add_iff_right]
      exact ih hα' hβ'
    · have hgt := hstep_lt (δ := Fin.init α) hltβ hc
      exact iff_of_false (by rintro (h | ⟨h, _⟩) <;> omega) (not_lt_of_gt hgt)

/-- General colexicographic `≤` equivalence for super-base weights: for any `w : ℕ → ℕ` with
`0 < w 0` and `∀ j, a * w j < w (j + 1)`, and any base-`a` residual `r`-tuples `α, β`,
`toColex α ≤ toColex β` if and only if `∑ j : Fin r, α j * w j.1 ≤ ∑ j : Fin r, β j * w j.1`. -/
theorem toColex_le_iff_sum_le {a : ℕ} {w : ℕ → ℕ} (hw0 : 0 < w 0)
    (hw : ∀ j, a * w j < w (j + 1)) {r : ℕ} {α β : Fin r → ℕ}
    (hα : IsResidualTuple a α) (hβ : IsResidualTuple a β) :
    toColex α ≤ toColex β ↔ ∑ j : Fin r, α j * w j.1 ≤ ∑ j : Fin r, β j * w j.1 := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact ((toColex_lt_iff_sum_lt hw0 hw hα hβ).mp hlt).le
    · rw [toColex_inj.mp heq]
  · intro h
    rcases lt_trichotomy (toColex α) (toColex β) with hlt | heq | hgt
    · exact hlt.le
    · exact heq.le
    · exact absurd ((toColex_lt_iff_sum_lt hw0 hw hβ hα).mp hgt) (not_lt_of_ge h)

/-- Repunit evaluation `repunitEval a α = ∑ j : Fin r, α j * repunit a (j.1 + 1)`. -/
def repunitEval (a : ℕ) {r : ℕ} (α : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, α j * repunit a (j.1 + 1)

/-- Unfolded definition of `Nat.repunitEval`. -/
theorem repunitEval_def (a : ℕ) {r : ℕ} (α : Fin r → ℕ) :
    repunitEval a α = ∑ j : Fin r, α j * repunit a (j.1 + 1) := by rfl

/-- Repunit evaluation of any `0`-tuple vanishes. -/
@[simp]
theorem repunitEval_zero (a : ℕ) (α : Fin 0 → ℕ) : repunitEval a α = 0 := by
  simp [repunitEval_def]

/-- Repunit evaluation of the zero `r`-tuple vanishes. -/
@[simp]
theorem repunitEval_zero_fun (a r : ℕ) : repunitEval a (0 : Fin r → ℕ) = 0 := by
  simp [repunitEval_def]

/-- Recursive formula for `Nat.repunitEval` under `Fin.snoc`. -/
@[simp]
theorem repunitEval_snoc (a : ℕ) {r : ℕ} (β : Fin r → ℕ) (c : ℕ) :
    repunitEval a (Fin.snoc β c) = repunitEval a β + c * repunit a (r + 1) := by
  simp [repunitEval_def, Fin.sum_univ_castSucc]

private lemma repunit_succ_weight_pos (a : ℕ) : 0 < repunit a (0 + 1) := by
  simp

private lemma mul_repunit_lt (a j : ℕ) :
    a * repunit a (j + 1) < repunit a ((j + 1) + 1) := by
  rw [repunit_succ' a (j + 1)]
  omega

/-- Every base-`a` residual `r`-tuple `α` satisfies `repunitEval a α < repunit a (r + 1)`. -/
theorem repunitEval_lt_repunit {a r : ℕ} {α : Fin r → ℕ} (hα : IsResidualTuple a α) :
    repunitEval a α < repunit a (r + 1) :=
  sum_residualTuple_lt (w := fun j ↦ repunit a (j + 1))
    (repunit_succ_weight_pos a) (mul_repunit_lt a) hα

/-- Colexicographic strict order on base-`a` residual `r`-tuples matches `<` on `repunitEval`. -/
theorem toColex_lt_iff_repunitEval_lt {a r : ℕ} {α β : Fin r → ℕ}
    (hα : IsResidualTuple a α) (hβ : IsResidualTuple a β) :
    toColex α < toColex β ↔ repunitEval a α < repunitEval a β :=
  toColex_lt_iff_sum_lt (w := fun j ↦ repunit a (j + 1))
    (repunit_succ_weight_pos a) (mul_repunit_lt a) hα hβ

/-- Colexicographic order on base-`a` residual `r`-tuples matches `≤` on `repunitEval`. -/
theorem toColex_le_iff_repunitEval_le {a r : ℕ} {α β : Fin r → ℕ}
    (hα : IsResidualTuple a α) (hβ : IsResidualTuple a β) :
    toColex α ≤ toColex β ↔ repunitEval a α ≤ repunitEval a β :=
  toColex_le_iff_sum_le (w := fun j ↦ repunit a (j + 1))
    (repunit_succ_weight_pos a) (mul_repunit_lt a) hα hβ

/-- `Nat.repunitEval a` is injective on `Nat.residualTuples a r`. -/
theorem injOn_repunitEval_residualTuples (a r : ℕ) :
    Set.InjOn (repunitEval a) (residualTuples a r : Set (Fin r → ℕ)) := by
  intro α hα β hβ heq
  rw [Finset.mem_coe, mem_residualTuples_iff] at hα hβ
  have hle1 : toColex α ≤ toColex β := (toColex_le_iff_repunitEval_le hα hβ).mpr heq.le
  have hle2 : toColex β ≤ toColex α := (toColex_le_iff_repunitEval_le hβ hα).mpr heq.symm.le
  exact ofColex_inj.mpr (le_antisymm hle1 hle2)

/-- The image of `Nat.residualTuples a r` under `Nat.repunitEval a` is
`Finset.range (Nat.repunit a (r + 1))`. -/
theorem image_repunitEval_residualTuples (a r : ℕ) :
    (residualTuples a r).image (repunitEval a) = Finset.range (repunit a (r + 1)) := by
  refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
  · rcases Finset.mem_image.mp ht with ⟨α, hα, rfl⟩
    exact Finset.mem_range.mpr (repunitEval_lt_repunit (mem_residualTuples_iff.mp hα))
  · rw [Finset.card_image_of_injOn (injOn_repunitEval_residualTuples a r),
      card_residualTuples, Finset.card_range]

/-- Every `t < Nat.repunit a (r + 1)` admits a unique base-`a` residual `r`-tuple `α` with
`Nat.repunitEval a α = t`. -/
theorem existsUnique_repunitEval_eq {a r t : ℕ} (ht : t < repunit a (r + 1)) :
    ∃! α : Fin r → ℕ, IsResidualTuple a α ∧ repunitEval a α = t := by
  have hmem : t ∈ (residualTuples a r).image (repunitEval a) := by
    rw [image_repunitEval_residualTuples]
    exact Finset.mem_range.mpr ht
  rcases Finset.mem_image.mp hmem with ⟨α, hα, rfl⟩
  refine ⟨α, ⟨mem_residualTuples_iff.mp hα, rfl⟩, fun β ⟨hβ, hbeq⟩ ↦ ?_⟩
  exact injOn_repunitEval_residualTuples a r (mem_residualTuples_iff.mpr hβ) hα hbeq

/-- For any base-`a` residual `r`-tuple `α`, the number of base-`a` residual `r`-tuples `β` with
`toColex β ≤ toColex α` equals `1 + Nat.repunitEval a α`. -/
theorem card_residualTuples_le_colex {a r : ℕ} {α : Fin r → ℕ} (hα : IsResidualTuple a α)
    [DecidablePred fun β ↦ toColex β ≤ toColex α] :
    {β ∈ residualTuples a r | toColex β ≤ toColex α}.card = 1 + repunitEval a α := by
  let s := {β ∈ residualTuples a r | toColex β ≤ toColex α}
  have hinj : Set.InjOn (repunitEval a) (s : Set (Fin r → ℕ)) :=
    (injOn_repunitEval_residualTuples a r).mono (fun β hβ ↦ (Finset.mem_filter.mp hβ).1)
  have him : s.image (repunitEval a) = Finset.range (1 + repunitEval a α) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, mem_residualTuples_iff, Finset.mem_range, s]
    constructor
    · rintro ⟨β, ⟨hβ, hle⟩, rfl⟩
      have hle' := (toColex_le_iff_repunitEval_le hβ hα).mp hle
      omega
    · intro ht
      have hlt : t < repunit a (r + 1) :=
        lt_of_le_of_lt (by omega) (repunitEval_lt_repunit hα)
      obtain ⟨β, ⟨hβ, hbeq⟩, -⟩ := existsUnique_repunitEval_eq hlt
      refine ⟨β, ⟨hβ, (toColex_le_iff_repunitEval_le hβ hα).mpr (by omega)⟩, hbeq⟩
  rw [← Finset.card_image_of_injOn hinj, him, Finset.card_range]

/-- Order isomorphism between base-`a` residual `r`-tuples ordered colexicographically and
`Fin (Nat.repunit a (r + 1))`, induced by `Nat.repunitEval a`. -/
noncomputable def residualTupleOrderIso (a r : ℕ) :
    {α : Colex (Fin r → ℕ) // IsResidualTuple a (ofColex α)} ≃o Fin (repunit a (r + 1)) where
  toFun α := ⟨repunitEval a (ofColex α.1), repunitEval_lt_repunit α.2⟩
  invFun t :=
    ⟨toColex (Classical.choose (existsUnique_repunitEval_eq t.2).exists),
      (Classical.choose_spec (existsUnique_repunitEval_eq t.2).exists).1⟩
  left_inv α := by
    apply Subtype.ext
    apply ofColex_inj.mpr
    have hspec := Classical.choose_spec
      (existsUnique_repunitEval_eq (repunitEval_lt_repunit α.2)).exists
    exact injOn_repunitEval_residualTuples a r
      (mem_residualTuples_iff.mpr hspec.1) (mem_residualTuples_iff.mpr α.2) hspec.2
  right_inv t := by
    ext
    exact (Classical.choose_spec (existsUnique_repunitEval_eq t.2).exists).2
  map_rel_iff' {α β} := (toColex_le_iff_repunitEval_le α.2 β.2).symm

/-- Forward evaluation of `Nat.residualTupleOrderIso`. -/
@[simp]
theorem residualTupleOrderIso_apply (a r : ℕ)
    (α : {α : Colex (Fin r → ℕ) // IsResidualTuple a (ofColex α)}) :
    residualTupleOrderIso a r α =
      ⟨repunitEval a (ofColex α.1), repunitEval_lt_repunit α.2⟩ := by rfl

/-- Inverse evaluation of `Nat.residualTupleOrderIso` characterized via `Nat.repunitEval`. -/
@[simp]
theorem residualTupleOrderIso_symm_apply (a r : ℕ) (t : Fin (repunit a (r + 1))) :
    repunitEval a (ofColex ((residualTupleOrderIso a r).symm t).1) = t :=
  (Classical.choose_spec (existsUnique_repunitEval_eq t.2).exists).2

end WeightedResidualSums

section CoordinateSum

private lemma two_mul_sum_range_id (a : ℕ) : 2 * ∑ c ∈ Finset.range a, c = a * (a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Coordinate sum identity: for every coordinate `j : Fin r`,
`2 * ∑ α ∈ Nat.residualTuples a r, α j = a ^ (r + 1) + a ^ (r - j.1)`. -/
theorem two_mul_sum_residualTuples_coord (a r : ℕ) (j : Fin r) :
    2 * ∑ α ∈ residualTuples a r, α j = a ^ (r + 1) + a ^ (r - j.1) := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    rw [sum_residualTuples_succ]
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Finset.sum_const, smul_eq_mul, card_residualTuples,
        Fin.val_last, Nat.add_sub_cancel_left, pow_one]
      have hsum : ∑ c ∈ Finset.range a, repunit a (r + 1) * c =
          repunit a (r + 1) * ∑ c ∈ Finset.range a, c := by
        rw [← Finset.mul_sum]
      rw [hsum, mul_add, ← mul_assoc, mul_comm 2 (repunit a (r + 1)), mul_assoc,
        two_mul_sum_range_id]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have hrep := sub_one_mul_repunit_add_one ha (r + 1)
        calc
          2 * a + repunit a (r + 1) * (a * (a - 1))
            = a * ((a - 1) * repunit a (r + 1) + 1) + a := by ring
          _ = a * a ^ (r + 1) + a := by rw [hrep]
          _ = a ^ (r + 2) + a := by rw [← pow_succ']
    | cast j =>
      simp only [Fin.snoc_castSucc, Pi.zero_apply, zero_add, Finset.sum_const, smul_eq_mul,
        Finset.card_range, Fin.val_castSucc]
      rw [mul_left_comm, ih j, Nat.succ_sub j.2.le, mul_add, ← pow_succ', ← pow_succ']

end CoordinateSum

end Nat
