module

public import PaperLib.GroupTheory.Finite.DixonGeneration.Basic
public import PaperLib.GroupTheory.Finite.DixonGeneration.PrimeCycle

import TauCeti.GroupTheory.Perm.Jordan

/-!
# Dixon's Theorem on Random Generation of Symmetric and Alternating Groups

This module combines the combinatorial transitivity and imprimitivity bounds from
`PaperLib.GroupTheory.Finite.DixonGeneration.Basic`, the second-moment prime-cycle window estimate
from `PaperLib.GroupTheory.Finite.DixonGeneration.PrimeCycle`, and Jordan's prime-cycle theorem
(`TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`) to prove Dixon's 1969 generation
theorem for random $k$-tuples of permutations and random homomorphisms out of free groups of rank
$k \ge 2$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Jordan prime-cycle recognition**:
   `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_hasWindowPrimeCycle` and
   `PaperLib.Equiv.Perm.alternatingGroup_le_tupleGroup_of_isPreprimitive_of_hasWindowPrimeCycle`
   deduce `alternatingGroup (Fin n) ≤ H` whenever a primitive subgroup `H ≤ Equiv.Perm (Fin n)`
   contains an element satisfying `PaperLib.Equiv.Perm.HasWindowPrimeCycle n`.
2. **Exact subgroup dichotomy above `alternatingGroup`**:
   `PaperLib.Equiv.Perm.eq_alternatingGroup_or_eq_top_of_alternatingGroup_le`,
   `PaperLib.Equiv.Perm.eq_alternatingGroup_iff_le_of_alternatingGroup_le`, and
   `PaperLib.Equiv.Perm.eq_top_iff_not_le_alternatingGroup_of_le` characterize every subgroup
   containing `alternatingGroup α` via sign parity.
3. **Containment probability and finite-degree bounds**:
   `PaperLib.Equiv.Perm.tupleProb_not_alternatingGroup_le_le`,
   `PaperLib.Equiv.Perm.eventually_tupleProb_not_alternatingGroup_le_le`, and
   `PaperLib.Equiv.Perm.tendsto_tupleProb_alternatingGroup_le` establish that for `k ≥ 2`, a random
   `k`-tuple generates a subgroup containing `alternatingGroup (Fin n)` with probability tending
   to `1`.
4. **Dixon's theorem for `k`-tuples and free-group homomorphisms**:
   `PaperLib.Equiv.Perm.tendsto_tupleProb_eq_alternatingGroup`,
   `PaperLib.Equiv.Perm.tendsto_tupleProb_eq_top`,
   `PaperLib.Equiv.Perm.tendsto_tupleProb_eq_alternatingGroup_or_eq_top`,
   `PaperLib.Equiv.Perm.card_freeGroupHom_div_eq_tupleProb`,
   `PaperLib.Equiv.Perm.tendsto_homProb_range_eq_alternatingGroup`,
   `PaperLib.Equiv.Perm.tendsto_homProb_range_eq_top`,
   `PaperLib.Equiv.Perm.dixon_theorem_two_alternating`, and
   `PaperLib.Equiv.Perm.dixon_theorem_two_symmetric` establish the asymptotic probabilities
   `2 ^ (-k)` for `alternatingGroup (Fin n)` and `1 - 2 ^ (-k)` for `Equiv.Perm (Fin n)`,
   specializing to `1 / 4` and `3 / 4` at `k = 2`.
5. **Sharpness at rank `k = 1`**:
   `PaperLib.Equiv.Perm.tupleProb_one_alternatingGroup_le_eq_zero` proves that for every `n ≥ 4`,
   a single random permutation generates a subgroup containing `alternatingGroup (Fin n)` with
   probability `0`.

## Main results

- `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_hasWindowPrimeCycle`,
  `PaperLib.Equiv.Perm.alternatingGroup_le_tupleGroup_of_isPreprimitive_of_hasWindowPrimeCycle`
- `PaperLib.Equiv.Perm.eq_alternatingGroup_or_eq_top_of_alternatingGroup_le`,
  `PaperLib.Equiv.Perm.eq_alternatingGroup_iff_le_of_alternatingGroup_le`,
  `PaperLib.Equiv.Perm.eq_top_iff_not_le_alternatingGroup_of_le`
- `PaperLib.Equiv.Perm.tupleProb_not_alternatingGroup_le_le`,
  `PaperLib.Equiv.Perm.eventually_tupleProb_not_alternatingGroup_le_le`,
  `PaperLib.Equiv.Perm.tendsto_tupleProb_alternatingGroup_le`
- `PaperLib.Equiv.Perm.tendsto_tupleProb_eq_alternatingGroup`,
  `PaperLib.Equiv.Perm.tendsto_tupleProb_eq_top`,
  `PaperLib.Equiv.Perm.tendsto_tupleProb_eq_alternatingGroup_or_eq_top`,
  `PaperLib.Equiv.Perm.tendsto_tupleProb_two_eq_alternatingGroup`,
  `PaperLib.Equiv.Perm.tendsto_tupleProb_two_eq_top`
- `PaperLib.Equiv.Perm.card_freeGroupHom_div_eq_tupleProb`,
  `PaperLib.Equiv.Perm.tendsto_homProb_range_eq_alternatingGroup`,
  `PaperLib.Equiv.Perm.tendsto_homProb_range_eq_top`,
  `PaperLib.Equiv.Perm.dixon_theorem_two_alternating`,
  `PaperLib.Equiv.Perm.dixon_theorem_two_symmetric`
- `PaperLib.Equiv.Perm.tupleProb_one_alternatingGroup_le_eq_zero`

## References

- J. D. Dixon, *The probability of generating the symmetric group*, Math. Z. 110 (1969),
  199-205, doi:10.1007/bf01110210.
- L. Babai, *The probability of generating the symmetric group*, J. Combin. Theory Ser. A 52
  (1989), 148-153, doi:10.1016/0097-3165(89)90068-x.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer, 1996,
  doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 978-0-12-749650-4.

## Tags

symmetric group, alternating group, random generation, Dixon's theorem, primitive permutation group
-/

public section

open Equiv.Perm
open Equiv (Perm)

namespace PaperLib.Equiv.Perm

section JordanRecognition

/-- If a subgroup `H ≤ Equiv.Perm (Fin n)` acts preprimitively on `Fin n` and contains an element
satisfying `PaperLib.Equiv.Perm.HasWindowPrimeCycle n`, then `alternatingGroup (Fin n) ≤ H`. -/
theorem alternatingGroup_le_of_isPreprimitive_of_hasWindowPrimeCycle
    {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (hprim : MulAction.IsPreprimitive H (Fin n))
    (hwin : ∃ σ ∈ H, HasWindowPrimeCycle n σ) :
    alternatingGroup (Fin n) ≤ H := by
  obtain ⟨σ, hσH, hσ⟩ := hwin
  rw [hasWindowPrimeCycle_def] at hσ
  obtain ⟨q, hq_win, hq_uniq⟩ := hσ
  obtain ⟨hq_prime, -, hq_le⟩ := mem_primeCycleWindow.mp hq_win
  obtain ⟨m, hm_cyc, hm_card⟩ := hq_uniq.exists_pow_isCycle_card_support hq_prime
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hq_prime
    (by simpa [Nat.card_fin] using hq_le) hm_cyc hm_card (H.pow_mem hσH m)

/-- If `PaperLib.Equiv.Perm.tupleGroup f` acts preprimitively on `Fin n` and some entry `f i`
satisfies `PaperLib.Equiv.Perm.HasWindowPrimeCycle n (f i)`, then
`alternatingGroup (Fin n) ≤ PaperLib.Equiv.Perm.tupleGroup f`. -/
theorem alternatingGroup_le_tupleGroup_of_isPreprimitive_of_hasWindowPrimeCycle
    {n k : ℕ} {f : Fin k → Equiv.Perm (Fin n)}
    (hprim : MulAction.IsPreprimitive (tupleGroup f) (Fin n))
    (hwin : ∃ i : Fin k, HasWindowPrimeCycle n (f i)) :
    alternatingGroup (Fin n) ≤ tupleGroup f := by
  obtain ⟨i, hi⟩ := hwin
  exact alternatingGroup_le_of_isPreprimitive_of_hasWindowPrimeCycle hprim
    ⟨f i, mem_tupleGroup_of_apply f i, hi⟩

end JordanRecognition

section AlternatingDichotomy

/-- Any subgroup of `Equiv.Perm α` containing `alternatingGroup α` is equal to either
`alternatingGroup α` or `⊤`. -/
theorem eq_alternatingGroup_or_eq_top_of_alternatingGroup_le
    {α : Type*} [Fintype α] [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    (hH : alternatingGroup α ≤ H) :
    H = alternatingGroup α ∨ H = ⊤ := by
  rcases subsingleton_or_nontrivial α with _ | _
  · left
    refine le_antisymm ?_ hH
    intro σ _
    rw [Subsingleton.elim σ 1]
    exact (alternatingGroup α).one_mem
  · have hdvd : H.index ∣ 2 := by
      simpa [alternatingGroup.index_eq_two (α := α)] using Subgroup.index_dvd_of_le hH
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Or.inr (Subgroup.index_eq_one.mp h1)
    · exact Or.inl (eq_alternatingGroup_of_index_eq_two h2)

/-- A subgroup `H ≤ Equiv.Perm α` containing `alternatingGroup α` equals `alternatingGroup α`
if and only if `H ≤ alternatingGroup α`. -/
theorem eq_alternatingGroup_iff_le_of_alternatingGroup_le
    {α : Type*} [Fintype α] [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    (hH : alternatingGroup α ≤ H) :
    H = alternatingGroup α ↔ H ≤ alternatingGroup α :=
  ⟨fun h ↦ h.le, fun hle ↦ le_antisymm hle hH⟩

/-- For a nontrivial finite type `α`, a subgroup `H ≤ Equiv.Perm α` containing
`alternatingGroup α` equals `⊤` if and only if `¬ H ≤ alternatingGroup α`. -/
theorem eq_top_iff_not_le_alternatingGroup_of_le
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {H : Subgroup (Equiv.Perm α)}
    (hH : alternatingGroup α ≤ H) :
    H = ⊤ ↔ ¬ H ≤ alternatingGroup α := by
  constructor
  · rintro rfl hle
    have hidx := alternatingGroup.index_eq_two (α := α)
    rw [top_le_iff.mp hle, Subgroup.index_top] at hidx
    omega
  · intro hnle
    rcases eq_alternatingGroup_or_eq_top_of_alternatingGroup_le hH with hA | hT
    · exact absurd hA.le hnle
    · exact hT

end AlternatingDichotomy

section AlternatingContainmentProb

/-- Unconditional finite-degree union bound for Dixon's theorem: for any `k` and `n`, the
probability that `tupleGroup f` fails to contain `alternatingGroup (Fin n)` is at most the sum
of the intransitive probability, the transitive-imprimitive probability, and `(1 - u_n) ^ k`,
where `u_n = permProb (HasWindowPrimeCycle n)`. -/
theorem tupleProb_not_alternatingGroup_le_le {k n : ℕ} :
    tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        ¬ alternatingGroup (Fin n) ≤ tupleGroup f) ≤
      tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
          ¬ MulAction.IsPretransitive (tupleGroup f) (Fin n)) +
        tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
          IsImprimitiveTransitive (tupleGroup f)) +
        (1 - permProb (HasWindowPrimeCycle n)) ^ k := by
  have hcov : ∀ f : Fin k → Equiv.Perm (Fin n),
      ¬ alternatingGroup (Fin n) ≤ tupleGroup f →
      (¬ MulAction.IsPretransitive (tupleGroup f) (Fin n) ∨
        IsImprimitiveTransitive (tupleGroup f)) ∨
        ∀ i : Fin k, ¬ HasWindowPrimeCycle n (f i) := by
    intro f hf
    by_cases ht : MulAction.IsPretransitive (tupleGroup f) (Fin n)
    · by_cases hp : MulAction.IsPreprimitive (tupleGroup f) (Fin n)
      · right
        intro i hi
        exact hf (alternatingGroup_le_tupleGroup_of_isPreprimitive_of_hasWindowPrimeCycle hp
          ⟨i, hi⟩)
      · left
        exact Or.inr (isImprimitiveTransitive_iff.mpr ⟨ht, hp⟩)
    · exact Or.inl (Or.inl ht)
  have h1 := tupleProb_mono hcov
  have h2 := tupleProb_or_le k
    (fun f : Fin k → Equiv.Perm (Fin n) ↦
      ¬ MulAction.IsPretransitive (tupleGroup f) (Fin n) ∨
        IsImprimitiveTransitive (tupleGroup f))
    (fun f : Fin k → Equiv.Perm (Fin n) ↦ ∀ i : Fin k, ¬ HasWindowPrimeCycle n (f i))
  have h3 := tupleProb_or_le k
    (fun f : Fin k → Equiv.Perm (Fin n) ↦ ¬ MulAction.IsPretransitive (tupleGroup f) (Fin n))
    (fun f : Fin k → Equiv.Perm (Fin n) ↦ IsImprimitiveTransitive (tupleGroup f))
  have hwin : tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        ∀ i : Fin k, ¬ HasWindowPrimeCycle n (f i)) =
      (1 - permProb (HasWindowPrimeCycle n)) ^ k := by
    rw [tupleProb_forall k (fun σ ↦ ¬ HasWindowPrimeCycle n σ), permProb_not]
  linarith

/-- Asymptotic form of Dixon's finite-degree exceptional bound: for `k ≥ 2` and all sufficiently
large `n`, the probability that `alternatingGroup (Fin n) ≤ tupleGroup f` fails is at most
`2 / n + n * 2 ^ (-n / 4) + (4 / (3 * Real.log (Real.log n))) ^ k`. -/
theorem eventually_tupleProb_not_alternatingGroup_le_le {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
          ¬ alternatingGroup (Fin n) ≤ tupleGroup f) ≤
        2 / (n : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 4) +
          (4 / (3 * Real.log (Real.log (n : ℝ)))) ^ k := by
  filter_upwards [Filter.eventually_ge_atTop 2, eventually_hasWindowPrimeCycle_prob_ge]
    with n hn hwin
  have hprob_eq : permProb (HasWindowPrimeCycle n) =
      (Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeCycle n σ } : ℝ) /
        (Nat.factorial n : ℝ) := by
    rw [permProb_def, Nat.card_perm, Nat.card_fin]
  have hsub_le : 1 - permProb (HasWindowPrimeCycle n) ≤ 4 / (3 * Real.log (Real.log (n : ℝ))) := by
    rw [hprob_eq]
    linarith
  have hpow_le : (1 - permProb (HasWindowPrimeCycle n)) ^ k ≤
      (4 / (3 * Real.log (Real.log (n : ℝ)))) ^ k :=
    pow_le_pow_left₀ (sub_nonneg.mpr (permProb_le_one _)) hsub_le k
  exact (tupleProb_not_alternatingGroup_le_le (k := k) (n := n)).trans
    (add_le_add (add_le_add (tupleProb_not_isPretransitive_le_two_div hk hn)
      (tupleProb_isImprimitiveTransitive_le hk (by omega : 1 ≤ n))) hpow_le)

/-- For any `k ≥ 2`, the probability that a random `k`-tuple in `Equiv.Perm (Fin n)` generates a
subgroup containing `alternatingGroup (Fin n)` tends to `1` as `n → ∞`. -/
theorem tendsto_tupleProb_alternatingGroup_le {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f))
      Filter.atTop (nhds 1) := by
  have hwin_tendsto : Filter.Tendsto (fun n : ℕ ↦ permProb (HasWindowPrimeCycle n))
      Filter.atTop (nhds 1) := by
    refine tendsto_hasWindowPrimeCycle_prob.congr fun n ↦ ?_
    rw [permProb_def, Nat.card_perm, Nat.card_fin]
  have hpow_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (1 - permProb (HasWindowPrimeCycle n)) ^ k) Filter.atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hwin_tendsto).pow k
    simpa [sub_self, zero_pow (by omega : k ≠ 0)] using h
  have hprim_not : Filter.Tendsto
      (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        ¬ MulAction.IsPreprimitive (tupleGroup f) (Fin n)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_tupleProb_isPreprimitive hk)
    rw [sub_self] at h
    exact h.congr fun n ↦ (tupleProb_not k _).symm
  have hnot_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        ¬ alternatingGroup (Fin n) ≤ tupleGroup f))
      Filter.atTop (nhds 0) := by
    have hsum := hprim_not.add hpow_tendsto
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Filter.Eventually.of_forall fun n ↦ tupleProb_nonneg k _)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hcov : ∀ f : Fin k → Equiv.Perm (Fin n),
        ¬ alternatingGroup (Fin n) ≤ tupleGroup f →
        ¬ MulAction.IsPreprimitive (tupleGroup f) (Fin n) ∨
          ∀ i : Fin k, ¬ HasWindowPrimeCycle n (f i) := by
      intro f hf
      by_cases hp : MulAction.IsPreprimitive (tupleGroup f) (Fin n)
      · right
        intro i hi
        exact hf (alternatingGroup_le_tupleGroup_of_isPreprimitive_of_hasWindowPrimeCycle hp
          ⟨i, hi⟩)
      · exact Or.inl hp
    calc tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
            ¬ alternatingGroup (Fin n) ≤ tupleGroup f)
        ≤ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
            ¬ MulAction.IsPreprimitive (tupleGroup f) (Fin n) ∨
              ∀ i : Fin k, ¬ HasWindowPrimeCycle n (f i)) := tupleProb_mono hcov
      _ ≤ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
            ¬ MulAction.IsPreprimitive (tupleGroup f) (Fin n)) +
            tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
              ∀ i : Fin k, ¬ HasWindowPrimeCycle n (f i)) := tupleProb_or_le k _ _
      _ = tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
            ¬ MulAction.IsPreprimitive (tupleGroup f) (Fin n)) +
            (1 - permProb (HasWindowPrimeCycle n)) ^ k := by
          rw [tupleProb_forall k (fun σ ↦ ¬ HasWindowPrimeCycle n σ), permProb_not]
  have hprob : (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f)) =
      (fun n : ℕ ↦ 1 - tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        ¬ alternatingGroup (Fin n) ≤ tupleGroup f)) := by
    funext n
    rw [tupleProb_congr (fun _ ↦ (not_not).symm), tupleProb_not]
  rw [hprob]
  simpa using tendsto_const_nhds.sub hnot_tendsto

end AlternatingContainmentProb

section DixonsTheorem

/-- **Dixon's theorem for `k`-tuples (alternating case)**: for `k ≥ 2`, the probability that a
random `k`-tuple in `Equiv.Perm (Fin n)` generates `alternatingGroup (Fin n)` converges to
`2 ^ (-k)` as `n → ∞`. -/
theorem tendsto_tupleProb_eq_alternatingGroup {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        tupleGroup f = alternatingGroup (Fin n)))
      Filter.atTop (nhds (((2 : ℝ)⁻¹) ^ k)) := by
  have hlo : Filter.Tendsto
      (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ k + tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f) - 1)
      Filter.atTop (nhds (((2 : ℝ)⁻¹) ^ k)) := by
    have h := ((tendsto_const_nhds (x := ((2 : ℝ)⁻¹) ^ k)).add
      (tendsto_tupleProb_alternatingGroup_le hk)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hcongr : tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
          tupleGroup f = alternatingGroup (Fin n)) =
        tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
          tupleGroup f ≤ alternatingGroup (Fin n) ∧
            alternatingGroup (Fin n) ≤ tupleGroup f) :=
      tupleProb_congr fun _ ↦ le_antisymm_iff
    rw [hcongr, ← tupleProb_le_alternatingGroup (k := k) hn]
    exact tupleProb_and_ge k _ _
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [← tupleProb_le_alternatingGroup (k := k) hn]
    exact tupleProb_mono fun _ h ↦ h.le

/-- **Dixon's theorem for `k`-tuples (symmetric case)**: for `k ≥ 2`, the probability that a
random `k`-tuple in `Equiv.Perm (Fin n)` generates the full symmetric group `⊤` converges to
`1 - 2 ^ (-k)` as `n → ∞`. -/
theorem tendsto_tupleProb_eq_top {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦ tupleGroup f = ⊤))
      Filter.atTop (nhds (1 - ((2 : ℝ)⁻¹) ^ k)) := by
  have hlo : Filter.Tendsto
      (fun n : ℕ ↦ (1 - ((2 : ℝ)⁻¹) ^ k) + tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f) - 1)
      Filter.atTop (nhds (1 - ((2 : ℝ)⁻¹) ^ k)) := by
    have h := ((tendsto_const_nhds (x := 1 - ((2 : ℝ)⁻¹) ^ k)).add
      (tendsto_tupleProb_alternatingGroup_le hk)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hcongr : tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦ tupleGroup f = ⊤) =
        tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
          ¬ tupleGroup f ≤ alternatingGroup (Fin n) ∧
            alternatingGroup (Fin n) ≤ tupleGroup f) := by
      refine tupleProb_congr fun f ↦ ⟨fun htop ↦ ?_, fun ⟨hnle, hle⟩ ↦ ?_⟩
      · have hle : alternatingGroup (Fin n) ≤ tupleGroup f := htop ▸ le_top
        exact ⟨(eq_top_iff_not_le_alternatingGroup_of_le hle).mp htop, hle⟩
      · exact (eq_top_iff_not_le_alternatingGroup_of_le hle).mpr hnle
    rw [hcongr, ← tupleProb_not_le_alternatingGroup (k := k) hn]
    exact tupleProb_and_ge k _ _
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    rw [← tupleProb_not_le_alternatingGroup (k := k) hn]
    exact tupleProb_mono fun f htop ↦
      (eq_top_iff_not_le_alternatingGroup_of_le (htop ▸ le_top)).mp htop

/-- **Netto's conjecture (Dixon's theorem, combined form)**: for `k ≥ 2`, the probability that a
random `k`-tuple in `Equiv.Perm (Fin n)` generates either `alternatingGroup (Fin n)` or `⊤`
converges to `1` as `n → ∞`. -/
theorem tendsto_tupleProb_eq_alternatingGroup_or_eq_top {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        tupleGroup f = alternatingGroup (Fin n) ∨ tupleGroup f = ⊤))
      Filter.atTop (nhds 1) := by
  have hcongr : ∀ n : ℕ,
      tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        tupleGroup f = alternatingGroup (Fin n) ∨ tupleGroup f = ⊤) =
      tupleProb k (fun f : Fin k → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f) := by
    intro n
    refine tupleProb_congr fun f ↦
      ⟨fun h ↦ ?_, eq_alternatingGroup_or_eq_top_of_alternatingGroup_le⟩
    rcases h with hA | hT
    · exact hA.ge
    · exact hT ▸ le_top
  simp_rw [hcongr]
  exact tendsto_tupleProb_alternatingGroup_le hk

/-- Specialization of `tendsto_tupleProb_eq_alternatingGroup` to pairs (`k = 2`), giving
asymptotic probability `1 / 4`. -/
theorem tendsto_tupleProb_two_eq_alternatingGroup :
    Filter.Tendsto
      (fun n : ℕ ↦ tupleProb 2 (fun f : Fin 2 → Equiv.Perm (Fin n) ↦
        tupleGroup f = alternatingGroup (Fin n)))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num]
  exact tendsto_tupleProb_eq_alternatingGroup le_rfl

/-- Specialization of `tendsto_tupleProb_eq_top` to pairs (`k = 2`), giving asymptotic probability
`3 / 4`. -/
theorem tendsto_tupleProb_two_eq_top :
    Filter.Tendsto
      (fun n : ℕ ↦ tupleProb 2 (fun f : Fin 2 → Equiv.Perm (Fin n) ↦ tupleGroup f = ⊤))
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
  rw [show (3 / 4 : ℝ) = 1 - ((2 : ℝ)⁻¹) ^ 2 by norm_num]
  exact tendsto_tupleProb_eq_top le_rfl

/-- Under `FreeGroup.lift`, the uniform proportion of homomorphisms
`φ : FreeGroup (Fin k) →* Equiv.Perm α` whose image satisfies `P` equals `tupleProb k` of the
predicate `P ∘ tupleGroup`. -/
theorem card_freeGroupHom_div_eq_tupleProb {α : Type*} (k : ℕ)
    (P : Subgroup (Equiv.Perm α) → Prop) :
    (Nat.card { φ : FreeGroup (Fin k) →* Equiv.Perm α // P φ.range } : ℝ) /
      (Nat.card (FreeGroup (Fin k) →* Equiv.Perm α) : ℝ) =
      tupleProb k (fun f : Fin k → Equiv.Perm α ↦ P (tupleGroup f)) := by
  let eSub : { f : Fin k → Equiv.Perm α // P (tupleGroup f) } ≃
      { φ : FreeGroup (Fin k) →* Equiv.Perm α // P φ.range } :=
    { toFun := fun f ↦ ⟨FreeGroup.lift f.1, by
        rw [← tupleGroup_eq_range_freeGroupLift f.1]
        exact f.2⟩
      invFun := fun φ ↦ ⟨FreeGroup.lift.symm φ.1, by
        rw [tupleGroup_eq_range_freeGroupLift, FreeGroup.lift.apply_symm_apply]
        exact φ.2⟩
      left_inv := fun f ↦ Subtype.ext (FreeGroup.lift.left_inv f.1)
      right_inv := fun φ ↦ Subtype.ext (FreeGroup.lift.right_inv φ.1) }
  rw [tupleProb_def, Nat.card_congr eSub.symm, Nat.card_congr FreeGroup.lift.symm]

/-- **Dixon's theorem for random homomorphisms (alternating case)**: for `k ≥ 2`, the proportion
of homomorphisms `FreeGroup (Fin k) →* Equiv.Perm (Fin n)` with image `alternatingGroup (Fin n)`
converges to `2 ^ (-k)` as `n → ∞`. -/
theorem tendsto_homProb_range_eq_alternatingGroup {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { φ : FreeGroup (Fin k) →* Equiv.Perm (Fin n) //
            φ.range = alternatingGroup (Fin n) } : ℝ) /
          (Nat.card (FreeGroup (Fin k) →* Equiv.Perm (Fin n)) : ℝ))
      Filter.atTop (nhds (((2 : ℝ)⁻¹) ^ k)) := by
  refine (tendsto_tupleProb_eq_alternatingGroup hk).congr fun n ↦ ?_
  exact (card_freeGroupHom_div_eq_tupleProb k (fun H ↦ H = alternatingGroup (Fin n))).symm

/-- **Dixon's theorem for random homomorphisms (symmetric case)**: for `k ≥ 2`, the proportion of
surjective homomorphisms `FreeGroup (Fin k) →* Equiv.Perm (Fin n)` converges to `1 - 2 ^ (-k)` as
`n → ∞`. -/
theorem tendsto_homProb_range_eq_top {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { φ : FreeGroup (Fin k) →* Equiv.Perm (Fin n) // φ.range = ⊤ } : ℝ) /
          (Nat.card (FreeGroup (Fin k) →* Equiv.Perm (Fin n)) : ℝ))
      Filter.atTop (nhds (1 - ((2 : ℝ)⁻¹) ^ k)) := by
  refine (tendsto_tupleProb_eq_top hk).congr fun n ↦ ?_
  exact (card_freeGroupHom_div_eq_tupleProb k (fun H ↦ H = ⊤)).symm

/-- **Dixon's theorem for pairs (alternating case)**: the proportion of homomorphisms
`FreeGroup (Fin 2) →* Equiv.Perm (Fin n)` with image `alternatingGroup (Fin n)` converges to
`1 / 4` as `n → ∞`. -/
theorem dixon_theorem_two_alternating :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin n) //
            φ.range = alternatingGroup (Fin n) } : ℝ) /
          (Nat.card (FreeGroup (Fin 2) →* Equiv.Perm (Fin n)) : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num]
  exact tendsto_homProb_range_eq_alternatingGroup le_rfl

/-- **Dixon's theorem for pairs (symmetric case)**: the proportion of surjective homomorphisms
`FreeGroup (Fin 2) →* Equiv.Perm (Fin n)` converges to `3 / 4` as `n → ∞`. -/
theorem dixon_theorem_two_symmetric :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin n) // φ.range = ⊤ } : ℝ) /
          (Nat.card (FreeGroup (Fin 2) →* Equiv.Perm (Fin n)) : ℝ))
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
  rw [show (3 / 4 : ℝ) = 1 - ((2 : ℝ)⁻¹) ^ 2 by norm_num]
  exact tendsto_homProb_range_eq_top le_rfl

end DixonsTheorem

section SharpnessWitness

/-- Rank sharpness (`k = 1`): for every `n ≥ 4`, a single permutation generates a cyclic (hence
commutative) subgroup while `alternatingGroup (Fin n)` is non-commutative, so the probability that
a `1`-tuple generates a subgroup containing `alternatingGroup (Fin n)` is `0`. -/
theorem tupleProb_one_alternatingGroup_le_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    tupleProb 1 (fun f : Fin 1 → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f) = 0 := by
  have hnot : ∀ f : Fin 1 → Equiv.Perm (Fin n), ¬ alternatingGroup (Fin n) ≤ tupleGroup f := by
    intro f hle
    have hr : Set.range f = {f 0} := by
      ext σ
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.eq_zero i ▸ hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    have hz : tupleGroup f = Subgroup.zpowers (f 0) := by
      rw [tupleGroup_def, hr, Subgroup.zpowers_eq_closure]
    have hcomm : IsMulCommutative (alternatingGroup (Fin n)) :=
      ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hz ▸ hle ha)
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hz ▸ hle hb)
        apply Subtype.ext
        change a * b = b * a
        rw [← hi, ← hj, zpow_mul_comm]⟩⟩
    have hcard : Nat.card (Fin n) ≤ 3 :=
      alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
    rw [Nat.card_fin] at hcard
    omega
  have hcongr : tupleProb 1 (fun f : Fin 1 → Equiv.Perm (Fin n) ↦
        alternatingGroup (Fin n) ≤ tupleGroup f) =
      tupleProb 1 (fun _ : Fin 1 → Equiv.Perm (Fin n) ↦ False) :=
    tupleProb_congr fun f ↦ iff_false_intro (hnot f)
  have hempty : IsEmpty { _f : Fin 1 → Equiv.Perm (Fin n) // False } := ⟨fun ⟨_, h⟩ ↦ h⟩
  rw [hcongr, tupleProb_def, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

end SharpnessWitness

end PaperLib.Equiv.Perm
