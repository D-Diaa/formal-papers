module

public import PaperLib.Probability.Exchangeability.ChineseRestaurant
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ewens--Pitman Sampling Formula and EPPF Identities

This module develops explicit product, Pochhammer, Ewens (`α = 0`), boundary, permutation, and
strict-positivity identities for the canonical Pitman--Yor exchangeable partition probability
function `PaperLib.ProbabilityTheory.pitmanYorEPPF`
(`PaperLib.Probability.Exchangeability.ChineseRestaurant`), together with the
block-frequency Ewens--Pitman sampling formula `ProbabilityTheory.ewensPitmanSamplingFormula`,
its exact bridge to `PaperLib.Nat.Partition.setPartitionCount` and
`PaperLib.ProbabilityTheory.pitmanYorEPPF`, and total-probability normalization across the full
nonnegative Pitman--Yor parameter domain `0 ≤ α < 1`, `θ > -α`.

## Main Definitions

* `ProbabilityTheory.ewensPitmanSamplingFormula`: the two-parameter Ewens--Pitman sampling
  formula on block-size multiplicity counts `x : Fin n → ℕ`.

## Main Theorems

* `ProbabilityTheory.pitmanYorEPPF_ofFn_eq_prod`, `ProbabilityTheory.pitmanYorEPPF_one_block`,
  `ProbabilityTheory.pitmanYorEPPF_replicate_one`, `ProbabilityTheory.pitmanYorEPPF_ofFn_perm`,
  `ProbabilityTheory.pitmanYorEPPF_alpha_zero`, `ProbabilityTheory.pitmanYorEPPF_eq_pochhammer`,
  `ProbabilityTheory.pitmanYorEPPF_pos_of_nonneg`.
* `ProbabilityTheory.ewensPitmanSamplingFormula_eq_pochhammer`,
  `ProbabilityTheory.ewensPitmanSamplingFormula_pos`,
  `ProbabilityTheory.ewensPitmanSamplingFormula_eq_setPartitionCount_mul_pitmanYorEPPF`,
  `ProbabilityTheory.sum_ewensPitmanSamplingFormula_eq_one_of_nonneg`.

## References

* J. Pitman, *Exchangeable and partially exchangeable random partitions*, Probab. Theory Relat.
  Fields **102** (1995), 145--158.
* J. Pitman and M. Yor, *The two-parameter Poisson--Dirichlet distribution derived from a stable
  subordinator*, Ann. Probab. **25** (1997), 855--900.
-/

open scoped BigOperators
open Finset PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-! ### Rising-factorial product helpers -/

section PochhammerHelpers

private lemma ascPochhammer_eval_eq_prod_range (R : Type*) [CommSemiring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ i ∈ Finset.range n, (x + (i : R)) := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma prod_Ico_one_add_mul_eq (α θ : ℝ) (hα : α ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Ico 1 k, (θ + (i : ℝ) * α)) =
      (ascPochhammer ℝ (k - 1)).eval (θ / α + 1) * α ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [ascPochhammer_zero]
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih (by omega), ascPochhammer_succ_eval, pow_succ]
    have hterm : θ + ((m + 1 : ℕ) : ℝ) * α = (θ / α + 1 + (m : ℝ)) * α := by
      push_cast; field_simp [hα]; ring
    rw [hterm]; ring

private lemma prod_Ico_one_sub_eq_range (α : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (∏ m ∈ Finset.Ico 1 s, ((m : ℝ) - α)) =
      ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_range_succ, ih (by omega)]
    congr 1; push_cast; ring

private lemma prod_Ico_one_sub_eq_ascPochhammer (α : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (∏ m ∈ Finset.Ico 1 c, ((m : ℝ) - α)) = (ascPochhammer ℝ (c - 1)).eval (1 - α) := by
  rw [prod_Ico_one_sub_eq_range α hc, ascPochhammer_eval_eq_prod_range]

private lemma prod_pos_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end PochhammerHelpers

/-! ### Explicit product, Pochhammer, Ewens, and positivity identities for `pitmanYorEPPF` -/

public section

/-- **Ordered block-size product formula for `ProbabilityTheory.pitmanYorEPPF`.** Whenever
`c : Fin k → ℕ` satisfies `∀ r, 1 ≤ c r`,
`pitmanYorEPPF α θ ((Finset.univ : Finset (Fin k)).val.map c) =
  ((∏ i ∈ Ico 1 k, (θ + i * α)) / (∏ j ∈ Ico 1 (∑ r, c r), (θ + j))) *
    ∏ r : Fin k, ∏ m ∈ Ico 1 (c r), (m - α)`. -/
theorem pitmanYorEPPF_ofFn_eq_prod (α θ : ℝ) {k : ℕ} {c : Fin k → ℕ} (hc : ∀ r, 1 ≤ c r) :
    pitmanYorEPPF α θ ((Finset.univ : Finset (Fin k)).val.map c) =
      ((∏ i ∈ Finset.Ico 1 k, (θ + (i : ℝ) * α)) /
          (∏ j ∈ Finset.Ico 1 (∑ r : Fin k, c r), (θ + (j : ℝ)))) *
        ∏ r : Fin k, ∏ m ∈ Finset.Ico 1 (c r), ((m : ℝ) - α) := by
  rw [pitmanYorEPPF_def, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    Multiset.map_map]
  have hsum : ((Finset.univ : Finset (Fin k)).val.map c).sum = ∑ r : Fin k, c r := by
    rw [Finset.sum_eq_multiset_sum]
  have hprod :
      ((Finset.univ : Finset (Fin k)).val.map
        ((fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))) ∘ c)).prod =
      ∏ r : Fin k, ∏ m ∈ Finset.Ico 1 (c r), ((m : ℝ) - α) := by
    rw [← Finset.prod_eq_multiset_prod]
    exact Finset.prod_congr rfl fun r _ ↦ (prod_Ico_one_sub_eq_range α (hc r)).symm
  rw [hsum, hprod, div_mul_eq_mul_div, mul_div_right_comm]

/-- For a single positive block `{n}` (`1 ≤ n`), `pitmanYorEPPF α θ {n}` simplifies to
`(∏ m ∈ Finset.Ico 1 n, (m - α)) / ∏ j ∈ Finset.Ico 1 n, (θ + j)`. -/
theorem pitmanYorEPPF_one_block (α θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pitmanYorEPPF α θ {n} =
      (∏ m ∈ Finset.Ico 1 n, ((m : ℝ) - α)) / (∏ j ∈ Finset.Ico 1 n, (θ + (j : ℝ))) := by
  have hof : (Finset.univ : Finset (Fin 1)).val.map (fun _ : Fin 1 ↦ n) = ({n} : Multiset ℕ) := by
    simp
  rw [← hof, pitmanYorEPPF_ofFn_eq_prod α θ (fun _ ↦ hn)]
  simp [inv_mul_eq_div]

/-- For `k` singleton blocks (`Multiset.replicate k 1`),
`pitmanYorEPPF α θ (Multiset.replicate k 1) =
  (∏ i ∈ Finset.Ico 1 k, (θ + i * α)) / ∏ j ∈ Finset.Ico 1 k, (θ + j)`. -/
theorem pitmanYorEPPF_replicate_one (α θ : ℝ) (k : ℕ) :
    pitmanYorEPPF α θ (Multiset.replicate k 1) =
      (∏ i ∈ Finset.Ico 1 k, (θ + (i : ℝ) * α)) / (∏ j ∈ Finset.Ico 1 k, (θ + (j : ℝ))) := by
  have hof : (Finset.univ : Finset (Fin k)).val.map (fun _ : Fin k ↦ (1 : ℕ)) =
      Multiset.replicate k 1 := by
    simp [Multiset.map_const']
  rw [← hof, pitmanYorEPPF_ofFn_eq_prod α θ (fun _ ↦ le_rfl)]
  simp

/-- **Permutation invariance of `pitmanYorEPPF`.** Re-indexing the block sizes `c : Fin k → ℕ`
along any equivalence `e : Fin k ≃ Fin k` preserves `pitmanYorEPPF α θ (Finset.univ.val.map c)`. -/
theorem pitmanYorEPPF_ofFn_perm (α θ : ℝ) {k : ℕ} (c : Fin k → ℕ) (e : Fin k ≃ Fin k) :
    pitmanYorEPPF α θ ((Finset.univ : Finset (Fin k)).val.map (c ∘ e)) =
      pitmanYorEPPF α θ ((Finset.univ : Finset (Fin k)).val.map c) := by
  have hm : (Finset.univ : Finset (Fin k)).val.map (c ∘ e) =
      (Finset.univ : Finset (Fin k)).val.map c := by
    rw [← Multiset.map_map]
    have heq : (Finset.univ : Finset (Fin k)).val.map e = (Finset.univ : Finset (Fin k)).val := by
      exact congrArg Finset.val (Finset.map_univ_equiv e)
    rw [heq]
  rw [hm]

/-- **Ewens sampling formula (`α = 0`).** At `α = 0` with `θ ≠ 0`, `1 ≤ parts.sum`, and
`1 ≤ parts.card`,
`pitmanYorEPPF 0 θ parts =
  (θ ^ parts.card / (∏ j ∈ Finset.range parts.sum, (θ + j))) *
    (parts.map fun s ↦ ((s - 1).factorial : ℝ)).prod`. -/
theorem pitmanYorEPPF_alpha_zero {θ : ℝ} (hθ : θ ≠ 0) {parts : Multiset ℕ}
    (hsum : 1 ≤ parts.sum) (hcard : 1 ≤ parts.card) :
    pitmanYorEPPF 0 θ parts =
      (θ ^ parts.card / (∏ j ∈ Finset.range parts.sum, (θ + (j : ℝ)))) *
        (parts.map fun s ↦ (((s - 1).factorial : ℕ) : ℝ)).prod := by
  rw [pitmanYorEPPF_def]
  have hnum : (∏ i ∈ Finset.Ico 1 parts.card, (θ + (i : ℝ) * 0)) = θ ^ (parts.card - 1) := by
    simp [Finset.prod_const, Nat.card_Ico]
  have hden : (∏ j ∈ Finset.range parts.sum, (θ + (j : ℝ))) =
      θ * ∏ j ∈ Finset.Ico 1 parts.sum, (θ + (j : ℝ)) := by
    obtain ⟨m, hm⟩ : ∃ m, parts.sum = m + 1 := ⟨parts.sum - 1, (Nat.sub_add_cancel hsum).symm⟩
    rw [hm, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    simp
  have hmap : (parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - (0 : ℝ) + (r : ℝ))) =
      parts.map fun s ↦ (((s - 1).factorial : ℕ) : ℝ) := by
    refine Multiset.map_congr rfl fun s _ ↦ ?_
    simp only [sub_zero]
    induction (s - 1) with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have hk_pow : θ ^ parts.card = θ * θ ^ (parts.card - 1) := by
    conv_lhs => rw [show parts.card = (parts.card - 1) + 1 from (Nat.sub_add_cancel hcard).symm,
      pow_succ']
  rw [hnum, hmap, hk_pow, hden]
  by_cases hP : (∏ j ∈ Finset.Ico 1 parts.sum, (θ + (j : ℝ))) = 0
  · simp [hP]
  · field_simp [hθ, hP]

/-- **Rising-factorial (Pochhammer) representation of `pitmanYorEPPF`.** For `α ≠ 0`, `θ ≠ 0`,
`1 ≤ parts.sum`, and `1 ≤ parts.card`,
`pitmanYorEPPF α θ parts = (((ascPochhammer ℝ parts.card).eval (θ / α) * α ^ parts.card) /
  (ascPochhammer ℝ parts.sum).eval θ) *
  (parts.map fun s ↦ (ascPochhammer ℝ (s - 1)).eval (1 - α)).prod`. -/
theorem pitmanYorEPPF_eq_pochhammer {α θ : ℝ} (hα : α ≠ 0) (hθ : θ ≠ 0) {parts : Multiset ℕ}
    (hsum : 1 ≤ parts.sum) (hcard : 1 ≤ parts.card) :
    pitmanYorEPPF α θ parts =
      (((ascPochhammer ℝ parts.card).eval (θ / α) * α ^ parts.card) /
          (ascPochhammer ℝ parts.sum).eval θ) *
        (parts.map fun s ↦ (ascPochhammer ℝ (s - 1)).eval (1 - α)).prod := by
  rw [pitmanYorEPPF_def, prod_Ico_one_add_mul_eq α θ hα hcard,
    ascPochhammer_eval_eq_prod_range ℝ parts.sum θ]
  have hmap : (parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))) =
      parts.map fun s ↦ (ascPochhammer ℝ (s - 1)).eval (1 - α) :=
    Multiset.map_congr rfl fun s _ ↦ (ascPochhammer_eval_eq_prod_range ℝ (s - 1) (1 - α)).symm
  obtain ⟨m, hm⟩ : ∃ m, parts.sum = m + 1 := ⟨parts.sum - 1, (Nat.sub_add_cancel hsum).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, parts.card = k + 1 := ⟨parts.card - 1, (Nat.sub_add_cancel hcard).symm⟩
  have hpoch_k : (ascPochhammer ℝ (k + 1)).eval (θ / α) =
      (θ / α) * (ascPochhammer ℝ k).eval (θ / α + 1) := by
    rw [ascPochhammer_succ_left]
    simp [add_comm]
  have hprod_m : (∏ j ∈ Finset.range (m + 1), (θ + (j : ℝ))) =
      θ * ∏ j ∈ Finset.Ico 1 (m + 1), (θ + (j : ℝ)) := by
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (Nat.zero_lt_succ m)]
    simp
  rw [hmap, hm, hk, Nat.add_sub_cancel, hpoch_k, hprod_m, pow_succ']
  by_cases hP : (∏ j ∈ Finset.Ico 1 (m + 1), (θ + (j : ℝ))) = 0
  · simp [hP]
  · field_simp [hα, hθ, hP]

/-- **Strict positivity of `pitmanYorEPPF` on the nonnegative Pitman--Yor parameter domain.** For
`0 ≤ α < 1` and `θ > -α`, `0 < pitmanYorEPPF α θ parts` for every `parts : Multiset ℕ`. -/
theorem pitmanYorEPPF_pos_of_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (parts : Multiset ℕ) :
    0 < pitmanYorEPPF α θ parts := by
  have h3 : 0 < (parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod := by
    induction parts using Multiset.induction_on with
    | empty => simp
    | @cons a l ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine mul_pos (prod_pos_of_pos _ fun r _ ↦ ?_) ih
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
  have h1 : 0 < ∏ i ∈ Finset.Ico 1 parts.card, (θ + (i : ℝ) * α) := by
    refine prod_pos_of_pos _ fun i hi ↦ ?_
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    nlinarith
  have h2 : 0 < ∏ j ∈ Finset.Ico 1 parts.sum, (θ + (j : ℝ)) := by
    refine prod_pos_of_pos _ fun j hj ↦ ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    linarith
  rw [pitmanYorEPPF_def]
  positivity

/-! ### Ewens--Pitman sampling formula on frequency counts -/

/-- **Ewens--Pitman sampling formula on block-size frequency counts.** For sample size `n`,
discount `α`, strength `θ`, and frequency vector `x : Fin n → ℕ` (where `x i` is the number of
blocks of size `i + 1`, with `s = ∑ i, x i`), `ewensPitmanSamplingFormula α θ n x` equals
`n! * ((∏_{r=1}^{s-1} (θ + r α)) / (∏_{j=1}^{n-1} (θ + j))) *
  ∏_{i=0}^{n-1} (1 / x_i!) * ((∏_{m=1}^i (m - α)) / (i + 1)!) ^ {x_i}`
when `1 ≤ ∑ i, x i`, `1` if `n = 0`, and `0` if `n ≥ 1` and `∑ i, x i = 0`. -/
noncomputable def ewensPitmanSamplingFormula (α θ : ℝ) (n : ℕ) (x : Fin n → ℕ) : ℝ :=
  if ∑ i : Fin n, x i = 0 then (if n = 0 then 1 else 0)
  else
    (n.factorial : ℝ) *
      ((∏ r ∈ Finset.Ico 1 (∑ i : Fin n, x i), (θ + (r : ℝ) * α)) /
        (∏ j ∈ Finset.Ico 1 n, (θ + (j : ℝ)))) *
      ∏ i : Fin n,
        (1 / ((x i).factorial : ℝ)) *
          (((∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) /
              (((i : ℕ) + 1).factorial : ℝ)) ^ (x i))

theorem ewensPitmanSamplingFormula_def (α θ : ℝ) (n : ℕ) (x : Fin n → ℕ) :
    ewensPitmanSamplingFormula α θ n x =
      if ∑ i : Fin n, x i = 0 then (if n = 0 then 1 else 0)
      else
        (n.factorial : ℝ) *
          ((∏ r ∈ Finset.Ico 1 (∑ i : Fin n, x i), (θ + (r : ℝ) * α)) /
            (∏ j ∈ Finset.Ico 1 n, (θ + (j : ℝ)))) *
          ∏ i : Fin n,
            (1 / ((x i).factorial : ℝ)) *
              (((∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) /
                  (((i : ℕ) + 1).factorial : ℝ)) ^ (x i)) := (rfl)

/-- **Pochhammer form of the Ewens--Pitman sampling formula (`α ≠ 0`, `θ ≠ 0`).** For `α ≠ 0`,
`θ ≠ 0`, `1 ≤ n`, and `1 ≤ ∑ i, x i`,
`ewensPitmanSamplingFormula α θ n x = n! * ((ascPochhammer ℝ (∑ i, x i)).eval (θ / α) /
  (ascPochhammer ℝ n).eval θ) *
  ∏ i : Fin n, (1 / x_i!) * (α * (ascPochhammer ℝ i).eval (1 - α) / (i + 1)!) ^ x_i`. -/
theorem ewensPitmanSamplingFormula_eq_pochhammer {α θ : ℝ} (hα : α ≠ 0) (hθ : θ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℕ} (hx : 1 ≤ ∑ i : Fin n, x i) :
    ewensPitmanSamplingFormula α θ n x =
      (n.factorial : ℝ) *
        ((ascPochhammer ℝ (∑ i : Fin n, x i)).eval (θ / α) / (ascPochhammer ℝ n).eval θ) *
        ∏ i : Fin n,
          (1 / ((x i).factorial : ℝ)) *
            ((α * (ascPochhammer ℝ (i : ℕ)).eval (1 - α) /
                (((i : ℕ) + 1).factorial : ℝ)) ^ (x i)) := by
  have hx0 : ∑ i : Fin n, x i ≠ 0 := by omega
  rw [ewensPitmanSamplingFormula_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
    ascPochhammer_eval_eq_prod_range ℝ n θ, prod_Ico_one_add_mul_eq α θ hα hx]
  have hblk (i : Fin n) :
      ((α * (ascPochhammer ℝ (i : ℕ)).eval (1 - α) / (((i : ℕ) + 1).factorial : ℝ)) ^ (x i)) =
        α ^ (x i) *
          (((∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) /
              (((i : ℕ) + 1).factorial : ℝ)) ^ (x i)) := by
    rw [prod_Ico_one_sub_eq_ascPochhammer α (by omega : 1 ≤ (i : ℕ) + 1), Nat.add_sub_cancel,
      mul_div_assoc, mul_pow]
  simp_rw [hblk, Finset.prod_mul_distrib]
  have hα_prod : (∏ i : Fin n, α ^ (x i)) = α ^ (∑ i : Fin n, x i) :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ x i) α
  rw [hα_prod]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨s, hs⟩ : ∃ s, ∑ i : Fin (m + 1), x i = s + 1 :=
    ⟨(∑ i, x i) - 1, (Nat.sub_add_cancel hx).symm⟩
  rw [hs, Nat.add_sub_cancel, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (Nat.zero_lt_succ m), pow_succ']
  simp only [Nat.cast_zero, add_zero]
  field_simp [hα, hθ]

/-- **Positivity of `ewensPitmanSamplingFormula`.** For `0 ≤ α < 1`, `θ > -α`, and `1 ≤ ∑ i, x i`,
`0 < ewensPitmanSamplingFormula α θ n x`. -/
theorem ewensPitmanSamplingFormula_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) {x : Fin n → ℕ} (hx : 1 ≤ ∑ i : Fin n, x i) :
    0 < ewensPitmanSamplingFormula α θ n x := by
  have hx0 : ∑ i : Fin n, x i ≠ 0 := by omega
  rw [ewensPitmanSamplingFormula_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
  have h1 : 0 < ∏ r ∈ Finset.Ico 1 (∑ i : Fin n, x i), (θ + (r : ℝ) * α) := by
    refine prod_pos_of_pos _ fun r hr ↦ ?_
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hr).1
    nlinarith
  have h2 : 0 < ∏ j ∈ Finset.Ico 1 n, (θ + (j : ℝ)) := by
    refine prod_pos_of_pos _ fun j hj ↦ ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    linarith
  have h3 : ∀ i : Fin n, 0 < ∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α) := by
    intro i
    refine prod_pos_of_pos _ fun m hm ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    linarith
  have h4 : 0 < ∏ i : Fin n, (1 / ((x i).factorial : ℝ)) *
      (((∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) /
          (((i : ℕ) + 1).factorial : ℝ)) ^ (x i)) := by
    refine prod_pos_of_pos _ fun i _ ↦ ?_
    have hi := h3 i
    positivity
  positivity

/-- **Nonnegativity of `ewensPitmanSamplingFormula`.** For `0 ≤ α < 1` and `θ > -α`,
`0 ≤ ewensPitmanSamplingFormula α θ n x`. -/
theorem ewensPitmanSamplingFormula_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (x : Fin n → ℕ) :
    0 ≤ ewensPitmanSamplingFormula α θ n x := by
  by_cases hx0 : ∑ i : Fin n, x i = 0
  · rw [ewensPitmanSamplingFormula_def, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · have hx1 : 1 ≤ ∑ i : Fin n, x i := Nat.one_le_iff_ne_zero.mpr hx0
    exact (ewensPitmanSamplingFormula_pos hα0 hα1 hθ n hx1).le

/-- **Bridge between `ewensPitmanSamplingFormula` and canonical `pitmanYorEPPF`.** For every
integer partition `p : Nat.Partition n`, evaluating `ewensPitmanSamplingFormula α θ n` on its
block-size count vector `fun i : Fin n ↦ p.parts.count (i + 1)` equals
`(PaperLib.Nat.Partition.setPartitionCount p : ℝ) * pitmanYorEPPF α θ p.parts`. -/
theorem ewensPitmanSamplingFormula_eq_setPartitionCount_mul_pitmanYorEPPF (α θ : ℝ) {n : ℕ}
    (p : Nat.Partition n) :
    ewensPitmanSamplingFormula α θ n (fun i : Fin n ↦ p.parts.count ((i : ℕ) + 1)) =
      (PaperLib.Nat.Partition.setPartitionCount p : ℝ) * pitmanYorEPPF α θ p.parts := by
  by_cases hn0 : n = 0
  · subst hn0
    have hp0 : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun s hs ↦ by
      have hpos := p.parts_pos hs
      have hle : s ≤ p.parts.sum := Multiset.le_sum_of_mem hs
      rw [p.parts_sum] at hle; omega
    have hcnt : PaperLib.Nat.Partition.setPartitionCount p = 1 := by
      have hmul := PaperLib.Nat.Partition.setPartitionCount_mul_partMultiplicity p
      have hm1 : PaperLib.Nat.Partition.partMultiplicity p = 1 := by
        simp [PaperLib.Nat.Partition.partMultiplicity_def]
      simpa [hm1] using hmul
    simp [ewensPitmanSamplingFormula_def, pitmanYorEPPF_def, hcnt]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hmem_Icc : ∀ s ∈ p.parts, s ∈ Finset.Icc 1 n := fun s hs ↦
      Finset.mem_Icc.mpr ⟨p.parts_pos hs, p.le_of_mem_parts hs⟩
    have hsum_cnt : (∑ i : Fin n, p.parts.count ((i : ℕ) + 1)) = p.parts.card := by
      have hIcc : (∑ j ∈ Finset.Icc 1 n, p.parts.count j) =
          ∑ i : Fin n, p.parts.count ((i : ℕ) + 1) := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by
            have := Finset.mem_Icc.mp hj; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := (Finset.mem_Icc.mp hj₁).1
            have := (Finset.mem_Icc.mp hj₂).1
            have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (fun i _ ↦ ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, i.2⟩, Fin.ext (by simp)⟩)
          (fun j hj ↦ by
            have hj1 := (Finset.mem_Icc.mp hj).1
            simp only [Nat.sub_add_cancel hj1])
      rw [← hIcc]
      clear hIcc
      have hcount_Icc : ∀ l : Multiset ℕ, (∀ s ∈ l, s ∈ Finset.Icc 1 n) →
          ∑ j ∈ Finset.Icc 1 n, l.count j = l.card := by
        intro l
        induction l using Multiset.induction_on with
        | empty => intro _; simp
        | @cons a l ih =>
          intro hmem
          have ha : a ∈ Finset.Icc 1 n := hmem a (Multiset.mem_cons_self a l)
          have hl : ∀ s ∈ l, s ∈ Finset.Icc 1 n := fun s hs ↦ hmem s (Multiset.mem_cons_of_mem hs)
          rw [Multiset.card_cons, ← ih hl]
          have hsplit : ∑ j ∈ Finset.Icc 1 n, (a ::ₘ l).count j =
              ∑ j ∈ Finset.Icc 1 n, (l.count j + if j = a then 1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hja : j = a
              · subst hja; simp [Multiset.count_cons_self]
              · simp [hja]
          rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [ha, add_comm]
      exact hcount_Icc p.parts hmem_Icc
    have hcard_ne : p.parts.card ≠ 0 := by
      intro h0
      have h0' : p.parts = 0 := Multiset.card_eq_zero.mp h0
      have hs0 := p.parts_sum
      rw [h0', Multiset.sum_zero] at hs0
      omega
    have hprod_map :
        (p.parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod =
          ∏ i : Fin n, (∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) ^
            (p.parts.count ((i : ℕ) + 1)) := by
      have hrew : (p.parts.map fun s : ℕ ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))) =
          p.parts.map fun s : ℕ ↦ ∏ m ∈ Finset.Ico 1 s, ((m : ℝ) - α) :=
        Multiset.map_congr rfl fun s hs ↦ (prod_Ico_one_sub_eq_range α (p.parts_pos hs)).symm
      rw [hrew, Finset.prod_multiset_map_count]
      have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun s hs ↦
        hmem_Icc s (Multiset.mem_toFinset.mp hs)
      rw [Finset.prod_subset hsub (fun s _ hs ↦ by
        rw [Multiset.count_eq_zero.mpr (fun h ↦ hs (Multiset.mem_toFinset.mpr h)), pow_zero])]
      refine Finset.prod_bij (fun s hs ↦ ⟨s - 1, by
          have := Finset.mem_Icc.mp hs; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_Icc.mp hj₁).1
          have h2 := (Finset.mem_Icc.mp hj₂).1
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (fun i _ ↦ ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, i.2⟩, Fin.ext (by simp)⟩)
        (fun s hs ↦ by
          have hs1 := (Finset.mem_Icc.mp hs).1
          simp only [Nat.sub_add_cancel hs1])
    have hpm_prod :
        (PaperLib.Nat.Partition.partMultiplicity p : ℝ) =
          (∏ i : Fin n, ((p.parts.count ((i : ℕ) + 1)).factorial : ℝ)) *
            ∏ i : Fin n, (((i : ℕ) + 1).factorial : ℝ) ^ (p.parts.count ((i : ℕ) + 1)) := by
      rw [PaperLib.Nat.Partition.partMultiplicity_eq_prod_Icc]
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_bij (fun j hj ↦ ⟨j - 1, by
          have := Finset.mem_Icc.mp hj; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_Icc.mp hj₁).1
          have h2 := (Finset.mem_Icc.mp hj₂).1
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (fun i _ ↦ ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, i.2⟩, Fin.ext (by simp)⟩)
        (fun j hj ↦ by
          have hj1 := (Finset.mem_Icc.mp hj).1
          simp only [Nat.sub_add_cancel hj1]; ring)
    have hset_eq : (PaperLib.Nat.Partition.setPartitionCount p : ℝ) *
        (PaperLib.Nat.Partition.partMultiplicity p : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast PaperLib.Nat.Partition.setPartitionCount_mul_partMultiplicity p
    have hpm_ne : (PaperLib.Nat.Partition.partMultiplicity p : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (PaperLib.Nat.Partition.partMultiplicity_pos p).ne'
    have hset_div : (PaperLib.Nat.Partition.setPartitionCount p : ℝ) =
        (n.factorial : ℝ) / (PaperLib.Nat.Partition.partMultiplicity p : ℝ) :=
      eq_div_of_mul_eq hpm_ne hset_eq
    rw [ewensPitmanSamplingFormula_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd (hsum_cnt ▸ h) hcard_ne),
      hsum_cnt, pitmanYorEPPF_def, p.parts_sum, hprod_map, hset_div, hpm_prod]
    have hfac1 : (∏ i : Fin n, ((p.parts.count ((i : ℕ) + 1)).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (∏ i : Fin n, (((i : ℕ) + 1).factorial : ℝ) ^ (p.parts.count ((i : ℕ) + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hsplit_prod :
        (∏ i : Fin n, (1 / ((p.parts.count ((i : ℕ) + 1)).factorial : ℝ)) *
          (((∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) /
              (((i : ℕ) + 1).factorial : ℝ)) ^ (p.parts.count ((i : ℕ) + 1)))) =
          (∏ i : Fin n, (∏ m ∈ Finset.Ico 1 ((i : ℕ) + 1), ((m : ℝ) - α)) ^
            (p.parts.count ((i : ℕ) + 1))) /
          ((∏ i : Fin n, ((p.parts.count ((i : ℕ) + 1)).factorial : ℝ)) *
            ∏ i : Fin n, (((i : ℕ) + 1).factorial : ℝ) ^ (p.parts.count ((i : ℕ) + 1))) := by
      simp_rw [div_pow, one_div]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_div_distrib]
      field_simp [hfac1, hfac2]
    rw [hsplit_prod]
    ring

/-- **Full-domain normalization of `ewensPitmanSamplingFormula`.** For every `n : ℕ`, `0 ≤ α < 1`,
and `θ > -α`, summing `ewensPitmanSamplingFormula α θ n x` over all frequency vectors
`x : Fin n → ℕ` with `∑ i, (i + 1) * x i = n` equals `1`. -/
theorem sum_ewensPitmanSamplingFormula_eq_one_of_nonneg (n : ℕ) {α θ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic n).filter
        (fun x ↦ ∑ i : Fin n, ((i : ℕ) + 1) * x i = n),
      ewensPitmanSamplingFormula α θ n x = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfilt :
        ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Iic 0).filter
          (fun x ↦ ∑ i : Fin 0, ((i : ℕ) + 1) * x i = 0)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic, Finset.univ_eq_empty,
        Finset.sum_empty, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0, fun hx ↦ ⟨fun i ↦ i.elim0, by trivial⟩⟩
    rw [hfilt, Finset.sum_singleton]
    simp [ewensPitmanSamplingFormula_def]
  · have hparams : IsPitmanYorParams α θ := isPitmanYorParams_iff.mpr (Or.inl ⟨hα0, hα1, hθ⟩)
    have hcrp := sum_setPartitionCount_mul_pitmanYorEPPF_eq_one hparams hn
    rw [← hcrp]
    refine Finset.sum_bij
      (fun x hx ↦
        have hfreq : ∑ i : Fin n, ((i : ℕ) + 1) * x i = n := (Finset.mem_filter.mp hx).2
        { parts := ∑ i : Fin n, Multiset.replicate (x i) ((i : ℕ) + 1)
          parts_pos := fun {s} hs ↦ by
            rw [Multiset.mem_sum] at hs
            obtain ⟨i, _, hi⟩ := hs
            rw [Multiset.eq_of_mem_replicate hi]
            exact Nat.succ_pos _
          parts_sum := by
            rw [Multiset.sum_sum]
            simpa [Multiset.sum_replicate, smul_eq_mul, mul_comm] using hfreq })
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have hparts := congrArg Nat.Partition.parts heq
      dsimp only at hparts
      ext i
      have hcnt := congrArg (fun m : Multiset ℕ ↦ m.count ((i : ℕ) + 1)) hparts
      have hcount_sum (x : Fin n → ℕ) :
          (∑ j : Fin n, Multiset.replicate (x j) ((j : ℕ) + 1)).count ((i : ℕ) + 1) = x i := by
        rw [Multiset.count_sum']
        have hsingle : ∀ j : Fin n,
            (Multiset.replicate (x j) ((j : ℕ) + 1)).count ((i : ℕ) + 1) =
              if j = i then x i else 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [Multiset.count_replicate_self]
          · simp [hji, Fin.val_injective.ne hji, Multiset.count_replicate]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rwa [hcount_sum x₁, hcount_sum x₂] at hcnt
    · intro p _
      let x : Fin n → ℕ := fun i ↦ p.parts.count ((i : ℕ) + 1)
      have hmem_Icc : ∀ s ∈ p.parts, s ∈ Finset.Icc 1 n := fun s hs ↦
        Finset.mem_Icc.mpr ⟨p.parts_pos hs, p.le_of_mem_parts hs⟩
      have hsum_Icc : ∀ l : Multiset ℕ, (∀ s ∈ l, s ∈ Finset.Icc 1 n) →
          ∑ j ∈ Finset.Icc 1 n, j * l.count j = l.sum := by
        intro l
        induction l using Multiset.induction_on with
        | empty => intro _; simp
        | @cons a l ih =>
          intro hmem
          have ha := hmem a (Multiset.mem_cons_self a l)
          have hl : ∀ s ∈ l, s ∈ Finset.Icc 1 n := fun s hs ↦ hmem s (Multiset.mem_cons_of_mem hs)
          rw [Multiset.sum_cons, ← ih hl]
          have hsplit : ∑ j ∈ Finset.Icc 1 n, j * (a ::ₘ l).count j =
              ∑ j ∈ Finset.Icc 1 n, (j * l.count j + if j = a then a else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hja : j = a
              · subst hja; simp [Multiset.count_cons_self, mul_add]
              · simp [hja]
          rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [ha]; omega
      have hfreq : ∑ i : Fin n, ((i : ℕ) + 1) * x i = n := by
        have hIcc : ∑ j ∈ Finset.Icc 1 n, j * p.parts.count j =
            ∑ i : Fin n, ((i : ℕ) + 1) * x i := by
          refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by
              have := Finset.mem_Icc.mp hj; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have := (Finset.mem_Icc.mp hj₁).1
              have := (Finset.mem_Icc.mp hj₂).1
              have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (fun i _ ↦ ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, i.2⟩, Fin.ext (by simp)⟩)
            (fun j hj ↦ by
              have hj1 := (Finset.mem_Icc.mp hj).1
              dsimp only [x]; simp only [Nat.sub_add_cancel hj1])
        rw [← hIcc, hsum_Icc p.parts hmem_Icc, p.parts_sum]
      have hx_le : ∀ i : Fin n, x i ≤ n := fun i ↦ by
        have h1 : x i ≤ ((i : ℕ) + 1) * x i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h2 : ((i : ℕ) + 1) * x i ≤ ∑ j : Fin n, ((j : ℕ) + 1) * x j :=
          Finset.single_le_sum (f := fun j : Fin n ↦ ((j : ℕ) + 1) * x j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [hfreq] at h2
        exact h1.trans h2
      refine ⟨x, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hx_le i), hfreq⟩, ?_⟩
      apply Nat.Partition.ext
      dsimp only
      ext s
      rw [Multiset.count_sum']
      by_cases hs : s ∈ Finset.Icc 1 n
      · have hs1 := (Finset.mem_Icc.mp hs).1
        let i₀ : Fin n := ⟨s - 1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
        have hsingle : ∀ j : Fin n,
            (Multiset.replicate (x j) ((j : ℕ) + 1)).count s = if j = i₀ then x i₀ else 0 :=
          fun j ↦ by
          by_cases hji : j = i₀
          · subst hji
            have hs_eq : (i₀ : ℕ) + 1 = s := by simp [i₀, Nat.sub_add_cancel hs1]
            simp [hs_eq, Multiset.count_replicate_self]
          · have hne : (j : ℕ) + 1 ≠ s := fun h ↦ hji (Fin.ext (by dsimp [i₀]; omega))
            simp [hji, hne, Multiset.count_replicate]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hs_eq : (i₀ : ℕ) + 1 = s := by simp [i₀, Nat.sub_add_cancel hs1]
        simp [x, hs_eq]
      · have hs_not_mem : s ∉ p.parts := fun h ↦ hs (hmem_Icc s h)
        have hcount0 : p.parts.count s = 0 := Multiset.count_eq_zero.mpr hs_not_mem
        rw [hcount0]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj_mem : (j : ℕ) + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, j.2⟩
        have hne : (j : ℕ) + 1 ≠ s := fun h ↦ hs (h ▸ hj_mem)
        simp [Multiset.count_replicate, hne]
    · intro x _
      dsimp only
      rw [← ewensPitmanSamplingFormula_eq_setPartitionCount_mul_pitmanYorEPPF α θ]
      congr 1
      ext i
      rw [Multiset.count_sum']
      have hsingle : ∀ j : Fin n,
          (Multiset.replicate (x j) ((j : ℕ) + 1)).count ((i : ℕ) + 1) =
            if j = i then x i else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [Multiset.count_replicate_self]
        · simp [hji, Fin.val_injective.ne hji, Multiset.count_replicate]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end

end ProbabilityTheory
