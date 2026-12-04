module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.SupersequenceCount

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Fractional Deletion Packing and Window-Dense Deletion Codes

This module constructs explicit greedy fractional-deletion codes inside arbitrary candidate finsets
and establishes rate lower bounds for $q$-ary, binary, high-deletion, and window-dense
endpoint-anchored binary deletion codes:

1. **Greedy fractional deletion packing (`TauCeti.greedyDeletionList`,
   `TauCeti.greedyFracDeletionCode`, `TauCeti.isFracDeletionCode_greedyFracDeletionCode`,
   `TauCeti.card_le_card_greedyFracDeletionCode_mul`)**: greedily selects pairwise low-LCS codewords
   from a candidate finset `S : Finset (Fin m → α)` and proves covering-to-packing cardinality
   bounds.
2. **Rate bounds (`TauCeti.exists_qary_fracDeletionCode_rate`,
   `TauCeti.exists_binary_fracDeletionCode_rate`,
   `TauCeti.exists_highNoise_fracDeletionCode_rate`)**: proves $q$-ary rate $1 - \delta - \gamma$
   for $q \ge 2^{2 h(\delta) / \gamma}$, binary rate $1 - 2 h(\delta) - \log_2(\delta m + 1) / m$
   for $\delta \in (0, 1 / 2)$, and high-deletion rate $\epsilon \theta$ against $1 - \epsilon$
   deletions for $q \ge 64 / \epsilon^{2 / (1 - \theta)}$.
3. **Window-dense endpoint-anchored binary deletion codes (`TauCeti.IsWindowDenseWord`,
   `TauCeti.windowDenseFinset`, `TauCeti.card_windowDenseFinset_ge`,
   `TauCeti.exists_windowDense_fracDeletionCode`)**: bounds the number of binary words failing
   contiguous-window `true`-density via `TauCeti.binomLeTailProb_le_rpow_qaryEntropyBase` and
   constructs greedy dense binary deletion codes starting and ending with `true`.

## Main declarations

- `TauCeti.greedyDeletionList`, `TauCeti.greedyDeletionList_def`
- `TauCeti.greedyFracDeletionCode`, `TauCeti.greedyFracDeletionCode_def`,
  `TauCeti.greedyFracDeletionCode_subset`, `TauCeti.isFracDeletionCode_greedyFracDeletionCode`,
  `TauCeti.card_le_card_greedyFracDeletionCode_mul`
- `TauCeti.exists_qary_fracDeletionCode_rate`, `TauCeti.exists_binary_fracDeletionCode_rate`,
  `TauCeti.exists_highNoise_fracDeletionCode_rate`
- `TauCeti.IsWindowDenseWord`, `TauCeti.isWindowDenseWord_def`,
  `TauCeti.instDecidablePredIsWindowDenseWord`
- `TauCeti.windowDenseFinset`, `TauCeti.windowDenseFinset_def`,
  `TauCeti.mem_windowDenseFinset_iff`, `TauCeti.card_windowDenseFinset_ge`,
  `TauCeti.exists_windowDense_fracDeletionCode`
-/

@[expose] public section

open Finset Function Set
open scoped List

namespace TauCeti

/-! ### Greedy fractional deletion code construction and rate bounds -/

section GreedyFracDeletion

/-- Explicit greedy fractional-deletion packing over `candidates : List (Fin m → α)`
at forbidden LCS threshold `ℓ : ℕ`. -/
def greedyDeletionList {α : Type*} [DecidableEq α] {m : ℕ} (ℓ : ℕ)
    (candidates : List (Fin m → α)) : List (Fin m → α) :=
  candidates.foldl
    (fun acc u ↦
      if acc.all (fun v ↦ decide (computableWordLcsLen v u < ℓ)) then u :: acc else acc)
    []

/-- Definitional unfolding of `TauCeti.greedyDeletionList`. -/
theorem greedyDeletionList_def {α : Type*} [DecidableEq α] {m : ℕ} (ℓ : ℕ)
    (candidates : List (Fin m → α)) :
    greedyDeletionList ℓ candidates =
      candidates.foldl
        (fun acc u ↦
          if acc.all (fun v ↦ decide (computableWordLcsLen v u < ℓ)) then u :: acc else acc)
        [] := rfl

/-- Explicit greedy fractional-deletion code inside a candidate finset `S : Finset (Fin m → α)`. -/
noncomputable def greedyFracDeletionCode {α : Type*} [DecidableEq α] {m : ℕ} (ℓ : ℕ)
    (S : Finset (Fin m → α)) : Finset (Fin m → α) :=
  (greedyDeletionList ℓ S.toList).toFinset

/-- Definitional unfolding of `TauCeti.greedyFracDeletionCode`. -/
theorem greedyFracDeletionCode_def {α : Type*} [DecidableEq α] {m : ℕ} (ℓ : ℕ)
    (S : Finset (Fin m → α)) :
    greedyFracDeletionCode ℓ S = (greedyDeletionList ℓ S.toList).toFinset := rfl

private lemma mem_foldl_greedy_of_mem_acc {α : Type*} [DecidableEq α] {m : ℕ} (ℓ : ℕ)
    (cands acc : List (Fin m → α)) {x : Fin m → α} (hx : x ∈ acc) :
    x ∈ cands.foldl
      (fun a u ↦ if a.all (fun v ↦ decide (computableWordLcsLen v u < ℓ)) then u :: a else a)
      acc := by
  induction cands generalizing acc with
  | nil => exact hx
  | cons c cs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih (c :: acc) (List.mem_cons_of_mem c hx)
    · exact ih acc hx

private lemma greedyDeletionList_step_props {α : Type*} [DecidableEq α] {m : ℕ} (ℓ : ℕ)
    (hℓm : ℓ ≤ m) :
    ∀ (cands acc : List (Fin m → α)),
      acc.Nodup →
      (∀ v ∈ acc, ∀ w ∈ acc, v ≠ w → wordLcsLen v w < ℓ) →
      let out := cands.foldl
        (fun a u ↦ if a.all (fun v ↦ decide (computableWordLcsLen v u < ℓ)) then u :: a else a)
        acc
      out.Nodup ∧
        (∀ x ∈ out, x ∈ acc ∨ x ∈ cands) ∧
        (∀ v ∈ out, ∀ w ∈ out, v ≠ w → wordLcsLen v w < ℓ) ∧
        (∀ u ∈ cands, ∃ v ∈ out, ℓ ≤ wordLcsLen v u) := by
  intro cands
  induction cands with
  | nil =>
    intro acc hnodup hpair
    exact ⟨hnodup, fun x hx ↦ Or.inl hx, hpair, fun _ hu ↦ absurd hu List.not_mem_nil⟩
  | cons c cs ih =>
    intro acc hnodup hpair
    by_cases hall : (acc.all fun v ↦ decide (computableWordLcsLen v c < ℓ)) = true
    · have hall' : ∀ v ∈ acc, wordLcsLen v c < ℓ := by
        intro v hv
        rw [← computableWordLcsLen_eq_wordLcsLen]
        exact of_decide_eq_true (List.all_eq_true.mp hall v hv)
      have hc_not_mem : c ∉ acc := by
        intro hc
        have := hall' c hc
        rw [wordLcsLen_self] at this
        omega
      have hnodup' : (c :: acc).Nodup := List.nodup_cons.mpr ⟨hc_not_mem, hnodup⟩
      have hpair' : ∀ v ∈ c :: acc, ∀ w ∈ c :: acc, v ≠ w → wordLcsLen v w < ℓ := by
        intro v hv w hw hvw
        rcases List.mem_cons.mp hv with rfl | hv'
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hvw
          · rw [wordLcsLen_comm]; exact hall' w hw'
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact hall' v hv'
          · exact hpair v hv' w hw' hvw
      rcases ih (c :: acc) hnodup' hpair' with ⟨ho1, ho2, ho3, ho4⟩
      simp only [List.foldl_cons, hall, ↓reduceIte]
      refine ⟨ho1, ?_, ho3, ?_⟩
      · intro x hx
        rcases ho2 x hx with hca | hcs
        · rcases List.mem_cons.mp hca with rfl | ha
          · exact Or.inr List.mem_cons_self
          · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem c hcs)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hus
        · exact ⟨u, mem_foldl_greedy_of_mem_acc ℓ cs (u :: acc) List.mem_cons_self,
            by rw [wordLcsLen_self]; exact hℓm⟩
        · exact ho4 u hus
    · simp only [Bool.not_eq_true] at hall
      obtain ⟨v₀, hv₀_acc, hv₀_ge⟩ : ∃ v₀ ∈ acc, ℓ ≤ wordLcsLen v₀ c := by
        rw [List.all_eq_false] at hall
        rcases hall with ⟨v₀, hv₀, hdec⟩
        rw [Bool.not_eq_true, decide_eq_false_iff_not, not_lt,
          computableWordLcsLen_eq_wordLcsLen] at hdec
        exact ⟨v₀, hv₀, hdec⟩
      rcases ih acc hnodup hpair with ⟨ho1, ho2, ho3, ho4⟩
      simp only [List.foldl_cons, hall, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ho1, ?_, ho3, ?_⟩
      · intro x hx
        rcases ho2 x hx with ha | hcs
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem c hcs)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hus
        · exact ⟨v₀, mem_foldl_greedy_of_mem_acc ℓ cs acc hv₀_acc, hv₀_ge⟩
        · exact ho4 u hus

/-- `greedyFracDeletionCode ℓ S` is a subset of `S`. -/
theorem greedyFracDeletionCode_subset {α : Type*} [DecidableEq α] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (S : Finset (Fin m → α)) :
    greedyFracDeletionCode ℓ S ⊆ S := by
  rcases greedyDeletionList_step_props ℓ hℓm S.toList [] List.nodup_nil
    (fun _ hv ↦ absurd hv List.not_mem_nil) with ⟨-, hsub, -, -⟩
  intro x hx
  rw [greedyFracDeletionCode_def, List.mem_toFinset, greedyDeletionList_def] at hx
  rcases hsub x hx with hnil | hcands
  · exact absurd hnil List.not_mem_nil
  · exact Finset.mem_toList.mp hcands

/-- Whenever `δ ≤ 1` and `ℓ ≤ ⌈(1 - δ) * m⌉₊`, `greedyFracDeletionCode ℓ S` is a `δ`-fraction
deletion-correcting code. -/
theorem isFracDeletionCode_greedyFracDeletionCode {α : Type*} [DecidableEq α] {m ℓ : ℕ}
    {δ : ℝ} (hδ : δ ≤ 1) (hℓm : ℓ ≤ m) (hℓ_le : ℓ ≤ ⌈(1 - δ) * (m : ℝ)⌉₊)
    (S : Finset (Fin m → α)) :
    IsFracDeletionCode δ (greedyFracDeletionCode ℓ S : Set (Fin m → α)) := by
  rw [isFracDeletionCode_iff_forall_wordLcsLen_lt_ceil hδ]
  rcases greedyDeletionList_step_props ℓ hℓm S.toList [] List.nodup_nil
    (fun _ hv ↦ absurd hv List.not_mem_nil) with ⟨-, -, hpair, -⟩
  intro u hu v hv huv
  rw [Finset.mem_coe, greedyFracDeletionCode_def, List.mem_toFinset, greedyDeletionList_def]
    at hu hv
  exact (hpair u hu v hv huv).trans_le hℓ_le

/-- Greedy covering-to-packing cardinality bound: if every `v ∈ S` has at most `B` words `u ∈ S`
with `ℓ ≤ wordLcsLen v u`, then `S.card ≤ (greedyFracDeletionCode ℓ S).card * B`. -/
theorem card_le_card_greedyFracDeletionCode_mul {α : Type*} [DecidableEq α] {m ℓ B : ℕ}
    (hℓm : ℓ ≤ m) (S : Finset (Fin m → α))
    (hball : ∀ v ∈ S, (S.filter fun u ↦ ℓ ≤ wordLcsLen v u).card ≤ B) :
    S.card ≤ (greedyFracDeletionCode ℓ S).card * B := by
  rcases greedyDeletionList_step_props ℓ hℓm S.toList [] List.nodup_nil
    (fun _ hv ↦ absurd hv List.not_mem_nil) with ⟨-, -, -, hcov_list⟩
  have hcov : S ⊆ (greedyFracDeletionCode ℓ S).biUnion
      fun v ↦ S.filter fun u ↦ ℓ ≤ wordLcsLen v u := by
    intro u hu
    rcases hcov_list u (Finset.mem_toList.mpr hu) with ⟨v, hv, hge⟩
    rw [Finset.mem_biUnion]
    refine ⟨v, ?_, Finset.mem_filter.mpr ⟨hu, hge⟩⟩
    rw [greedyFracDeletionCode_def, List.mem_toFinset, greedyDeletionList_def]
    exact hv
  have hsub := greedyFracDeletionCode_subset hℓm S
  calc
    S.card ≤ ((greedyFracDeletionCode ℓ S).biUnion
        fun v ↦ S.filter fun u ↦ ℓ ≤ wordLcsLen v u).card := Finset.card_le_card hcov
    _ ≤ ∑ v ∈ greedyFracDeletionCode ℓ S,
          (S.filter fun u ↦ ℓ ≤ wordLcsLen v u).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ greedyFracDeletionCode ℓ S, B :=
      Finset.sum_le_sum fun v hv ↦ hball v (hsub hv)
    _ = (greedyFracDeletionCode ℓ S).card * B := by simp

private lemma one_sub_inv_sq_le_two_rpow_entropy {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 - δ) :
    (1 / (1 - δ)) ^ 2 ≤ (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 δ / γ) := by
  have h1mp : 0 < 1 - δ := by linarith
  have hent_ge : (1 - δ) * Real.logb 2 (1 / (1 - δ)) ≤ Real.qaryEntropyBase 2 δ := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat]
    have h21 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
    have hlogδ : Real.logb 2 δ ≤ 0 :=
      Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hδ0.le hδ1.le
    have hlog1 : Real.logb 2 (1 / (1 - δ)) = -Real.logb 2 (1 - δ) := by
      rw [one_div, Real.logb_inv]
    rw [h21, hlog1]
    nlinarith
  have hexp_ge : 2 * Real.logb 2 (1 / (1 - δ)) ≤ 2 * Real.qaryEntropyBase 2 δ / γ := by
    have hdiv : 2 * ((1 - δ) * Real.logb 2 (1 / (1 - δ))) / (1 - δ) ≤
        2 * Real.qaryEntropyBase 2 δ / γ := by
      have hnum_nn : 0 ≤ 2 * ((1 - δ) * Real.logb 2 (1 / (1 - δ))) := by
        have h1 : 1 ≤ 1 / (1 - δ) := (one_le_div h1mp).mpr (by linarith)
        have hlg : 0 ≤ Real.logb 2 (1 / (1 - δ)) := Real.logb_nonneg (by norm_num) h1
        positivity
      calc
        2 * ((1 - δ) * Real.logb 2 (1 / (1 - δ))) / (1 - δ)
            ≤ 2 * ((1 - δ) * Real.logb 2 (1 / (1 - δ))) / γ :=
          div_le_div_of_nonneg_left hnum_nn hγ0 hγ1
        _ ≤ 2 * Real.qaryEntropyBase 2 δ / γ :=
          div_le_div_of_nonneg_right (by linarith) hγ0.le
    have hsimp : 2 * ((1 - δ) * Real.logb 2 (1 / (1 - δ))) / (1 - δ) =
        2 * Real.logb 2 (1 / (1 - δ)) := by field_simp [h1mp.ne']
    linarith
  calc
    (1 / (1 - δ)) ^ 2 = ((2 : ℝ) ^ Real.logb 2 (1 / (1 - δ))) ^ (2 : ℕ) := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    _ = (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - δ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    _ ≤ (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 δ / γ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge

/-- **$q$-ary greedy fractional deletion code existence**: for every `δ ∈ (0, 1)`, `γ > 0`,
`1 ≤ m`, and finite alphabet `α` of size `2 ≤ q` satisfying `2 ^ (2 * h(δ) / γ) ≤ q`, the explicit
greedy code `greedyFracDeletionCode ⌈(1 - δ) * m⌉₊ Finset.univ` is nonempty, corrects a
`δ`-fraction of worst-case deletions, and achieves rate at least `1 - δ - γ`. -/
theorem exists_qary_fracDeletionCode_rate {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m) {δ γ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ)
    (hq_ge : (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 δ / γ) ≤ (Fintype.card α : ℝ)) :
    let C := greedyFracDeletionCode ⌈(1 - δ) * (m : ℝ)⌉₊ (Finset.univ : Finset (Fin m → α))
    C.Nonempty ∧
      IsFracDeletionCode δ (C : Set (Fin m → α)) ∧
      1 - δ - γ ≤ blockCodeRate C := by
  set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
  set q := Fintype.card α
  set C := greedyFracDeletionCode ℓ (Finset.univ : Finset (Fin m → α))
  have h1mp : 0 < 1 - δ := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by positivity)
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have hpack : q ^ m ≤ C.card * (m.choose ℓ * (q ^ (m - ℓ) * m.choose ℓ)) := by
    have huniv : (Finset.univ : Finset (Fin m → α)).card = q ^ m := by
      simp [q, Fintype.card_fin]
    rw [← huniv]
    refine card_le_card_greedyFracDeletionCode_mul hℓm Finset.univ fun v _ ↦ ?_
    exact (card_filter_le_wordLcsLen_le hℓ_pos v).trans
      (Nat.mul_le_mul_left _ (superseqCountSum_le_pow_mul_choose q m ℓ hℓ_pos))
  have hC_pos : 1 ≤ C.card := by
    by_contra h0
    have hC0 : C.card = 0 := by omega
    rw [hC0, zero_mul] at hpack
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    omega
  refine ⟨Finset.card_pos.mp hC_pos,
    isFracDeletionCode_greedyFracDeletionCode hδ1.le hℓm le_rfl Finset.univ, ?_⟩
  by_cases hR_le : 1 - δ - γ ≤ 0
  · refine hR_le.trans ?_
    rw [blockCodeRate_def]
    have hlogC : 0 ≤ Real.logb 2 (C.card : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hC_pos)
    have hlogq : 0 < Real.logb 2 (q : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < q))
    positivity
  · push Not at hR_le
    have hγ_le : γ ≤ 1 - δ := by linarith
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    set θ : ℝ := (ℓ : ℝ) - (1 - δ) * (m : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.le_ceil _)
    have hrat_q : (δ / (1 - δ)) ^ 2 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      have h1 : (δ / (1 - δ)) ^ 2 ≤ (1 / (1 - δ)) ^ 2 := by
        apply sq_le_sq'
        · linarith [show 0 ≤ δ / (1 - δ) by positivity, show 0 ≤ 1 / (1 - δ) by positivity]
        · exact div_le_div_of_nonneg_right hδ1.le h1mp.le
      exact h1.trans ((one_sub_inv_sq_le_two_rpow_entropy hδ0 hδ1 hγ hγ_le).trans hq_ge)
    have hch := choose_ceil_one_sub_le_rpow_mul_shift m hδ0 hδ1
    have hB_real : ((m.choose ℓ * (q ^ (m - ℓ) * m.choose ℓ) : ℕ) : ℝ) ≤
        (q : ℝ) ^ ((δ + γ) * (m : ℝ)) := by
      push_cast
      have h2q : (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) ≤
          (q : ℝ) ^ (γ * (m : ℝ)) := by
        have h1 : (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) =
            ((2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 δ / γ)) ^ (γ * (m : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; field_simp [hγ.ne']
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) hq_ge (by positivity)
      have hqmℓ : (q : ℝ) ^ (m - ℓ) = (q : ℝ) ^ (δ * (m : ℝ)) * (q : ℝ) ^ (-θ) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hℓm, ← Real.rpow_add hq_pos]
        congr 1; dsimp [θ]; ring
      have hsq_ch : (m.choose ℓ : ℝ) ^ 2 ≤
          (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) *
            ((δ / (1 - δ)) ^ 2) ^ θ := by
        have hsq := mul_self_le_mul_self (by positivity) hch
        calc
          (m.choose ℓ : ℝ) ^ 2 = (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ) := sq _
          _ ≤ ((2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) * (δ / (1 - δ)) ^ θ) *
                ((2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) * (δ / (1 - δ)) ^ θ) := hsq
          _ = ((2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) *
                (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ)) *
                ((δ / (1 - δ)) ^ θ * (δ / (1 - δ)) ^ θ) := by ring
          _ = (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) *
                ((δ / (1 - δ)) ^ 2) ^ θ := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (m : ℝ) * Real.qaryEntropyBase 2 δ + (m : ℝ) * Real.qaryEntropyBase 2 δ =
                2 * (m : ℝ) * Real.qaryEntropyBase 2 δ by ring,
              sq (δ / (1 - δ)), Real.mul_rpow (by positivity) (by positivity)]
      have hshift_le : ((δ / (1 - δ)) ^ 2) ^ θ * (q : ℝ) ^ (-θ) ≤ 1 := by
        rw [Real.rpow_neg hq_pos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hq_pos.le]
        exact Real.rpow_le_one (by positivity) hrat_q hθ0
      calc
        (m.choose ℓ : ℝ) * ((q : ℝ) ^ (m - ℓ) * (m.choose ℓ : ℝ))
            = (m.choose ℓ : ℝ) ^ 2 * (q : ℝ) ^ (m - ℓ) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) * ((δ / (1 - δ)) ^ 2) ^ θ) *
              ((q : ℝ) ^ (δ * (m : ℝ)) * (q : ℝ) ^ (-θ)) := by
            rw [hqmℓ]
            exact mul_le_mul_of_nonneg_right hsq_ch (by positivity)
        _ = ((2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) * (q : ℝ) ^ (δ * (m : ℝ))) *
              (((δ / (1 - δ)) ^ 2) ^ θ * (q : ℝ) ^ (-θ)) := by ring
        _ ≤ ((q : ℝ) ^ (γ * (m : ℝ)) * (q : ℝ) ^ (δ * (m : ℝ))) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2q (by positivity)) hshift_le
              (by positivity) (by positivity)
        _ = (q : ℝ) ^ ((δ + γ) * (m : ℝ)) := by
            rw [mul_one, ← Real.rpow_add hq_pos]
            congr 1; ring
    have hC_real : (q : ℝ) ^ ((1 - δ - γ) * (m : ℝ)) ≤ (C.card : ℝ) := by
      have hpack_r : (q : ℝ) ^ m ≤
          (C.card : ℝ) * ((m.choose ℓ * (q ^ (m - ℓ) * m.choose ℓ) : ℕ) : ℝ) := by
        exact_mod_cast hpack
      have hmul_le : (q : ℝ) ^ m ≤ (C.card : ℝ) * (q : ℝ) ^ ((δ + γ) * (m : ℝ)) :=
        hpack_r.trans (mul_le_mul_of_nonneg_left hB_real (by positivity))
      have hrew : (q : ℝ) ^ m =
          (q : ℝ) ^ ((1 - δ - γ) * (m : ℝ)) * (q : ℝ) ^ ((δ + γ) * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
        congr 1; ring
      rw [hrew] at hmul_le
      exact le_of_mul_le_mul_right hmul_le (by positivity)
    rw [blockCodeRate_def]
    have hlogq : 0 < Real.logb 2 (q : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < q))
    rw [le_div_iff₀ (mul_pos hm_pos hlogq)]
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hC_real
    rw [Real.logb_rpow_eq_mul_logb_of_pos hq_pos] at hlog_le
    linarith

/-- **Binary greedy fractional deletion code existence**: for every `δ ∈ (0, 1 / 2)`, `1 ≤ m`, and
2-letter alphabet `α`, `greedyFracDeletionCode ⌈(1 - δ) * m⌉₊ Finset.univ` is nonempty, corrects a
`δ`-fraction of worst-case deletions, and achieves rate at least
`1 - 2 * h(δ) - log₂ (δ * m + 1) / m`. -/
theorem exists_binary_fracDeletionCode_rate {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let C := greedyFracDeletionCode ⌈(1 - δ) * (m : ℝ)⌉₊ (Finset.univ : Finset (Fin m → α))
    C.Nonempty ∧
      IsFracDeletionCode δ (C : Set (Fin m → α)) ∧
      1 - 2 * Real.qaryEntropyBase 2 δ - Real.logb 2 (δ * (m : ℝ) + 1) / (m : ℝ) ≤
        blockCodeRate C := by
  set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
  set C := greedyFracDeletionCode ℓ (Finset.univ : Finset (Fin m → α))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by nlinarith)
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have h2ℓ : m + 1 ≤ 2 * ℓ := by
    have hlt_r : (m : ℝ) < 2 * (ℓ : ℝ) := by
      have h1 : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      nlinarith
    have hlt_n : m < 2 * ℓ := by exact_mod_cast hlt_r
    omega
  have hpack : 2 ^ m ≤ C.card * (m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ)) := by
    have huniv : (Finset.univ : Finset (Fin m → α)).card = 2 ^ m := by
      simp [hα, Fintype.card_fin]
    rw [← huniv]
    refine card_le_card_greedyFracDeletionCode_mul hℓm Finset.univ fun v _ ↦ ?_
    refine (card_filter_le_wordLcsLen_le hℓ_pos v).trans (Nat.mul_le_mul_left _ ?_)
    rw [hα]
    refine (superseqCountSum_two_le hℓ_pos hℓm h2ℓ).trans (Nat.mul_le_mul_left _ ?_)
    have hm1 : m = (m - 1) + 1 := by omega
    have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
    conv_rhs => rw [hm1, hℓ1]
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  have hC_pos : 1 ≤ C.card := by
    by_contra h0
    have hC0 : C.card = 0 := by omega
    rw [hC0, zero_mul] at hpack
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    omega
  refine ⟨Finset.card_pos.mp hC_pos,
    isFracDeletionCode_greedyFracDeletionCode (by linarith) hℓm le_rfl Finset.univ, ?_⟩
  have hch := choose_ceil_one_sub_le_two_rpow m hδ0 hδ1.le
  have hsub_le : ((m - ℓ + 1 : ℕ) : ℝ) ≤ δ * (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hℓm, Nat.cast_one]
    have h1 : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
    linarith
  have hB_le : ((m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ) : ℕ) : ℝ) ≤
      (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    have hsq : (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ) ≤
        (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
      calc
        (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ)
            ≤ (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) *
                (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) :=
          mul_self_le_mul_self (by positivity) hch
        _ = (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
    calc
      (m.choose ℓ : ℝ) * (((m - ℓ + 1 : ℕ) : ℝ) * (m.choose ℓ : ℝ))
          = ((m - ℓ + 1 : ℕ) : ℝ) * ((m.choose ℓ : ℝ) * (m.choose ℓ : ℝ)) := by ring
      _ ≤ (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) :=
        mul_le_mul hsub_le hsq (by positivity) (by positivity)
  have hpack_r : (2 : ℝ) ^ (m : ℝ) ≤
      (C.card : ℝ) *
        ((δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ)) := by
    rw [Real.rpow_natCast]
    have hp : (2 : ℝ) ^ m ≤
        (C.card : ℝ) * ((m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ) : ℕ) : ℝ) := by
      exact_mod_cast hpack
    exact hp.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))
  rw [blockCodeRate_of_card_two hα, le_div_iff₀ hm_pos]
  have hdiv : (2 : ℝ) ^ ((m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) /
      (δ * (m : ℝ) + 1) ≤ (C.card : ℝ) := by
    rw [div_le_iff₀ (by positivity), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ (by positivity)]
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hdiv
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hgoal : (1 - 2 * Real.qaryEntropyBase 2 δ -
      Real.logb 2 (δ * (m : ℝ) + 1) / (m : ℝ)) * (m : ℝ) =
      (m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - Real.logb 2 (δ * (m : ℝ) + 1) := by
    field_simp [hm_pos.ne']
  linarith

private lemma qaryEntropyBase_two_le_add_two_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Real.qaryEntropyBase 2 ε ≤ ε * Real.logb 2 (1 / ε) + 2 * ε := by
  have h1me : 0 < 1 - ε := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hln : (1 - ε) * Real.log (1 / (1 - ε)) ≤ ε := by
    have heq : 1 / (1 - ε) = 1 + ε / (1 - ε) := by field_simp [h1me.ne']; ring
    rw [heq]
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / (1 - ε) by positivity)
    have hmul := mul_le_mul_of_nonneg_left hle h1me.le
    have hrhs : (1 - ε) * (1 + ε / (1 - ε) - 1) = ε := by field_simp [h1me.ne']; ring
    linarith
  have hterm2 : -(1 - ε) * Real.logb 2 (1 - ε) ≤ 2 * ε := by
    have heq : -(1 - ε) * Real.logb 2 (1 - ε) =
        ((1 - ε) * Real.log (1 / (1 - ε))) / Real.log 2 := by
      simp only [Real.logb, one_div, Real.log_inv]
      ring
    rw [heq, div_le_iff₀ hlog2_pos]
    nlinarith
  rw [Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat]
  have h21 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  have hinv : Real.logb 2 (1 / ε) = -Real.logb 2 ε := by rw [one_div, Real.logb_inv]
  rw [h21, hinv]
  linarith

/-- **High-deletion greedy code corollary**: for `ε ∈ (0, 1 / 2)`, `θ ≤ 1 / 3`, `1 ≤ m`, and
alphabet size `q ≥ 64 / ε ^ (2 / (1 - θ))`, the greedy fractional deletion code achieves rate at
least `ε * θ` and corrects a `1 - ε` fraction of worst-case deletions. -/
theorem exists_highNoise_fracDeletionCode_rate {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hθ1 : θ ≤ 1 / 3)
    (hq_ge : 64 / ε ^ (2 / (1 - θ)) ≤ (Fintype.card α : ℝ)) :
    let C := greedyFracDeletionCode ⌈(1 - (1 - ε)) * (m : ℝ)⌉₊
      (Finset.univ : Finset (Fin m → α))
    C.Nonempty ∧
      IsFracDeletionCode (1 - ε) (C : Set (Fin m → α)) ∧
      ε * θ ≤ blockCodeRate C := by
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h64 : (64 : ℝ) ≤ 64 / ε ^ (2 / (1 - θ)) := by
    have hpow_le : ε ^ (2 / (1 - θ)) ≤ 1 :=
      Real.rpow_le_one hε0.le (by linarith) (by positivity)
    exact le_div_self (by norm_num) (Real.rpow_pos_of_pos hε0 _) hpow_le
  have hα : 2 ≤ Fintype.card α := by
    have : (64 : ℝ) ≤ (Fintype.card α : ℝ) := h64.trans hq_ge
    have hn : 64 ≤ Fintype.card α := by exact_mod_cast this
    omega
  have hent := qaryEntropyBase_two_le_add_two_mul hε0 hε1
  have hsymm := qaryEntropyBase_two_one_sub ε
  have hexp_le : 2 * Real.qaryEntropyBase 2 (1 - ε) / ((1 - θ) * ε) ≤
      (2 / (1 - θ)) * Real.logb 2 (1 / ε) + 6 := by
    rw [hsymm]
    have hdiv : 2 * Real.qaryEntropyBase 2 ε / ((1 - θ) * ε) ≤
        2 * (ε * Real.logb 2 (1 / ε) + 2 * ε) / ((1 - θ) * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsimp : 2 * (ε * Real.logb 2 (1 / ε) + 2 * ε) / ((1 - θ) * ε) =
        (2 / (1 - θ)) * Real.logb 2 (1 / ε) + 4 / (1 - θ) := by
      field_simp [h1mθ_pos.ne', hε0.ne']
      ring
    have h46 : 4 / (1 - θ) ≤ 6 := by
      rw [div_le_iff₀ h1mθ_pos]
      linarith
    linarith
  have h2pow_le : (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 (1 - ε) / ((1 - θ) * ε)) ≤
      64 / ε ^ (2 / (1 - θ)) := by
    calc
      (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 (1 - ε) / ((1 - θ) * ε))
          ≤ (2 : ℝ) ^ ((2 / (1 - θ)) * Real.logb 2 (1 / ε) + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ Real.logb 2 (1 / ε)) ^ (2 / (1 - θ)) * (2 : ℝ) ^ (6 : ℝ) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (2 / (1 - θ))]
      _ = (1 / ε) ^ (2 / (1 - θ)) * 64 := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        norm_num
      _ = 64 / ε ^ (2 / (1 - θ)) := by
        rw [Real.div_rpow zero_le_one hε0.le, Real.one_rpow]
        ring
  rcases exists_qary_fracDeletionCode_rate hα hm (by linarith : 0 < 1 - ε)
    (by linarith : 1 - ε < 1) (mul_pos h1mθ_pos hε0) (h2pow_le.trans hq_ge) with
    ⟨hne, hfrac, hrate⟩
  refine ⟨hne, hfrac, ?_⟩
  linarith [show 1 - (1 - ε) - (1 - θ) * ε = ε * θ by ring]

end GreedyFracDeletion

/-! ### Window-dense endpoint-anchored binary deletion codes -/

section WindowDenseCodes

/-- A binary word `u : Fin m → Bool` is `(w, d)`-window-dense and endpoint-anchored if its first and
last symbols are `true` (whenever `1 ≤ m`) and every contiguous subword of length `w` contains at
least `d` occurrences of `true`. -/
def IsWindowDenseWord {m : ℕ} (w d : ℕ) (u : Fin m → Bool) : Prop :=
  (∀ hm : 1 ≤ m, u ⟨0, hm⟩ = true ∧ u ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = true) ∧
    ∀ start : ℕ, ∀ hsw : start + w ≤ m,
      d ≤ (Finset.univ.filter fun j : Fin w ↦
        u ⟨start + j.1, by omega⟩ = true).card

/-- Definitional unfolding of `TauCeti.IsWindowDenseWord`. -/
theorem isWindowDenseWord_def {m : ℕ} (w d : ℕ) (u : Fin m → Bool) :
    IsWindowDenseWord w d u ↔
      (∀ hm : 1 ≤ m, u ⟨0, hm⟩ = true ∧ u ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = true) ∧
        ∀ start : ℕ, ∀ hsw : start + w ≤ m,
          d ≤ (Finset.univ.filter fun j : Fin w ↦
            u ⟨start + j.1, by omega⟩ = true).card := Iff.rfl

/-- Decidability of `TauCeti.IsWindowDenseWord`. -/
instance instDecidablePredIsWindowDenseWord {m : ℕ} (w d : ℕ) :
    DecidablePred (IsWindowDenseWord (m := m) w d) := by
  intro u
  rw [isWindowDenseWord_def]
  have hdec1 : Decidable
      (∀ hm : 1 ≤ m, u ⟨0, hm⟩ = true ∧ u ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = true) :=
    if hm : 1 ≤ m then
      decidable_of_iff (u ⟨0, hm⟩ = true ∧ u ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = true)
        ⟨fun h _ ↦ h, fun h ↦ h hm⟩
    else isTrue fun hm' ↦ absurd hm' hm
  have hdec2 : Decidable (∀ start : ℕ, ∀ hsw : start + w ≤ m,
      d ≤ (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card) :=
    decidable_of_iff
      (∀ s : Fin (m + 1), ∀ hsw : s.1 + w ≤ m,
        d ≤ (Finset.univ.filter fun j : Fin w ↦ u ⟨s.1 + j.1, by omega⟩ = true).card)
      ⟨fun H start hsw ↦ H ⟨start, by omega⟩ hsw, fun H s hsw ↦ H s.1 hsw⟩
  exact @instDecidableAnd _ _ hdec1 hdec2

/-- Finset of all `(w, d)`-dense endpoint-anchored binary words of length `m`. -/
def windowDenseFinset (m w d : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (IsWindowDenseWord w d)

/-- Definitional unfolding of `TauCeti.windowDenseFinset`. -/
theorem windowDenseFinset_def (m w d : ℕ) :
    windowDenseFinset m w d = Finset.univ.filter (IsWindowDenseWord w d) := rfl

/-- Membership characterization for `windowDenseFinset m w d`. -/
@[simp, grind =]
theorem mem_windowDenseFinset_iff {m w d : ℕ} {u : Fin m → Bool} :
    u ∈ windowDenseFinset m w d ↔ IsWindowDenseWord w d u := by
  simp [windowDenseFinset_def]

private lemma qaryEntropyBase_two_one_tenth_lt_half :
    Real.qaryEntropyBase 2 (1 / 10 : ℝ) < 1 / 2 := by
  rw [Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat]
  have h21 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  rw [h21]
  suffices 10 * (1 / 10 * 0 - 1 / 10 * Real.logb 2 (1 / 10) -
      (1 - 1 / 10) * Real.logb 2 (1 - 1 / 10)) < 5 by linarith
  have heq : 10 * (1 / 10 * (0 : ℝ) - 1 / 10 * Real.logb 2 (1 / 10) -
      (1 - 1 / 10) * Real.logb 2 (1 - 1 / 10)) =
      Real.logb 2 ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) := by
    have h1 : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
    rw [h1]
    simp only [Real.logb, one_div, Real.log_inv]
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  rw [heq]
  have hlt : ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlg := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at hlg

private lemma card_anchored_eq {m : ℕ} (hm : 2 ≤ m) :
    (Finset.univ.filter fun u : Fin m → Bool ↦
      u ⟨0, by omega⟩ = true ∧ u ⟨m - 1, by omega⟩ = true).card = 2 ^ (m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcard_univ : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    simp [Fintype.card_fin]
  rw [← hcard_univ]
  symm
  refine Finset.card_bij (fun (v : Fin k → Bool) _ ↦ Fin.cons true (Fin.snoc v true)) ?_ ?_ ?_
  · intro v _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, rfl, ?_⟩
    have heq_idx : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.succ (Fin.last k) :=
      Fin.ext (by simp)
    rw [heq_idx, Fin.cons_succ, Fin.snoc_last]
  · intro v₁ _ v₂ _ h
    funext j
    have hj := congrFun h (Fin.succ (Fin.castSucc j))
    simpa [Fin.cons_succ, Fin.snoc_castSucc] using hj
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨fun j ↦ u (Fin.succ (Fin.castSucc j)), Finset.mem_univ _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hu.2.1.symm
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [Fin.snoc_last]; exact hu.2.2.symm
      · rw [Fin.snoc_castSucc]

private lemma card_bad_window_fin_le {w : ℕ} (hw : 1 ≤ w) :
    ((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
      (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊).card ≤
      Nat.floor ((2 : ℝ) ^ ((w : ℝ) / 2)) := by
  apply Nat.le_floor
  have hsub : ((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
      (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊).card ≤
      ∑ k ∈ (Finset.range (w + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (1 / 10 : ℝ) * w),
        w.choose k := by
    let toFin : (Fin w → Bool) → Finset (Fin w) :=
      fun v ↦ Finset.univ.filter fun j : Fin w ↦ v j = true
    have hinj : Function.Injective toFin := by
      intro v₁ v₂ h
      funext j
      have hj := Finset.ext_iff.mp h j
      simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp_all
    have himg : ((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
        (toFin v).card < ⌈(w : ℝ) / 10⌉₊).image toFin ⊆
        ((Finset.range (w + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (1 / 10 : ℝ) * w)).biUnion
          fun k ↦ (Finset.univ : Finset (Fin w)).powersetCard k := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      have hlt : ((toFin v).card : ℝ) < (w : ℝ) / 10 := Nat.lt_ceil.mp hv.2
      rw [Finset.mem_biUnion]
      refine ⟨(toFin v).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by linarith⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      have : (toFin v).card ≤ w := ((toFin v).card_le_univ).trans_eq (Fintype.card_fin w)
      omega
    rw [← Finset.card_image_of_injective _ hinj]
    refine (Finset.card_le_card himg).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp [Finset.card_powersetCard]
  have htail := TauCeti.binomLeTailProb_le_rpow_qaryEntropyBase (s := 2) (N := w)
    (δ := 1 / 10) (by norm_num) hw (by norm_num) (by norm_num)
  have hprob_eq : TauCeti.binomLeTailProb w (1 - 1 / (2 : ℝ)) (1 / 10) * (2 : ℝ) ^ w =
      ∑ k ∈ (Finset.range (w + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (1 / 10 : ℝ) * w),
        (w.choose k : ℝ) := by
    rw [TauCeti.binomLeTailProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkw : k ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hhalf : (1 - 1 / (2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    have h1mh : 1 - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, h1mh, inv_pow, inv_pow]
    have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (w - k) = (2 : ℝ) ^ w := by
      rw [← pow_add, Nat.add_sub_of_le hkw]
    field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0),
      pow_ne_zero (w - k) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← hpow]; ring
  have hsum_r : (∑ k ∈ (Finset.range (w + 1)).filter
        (fun k : ℕ ↦ (k : ℝ) ≤ (1 / 10 : ℝ) * w), (w.choose k : ℝ)) ≤
      (2 : ℝ) ^ ((w : ℝ) * Real.qaryEntropyBase 2 (1 / 10)) := by
    rw [← hprob_eq]
    calc
      TauCeti.binomLeTailProb w (1 - 1 / (2 : ℝ)) (1 / 10) * (2 : ℝ) ^ w
          ≤ (2 : ℝ) ^ (-(w : ℝ) * (1 - Real.qaryEntropyBase 2 (1 / 10))) * (2 : ℝ) ^ w :=
        mul_le_mul_of_nonneg_right htail (by positivity)
      _ = (2 : ℝ) ^ ((w : ℝ) * Real.qaryEntropyBase 2 (1 / 10)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
  have hlt_half := qaryEntropyBase_two_one_tenth_lt_half
  have hcast : (((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
      (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊).card : ℝ) ≤
      ∑ k ∈ (Finset.range (w + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (1 / 10 : ℝ) * w),
        (w.choose k : ℝ) := by exact_mod_cast hsub
  exact hcast.trans (hsum_r.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by have : (0 : ℝ) ≤ w := Nat.cast_nonneg w; nlinarith)))

private lemma card_bad_window_le {m w : ℕ} (hw : 1 ≤ w) (start : ℕ) (hsw : start + w ≤ m) :
    (Finset.univ.filter fun u : Fin m → Bool ↦
      (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
        ⌈(w : ℝ) / 10⌉₊).card ≤
      Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by
  let windowSet : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ start ≤ i.1 ∧ i.1 < start + w
  have hw_card : windowSet.card = w := by
    rw [← Fintype.card_fin w, ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin m) (hi : i ∈ windowSet) ↦
      (⟨i.1 - start, by
        have h := (Finset.mem_filter.mp hi).2; omega⟩ : Fin w)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨start + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; omega
      · apply Fin.ext; dsimp only; omega
  have hcompl_card : windowSetᶜ.card = m - w := by
    rw [Finset.card_compl, Fintype.card_fin, hw_card]
  have hsmall := card_bad_window_fin_le hw
  let equivSplit : (Fin m → Bool) ≃ ((Fin w → Bool) × (↥windowSetᶜ → Bool)) :=
    { toFun := fun u ↦ (fun j ↦ u ⟨start + j.1, by omega⟩, fun i ↦ u i.1)
      invFun := fun p i ↦
        if hi : start ≤ i.1 ∧ i.1 < start + w then p.1 ⟨i.1 - start, by omega⟩
        else p.2 ⟨i, Finset.mem_compl.mpr <| by
          simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi⟩
      left_inv := fun u ↦ by
        funext i
        dsimp only
        split_ifs with hi
        · congr 1; apply Fin.ext; dsimp only; omega
        · rfl
      right_inv := fun ⟨v, z⟩ ↦ by
        ext j
        · have hi : start ≤ start + j.1 ∧ start + j.1 < start + w := ⟨by omega, by omega⟩
          dsimp only
          simp only [hi, and_self, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · have hnot : ¬ (start ≤ j.1.1 ∧ j.1.1 < start + w) := by
            have hc := Finset.mem_compl.mp j.2
            simpa [windowSet] using hc
          dsimp only
          simp [hnot] }
  have hcard_prod : (Finset.univ.filter fun u : Fin m → Bool ↦
      (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
        ⌈(w : ℝ) / 10⌉₊).card =
      ((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
        (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊).card *
        2 ^ (m - w) := by
    have h1 : (Finset.univ.filter fun u : Fin m → Bool ↦
        (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
          ⌈(w : ℝ) / 10⌉₊).card =
        (((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
          (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊) ×ˢ
          (Finset.univ : Finset (↥windowSetᶜ → Bool))).card := by
      refine Finset.card_bij (fun u _ ↦ equivSplit u) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_product]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h; exact equivSplit.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨equivSplit.symm p, ?_, equivSplit.apply_symm_apply p⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfst := congrArg Prod.fst (equivSplit.apply_symm_apply p)
        simpa [equivSplit] using hfst.symm ▸ hp.1.2
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hcompl_card]
  rw [hcard_prod]
  apply Nat.le_floor
  have hsmall_r : (((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
      (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊).card : ℝ) ≤
      (2 : ℝ) ^ ((w : ℝ) / 2) := by
    have hpos : 0 ≤ (2 : ℝ) ^ ((w : ℝ) / 2) := by positivity
    exact (Nat.cast_le.mpr hsmall).trans (Nat.floor_le hpos)
  push_cast
  calc
    (((Finset.univ : Finset (Fin w → Bool)).filter fun v ↦
        (Finset.univ.filter fun j : Fin w ↦ v j = true).card < ⌈(w : ℝ) / 10⌉₊).card : ℝ) *
        (2 : ℝ) ^ (m - w)
        ≤ (2 : ℝ) ^ ((w : ℝ) / 2) * (2 : ℝ) ^ (m - w) :=
      mul_le_mul_of_nonneg_right hsmall_r (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : w ≤ m),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring

/-- Lower bound on `(windowDenseFinset m w ⌈w / 10⌉₊).card`: whenever `2 ≤ m`, `1 ≤ w ≤ m`, and
`(m : ℝ) * 2 ^ (-w / 2) ≤ 1 / 8`, at least `2 ^ m / 8` binary words of length `m` are
`(w, ⌈w / 10⌉₊)`-dense and start and end with `true`. -/
theorem card_windowDenseFinset_ge {m w : ℕ} (hm : 2 ≤ m) (hw : 1 ≤ w) (hwm : w ≤ m)
    (hprob : (m : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) ≤ 1 / 8) :
    ((2 : ℝ) ^ m) / 8 ≤ ((windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊).card : ℝ) := by
  let anch : Finset (Fin m → Bool) :=
    Finset.univ.filter fun u : Fin m → Bool ↦
      u ⟨0, by omega⟩ = true ∧ u ⟨m - 1, by omega⟩ = true
  let bad : Finset (Fin m → Bool) :=
    (Finset.range (m - w + 1)).biUnion fun start ↦
      if hsw : start + w ≤ m then
        Finset.univ.filter fun u : Fin m → Bool ↦
          (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
            ⌈(w : ℝ) / 10⌉₊
      else ∅
  have hsub : anch \ bad ⊆ windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊ := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    rw [mem_windowDenseFinset_iff, isWindowDenseWord_def]
    refine ⟨fun _ ↦ (Finset.mem_filter.mp hu.1).2, fun start hsw ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    apply hu.2
    rw [Finset.mem_biUnion]
    refine ⟨start, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [hsw, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hlt
  have hbad_le : (bad.card : ℝ) ≤ (2 : ℝ) ^ m / 8 := by
    have h1 : bad.card ≤ (m - w + 1) * Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by
      calc
        bad.card ≤ ∑ start ∈ Finset.range (m - w + 1),
            (if hsw : start + w ≤ m then
              Finset.univ.filter fun u : Fin m → Bool ↦
                (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
                  ⌈(w : ℝ) / 10⌉₊
            else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.range (m - w + 1),
              Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun start _ ↦ ?_
          split_ifs with hsw
          · exact card_bad_window_le hw start hsw
          · simp
        _ = (m - w + 1) * Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by simp
    have hmw : ((m - w + 1 : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_add, Nat.cast_sub hwm, Nat.cast_one]
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw
      linarith
    have hfl : (Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2) := Nat.floor_le (by positivity)
    calc
      (bad.card : ℝ) ≤ ((m - w + 1 : ℕ) : ℝ) *
          (Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) : ℝ) := by exact_mod_cast h1
      _ ≤ (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2) :=
        mul_le_mul hmw hfl (by positivity) (by positivity)
      _ = ((m : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2)) * (2 : ℝ) ^ m := by
        have heq : (m : ℝ) - (w : ℝ) / 2 = -(w : ℝ) / 2 + (m : ℝ) := by ring
        rw [heq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        ring
      _ ≤ (1 / 8) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hprob (by positivity)
      _ = (2 : ℝ) ^ m / 8 := by ring
  have hanch_r : (anch.card : ℝ) = (2 : ℝ) ^ m / 4 := by
    rw [card_anchored_eq hm]
    have hpow : 2 ^ m = 2 ^ (m - 2) * 4 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      simp [pow_add]
    have hpow_r : (2 : ℝ) ^ m = ((2 ^ (m - 2) : ℕ) : ℝ) * 4 := by exact_mod_cast hpow
    linarith
  have hsdiff : anch.card - bad.card ≤ (anch \ bad).card := Finset.le_card_sdiff bad anch
  have hle_dense : (anch \ bad).card ≤ (windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊).card :=
    Finset.card_le_card hsub
  have hbad_lt : bad.card ≤ anch.card := by
    have : (bad.card : ℝ) ≤ (anch.card : ℝ) := by linarith
    exact_mod_cast this
  have hcast_sdiff : (anch.card : ℝ) - (bad.card : ℝ) ≤
      ((windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊).card : ℝ) := by
    have hnat : anch.card - bad.card ≤ (windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊).card :=
      hsdiff.trans hle_dense
    have hc : ((anch.card - bad.card : ℕ) : ℝ) = (anch.card : ℝ) - (bad.card : ℝ) :=
      Nat.cast_sub hbad_lt
    rw [← hc]
    exact_mod_cast hnat
  linarith

/-- **Greedy window-dense endpoint-anchored binary deletion code**: for `δ ∈ (0, 1 / 2)`,
`2 ≤ m`, `1 ≤ w ≤ m`, and `(m : ℝ) * 2 ^ (-w / 2) ≤ 1 / 8`, the greedy code inside
`windowDenseFinset m w ⌈w / 10⌉₊` corrects a `δ`-fraction of deletions, consists exclusively of
`(w, ⌈w / 10⌉₊)`-dense endpoint-anchored words, and achieves rate at least
`1 - 2 * h(δ) - (log₂ (δ * m + 1) + 3) / m`. -/
theorem exists_windowDense_fracDeletionCode {m w : ℕ} (hm : 2 ≤ m) (hw : 1 ≤ w) (hwm : w ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hprob : (m : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) ≤ 1 / 8) :
    let S := windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊
    let C := greedyFracDeletionCode ⌈(1 - δ) * (m : ℝ)⌉₊ S
    C.Nonempty ∧
      (∀ u ∈ C, IsWindowDenseWord w ⌈(w : ℝ) / 10⌉₊ u) ∧
      IsFracDeletionCode δ (C : Set (Fin m → Bool)) ∧
      1 - 2 * Real.qaryEntropyBase 2 δ - (Real.logb 2 (δ * (m : ℝ) + 1) + 3) / (m : ℝ) ≤
        blockCodeRate C := by
  set S := windowDenseFinset m w ⌈(w : ℝ) / 10⌉₊
  set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
  set C := greedyFracDeletionCode ℓ S
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by nlinarith)
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have h2ℓ : m + 1 ≤ 2 * ℓ := by
    have hlt_r : (m : ℝ) < 2 * (ℓ : ℝ) := by
      have h1 : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      nlinarith
    have hlt_n : m < 2 * ℓ := by exact_mod_cast hlt_r
    omega
  have hS_ge := card_windowDenseFinset_ge hm hw hwm hprob
  have hpack : S.card ≤ C.card * (m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ)) := by
    refine card_le_card_greedyFracDeletionCode_mul hℓm S fun v _ ↦ ?_
    have hle_univ : (S.filter fun u ↦ ℓ ≤ wordLcsLen v u).card ≤
        (Finset.univ.filter fun u : Fin m → Bool ↦ ℓ ≤ wordLcsLen v u).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    refine hle_univ.trans ((card_filter_le_wordLcsLen_le hℓ_pos v).trans
      (Nat.mul_le_mul_left _ ?_))
    rw [Fintype.card_bool]
    refine (superseqCountSum_two_le hℓ_pos hℓm h2ℓ).trans (Nat.mul_le_mul_left _ ?_)
    have hm1' : m = (m - 1) + 1 := by omega
    have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
    conv_rhs => rw [hm1', hℓ1]
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  have hS_pos : 1 ≤ S.card := by
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_ge
    have hn : 0 < S.card := by exact_mod_cast this
    omega
  have hC_pos : 1 ≤ C.card := by
    by_contra h0
    have hC0 : C.card = 0 := by omega
    rw [hC0, zero_mul] at hpack
    omega
  refine ⟨Finset.card_pos.mp hC_pos, ?_,
    isFracDeletionCode_greedyFracDeletionCode (by linarith) hℓm le_rfl S, ?_⟩
  · intro u hu
    exact mem_windowDenseFinset_iff.mp (greedyFracDeletionCode_subset hℓm S hu)
  · have hch := choose_ceil_one_sub_le_two_rpow m hδ0 hδ1.le
    have hsub_le : ((m - ℓ + 1 : ℕ) : ℝ) ≤ δ * (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hℓm, Nat.cast_one]
      have h1 : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      linarith
    have hB_le : ((m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ) : ℕ) : ℝ) ≤
        (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hsq : (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ) ≤
          (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
        calc
          (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ)
              ≤ (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) *
                  (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) :=
            mul_self_le_mul_self (by positivity) hch
          _ = (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
      calc
        (m.choose ℓ : ℝ) * (((m - ℓ + 1 : ℕ) : ℝ) * (m.choose ℓ : ℝ))
            = ((m - ℓ + 1 : ℕ) : ℝ) * ((m.choose ℓ : ℝ) * (m.choose ℓ : ℝ)) := by ring
        _ ≤ (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) :=
          mul_le_mul hsub_le hsq (by positivity) (by positivity)
    have hpack_r : (2 : ℝ) ^ (m : ℝ) / 8 ≤
        (C.card : ℝ) * ((δ * (m : ℝ) + 1) *
          (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ)) := by
      rw [Real.rpow_natCast]
      have hp : (S.card : ℝ) ≤
          (C.card : ℝ) * ((m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ) : ℕ) : ℝ) := by
        exact_mod_cast hpack
      exact hS_ge.trans (hp.trans (mul_le_mul_of_nonneg_left hB_le (by positivity)))
    rw [blockCodeRate_of_card_two Fintype.card_bool, le_div_iff₀ hm_pos]
    have hdiv : (2 : ℝ) ^ ((m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - 3) /
        (δ * (m : ℝ) + 1) ≤ (C.card : ℝ) := by
      have h8 : (2 : ℝ) ^ ((m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - 3) =
          ((2 : ℝ) ^ (m : ℝ) / 8) /
            (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h8, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hdiv
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hgoal : (1 - 2 * Real.qaryEntropyBase 2 δ -
        (Real.logb 2 (δ * (m : ℝ) + 1) + 3) / (m : ℝ)) * (m : ℝ) =
        (m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - 3 -
          Real.logb 2 (δ * (m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
      ring
    linarith

/-- **Greedy two-sided window-balanced binary deletion code**: for `δ ∈ (0, 1 / 2)`, `1 ≤ m`,
`1 ≤ w ≤ m`, and `(m : ℝ) * 2 ^ (-w / 2) ≤ 1 / 8`, greedy deletion packing inside the subset of
binary words having at least `⌈w / 10⌉₊` ones and at least `⌈w / 10⌉₊` zeros in every contiguous
length-`w` subinterval produces a nonempty `δ`-deletion code of rate at least
`1 - 2 * h₂(δ) - (log₂ (δ * m + 1) + 1) / m`. -/
theorem exists_twoSidedBalanced_fracDeletionCode {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) (hwm : w ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hprob : (m : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) ≤ 1 / 8) :
    ∃ C : Finset (Fin m → Bool),
      C.Nonempty ∧
      (∀ u ∈ C, ∀ start : ℕ, ∀ hsw : start + w ≤ m,
        ⌈(w : ℝ) / 10⌉₊ ≤
          (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card ∧
        ⌈(w : ℝ) / 10⌉₊ ≤
          (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = false).card) ∧
      IsFracDeletionCode δ (C : Set (Fin m → Bool)) ∧
      1 - 2 * Real.qaryEntropyBase 2 δ - (Real.logb 2 (δ * (m : ℝ) + 1) + 1) / (m : ℝ) ≤
        blockCodeRate C := by
  let bad₁ : Finset (Fin m → Bool) :=
    (Finset.range (m - w + 1)).biUnion fun start ↦
      if hsw : start + w ≤ m then
        Finset.univ.filter fun u : Fin m → Bool ↦
          (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
            ⌈(w : ℝ) / 10⌉₊
      else ∅
  let flip : (Fin m → Bool) ↪ (Fin m → Bool) :=
    ⟨fun u i ↦ !u i, fun u₁ u₂ h ↦ funext fun i ↦ Bool.not_inj (congrFun h i)⟩
  let bad₀ : Finset (Fin m → Bool) := bad₁.map flip
  let S : Finset (Fin m → Bool) := Finset.univ \ (bad₁ ∪ bad₀)
  have hbad₁_le : (bad₁.card : ℝ) ≤ (2 : ℝ) ^ m / 8 := by
    have h1 : bad₁.card ≤ (m - w + 1) * Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by
      calc
        bad₁.card ≤ ∑ start ∈ Finset.range (m - w + 1),
            (if hsw : start + w ≤ m then
              Finset.univ.filter fun u : Fin m → Bool ↦
                (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = true).card <
                  ⌈(w : ℝ) / 10⌉₊
            else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.range (m - w + 1),
              Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun start _ ↦ ?_
          split_ifs with hsw
          · exact card_bad_window_le hw start hsw
          · simp
        _ = (m - w + 1) * Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) := by simp
    have hmw : ((m - w + 1 : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_add, Nat.cast_sub hwm, Nat.cast_one]
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw
      linarith
    have hfl : (Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2) := Nat.floor_le (by positivity)
    calc
      (bad₁.card : ℝ) ≤ ((m - w + 1 : ℕ) : ℝ) *
          (Nat.floor ((2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2)) : ℝ) := by exact_mod_cast h1
      _ ≤ (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) - (w : ℝ) / 2) :=
        mul_le_mul hmw hfl (by positivity) (by positivity)
      _ = ((m : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2)) * (2 : ℝ) ^ m := by
        have heq : (m : ℝ) - (w : ℝ) / 2 = -(w : ℝ) / 2 + (m : ℝ) := by ring
        rw [heq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        ring
      _ ≤ (1 / 8) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hprob (by positivity)
      _ = (2 : ℝ) ^ m / 8 := by ring
  have hS_ge : (2 : ℝ) ^ m / 2 ≤ (S.card : ℝ) := by
    have hun_le : ((bad₁ ∪ bad₀).card : ℝ) ≤ (2 : ℝ) ^ m / 4 := by
      have hc : (bad₁ ∪ bad₀).card ≤ bad₁.card + bad₁.card :=
        (Finset.card_union_le bad₁ bad₀).trans (by rw [Finset.card_map])
      have hcr : ((bad₁ ∪ bad₀).card : ℝ) ≤ (bad₁.card : ℝ) + (bad₁.card : ℝ) := by
        exact_mod_cast hc
      linarith
    have huniv_r : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
      simp
    have hsub_u : bad₁ ∪ bad₀ ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff : (S.card : ℝ) =
        ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) - ((bad₁ ∪ bad₀).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_u,
        Nat.cast_sub (Finset.card_le_card hsub_u)]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
  set C := greedyFracDeletionCode ℓ S
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by nlinarith)
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have h2ℓ : m + 1 ≤ 2 * ℓ := by
    have hlt_r : (m : ℝ) < 2 * (ℓ : ℝ) := by
      have h1 : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      nlinarith
    have hlt_n : m < 2 * ℓ := by exact_mod_cast hlt_r
    omega
  have hpack : S.card ≤ C.card * (m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ)) := by
    refine card_le_card_greedyFracDeletionCode_mul hℓm S fun v _ ↦ ?_
    have hle_univ : (S.filter fun u ↦ ℓ ≤ wordLcsLen v u).card ≤
        (Finset.univ.filter fun u : Fin m → Bool ↦ ℓ ≤ wordLcsLen v u).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    refine hle_univ.trans ((card_filter_le_wordLcsLen_le hℓ_pos v).trans
      (Nat.mul_le_mul_left _ ?_))
    rw [Fintype.card_bool]
    refine (superseqCountSum_two_le hℓ_pos hℓm h2ℓ).trans (Nat.mul_le_mul_left _ ?_)
    have hm1' : m = (m - 1) + 1 := by omega
    have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
    conv_rhs => rw [hm1', hℓ1]
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  have hS_pos : 1 ≤ S.card := by
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_ge
    have hn : 0 < S.card := by exact_mod_cast this
    omega
  have hC_pos : 1 ≤ C.card := by
    by_contra h0
    have hC0 : C.card = 0 := by omega
    rw [hC0, zero_mul] at hpack
    omega
  refine ⟨C, Finset.card_pos.mp hC_pos, ?_,
    isFracDeletionCode_greedyFracDeletionCode (by linarith) hℓm le_rfl S, ?_⟩
  · intro u hu start hsw
    have huS := greedyFracDeletionCode_subset hℓm S hu
    rcases Finset.mem_sdiff.mp huS with ⟨_, hnot_un⟩
    rw [Finset.mem_union, not_or] at hnot_un
    constructor
    · by_contra hlt; push Not at hlt
      refine hnot_un.1 (Finset.mem_biUnion.mpr ⟨start, Finset.mem_range.mpr (by omega), ?_⟩)
      simp only [hsw, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · by_contra hlt; push Not at hlt
      apply hnot_un.2
      rw [Finset.mem_map]
      refine ⟨flip u, Finset.mem_biUnion.mpr ⟨start, Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simp only [hsw, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_f : (Finset.univ.filter fun j : Fin w ↦ (flip u) ⟨start + j.1, by omega⟩ = true) =
            (Finset.univ.filter fun j : Fin w ↦ u ⟨start + j.1, by omega⟩ = false) := by
          ext j; rw [Finset.mem_filter, Finset.mem_filter]
          exact and_congr_right fun _ ↦ by change (!u _) = true ↔ _; simp
        rwa [heq_f]
      · funext i; exact Bool.not_not (u i)
  · have hch := choose_ceil_one_sub_le_two_rpow m hδ0 hδ1.le
    have hsub_le : ((m - ℓ + 1 : ℕ) : ℝ) ≤ δ * (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hℓm, Nat.cast_one]
      have h1 : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      linarith
    have hB_le : ((m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ) : ℕ) : ℝ) ≤
        (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hsq : (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ) ≤
          (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
        calc
          (m.choose ℓ : ℝ) * (m.choose ℓ : ℝ)
              ≤ (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) *
                  (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) :=
            mul_self_le_mul_self (by positivity) hch
          _ = (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
      calc
        (m.choose ℓ : ℝ) * (((m - ℓ + 1 : ℕ) : ℝ) * (m.choose ℓ : ℝ))
            = ((m - ℓ + 1 : ℕ) : ℝ) * ((m.choose ℓ : ℝ) * (m.choose ℓ : ℝ)) := by ring
        _ ≤ (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) :=
          mul_le_mul hsub_le hsq (by positivity) (by positivity)
    have hpack_r : (2 : ℝ) ^ (m : ℝ) / 2 ≤
        (C.card : ℝ) * ((δ * (m : ℝ) + 1) *
          (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ)) := by
      rw [Real.rpow_natCast]
      have hp : (S.card : ℝ) ≤
          (C.card : ℝ) * ((m.choose ℓ * ((m - ℓ + 1) * m.choose ℓ) : ℕ) : ℝ) := by
        exact_mod_cast hpack
      exact hS_ge.trans (hp.trans (mul_le_mul_of_nonneg_left hB_le (by positivity)))
    rw [blockCodeRate_of_card_two Fintype.card_bool, le_div_iff₀ hm_pos]
    have hdiv : (2 : ℝ) ^ ((m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - 1) /
        (δ * (m : ℝ) + 1) ≤ (C.card : ℝ) := by
      have h2 : (2 : ℝ) ^ ((m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - 1) =
          ((2 : ℝ) ^ (m : ℝ) / 2) /
            (2 : ℝ) ^ (2 * (m : ℝ) * Real.qaryEntropyBase 2 δ) := by
        rw [show (2 : ℝ) ^ (m : ℝ) / 2 = (2 : ℝ) ^ (m : ℝ) / (2 : ℝ) ^ (1 : ℝ) by norm_num,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h2, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hdiv
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hgoal : (1 - 2 * Real.qaryEntropyBase 2 δ -
        (Real.logb 2 (δ * (m : ℝ) + 1) + 1) / (m : ℝ)) * (m : ℝ) =
        (m : ℝ) - 2 * (m : ℝ) * Real.qaryEntropyBase 2 δ - 1 -
          Real.logb 2 (δ * (m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
      ring
    linarith

end WindowDenseCodes

end TauCeti
