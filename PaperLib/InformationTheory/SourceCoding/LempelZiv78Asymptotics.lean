module

public import PaperLib.InformationTheory.SourceCoding.LempelZiv78
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Sublinearity of the Lempel–Ziv (LZ78) Phrase Count

This module derives non-asymptotic upper bounds and the uniform sublinear convergence rate
`lz78Count xs / xs.length → 0` for incremental LZ78 parsing over arbitrary finite alphabets:

1. **Block-cutoff phrase bound**: `PaperLib.InformationTheory.lz78Count_le_cutoff` partitions
   `lz78Blocks xs` at any threshold `L ≥ 1` into long blocks (`≥ L`) and distinct nonempty short
   phrases (`< L`).
2. **Unary / singleton-alphabet square-root bound**:
   `PaperLib.InformationTheory.lz78Count_le_sqrt_add_one` gives
   `lz78Count xs ≤ 2 * Nat.sqrt xs.length + 1` when `Fintype.card α ≤ 1`.
3. **Logarithmic Ziv–Lempel upper bound**: `PaperLib.InformationTheory.lz78Count_le_mul_div_log`
   proves `lz78Count xs ≤ (4 * log |α| + 3) * n / log n` whenever `2 ≤ |α|` and `|α| ^ 2 ≤ n`.
4. **Uniform sublinearity**: `PaperLib.InformationTheory.tendsto_lz78Count_div_atTop` and
   `PaperLib.InformationTheory.tendsto_lz78Count_div_ofFn` establish `C(x^n) / n → 0` uniformly
   over all sequences of length `n` and along infinite streams.

## Main declarations

* `PaperLib.InformationTheory.lz78Count_le_cutoff`
* `PaperLib.InformationTheory.lz78Count_le_sqrt_add_one`
* `PaperLib.InformationTheory.lz78Count_le_mul_div_log`
* `PaperLib.InformationTheory.tendsto_lz78Count_div_atTop`
* `PaperLib.InformationTheory.tendsto_lz78Count_div_ofFn`
-/

public section

namespace PaperLib.InformationTheory

open scoped Topology

section PhraseCountBounds

variable {α : Type*}

private lemma sum_length_blocks [DecidableEq α] (xs : List α) :
    ∑ b : Fin (lz78Blocks xs).length, (lz78Blocks xs)[b.1].length = xs.length := by
  have hsum : (∑ b : Fin (lz78Blocks xs).length, (lz78Blocks xs)[b.1].length) =
      (lz78Blocks xs).flatten.length := by
    rw [List.length_flatten, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  simpa using hsum

/-- Cutoff upper bound on the LZ78 dictionary size `lz78Count xs`: for any block threshold
`1 ≤ L`, at most `xs.length / L` blocks have length `≥ L`, and at most
`∑ ℓ ∈ Finset.Ico 1 L, |α| ^ ℓ + 1` blocks have length `< L`. -/
theorem lz78Count_le_cutoff [Fintype α] [DecidableEq α] (xs : List α) {L : ℕ} (hL : 1 ≤ L) :
    lz78Count xs ≤ xs.length / L + (∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ) + 1 := by
  classical
  let B := lz78Blocks xs
  let longB : Finset (Fin B.length) :=
    Finset.univ.filter fun b : Fin B.length ↦ L ≤ B[b.1].length
  let shortB : Finset (Fin B.length) :=
    Finset.univ.filter fun b : Fin B.length ↦ B[b.1].length < L
  have hpart : (Finset.univ : Finset (Fin B.length)).card = longB.card + shortB.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun b : Fin B.length ↦ L ≤ B[b.1].length)]
    congr 2
    ext b
    simp [shortB, not_le]
  have hlong_card : longB.card ≤ xs.length / L := by
    rw [Nat.le_div_iff_mul_le hL, mul_comm]
    calc
      L * longB.card = ∑ _ ∈ longB, L := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ b ∈ longB, B[b.1].length :=
        Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
      _ ≤ ∑ b : Fin B.length, B[b.1].length :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = xs.length := sum_length_blocks xs
  let shortPhrases : Finset (Fin (lz78Phrases xs).length) :=
    Finset.univ.filter fun b : Fin (lz78Phrases xs).length ↦ (lz78Phrases xs)[b.1].length < L
  have hshortB_le : shortB.card ≤ shortPhrases.card + 1 := by
    let g : Fin B.length → Option (Fin (lz78Phrases xs).length) := fun b ↦
      if h : b.1 < (lz78Phrases xs).length then some ⟨b.1, h⟩ else none
    have hg_mem : ∀ b ∈ shortB, g b ∈ (shortPhrases.image some ∪ {none}) := by
      intro b hb
      have hblen : B[b.1].length < L := (Finset.mem_filter.mp hb).2
      by_cases hlt : b.1 < (lz78Phrases xs).length
      · have hB_eq : B[b.1] = (lz78Phrases xs)[b.1] := by
          simp [B, lz78Blocks_def, List.getElem_append_left hlt]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨b.1, hlt⟩, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hB_eq] using hblen⟩
        · simp [g, hlt]
      · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
        simp [g, hlt]
    have hg_inj : Set.InjOn g shortB := by
      intro b₁ _ b₂ _ heq
      dsimp [g] at heq
      split_ifs at heq with h₁ h₂
      · exact Fin.ext (by simpa using congrArg Fin.val (Option.some.inj heq))
      · have hb₁_eq : b₁.1 = (lz78Phrases xs).length := by
          have := b₁.2
          simp [B, lz78Blocks_def] at this
          omega
        have hb₂_eq : b₂.1 = (lz78Phrases xs).length := by
          have := b₂.2
          simp [B, lz78Blocks_def] at this
          omega
        exact Fin.ext (hb₁_eq.trans hb₂_eq.symm)
    calc
      shortB.card ≤ (shortPhrases.image some ∪ {none}).card :=
        Finset.card_le_card_of_injOn g hg_mem hg_inj
      _ ≤ (shortPhrases.image some).card + ({none} : Finset (Option _)).card :=
        Finset.card_union_le _ _
      _ ≤ shortPhrases.card + 1 := Nat.add_le_add Finset.card_image_le (by simp)
  have hshortPhrases : shortPhrases.card ≤ ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ := by
    let enc : Fin (lz78Phrases xs).length → Σ ℓ : ℕ, (Fin ℓ → α) := fun b ↦
      ⟨(lz78Phrases xs)[b.1].length, fun j ↦ (lz78Phrases xs)[b.1][j.1]⟩
    let target : Finset (Σ ℓ : ℕ, (Fin ℓ → α)) :=
      (Finset.Ico 1 L).sigma fun _ ↦ Finset.univ
    have henc_mem : ∀ b ∈ shortPhrases, enc b ∈ target := by
      intro b hb
      have hblen : (lz78Phrases xs)[b.1].length < L := (Finset.mem_filter.mp hb).2
      have hne : (lz78Phrases xs)[b.1] ≠ [] :=
        ne_nil_of_mem_lz78Phrases (List.getElem_mem b.2)
      have hpos : 1 ≤ (lz78Phrases xs)[b.1].length := List.length_pos_of_ne_nil hne
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hblen⟩, Finset.mem_univ _⟩
    have henc_inj : Set.InjOn enc shortPhrases := by
      intro b₁ _ b₂ _ heq
      have hlist : List.ofFn (enc b₁).2 = List.ofFn (enc b₂).2 := by
        cases h : enc b₁
        cases h' : enc b₂
        rw [h, h'] at heq
        cases heq
        rfl
      have hget : (lz78Phrases xs)[b₁.1] = (lz78Phrases xs)[b₂.1] := by
        simpa [enc] using hlist
      exact Fin.ext ((lz78Phrases_nodup xs).getElem_inj_iff.mp hget)
    calc
      shortPhrases.card ≤ target.card := Finset.card_le_card_of_injOn enc henc_mem henc_inj
      _ = ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ := by
        simp [target, Finset.card_sigma]
  have hcount : lz78Count xs = (Finset.univ : Finset (Fin B.length)).card := by
    simp [B]
  rw [hcount, hpart]
  omega

private lemma sum_pow_Ico_le_pow {A L : ℕ} (hA : 2 ≤ A) :
    ∑ ℓ ∈ Finset.Ico 1 L, A ^ ℓ ≤ A ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    by_cases hL : 1 ≤ L
    · rw [Finset.sum_Ico_succ_top hL]
      calc
        ∑ ℓ ∈ Finset.Ico 1 L, A ^ ℓ + A ^ L ≤ A ^ L + A ^ L := Nat.add_le_add_right ih _
        _ = 2 * A ^ L := by ring
        _ ≤ A * A ^ L := Nat.mul_le_mul_right _ hA
        _ = A ^ (L + 1) := by rw [pow_succ']
    · have hL0 : L = 0 := by omega
      subst hL0
      simp

/-- Square-root upper bound on `lz78Count xs` when the alphabet has at most one symbol. -/
theorem lz78Count_le_sqrt_add_one [Fintype α] [DecidableEq α] (xs : List α)
    (hα : Fintype.card α ≤ 1) :
    lz78Count xs ≤ 2 * Nat.sqrt xs.length + 1 := by
  let L := Nat.sqrt xs.length + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hcut := lz78Count_le_cutoff xs hL
  have hlt : xs.length < L * L := by
    simpa [sq, L] using Nat.lt_succ_sqrt' xs.length
  have hdiv : xs.length / L ≤ Nat.sqrt xs.length := by
    have hlt_div : xs.length / L < L := Nat.div_lt_of_lt_mul hlt
    omega
  have hsum : ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ ≤ Nat.sqrt xs.length := by
    calc
      ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ
        ≤ ∑ _ ∈ Finset.Ico 1 L, 1 := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          simpa using Nat.pow_le_pow_left hα ℓ
      _ = L - 1 := by simp
      _ = Nat.sqrt xs.length := by omega
  omega

/-- Non-asymptotic $O(n / \log n)$ upper bound on `lz78Count xs` over any finite alphabet of size
at least `2` when `|α| ^ 2 ≤ xs.length`. -/
theorem lz78Count_le_mul_div_log [Fintype α] [DecidableEq α] (xs : List α)
    (hα : 2 ≤ Fintype.card α) (hn : (Fintype.card α) ^ 2 ≤ xs.length) :
    (lz78Count xs : ℝ) ≤
      (4 * Real.log (Fintype.card α : ℝ) + 3) * (xs.length : ℝ) / Real.log (xs.length : ℝ) := by
  let A := Fintype.card α
  let n := xs.length
  let L := Nat.log A n / 2
  have hA_gt1 : 1 < A := by dsimp [A]; omega
  have hA_gt1R : (1 : ℝ) < (A : ℝ) := by exact_mod_cast hA_gt1
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA_gt1R
  have hn4 : 4 ≤ n := by
    have h4 : 2 ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by dsimp [A]; exact hα) 2
    dsimp [n, A] at *
    omega
  have hn_pos : 0 < n := by omega
  have hn_gt1R : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1R
  have hlog_ge2 : 2 ≤ Nat.log A n := Nat.le_log_of_pow_le hA_gt1 hn
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcut : lz78Count xs ≤ n / L + A ^ L + 1 := by
    have h0 : lz78Count xs ≤ n / L + (∑ ℓ ∈ Finset.Ico 1 L, A ^ ℓ) + 1 :=
      lz78Count_le_cutoff xs hL
    have h1 := sum_pow_Ico_le_pow (A := A) (L := L) hα
    omega
  have hcutR : (lz78Count xs : ℝ) ≤ (n : ℝ) / (L : ℝ) + (A ^ L : ℝ) + 1 := by
    have h0 : (lz78Count xs : ℝ) ≤ ((n / L + A ^ L + 1 : ℕ) : ℝ) := by exact_mod_cast hcut
    push_cast at h0
    have hdivR : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / (L : ℝ) := Nat.cast_div_le
    linarith
  have hterm1 : (n : ℝ) / (L : ℝ) ≤ 4 * Real.log (A : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    have hlt : n < A ^ (Nat.log A n + 1) := Nat.lt_pow_succ_log_self hA_gt1 n
    have hltR : (n : ℝ) < (A : ℝ) ^ (Nat.log A n + 1) := by exact_mod_cast hlt
    have hlog_lt : Real.log (n : ℝ) < ((Nat.log A n + 1 : ℕ) : ℝ) * Real.log (A : ℝ) := by
      have h := Real.log_lt_log hn_posR hltR
      rwa [Real.log_pow] at h
    have hlog_nat : Nat.log A n + 1 ≤ 4 * L := by dsimp [L]; omega
    have hlog_le : Real.log (n : ℝ) ≤ 4 * (L : ℝ) * Real.log (A : ℝ) := by
      have hcast : ((Nat.log A n + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
        simpa using (show ((Nat.log A n + 1 : ℕ) : ℝ) ≤ ((4 * L : ℕ) : ℝ) from by
          exact_mod_cast hlog_nat)
      exact hlog_lt.le.trans (mul_le_mul_of_nonneg_right hcast hlogA_pos.le)
    rw [div_le_div_iff₀ hL_posR hlogn_pos]
    calc
      (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (4 * (L : ℝ) * Real.log (A : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le hn_posR.le
      _ = 4 * Real.log (A : ℝ) * (n : ℝ) * (L : ℝ) := by ring
  have hterm2 : (A ^ L : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
    have hpow_le : A ^ (2 * L) ≤ n := by
      have h1 : A ^ (2 * L) ≤ A ^ Nat.log A n :=
        Nat.pow_le_pow_right (by omega : 0 < A) (by dsimp [L]; omega)
      exact h1.trans (Nat.pow_log_le_self A hn_pos.ne')
    have hsq_le : ((A ^ L : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hcast : ((A ^ L) ^ 2 : ℕ) ≤ n := by
        simpa [pow_mul'] using hpow_le
      exact_mod_cast hcast
    have hAL_le_sqrt : ((A ^ L : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
    have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_posR.le
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        calc
          Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
          _ = Real.log (Real.sqrt (n : ℝ)) + Real.log (Real.sqrt (n : ℝ)) :=
            Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne'
          _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by ring
      have hsub := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_posR.le
      calc
        Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sqrt hsqrt_pos.le
        _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) := by rw [hsq]
    have hAL' : (A ^ L : ℝ) ≤ Real.sqrt (n : ℝ) := by exact_mod_cast hAL_le_sqrt
    exact hAL'.trans hsqrt_le
  have hterm3 : (1 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos, one_mul]
    linarith [Real.log_le_sub_one_of_pos hn_posR]
  have hrhs :
      (4 * Real.log (A : ℝ) + 3) * (n : ℝ) / Real.log (n : ℝ) =
        4 * Real.log (A : ℝ) * (n : ℝ) / Real.log (n : ℝ) +
          2 * (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) := by
    ring
  change (lz78Count xs : ℝ) ≤ (4 * Real.log (A : ℝ) + 3) * (n : ℝ) / Real.log (n : ℝ)
  rw [hrhs]
  linarith

/-- Uniform sublinearity of the LZ78 dictionary size over all finite-alphabet sequences:
for every `ε > 0`, there exists `N` such that `lz78Count xs / xs.length < ε` for all sequences
`xs : List α` of length `N ≤ xs.length`. -/
theorem tendsto_lz78Count_div_atTop [Finite α] [DecidableEq α] :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ xs : List α, N ≤ xs.length → (lz78Count xs : ℝ) / (xs.length : ℝ) < ε := by
  let _instF : Fintype α := Fintype.ofFinite α
  intro ε hε
  by_cases hα : Fintype.card α ≤ 1
  · refine ⟨max 1 (Nat.ceil ((3 / ε) ^ 2) + 1), fun xs hxs ↦ ?_⟩
    have hn_pos : 0 < xs.length := by omega
    have hn_posR : (0 : ℝ) < (xs.length : ℝ) := by exact_mod_cast hn_pos
    have hsqrt_ge1 : 1 ≤ Nat.sqrt xs.length := Nat.sqrt_pos.mpr hn_pos
    have hcount := lz78Count_le_sqrt_add_one xs hα
    have hle3 : (lz78Count xs : ℝ) ≤ 3 * (Nat.sqrt xs.length : ℝ) := by
      have hcast : (lz78Count xs : ℝ) ≤ ((2 * Nat.sqrt xs.length + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcount
      have hge1R : (1 : ℝ) ≤ (Nat.sqrt xs.length : ℝ) := by exact_mod_cast hsqrt_ge1
      push_cast at hcast
      linarith
    have hsqrt_le : (Nat.sqrt xs.length : ℝ) ≤ Real.sqrt (xs.length : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hsq : (Nat.sqrt xs.length) ^ 2 ≤ xs.length := by
        simpa [sq] using Nat.sqrt_le xs.length
      exact_mod_cast hsq
    have hsqrt_pos : 0 < Real.sqrt (xs.length : ℝ) := Real.sqrt_pos.mpr hn_posR
    have hn_gt : (3 / ε) ^ 2 < (xs.length : ℝ) := by
      have hceil : (3 / ε) ^ 2 ≤ (Nat.ceil ((3 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hltN : Nat.ceil ((3 / ε) ^ 2) < xs.length := by omega
      have hltR : (Nat.ceil ((3 / ε) ^ 2) : ℝ) < (xs.length : ℝ) := by exact_mod_cast hltN
      linarith
    have h3_lt : 3 / ε < Real.sqrt (xs.length : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hn_gt
    have hdiv_lt : 3 / Real.sqrt (xs.length : ℝ) < ε := by
      rw [div_lt_iff₀ hsqrt_pos]
      have h := (div_lt_iff₀ hε).mp h3_lt
      linarith
    have hsq : Real.sqrt (xs.length : ℝ) * Real.sqrt (xs.length : ℝ) = (xs.length : ℝ) :=
      Real.mul_self_sqrt hn_posR.le
    calc
      (lz78Count xs : ℝ) / (xs.length : ℝ)
        ≤ (3 * Real.sqrt (xs.length : ℝ)) /
            (Real.sqrt (xs.length : ℝ) * Real.sqrt (xs.length : ℝ)) := by
          rw [hsq]
          exact div_le_div_of_nonneg_right (hle3.trans (by linarith)) hn_posR.le
      _ = 3 / Real.sqrt (xs.length : ℝ) := by
          rw [mul_div_mul_right _ _ hsqrt_pos.ne']
      _ < ε := hdiv_lt
  · have hα2 : 2 ≤ Fintype.card α := by omega
    let C : ℝ := 4 * Real.log (Fintype.card α : ℝ) + 3
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (Real.tendsto_log_atTop.eventually_gt_atTop (C / ε))
    let N₁ : ℕ := Nat.ceil (max M 2)
    refine ⟨max ((Fintype.card α) ^ 2) N₁, fun xs hxs ↦ ?_⟩
    have hn_sq : (Fintype.card α) ^ 2 ≤ xs.length := (le_max_left _ _).trans hxs
    have hn_N1 : N₁ ≤ xs.length := (le_max_right _ _).trans hxs
    have hn_ge2 : (2 : ℝ) ≤ (xs.length : ℝ) := by
      have hceil : max M 2 ≤ (N₁ : ℝ) := Nat.le_ceil _
      have hcast : (N₁ : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hn_N1
      linarith [le_max_right M 2]
    have hn_geM : M ≤ (xs.length : ℝ) := by
      have hceil : max M 2 ≤ (N₁ : ℝ) := Nat.le_ceil _
      have hcast : (N₁ : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hn_N1
      linarith [le_max_left M 2]
    have hn_posR : (0 : ℝ) < (xs.length : ℝ) := by linarith
    have hlog_gt : C / ε < Real.log (xs.length : ℝ) := hM (xs.length : ℝ) hn_geM
    have hlog_pos : 0 < Real.log (xs.length : ℝ) := Real.log_pos (by linarith)
    have hbound := lz78Count_le_mul_div_log xs hα2 hn_sq
    have hdiv_le : (lz78Count xs : ℝ) / (xs.length : ℝ) ≤ C / Real.log (xs.length : ℝ) := by
      rw [div_le_iff₀ hn_posR]
      calc
        (lz78Count xs : ℝ) ≤ C * (xs.length : ℝ) / Real.log (xs.length : ℝ) := hbound
        _ = C / Real.log (xs.length : ℝ) * (xs.length : ℝ) := by ring
    have hC_lt : C / Real.log (xs.length : ℝ) < ε := by
      rw [div_lt_iff₀ hlog_pos]
      have h := (div_lt_iff₀ hε).mp hlog_gt
      linarith
    exact hdiv_le.trans_lt hC_lt

/-- Along any infinite stream `x : ℕ → α` over a finite alphabet, the normalized LZ78 dictionary
size `lz78Count (x^n) / n` converges to `0`. -/
theorem tendsto_lz78Count_div_ofFn [Finite α] [DecidableEq α] (x : ℕ → α) :
    Filter.Tendsto
      (fun n : ℕ ↦ (lz78Count (List.ofFn (fun i : Fin n ↦ x i.1)) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := tendsto_lz78Count_div_atTop (α := α) ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hlen : (List.ofFn (fun i : Fin n ↦ x i.1)).length = n := List.length_ofFn
  have hlt := hN (List.ofFn (fun i : Fin n ↦ x i.1)) (by simpa [hlen] using hnN)
  have hnonneg : 0 ≤ (lz78Count (List.ofFn (fun i : Fin n ↦ x i.1)) : ℝ) / (n : ℝ) := by positivity
  rw [hlen] at hlt
  simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hlt

end PhraseCountBounds

end PaperLib.InformationTheory
