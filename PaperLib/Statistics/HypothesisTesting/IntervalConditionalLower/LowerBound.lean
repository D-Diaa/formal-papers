/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HypothesisTesting.IntervalConditionalLower.Mixture
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Transcript Indistinguishability and Lower Bound for Interval Conditional Uniformity Testing

Formalization of the multi-scale transcript indistinguishability theorem for bounded deterministic
adaptive interval-conditional strategies (`d_TV(Λ_T(S, U_N), Λ̄_T) ≤ 1 / 10`), the main
`Ω(log N / log log N)` expected-query lower bound for randomized interval-conditional uniformity
testers (Canonne, Ron, and Servedio, 2015), and the base-`2` logarithm reformulation, proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Statistics.HypothesisTesting.scaleMixtureTranscript`: scale-`j` mixture transcript
  distribution `Λ̄_{T, j}`.
- `PaperLib.Statistics.HypothesisTesting.fullMixtureTranscript`: full multi-scale mixture
  transcript distribution `Λ̄_T`.
- `PaperLib.Statistics.HypothesisTesting.epsZero`,
  `PaperLib.Statistics.HypothesisTesting.lowerConst`,
  `PaperLib.Statistics.HypothesisTesting.minAlphabetSize`: explicit threshold constants `1 / 8`,
  `1 / 7200`, and `8 * 28800 ^ 20`.

## Main results

- `PaperLib.Statistics.HypothesisTesting.finiteTVDist_transcriptDist_uniformFin_le`: transcript
  indistinguishability `d_TV(Λ_T(S, U_N), Λ̄_T) ≤ 1 / 10`.
- `PaperLib.Statistics.HypothesisTesting.interval_cond_uniformity_lower_bound`: main
  `Ω(ln N / ln ln N)` expected-query lower bound for randomized interval-conditional testers.
- `PaperLib.Statistics.HypothesisTesting.interval_cond_uniformity_worst_case_lower_bound`:
  worst-case expected-query lower bound corollary.
- `PaperLib.Statistics.HypothesisTesting.interval_cond_uniformity_lower_bound_logb2`: base-`2`
  logarithm reformulation.

## References

- C. L. Canonne, D. Ron, and R. A. Servedio, *Testing probability distributions using conditional
  samples*, SIAM J. Comput. 44(3), 540–616, 2015.
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, New York, 2009,
  DOI `10.1007/b13794`.
- B. Yu, *Assouad, Fano, and Le Cam*, in *Festschrift for Lucien Le Cam*, Springer, 1997,
  DOI `10.1007/978-1-4612-1880-7_29`.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace PaperLib.Statistics.HypothesisTesting

/-! ### 4. Transcript Indistinguishability and Main Lower Bound -/

/-- Scale-`j` mixture transcript distribution
`Λ̄_{T, j}(τ) = (N * 2^{m_j})⁻¹ ∑ s ∑ σ Λ_T(S, μ_{j, s, σ})(τ)`. -/
@[expose]
def scaleMixtureTranscript {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N) (j : ℕ)
    (τ : Fin T → Fin N) : ℝ :=
  ((1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (blockCount N T j))) *
    ∑ s : Fin N, ∑ σ : Fin (blockCount N T j) → Bool,
      transcriptDist S (blockDist N T j s σ) T τ

/-- Definitional unfolding of `scaleMixtureTranscript`. -/
theorem scaleMixtureTranscript_def {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    (j : ℕ) (τ : Fin T → Fin N) :
    scaleMixtureTranscript T S j τ =
      ((1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (blockCount N T j))) *
        ∑ s : Fin N, ∑ σ : Fin (blockCount N T j) → Bool,
          transcriptDist S (blockDist N T j s σ) T τ :=
  rfl

/-- Normalization-neutral zero preservation for `scaleMixtureTranscript`. -/
@[simp]
theorem scaleMixtureTranscript_zero {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (j : ℕ) (τ : Fin 0 → Fin N) :
    scaleMixtureTranscript 0 S j τ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [scaleMixtureTranscript_def]
  have h1 : ∀ (s : Fin N) (σ : Fin (blockCount N 0 j) → Bool),
      transcriptDist S (blockDist N 0 j s σ) 0 τ = 1 := fun _ _ ↦ by
    rw [transcriptDist_eq_prod]; simp
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact one_div_mul_cancel (by positivity)

/-- Full multi-scale mixture transcript distribution
`Λ̄_T(τ) = r⁻¹ ∑ j < r Λ̄_{T, j}(τ)`. -/
@[expose]
def fullMixtureTranscript {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    (τ : Fin T → Fin N) : ℝ :=
  ((1 : ℝ) / (scaleR T : ℝ)) * ∑ j : Fin (scaleR T), scaleMixtureTranscript T S j.val τ

/-- Definitional unfolding of `fullMixtureTranscript`. -/
theorem fullMixtureTranscript_def {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    (τ : Fin T → Fin N) :
    fullMixtureTranscript T S τ =
      ((1 : ℝ) / (scaleR T : ℝ)) * ∑ j : Fin (scaleR T), scaleMixtureTranscript T S j.val τ :=
  rfl

/-- `scaleMixtureTranscript T S j` is a finite probability distribution on `Fin T → Fin N`. -/
theorem isFiniteProbDist_scaleMixtureTranscript {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (S : DetIntervalStrategy N) :
    _root_.Statistics.IsFiniteProbDist (scaleMixtureTranscript T S j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨fun τ ↦ ?_, ?_⟩
  · refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun σ _ ↦ ?_
    exact (isFiniteProbDist_transcriptDist S
      (isFiniteProbDist_blockDist hT hN hj s σ) T).nonneg τ
  · simp only [scaleMixtureTranscript_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        ∑ s : Fin N, ∑ τ : Fin T → Fin N, ∑ σ : Fin (blockCount N T j) → Bool,
            transcriptDist S (blockDist N T j s σ) T τ =
          ∑ s : Fin N, ∑ σ : Fin (blockCount N T j) → Bool, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact (isFiniteProbDist_transcriptDist S
        (isFiniteProbDist_blockDist hT hN hj s σ) T).sum_eq_one
    rw [hswap]
    have hcard :
        ∑ _s : Fin N, ∑ _σ : Fin (blockCount N T j) → Bool, (1 : ℝ) =
          (N : ℝ) * (2 : ℝ) ^ (blockCount N T j) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    rw [hcard, one_div_mul_cancel (by positivity)]

/-- `fullMixtureTranscript T S` is a finite probability distribution on `Fin T → Fin N`. -/
theorem isFiniteProbDist_fullMixtureTranscript {N T : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (S : DetIntervalStrategy N) :
    _root_.Statistics.IsFiniteProbDist (fullMixtureTranscript T S) := by
  have hrpos : (0 : ℝ) < scaleR T := Nat.cast_pos.mpr (by have := one_le_scaleR hT; omega)
  refine ⟨fun τ ↦ ?_, ?_⟩
  · refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun j _ ↦
      (isFiniteProbDist_scaleMixtureTranscript hT hN j.isLt S).nonneg τ
  · simp only [fullMixtureTranscript_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum_j :
        ∑ j : Fin (scaleR T), ∑ τ : Fin T → Fin N, scaleMixtureTranscript T S j.val τ =
          (scaleR T : ℝ) := by
      have h1 : ∀ j : Fin (scaleR T),
          ∑ τ : Fin T → Fin N, scaleMixtureTranscript T S j.val τ = 1 :=
        fun j ↦ (isFiniteProbDist_scaleMixtureTranscript hT hN j.isLt S).sum_eq_one
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_j, one_div_mul_cancel hrpos.ne']

private theorem list_take_ofFn_castLE {α : Type*} {k T : ℕ} (hk : k ≤ T) (τ : Fin T → α)
    {i : ℕ} (hi : i ≤ k) :
    (List.ofFn τ).take i = (List.ofFn fun a : Fin k ↦ τ (Fin.castLE hk a)).take i := by
  refine List.ext_getElem ?_ fun m h1 h2 ↦ ?_
  · simp [Nat.min_eq_left (le_trans hi hk), Nat.min_eq_left hi]
  · simp [List.getElem_take, List.getElem_ofFn]

private def equivSnoc (α : Type*) (t : ℕ) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.fst p.snd
  invFun τ := (Fin.init τ, τ (Fin.last t))
  left_inv p := by
    obtain ⟨a, b⟩ := p
    exact Prod.ext (@Fin.init_snoc t (fun _ ↦ α) b a) (@Fin.snoc_last t (fun _ ↦ α) b a)
  right_inv τ := Fin.snoc_init_self τ

private theorem list_ofFn_snoc {α : Type*} {t : ℕ} (τ₀ : Fin t → α) (x : α) :
    List.ofFn (Fin.snoc τ₀ x) = List.ofFn τ₀ ++ [x] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1; ext i; exact @Fin.snoc_castSucc t (fun _ ↦ α) x τ₀ i
  · congr 1; exact @Fin.snoc_last t (fun _ ↦ α) x τ₀

private theorem list_take_ofFn_snoc {α : Type*} {t : ℕ} (τ₀ : Fin t → α) (x : α) :
    (List.ofFn (Fin.snoc τ₀ x)).take t = List.ofFn τ₀ := by
  rw [list_ofFn_snoc, List.take_left' List.length_ofFn]

/-- If `Λ_T(S, U_N)(τ) = 0`, then `τ i ∉ q_i.interval` for some `i`, so every `blockDist` and the
scale mixture assign probability `0` to `τ`. -/
theorem transcriptDist_blockDist_eq_zero_of_uniformFin_eq_zero {N T j : ℕ} [NeZero N]
    (S : DetIntervalStrategy N) (s : Fin N) (σ : Fin (blockCount N T j) → Bool)
    {τ : Fin T → Fin N} (h0 : transcriptDist S (uniformFin N) T τ = 0) :
    transcriptDist S (blockDist N T j s σ) T τ = 0 := by
  rw [transcriptDist_eq_prod] at h0 ⊢
  rw [Finset.prod_eq_zero_iff] at h0 ⊢
  rcases h0 with ⟨i, hi, hfac⟩
  refine ⟨i, hi, ?_⟩
  rw [intervalCondDist_uniformFin] at hfac
  have hnotMem : τ i ∉ (paddedQuery S ((List.ofFn τ).take i.val)).interval := by
    intro hmem
    simp only [hmem, ↓reduceIte] at hfac
    have hpos : (0 : ℝ) <
        (1 : ℝ) / ((paddedQuery S ((List.ofFn τ).take i.val)).interval.card : ℝ) := by
      have hcard := (paddedQuery S ((List.ofFn τ).take i.val)).one_le_card_interval
      positivity
    linarith
  exact intervalCondDist_eq_zero_of_notMem (blockDist N T j s σ) _ hnotMem

/-- Absolute continuity of `scaleMixtureTranscript T S j` with respect to
`transcriptDist S (uniformFin N) T`. -/
theorem scaleMixtureTranscript_eq_zero_of_uniformFin_eq_zero {N T j : ℕ} [NeZero N]
    (S : DetIntervalStrategy N) {τ : Fin T → Fin N}
    (h0 : transcriptDist S (uniformFin N) T τ = 0) :
    scaleMixtureTranscript T S j τ = 0 := by
  rw [scaleMixtureTranscript_def]
  have hsum0 : ∑ s : Fin N, ∑ σ : Fin (blockCount N T j) → Bool,
      transcriptDist S (blockDist N T j s σ) T τ = 0 :=
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun σ _ ↦
      transcriptDist_blockDist_eq_zero_of_uniformFin_eq_zero S s σ h0
  rw [hsum0, mul_zero]

/-- Step 1 helper: for fixed scale `j < r` and step pair `t' < t < T`, the probability under
`Λ_T(S, U_N)` of `|I(q_t(τ))| > K B_j ∧ d_cyc(τ_t, τ_{t'}) < 2 B_j` is at most `4 / K`. -/
private theorem near_pair_prob_le {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T) (S : DetIntervalStrategy N)
    {t' t : Fin T} (htt : t' < t) :
    (∑ τ : Fin T → Fin N,
        (if (scaleK T : ℝ) * (blockSize T j : ℝ) <
              ((paddedQuery S ((List.ofFn τ).take t.val)).interval.card : ℝ) ∧
            cyclicDist (τ t) (τ t') < 2 * blockSize T j
          then (1 : ℝ) else 0) * transcriptDist S (uniformFin N) T τ) ≤
      (4 : ℝ) / (scaleK T : ℝ) := by
  have hKpos : (0 : ℝ) < scaleK T := Nat.cast_pos.mpr (by have := scaleK_ge hT; omega)
  have hBpos : (0 : ℝ) < blockSize T j := Nat.cast_pos.mpr (blockSize_pos hT j)
  have hk1 : t.val + 1 ≤ T := Nat.succ_le_of_lt t.isLt
  let g : (Fin (t.val + 1) → Fin N) → ℝ := fun τ' ↦
    if (scaleK T : ℝ) * (blockSize T j : ℝ) <
          ((paddedQuery S ((List.ofFn τ').take t.val)).interval.card : ℝ) ∧
        cyclicDist (τ' ⟨t.val, Nat.lt_succ_self t.val⟩) (τ' ⟨t'.val, Nat.lt_succ_of_lt htt⟩) <
          2 * blockSize T j
      then 1 else 0
  have hcongr :
      ∑ τ : Fin T → Fin N,
          (if (scaleK T : ℝ) * (blockSize T j : ℝ) <
                ((paddedQuery S ((List.ofFn τ).take t.val)).interval.card : ℝ) ∧
              cyclicDist (τ t) (τ t') < 2 * blockSize T j
            then (1 : ℝ) else 0) * transcriptDist S (uniformFin N) T τ =
        ∑ τ : Fin T → Fin N,
          g (fun a : Fin (t.val + 1) ↦ τ (Fin.castLE hk1 a)) *
            transcriptDist S (uniformFin N) T τ := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have htake := list_take_ofFn_castLE hk1 τ (i := t.val) (Nat.le_succ t.val)
    have ht_eq : τ t = τ (Fin.castLE hk1 ⟨t.val, Nat.lt_succ_self t.val⟩) := rfl
    have ht'_eq : τ t' = τ (Fin.castLE hk1 ⟨t'.val, Nat.lt_succ_of_lt htt⟩) := rfl
    simp only [g, htake, ht_eq, ht'_eq]
  rw [hcongr, transcriptDist_marginal S isFiniteProbDist_uniformFin hk1 g]
  have hsnoc_sum :
      ∑ τ' : Fin (t.val + 1) → Fin N, g τ' * transcriptDist S (uniformFin N) (t.val + 1) τ' =
        ∑ τ₀ : Fin t.val → Fin N, transcriptDist S (uniformFin N) t.val τ₀ *
          (if (scaleK T : ℝ) * (blockSize T j : ℝ) <
                ((paddedQuery S (List.ofFn τ₀)).interval.card : ℝ) then
            ∑ x : Fin N, intervalCondDist (uniformFin N) (paddedQuery S (List.ofFn τ₀)) x *
              (if cyclicDist x (τ₀ ⟨t'.val, htt⟩) < 2 * blockSize T j then (1 : ℝ) else 0)
          else 0) := by
    rw [← Fintype.sum_equiv (equivSnoc (Fin N) t.val)
      (fun p ↦ g (Fin.snoc p.fst p.snd) *
        transcriptDist S (uniformFin N) (t.val + 1) (Fin.snoc p.fst p.snd))
      (fun τ' ↦ g τ' * transcriptDist S (uniformFin N) (t.val + 1) τ') (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
    have hrewrite :
        ∑ x : Fin N, g (Fin.snoc τ₀ x) *
            transcriptDist S (uniformFin N) (t.val + 1) (Fin.snoc τ₀ x) =
          ∑ x : Fin N, transcriptDist S (uniformFin N) t.val τ₀ *
            (intervalCondDist (uniformFin N) (paddedQuery S (List.ofFn τ₀)) x *
              g (Fin.snoc τ₀ x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have htd :
          transcriptDist S (uniformFin N) (t.val + 1) (Fin.snoc τ₀ x) =
            transcriptDist S (uniformFin N) t.val τ₀ *
              intervalCondDist (uniformFin N) (paddedQuery S (List.ofFn τ₀)) x := by
        rw [transcriptDist_succ, Fin.init_snoc, Fin.snoc_last]
      rw [htd]
      ring
    rw [hrewrite, ← Finset.mul_sum]
    congr 1
    by_cases hlong : (scaleK T : ℝ) * (blockSize T j : ℝ) <
        ((paddedQuery S (List.ofFn τ₀)).interval.card : ℝ)
    · simp only [hlong, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have htake : (List.ofFn (Fin.snoc τ₀ x)).take t.val = List.ofFn τ₀ :=
        list_take_ofFn_snoc τ₀ x
      have hx1 : (Fin.snoc (α := fun _ ↦ Fin N) τ₀ x) ⟨t.val, Nat.lt_succ_self t.val⟩ = x := by
        rw [show (⟨t.val, Nat.lt_succ_self t.val⟩ : Fin (t.val + 1)) = Fin.last t.val from rfl]
        exact @Fin.snoc_last t.val (fun _ ↦ Fin N) x τ₀
      have hx2 : (Fin.snoc (α := fun _ ↦ Fin N) τ₀ x) ⟨t'.val, Nat.lt_succ_of_lt htt⟩ =
          τ₀ ⟨t'.val, htt⟩ :=
        @Fin.snoc_castSucc t.val (fun _ ↦ Fin N) x τ₀ ⟨t'.val, htt⟩
      dsimp only [g]
      simp only [htake, hlong, true_and, hx1, hx2]
    · simp only [hlong, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have htake : (List.ofFn (Fin.snoc τ₀ x)).take t.val = List.ofFn τ₀ :=
        list_take_ofFn_snoc τ₀ x
      dsimp only [g]
      simp only [htake, hlong, false_and, ↓reduceIte, mul_zero]
  rw [hsnoc_sum]
  have hinner_le : ∀ τ₀ : Fin t.val → Fin N,
      (if (scaleK T : ℝ) * (blockSize T j : ℝ) <
            ((paddedQuery S (List.ofFn τ₀)).interval.card : ℝ) then
        ∑ x : Fin N, intervalCondDist (uniformFin N) (paddedQuery S (List.ofFn τ₀)) x *
          (if cyclicDist x (τ₀ ⟨t'.val, htt⟩) < 2 * blockSize T j then (1 : ℝ) else 0)
      else 0) ≤ (4 : ℝ) / (scaleK T : ℝ) := by
    intro τ₀
    split_ifs with hlong
    · let q₀ := paddedQuery S (List.ofFn τ₀)
      let y₀ := τ₀ ⟨t'.val, htt⟩
      have hqpos : (0 : ℝ) < (q₀.interval.card : ℝ) :=
        Nat.cast_pos.mpr q₀.one_le_card_interval
      have hterm_le : ∀ x : Fin N,
          intervalCondDist (uniformFin N) q₀ x *
            (if cyclicDist x y₀ < 2 * blockSize T j then (1 : ℝ) else 0) ≤
          (1 / (q₀.interval.card : ℝ)) *
            (if cyclicDist y₀ x < 2 * blockSize T j then (1 : ℝ) else 0) := by
        intro x
        rw [intervalCondDist_uniformFin q₀ x, cyclicDist_comm y₀ x]
        split_ifs with hx hcyc
        · exact le_rfl
        · simp
        · simp only [zero_mul]
          positivity
        · simp
      have hsum_x :
          ∑ x : Fin N, intervalCondDist (uniformFin N) q₀ x *
            (if cyclicDist x y₀ < 2 * blockSize T j then (1 : ℝ) else 0) ≤
          (1 / (q₀.interval.card : ℝ)) *
            ((Finset.univ.filter
              fun x : Fin N ↦ cyclicDist y₀ x < 2 * blockSize T j).card : ℝ) := by
        calc
          ∑ x : Fin N, intervalCondDist (uniformFin N) q₀ x *
              (if cyclicDist x y₀ < 2 * blockSize T j then (1 : ℝ) else 0)
            ≤ ∑ x : Fin N, (1 / (q₀.interval.card : ℝ)) *
                (if cyclicDist y₀ x < 2 * blockSize T j then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ ↦ hterm_le x
          _ = (1 / (q₀.interval.card : ℝ)) *
                ∑ x : Fin N, (if cyclicDist y₀ x < 2 * blockSize T j then (1 : ℝ) else 0) := by
              rw [← Finset.mul_sum]
          _ = (1 / (q₀.interval.card : ℝ)) *
                ((Finset.univ.filter fun x : Fin N ↦
                  cyclicDist y₀ x < 2 * blockSize T j).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_lt :
          ((Finset.univ.filter fun x : Fin N ↦ cyclicDist y₀ x < 2 * blockSize T j).card : ℝ) <
            4 * (blockSize T j : ℝ) := by
        exact_mod_cast card_cyclicDist_lt hT hN hj y₀
      calc
        ∑ x : Fin N, intervalCondDist (uniformFin N) q₀ x *
            (if cyclicDist x y₀ < 2 * blockSize T j then (1 : ℝ) else 0)
          ≤ (1 / (q₀.interval.card : ℝ)) *
              ((Finset.univ.filter fun x : Fin N ↦
                cyclicDist y₀ x < 2 * blockSize T j).card : ℝ) := hsum_x
        _ ≤ (1 / (q₀.interval.card : ℝ)) * (4 * (blockSize T j : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hcard_lt.le (by positivity)
        _ ≤ (1 / ((scaleK T : ℝ) * (blockSize T j : ℝ))) * (4 * (blockSize T j : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact one_div_le_one_div_of_le (by positivity) hlong.le
        _ = (4 : ℝ) / (scaleK T : ℝ) := by
            field_simp [hKpos.ne', hBpos.ne']
    · positivity
  have hprob := isFiniteProbDist_transcriptDist S isFiniteProbDist_uniformFin t.val
  calc
    ∑ τ₀ : Fin t.val → Fin N, transcriptDist S (uniformFin N) t.val τ₀ *
        (if (scaleK T : ℝ) * (blockSize T j : ℝ) <
              ((paddedQuery S (List.ofFn τ₀)).interval.card : ℝ) then
          ∑ x : Fin N, intervalCondDist (uniformFin N) (paddedQuery S (List.ofFn τ₀)) x *
            (if cyclicDist x (τ₀ ⟨t'.val, htt⟩) < 2 * blockSize T j then (1 : ℝ) else 0)
        else 0)
      ≤ ∑ τ₀ : Fin t.val → Fin N,
          transcriptDist S (uniformFin N) t.val τ₀ * ((4 : ℝ) / (scaleK T : ℝ)) := by
        refine Finset.sum_le_sum fun τ₀ _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hinner_le τ₀) (hprob.nonneg τ₀)
    _ = (4 : ℝ) / (scaleK T : ℝ) := by
        rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]

/-- Step 2 helper: on a good transcript `τ ∉ E_j^mid ∪ E_j^near` with positive probability under
`Λ_T(S, U_N)`, the likelihood ratio `Λ̄_{T, j}(τ) / Λ_T(S, U_N)(τ)` is at least `1 - 4 T / K`. -/
private theorem scaleMixture_div_uniformFin_ge {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T) (S : DetIntervalStrategy N)
    {τ : Fin T → Fin N} (hpos : 0 < transcriptDist S (uniformFin N) T τ)
    (hnotMid : ∀ i : Fin T,
      ¬ ((blockSize T j : ℝ) / (scaleK T : ℝ) ≤
          ((paddedQuery S ((List.ofFn τ).take i.val)).interval.card : ℝ) ∧
        ((paddedQuery S ((List.ofFn τ).take i.val)).interval.card : ℝ) ≤
          (scaleK T : ℝ) * (blockSize T j : ℝ)))
    (hnotNear : ∀ t' t : Fin T, t' < t →
      (scaleK T : ℝ) * (blockSize T j : ℝ) <
          ((paddedQuery S ((List.ofFn τ).take t.val)).interval.card : ℝ) →
      2 * blockSize T j ≤ cyclicDist (τ t) (τ t')) :
    1 - 4 * (T : ℝ) / (scaleK T : ℝ) ≤
      scaleMixtureTranscript T S j τ / transcriptDist S (uniformFin N) T τ := by
  have hK_ge : 120 ≤ scaleK T := scaleK_ge hT
  have hKpos : (0 : ℝ) < scaleK T := Nat.cast_pos.mpr (by omega)
  have hBpos : (0 : ℝ) < blockSize T j := Nat.cast_pos.mpr (blockSize_pos hT j)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let qAt : Fin T → IntervalQuery N := fun i ↦ paddedQuery S ((List.ofFn τ).take i.val)
  have hmem : ∀ i : Fin T, τ i ∈ (qAt i).interval := by
    intro i
    by_contra hnm
    have hfac0 : intervalCondDist (uniformFin N) (qAt i) (τ i) = 0 :=
      intervalCondDist_eq_zero_of_notMem (uniformFin N) (qAt i) hnm
    have htd0 : transcriptDist S (uniformFin N) T τ = 0 := by
      rw [transcriptDist_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hfac0
    linarith
  have hratio : ∀ (s : Fin N) (σ : Fin (blockCount N T j) → Bool),
      transcriptDist S (blockDist N T j s σ) T τ / transcriptDist S (uniformFin N) T τ =
        ∏ i : Fin T, blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) := by
    intro s σ
    rw [transcriptDist_eq_prod, transcriptDist_eq_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact intervalCondDist_blockDist_div_uniform s σ (qAt i) (hmem i)
  let shortSet : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦
    ((qAt i).interval.card : ℝ) < (blockSize T j : ℝ) / (scaleK T : ℝ)
  let longSet : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦
    (scaleK T : ℝ) * (blockSize T j : ℝ) < ((qAt i).interval.card : ℝ)
  have huniv_split : (Finset.univ : Finset (Fin T)) = shortSet ∪ longSet := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, shortSet, longSet, Finset.mem_filter,
      true_and, true_iff]
    by_contra hneither
    rw [not_or, not_lt, not_lt] at hneither
    exact hnotMid i hneither
  have hdisj_sl : Disjoint shortSet longSet := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [shortSet, longSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    have hle : (blockSize T j : ℝ) / (scaleK T : ℝ) ≤ (scaleK T : ℝ) * (blockSize T j : ℝ) := by
      rw [div_le_iff₀ hKpos]
      have hK2 : (1 : ℝ) ≤ (scaleK T : ℝ) * (scaleK T : ℝ) := by
        have h1 : (120 : ℝ) ≤ scaleK T := by exact_mod_cast hK_ge
        nlinarith
      nlinarith
    linarith
  let badShifts : Finset (Fin N) := shortSet.biUnion fun i ↦ boundaryShifts N T j (qAt i)
  let goodShifts : Finset (Fin N) := Finset.univ \ badShifts
  have hbad_card : (badShifts.card : ℝ) ≤ (T : ℝ) * (2 * (N : ℝ) / (scaleK T : ℝ)) := by
    have hbi_le : badShifts.card ≤ ∑ i ∈ shortSet, (boundaryShifts N T j (qAt i)).card :=
      Finset.card_biUnion_le
    have hcast : (badShifts.card : ℝ) ≤
        ∑ i ∈ shortSet, ((boundaryShifts N T j (qAt i)).card : ℝ) := by
      exact_mod_cast hbi_le
    have hterm : ∀ i ∈ shortSet,
        ((boundaryShifts N T j (qAt i)).card : ℝ) ≤ 2 * (N : ℝ) / (scaleK T : ℝ) := by
      intro i hi
      simp only [shortSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (card_boundaryShifts_lt hT hN hj hi).le
    have hshort_le : (shortSet.card : ℝ) ≤ (T : ℝ) := by
      have : shortSet.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc
      (badShifts.card : ℝ) ≤ ∑ i ∈ shortSet, ((boundaryShifts N T j (qAt i)).card : ℝ) := hcast
      _ ≤ ∑ _i ∈ shortSet, (2 * (N : ℝ) / (scaleK T : ℝ)) := Finset.sum_le_sum hterm
      _ = (shortSet.card : ℝ) * (2 * (N : ℝ) / (scaleK T : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (2 * (N : ℝ) / (scaleK T : ℝ)) :=
          mul_le_mul_of_nonneg_right hshort_le (by positivity)
  have hgood_card : (N : ℝ) * (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) ≤ (goodShifts.card : ℝ) := by
    have hsub : badShifts ⊆ Finset.univ := Finset.subset_univ _
    have hcard_eq : goodShifts.card + badShifts.card = N := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      simpa [goodShifts, Finset.card_univ, Fintype.card_fin] using this
    have hcardR : (goodShifts.card : ℝ) = (N : ℝ) - (badShifts.card : ℝ) := by
      have : (goodShifts.card : ℝ) + (badShifts.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_eq
      linarith
    have heq : (T : ℝ) * (2 * (N : ℝ) / (scaleK T : ℝ)) =
        (N : ℝ) * (2 * (T : ℝ) / (scaleK T : ℝ)) := by ring
    linarith
  have hgood_bound : ∀ s ∈ goodShifts,
      ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T ≤
        ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
          ∑ σ : Fin (blockCount N T j) → Bool,
            transcriptDist S (blockDist N T j s σ) T τ / transcriptDist S (uniformFin N) T τ := by
    intro s hs
    have hs_notBad : s ∉ badShifts := (Finset.mem_sdiff.mp hs).right
    have hshort_one : ∀ (σ : Fin (blockCount N T j) → Bool) (i : Fin T), i ∈ shortSet →
        blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) = 1 := by
      intro σ i hi
      have hs_notB : s ∉ boundaryShifts N T j (qAt i) := by
        intro hmemB
        exact hs_notBad (Finset.mem_biUnion.mpr ⟨i, hi, hmemB⟩)
      exact (blockWeight_eq_avgBlockWeight_of_notMem hT hs_notB σ (hmem i)).right
    have hlong_le : ∀ (σ : Fin (blockCount N T j) → Bool) (i : Fin T), i ∈ longSet →
        (1 + 2 / (scaleK T : ℝ))⁻¹ * blockWeight N T j s σ (τ i) ≤
          blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) := by
      intro σ i hi
      simp only [longSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have havg_le := avgBlockWeight_le_of_long hT hN hj s σ hi
      have havg_pos := avgBlockWeight_pos N T j s σ (qAt i)
      have hw_pos := (blockWeight_pos N T j s σ (τ i)).le
      have hinv : (1 + 2 / (scaleK T : ℝ))⁻¹ ≤ (avgBlockWeight N T j s σ (qAt i))⁻¹ :=
        inv_anti₀ havg_pos havg_le
      calc
        (1 + 2 / (scaleK T : ℝ))⁻¹ * blockWeight N T j s σ (τ i)
          = blockWeight N T j s σ (τ i) * (1 + 2 / (scaleK T : ℝ))⁻¹ := mul_comm _ _
        _ ≤ blockWeight N T j s σ (τ i) * (avgBlockWeight N T j s σ (qAt i))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hw_pos
        _ = blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) :=
            (div_eq_mul_inv _ _).symm
    have hprod_ge : ∀ σ : Fin (blockCount N T j) → Bool,
        ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T *
            (∏ i ∈ longSet, blockWeight N T j s σ (τ i)) ≤
          transcriptDist S (blockDist N T j s σ) T τ / transcriptDist S (uniformFin N) T τ := by
      intro σ
      rw [hratio s σ, huniv_split, Finset.prod_union hdisj_sl]
      have hprod_short :
          ∏ i ∈ shortSet, blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ hshort_one σ i hi
      rw [hprod_short, one_mul]
      have hprod_long :
          ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ longSet.card *
              (∏ i ∈ longSet, blockWeight N T j s σ (τ i)) ≤
            ∏ i ∈ longSet, blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) := by
        calc
          ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ longSet.card *
              (∏ i ∈ longSet, blockWeight N T j s σ (τ i))
            = ∏ i ∈ longSet, (1 + 2 / (scaleK T : ℝ))⁻¹ * blockWeight N T j s σ (τ i) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ ∏ i ∈ longSet, blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) := by
              have haux : ∀ (S : Finset (Fin T)), S ⊆ longSet →
                  ∏ i ∈ S, (1 + 2 / (scaleK T : ℝ))⁻¹ * blockWeight N T j s σ (τ i) ≤
                    ∏ i ∈ S, blockWeight N T j s σ (τ i) / avgBlockWeight N T j s σ (qAt i) := by
                intro S
                induction S using Finset.induction_on with
                | empty => intro _; simp
                | insert a S ha ih =>
                  intro hsub
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  have ha_mem : a ∈ longSet := hsub (Finset.mem_insert_self a S)
                  have hsub' : S ⊆ longSet := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
                  have hnonneg_tail : 0 ≤
                      ∏ i ∈ S, (1 + 2 / (scaleK T : ℝ))⁻¹ * blockWeight N T j s σ (τ i) :=
                    Finset.prod_nonneg fun i _ ↦
                      mul_nonneg (by positivity) (blockWeight_pos N T j s σ (τ i)).le
                  have hnonneg_head :
                      0 ≤ blockWeight N T j s σ (τ a) / avgBlockWeight N T j s σ (qAt a) :=
                    div_nonneg (blockWeight_pos N T j s σ (τ a)).le
                      (avgBlockWeight_pos N T j s σ (qAt a)).le
                  exact mul_le_mul (hlong_le σ a ha_mem) (ih hsub') hnonneg_tail hnonneg_head
              exact haux longSet (Finset.Subset.refl _)
      have hpow_le : ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T ≤
          ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ longSet.card := by
        have hinv_le : (1 + 2 / (scaleK T : ℝ))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]
          right
          linarith [show (0 : ℝ) < 2 / (scaleK T : ℝ) by positivity]
        have hcard_le : longSet.card ≤ T := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ longSet
        exact pow_le_pow_of_le_one (by positivity) hinv_le hcard_le
      have hprod_w_nonneg : 0 ≤ ∏ i ∈ longSet, blockWeight N T j s σ (τ i) :=
        Finset.prod_nonneg fun i _ ↦ (blockWeight_pos N T j s σ (τ i)).le
      exact le_trans (mul_le_mul_of_nonneg_right hpow_le hprod_w_nonneg) hprod_long
    let e : Fin (Fintype.card ↥longSet) ≃ ↥longSet := (Fintype.equivFin ↥longSet).symm
    let pts : Fin (Fintype.card ↥longSet) → Fin N := fun a ↦ τ (e a).val
    have hsep : ∀ a b : Fin (Fintype.card ↥longSet), a ≠ b →
        2 * blockSize T j ≤ cyclicDist (pts a) (pts b) := by
      intro a b hne
      have hab : (e a).val ≠ (e b).val := fun h ↦ hne (e.injective (Subtype.ext h))
      have ha_long : (scaleK T : ℝ) * (blockSize T j : ℝ) <
          ((qAt (e a).val).interval.card : ℝ) := by
        have hmem_a := (e a).property
        simp only [longSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_a
        exact hmem_a
      have hb_long : (scaleK T : ℝ) * (blockSize T j : ℝ) <
          ((qAt (e b).val).interval.card : ℝ) := by
        have hmem_b := (e b).property
        simp only [longSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_b
        exact hmem_b
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [cyclicDist_comm]
        exact hnotNear (e a).val (e b).val hlt hb_long
      · exact hnotNear (e b).val (e a).val hgt ha_long
    have havg_w : ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
        ∑ σ : Fin (blockCount N T j) → Bool,
          (∏ i ∈ longSet, blockWeight N T j s σ (τ i)) = 1 := by
      have hrew : ∀ σ : Fin (blockCount N T j) → Bool,
          ∏ i ∈ longSet, blockWeight N T j s σ (τ i) =
            ∏ a : Fin (Fintype.card ↥longSet), blockWeight N T j s σ (pts a) := by
        intro σ
        rw [← Finset.prod_coe_sort longSet]
        exact (Fintype.prod_equiv e (fun a ↦ blockWeight N T j s σ (pts a))
          (fun x ↦ blockWeight N T j s σ (τ x.val)) (fun _ ↦ rfl)).symm
      simp_rw [hrew]
      exact avg_prod_blockWeight_eq_one hT s pts hsep
    calc
      ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T
        = ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T *
            (((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
              ∑ σ : Fin (blockCount N T j) → Bool,
                ∏ i ∈ longSet, blockWeight N T j s σ (τ i)) := by rw [havg_w, mul_one]
      _ = ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
            ∑ σ : Fin (blockCount N T j) → Bool,
              ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T *
                ∏ i ∈ longSet, blockWeight N T j s σ (τ i) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
            ∑ σ : Fin (blockCount N T j) → Bool,
              transcriptDist S (blockDist N T j s σ) T τ / transcriptDist S (uniformFin N) T τ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hprod_ge σ)
            (by positivity)
  have hsum_s_le :
      (goodShifts.card : ℝ) * ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T ≤
        ∑ s : Fin N, ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
          ∑ σ : Fin (blockCount N T j) → Bool,
            transcriptDist S (blockDist N T j s σ) T τ / transcriptDist S (uniformFin N) T τ := by
    calc
      (goodShifts.card : ℝ) * ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T
        = ∑ _s ∈ goodShifts, ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ goodShifts, ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
            ∑ σ : Fin (blockCount N T j) → Bool,
              transcriptDist S (blockDist N T j s σ) T τ /
                transcriptDist S (uniformFin N) T τ :=
            Finset.sum_le_sum hgood_bound
      _ ≤ ∑ s : Fin N, ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
            ∑ σ : Fin (blockCount N T j) → Bool,
              transcriptDist S (blockDist N T j s σ) T τ /
                transcriptDist S (uniformFin N) T τ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodShifts) ?_
            intro s _ _
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ ?_)
            exact div_nonneg
              ((isFiniteProbDist_transcriptDist S
                (isFiniteProbDist_blockDist hT hN hj s σ) T).nonneg τ)
              hpos.le
  have hmix_eq :
      scaleMixtureTranscript T S j τ / transcriptDist S (uniformFin N) T τ =
        (1 / (N : ℝ)) * ∑ s : Fin N, ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
          ∑ σ : Fin (blockCount N T j) → Bool,
            transcriptDist S (blockDist N T j s σ) T τ / transcriptDist S (uniformFin N) T τ := by
    rw [scaleMixtureTranscript_def, mul_div_assoc]
    simp only [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
  have h1_sub_inv : 1 - 2 / (scaleK T : ℝ) ≤ (1 + 2 / (scaleK T : ℝ))⁻¹ := by
    have hpos1 : (0 : ℝ) < 1 + 2 / (scaleK T : ℝ) := by positivity
    rw [← one_div, le_div_iff₀ hpos1]
    have hprod : (1 - 2 / (scaleK T : ℝ)) * (1 + 2 / (scaleK T : ℝ)) =
        1 - (2 / (scaleK T : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg (2 / (scaleK T : ℝ))]
  have h0_sub : 0 ≤ 1 - 2 / (scaleK T : ℝ) := by
    have h120 : (120 : ℝ) ≤ scaleK T := by exact_mod_cast hK_ge
    rw [sub_nonneg, div_le_one hKpos]
    linarith
  have hbern : 1 - 2 * (T : ℝ) / (scaleK T : ℝ) ≤ ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T := by
    have h1 : (-2 : ℝ) ≤ -(2 / (scaleK T : ℝ)) := by linarith
    have hb := one_add_mul_le_pow h1 T
    rw [show 1 + -(2 / (scaleK T : ℝ)) = 1 - 2 / (scaleK T : ℝ) by ring] at hb
    have hp : (1 - 2 / (scaleK T : ℝ)) ^ T ≤ ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T :=
      pow_le_pow_left₀ h0_sub h1_sub_inv T
    linarith [show 1 + (T : ℝ) * -(2 / (scaleK T : ℝ)) = 1 - 2 * (T : ℝ) / (scaleK T : ℝ) by ring]
  have h0_subT : 0 ≤ 1 - 2 * (T : ℝ) / (scaleK T : ℝ) := by
    have hK_eq : (scaleK T : ℝ) = 120 * (T : ℝ) ^ 2 := by exact_mod_cast scaleK_def T
    have hTpos : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    rw [sub_nonneg, div_le_one hKpos, hK_eq]
    nlinarith
  have hsq : 1 - 4 * (T : ℝ) / (scaleK T : ℝ) ≤
      (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) * (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) := by
    have heq : (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) * (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) =
        1 - 4 * (T : ℝ) / (scaleK T : ℝ) + (2 * (T : ℝ) / (scaleK T : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * (T : ℝ) / (scaleK T : ℝ))]
  calc
    1 - 4 * (T : ℝ) / (scaleK T : ℝ)
      ≤ (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) * (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) := hsq
    _ ≤ (1 - 2 * (T : ℝ) / (scaleK T : ℝ)) * ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T :=
        mul_le_mul_of_nonneg_left hbern h0_subT
    _ = ((1 / (N : ℝ)) * ((N : ℝ) * (1 - 2 * (T : ℝ) / (scaleK T : ℝ)))) *
          ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T := by field_simp [hNpos.ne']
    _ ≤ ((1 / (N : ℝ)) * (goodShifts.card : ℝ)) * ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hgood_card (by positivity)
    _ = (1 / (N : ℝ)) * ((goodShifts.card : ℝ) * ((1 + 2 / (scaleK T : ℝ))⁻¹) ^ T) := by ring
    _ ≤ scaleMixtureTranscript T S j τ / transcriptDist S (uniformFin N) T τ := by
        rw [hmix_eq]
        exact mul_le_mul_of_nonneg_left hsum_s_le (by positivity)

/-- Multi-scale transcript indistinguishability (`thm:stat-ht-intcond-indist`):
for `T ≥ 1`, `N ≥ 8 M^r`, and every deterministic adaptive strategy `S`,
`d_TV(Λ_T(S, U_N), Λ̄_T) ≤ 1 / 10`. -/
theorem finiteTVDist_transcriptDist_uniformFin_le {N T : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (S : DetIntervalStrategy N) :
    _root_.Statistics.finiteTVDist (transcriptDist S (uniformFin N) T)
      (fullMixtureTranscript T S) ≤ (1 / 10 : ℝ) := by
  let p := transcriptDist S (uniformFin N) T
  have hp : _root_.Statistics.IsFiniteProbDist p :=
    isFiniteProbDist_transcriptDist S isFiniteProbDist_uniformFin T
  have hKpos : (0 : ℝ) < scaleK T := Nat.cast_pos.mpr (by have := scaleK_ge hT; omega)
  have hrpos : (0 : ℝ) < scaleR T := Nat.cast_pos.mpr (by have := one_le_scaleR hT; omega)
  let qAt : (Fin T → Fin N) → Fin T → IntervalQuery N :=
    fun τ i ↦ paddedQuery S ((List.ofFn τ).take i.val)
  let isMid : ℕ → (Fin T → Fin N) → Prop := fun j τ ↦
    ∃ i : Fin T,
      (blockSize T j : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
        ((qAt τ i).interval.card : ℝ) ≤ (scaleK T : ℝ) * (blockSize T j : ℝ)
  let isNear : ℕ → (Fin T → Fin N) → Prop := fun j τ ↦
    ∃ t' t : Fin T, t' < t ∧
      (scaleK T : ℝ) * (blockSize T j : ℝ) < ((qAt τ t).interval.card : ℝ) ∧
      cyclicDist (τ t) (τ t') < 2 * blockSize T j
  classical
  let pMid : ℕ → ℝ := fun j ↦ ∑ τ : Fin T → Fin N, if isMid j τ then p τ else 0
  let pairs : Finset (Fin T × Fin T) := Finset.univ.filter fun pr : Fin T × Fin T ↦ pr.fst < pr.snd
  have hpairs_card : (pairs.card : ℝ) ≤ (T : ℝ) ^ 2 / 2 := by
    let pairsSwap := pairs.map ⟨Prod.swap, Prod.swap_injective⟩
    have hdisj : Disjoint pairs pairsSwap := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [pairs, pairsSwap, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk] at h1 h2
      rcases h2 with ⟨⟨c, d⟩, hcd, heq⟩
      simp only [Prod.swap, Prod.mk.injEq] at heq
      simp only [Fin.lt_def] at h1 hcd
      omega
    have hcard_le : 2 * pairs.card ≤ T * T := by
      have h1 : 2 * pairs.card = (pairs ∪ pairsSwap).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]; ring
      have h2 : (pairs ∪ pairsSwap).card ≤ (Finset.univ : Finset (Fin T × Fin T)).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2
      omega
    have hcardR : (2 : ℝ) * (pairs.card : ℝ) ≤ (T : ℝ) ^ 2 := by
      have : ((2 * pairs.card : ℕ) : ℝ) ≤ ((T * T : ℕ) : ℝ) := by exact_mod_cast hcard_le
      push_cast at this
      linarith
    linarith
  have hj_bound : ∀ j : Fin (scaleR T),
      _root_.Statistics.finiteTVDist p (scaleMixtureTranscript T S j.val) ≤
        pMid j.val + 6 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by
    intro j
    have hq := isFiniteProbDist_scaleMixtureTranscript hT hN j.isLt S
    rw [_root_.Statistics.finiteTVDist_eq_sum_mul_max_zero_one_sub_div hp.nonneg
      (hp.sum_eq_one.trans hq.sum_eq_one.symm)
      (fun τ h0 ↦ scaleMixtureTranscript_eq_zero_of_uniformFin_eq_zero S h0)]
    have hnear_prob :
        (∑ τ : Fin T → Fin N, if isNear j.val τ then p τ else 0) ≤
          2 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by
      have hpoint : ∀ τ : Fin T → Fin N,
          (if isNear j.val τ then p τ else 0) ≤
            ∑ pr ∈ pairs,
              (if (scaleK T : ℝ) * (blockSize T j.val : ℝ) <
                    ((qAt τ pr.snd).interval.card : ℝ) ∧
                  cyclicDist (τ pr.snd) (τ pr.fst) < 2 * blockSize T j.val
                then (1 : ℝ) else 0) * p τ := by
        intro τ
        by_cases hn : isNear j.val τ
        · simp only [hn, ↓reduceIte]
          rcases hn with ⟨t', t, htt, hlong, hcyc⟩
          have hmem_pr : (t', t) ∈ pairs := by
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact htt
          refine Finset.single_le_sum (fun pr _ ↦ ?_) hmem_pr |>.trans_eq' ?_
          · split_ifs
            · simp [hp.nonneg τ]
            · simp
          · simp [hlong, hcyc]
        · simp only [hn, ↓reduceIte]
          refine Finset.sum_nonneg fun pr _ ↦ ?_
          split_ifs
          · simpa using hp.nonneg τ
          · simp
      calc
        (∑ τ : Fin T → Fin N, if isNear j.val τ then p τ else 0)
          ≤ ∑ τ : Fin T → Fin N, ∑ pr ∈ pairs,
              (if (scaleK T : ℝ) * (blockSize T j.val : ℝ) <
                    ((qAt τ pr.snd).interval.card : ℝ) ∧
                  cyclicDist (τ pr.snd) (τ pr.fst) < 2 * blockSize T j.val
                then (1 : ℝ) else 0) * p τ := Finset.sum_le_sum fun τ _ ↦ hpoint τ
        _ = ∑ pr ∈ pairs, ∑ τ : Fin T → Fin N,
              (if (scaleK T : ℝ) * (blockSize T j.val : ℝ) <
                    ((qAt τ pr.snd).interval.card : ℝ) ∧
                  cyclicDist (τ pr.snd) (τ pr.fst) < 2 * blockSize T j.val
                then (1 : ℝ) else 0) * p τ := Finset.sum_comm
        _ ≤ ∑ _pr ∈ pairs, ((4 : ℝ) / (scaleK T : ℝ)) := by
            refine Finset.sum_le_sum fun pr hpr ↦ ?_
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
            exact near_pair_prob_le hT hN j.isLt S hpr
        _ = (pairs.card : ℝ) * ((4 : ℝ) / (scaleK T : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((T : ℝ) ^ 2 / 2) * ((4 : ℝ) / (scaleK T : ℝ)) :=
            mul_le_mul_of_nonneg_right hpairs_card (by positivity)
        _ = 2 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by ring
    have hterm_le : ∀ τ : Fin T → Fin N,
        p τ * max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ) ≤
          (if isMid j.val τ then p τ else 0) + (if isNear j.val τ then p τ else 0) +
            p τ * (4 * (T : ℝ) / (scaleK T : ℝ)) := by
      intro τ
      have hpτ : 0 ≤ p τ := hp.nonneg τ
      have hqτ : 0 ≤ scaleMixtureTranscript T S j.val τ := hq.nonneg τ
      by_cases hp0 : p τ = 0
      · simp [hp0]
      · have hppos : 0 < p τ := lt_of_le_of_ne hpτ (Ne.symm hp0)
        by_cases hm : isMid j.val τ
        · have hmax1 : max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ) ≤ 1 := by
            have : 0 ≤ scaleMixtureTranscript T S j.val τ / p τ := div_nonneg hqτ hpτ
            exact max_le (by norm_num) (by linarith)
          have h1 : p τ * max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ) ≤ p τ :=
            mul_le_of_le_one_right hpτ hmax1
          have hn_nonneg : 0 ≤ (if isNear j.val τ then p τ else 0) := by split_ifs <;> positivity
          have h4_nonneg : 0 ≤ p τ * (4 * (T : ℝ) / (scaleK T : ℝ)) := by positivity
          simp only [hm, ↓reduceIte]
          linarith
        · by_cases hn : isNear j.val τ
          · have hmax1 : max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ) ≤ 1 := by
              have : 0 ≤ scaleMixtureTranscript T S j.val τ / p τ := div_nonneg hqτ hpτ
              exact max_le (by norm_num) (by linarith)
            have h1 : p τ * max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ) ≤ p τ :=
              mul_le_of_le_one_right hpτ hmax1
            have h4_nonneg : 0 ≤ p τ * (4 * (T : ℝ) / (scaleK T : ℝ)) := by positivity
            simp only [hm, hn, ↓reduceIte]
            linarith
          · have hnotMid : ∀ i : Fin T,
                ¬ ((blockSize T j.val : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
                  ((qAt τ i).interval.card : ℝ) ≤
                    (scaleK T : ℝ) * (blockSize T j.val : ℝ)) := by
              intro i hi; exact hm ⟨i, hi⟩
            have hnotNear : ∀ t' t : Fin T, t' < t →
                (scaleK T : ℝ) * (blockSize T j.val : ℝ) < ((qAt τ t).interval.card : ℝ) →
                2 * blockSize T j.val ≤ cyclicDist (τ t) (τ t') := by
              intro t' t htt hlong
              by_contra hlt
              exact hn ⟨t', t, htt, hlong, by omega⟩
            have hge := scaleMixture_div_uniformFin_ge hT hN j.isLt S hppos hnotMid hnotNear
            have hmax_le : max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ) ≤
                4 * (T : ℝ) / (scaleK T : ℝ) :=
              max_le (by positivity) (by linarith)
            simp only [hm, hn, ↓reduceIte, zero_add]
            exact mul_le_mul_of_nonneg_left hmax_le hpτ
    have h4T_le : 4 * (T : ℝ) / (scaleK T : ℝ) ≤ 4 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by
      have hT_le : (T : ℝ) ≤ (T : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        nlinarith
      exact div_le_div_of_nonneg_right (by linarith) hKpos.le
    calc
      ∑ τ : Fin T → Fin N, p τ * max 0 (1 - scaleMixtureTranscript T S j.val τ / p τ)
        ≤ ∑ τ : Fin T → Fin N,
            ((if isMid j.val τ then p τ else 0) + (if isNear j.val τ then p τ else 0) +
              p τ * (4 * (T : ℝ) / (scaleK T : ℝ))) :=
          Finset.sum_le_sum fun τ _ ↦ hterm_le τ
      _ = pMid j.val + (∑ τ : Fin T → Fin N, if isNear j.val τ then p τ else 0) +
            4 * (T : ℝ) / (scaleK T : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, pMid]
      _ ≤ pMid j.val + 2 * (T : ℝ) ^ 2 / (scaleK T : ℝ) +
            4 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by linarith
      _ = pMid j.val + 6 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by ring
  have hmid_sum : ∑ j : Fin (scaleR T), pMid j.val ≤ (T : ℝ) := by
    have hpoint : ∀ τ : Fin T → Fin N,
        (∑ j : Fin (scaleR T), if isMid j.val τ then (1 : ℝ) else 0) ≤ (T : ℝ) := by
      intro τ
      have h1 : ∀ j : Fin (scaleR T),
          (if isMid j.val τ then (1 : ℝ) else 0) ≤
            ∑ i : Fin T,
              if (blockSize T j.val : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
                  ((qAt τ i).interval.card : ℝ) ≤
                    (scaleK T : ℝ) * (blockSize T j.val : ℝ)
                then (1 : ℝ) else 0 := by
        intro j
        by_cases hm : isMid j.val τ
        · simp only [hm, ↓reduceIte]
          rcases hm with ⟨i, hi⟩
          refine Finset.single_le_sum (fun i' _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_univ i) |>.trans_eq' ?_
          simp [hi]
        · simp only [hm, ↓reduceIte]
          exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
      have huniq : ∀ i : Fin T,
          (∑ j : Fin (scaleR T),
            if (blockSize T j.val : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
                ((qAt τ i).interval.card : ℝ) ≤
                  (scaleK T : ℝ) * (blockSize T j.val : ℝ)
              then (1 : ℝ) else 0) ≤ 1 := by
        intro i
        let hit := Finset.univ.filter fun j : Fin (scaleR T) ↦
          (blockSize T j.val : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
            ((qAt τ i).interval.card : ℝ) ≤ (scaleK T : ℝ) * (blockSize T j.val : ℝ)
        have hle1 : hit.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
          simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          by_contra hne
          have hdisj := disjoint_scale_bands hT j₁.isLt j₂.isLt (Fin.val_ne_of_ne hne)
          exact Set.disjoint_left.mp hdisj hj₁ hj₂
        have hcardR : (hit.card : ℝ) ≤ 1 := by exact_mod_cast hle1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hcardR
      calc
        (∑ j : Fin (scaleR T), if isMid j.val τ then (1 : ℝ) else 0)
          ≤ ∑ j : Fin (scaleR T), ∑ i : Fin T,
              if (blockSize T j.val : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
                  ((qAt τ i).interval.card : ℝ) ≤ (scaleK T : ℝ) * (blockSize T j.val : ℝ)
                then (1 : ℝ) else 0 := Finset.sum_le_sum fun j _ ↦ h1 j
        _ = ∑ i : Fin T, ∑ j : Fin (scaleR T),
              if (blockSize T j.val : ℝ) / (scaleK T : ℝ) ≤ ((qAt τ i).interval.card : ℝ) ∧
                  ((qAt τ i).interval.card : ℝ) ≤ (scaleK T : ℝ) * (blockSize T j.val : ℝ)
                then (1 : ℝ) else 0 := Finset.sum_comm
        _ ≤ ∑ _i : Fin T, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ huniq i
        _ = (T : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
    calc
      ∑ j : Fin (scaleR T), pMid j.val
        = ∑ j : Fin (scaleR T), ∑ τ : Fin T → Fin N,
            p τ * (if isMid j.val τ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ τ : Fin T → Fin N, p τ * ∑ j : Fin (scaleR T),
            if isMid j.val τ then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ τ : Fin T → Fin N, p τ * (T : ℝ) :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hpoint τ) (hp.nonneg τ)
      _ = (T : ℝ) := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hmix := _root_.Statistics.finiteTVDist_mixture_right_le p
    (fun _ : Fin (scaleR T) ↦ (1 : ℝ) / (scaleR T : ℝ))
    (fun j : Fin (scaleR T) ↦ scaleMixtureTranscript T S j.val)
    (fun _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hrpos.ne'])
  have hmix_eq :
      (fun τ ↦ ∑ j : Fin (scaleR T),
        ((1 : ℝ) / (scaleR T : ℝ)) * scaleMixtureTranscript T S j.val τ) =
      fullMixtureTranscript T S := by
    ext τ
    rw [fullMixtureTranscript_def, Finset.mul_sum]
  rw [hmix_eq] at hmix
  have havg_le :
      (∑ j : Fin (scaleR T),
        ((1 : ℝ) / (scaleR T : ℝ)) *
          _root_.Statistics.finiteTVDist p (scaleMixtureTranscript T S j.val)) ≤
      (1 : ℝ) / (scaleR T : ℝ) * (T : ℝ) + 6 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by
    calc
      ∑ j : Fin (scaleR T),
          ((1 : ℝ) / (scaleR T : ℝ)) *
            _root_.Statistics.finiteTVDist p (scaleMixtureTranscript T S j.val)
        ≤ ∑ j : Fin (scaleR T),
            ((1 : ℝ) / (scaleR T : ℝ)) * (pMid j.val + 6 * (T : ℝ) ^ 2 / (scaleK T : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj_bound j) (by positivity)
      _ = (1 / (scaleR T : ℝ)) * (∑ j : Fin (scaleR T), pMid j.val) +
            6 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          field_simp [hrpos.ne']
      _ ≤ (1 : ℝ) / (scaleR T : ℝ) * (T : ℝ) + 6 * (T : ℝ) ^ 2 / (scaleK T : ℝ) := by
          have hmul_le :=
            mul_le_mul_of_nonneg_left hmid_sum (by positivity : (0 : ℝ) ≤ 1 / scaleR T)
          linarith
  have hconst_eq :
      (1 : ℝ) / (scaleR T : ℝ) * (T : ℝ) + 6 * (T : ℝ) ^ 2 / (scaleK T : ℝ) = (1 / 10 : ℝ) := by
    have hr_eq : (scaleR T : ℝ) = 20 * (T : ℝ) := by exact_mod_cast scaleR_def T
    have hK_eq : (scaleK T : ℝ) = 120 * (T : ℝ) ^ 2 := by exact_mod_cast scaleK_def T
    have hTpos : (T : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    rw [hr_eq, hK_eq]
    field_simp [hTpos]
    ring
  linarith

/-- Proximity threshold `ε₀ = 1 / 8`. -/
@[expose]
def epsZero : ℝ :=
  1 / 8

/-- Definitional unfolding of `epsZero`. -/
theorem epsZero_def : epsZero = 1 / 8 :=
  rfl

/-- Multiplicative constant `c = 1 / 7200` in the `Ω(ln N / ln ln N)` lower bound. -/
@[expose]
def lowerConst : ℝ :=
  1 / 7200

/-- Definitional unfolding of `lowerConst`. -/
theorem lowerConst_def : lowerConst = 1 / 7200 :=
  rfl

/-- Minimum alphabet size `N₀ = 8 * 28800 ^ 20`. -/
@[expose]
def minAlphabetSize : ℕ :=
  8 * 28800 ^ 20

/-- Definitional unfolding of `minAlphabetSize`. -/
theorem minAlphabetSize_def : minAlphabetSize = 8 * 28800 ^ 20 :=
  rfl

private theorem integrable_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_eq {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Volume bound: if `N ≥ N₀` and `1 ≤ T < (1 / 600) * (ln N / ln ln N)`, then `8 * M^r < N`. -/
private theorem mul_scaleM_pow_lt_of_bound {N T : ℕ} (hN : minAlphabetSize ≤ N) (hT : 1 ≤ T)
    (hT_lt : (T : ℝ) < (1 / 600 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) :
    8 * (scaleM T) ^ (scaleR T) < N := by
  have h22_le : (22 : ℕ) ≤ N := le_trans (by unfold minAlphabetSize; norm_num) hN
  have h64_le : (64 : ℕ) ≤ N := le_trans (by unfold minAlphabetSize; norm_num) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hexp1_lt : Real.exp 1 < (2.75 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3_lt : Real.exp (Real.exp 1) < (22 : ℝ) := by
    have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 3 < (2.75 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    have h4 : (2.75 : ℝ) ^ 3 < 22 := by norm_num
    linarith
  have hexp_lt_N : Real.exp (Real.exp 1) < (N : ℝ) := by
    have h22R : (22 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h22_le
    linarith
  have hexp1_lt_logN : Real.exp 1 < Real.log (N : ℝ) :=
    (Real.lt_log_iff_exp_lt hN_pos).mpr hexp_lt_N
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos 1) hexp1_lt_logN
  have hone_lt_loglogN : 1 < Real.log (Real.log (N : ℝ)) :=
    (Real.lt_log_iff_exp_lt hlogN_pos).mpr hexp1_lt_logN
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_lt_logN : (T : ℝ) < Real.log (N : ℝ) := by
    have hdiv : Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) < Real.log (N : ℝ) :=
      div_lt_self hlogN_pos hone_lt_loglogN
    linarith
  have hlogT_lt : Real.log (T : ℝ) < Real.log (Real.log (N : ℝ)) :=
    Real.log_lt_log hT_pos hT_lt_logN
  have h28800_lt : (28800 : ℝ) < Real.exp 11 := by
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp11 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2.7 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hnum : (28800 : ℝ) < (2.7 : ℝ) ^ 11 := by norm_num
    linarith
  have hlog28800_lt : Real.log (28800 : ℝ) < 11 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr h28800_lt
  have hlog8_le : Real.log (8 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    have h64R : (8 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h64_le
      linarith
    have hlog64 : Real.log ((8 : ℝ) ^ 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) h64R
    rw [Real.log_pow] at hlog64
    norm_num at hlog64
    linarith
  have hM_pos : (0 : ℝ) < (scaleM T : ℝ) := Nat.cast_pos.mpr (by have := scaleM_ge hT; omega)
  have hlhs_pos : (0 : ℝ) < ((8 * (scaleM T) ^ (scaleR T) : ℕ) : ℝ) := by
    push_cast
    exact mul_pos (by norm_num) (pow_pos hM_pos _)
  have hlog_lhs :
      Real.log ((8 * (scaleM T) ^ (scaleR T) : ℕ) : ℝ) =
        Real.log (8 : ℝ) + 20 * (T : ℝ) * (Real.log (28800 : ℝ) + 4 * Real.log (T : ℝ)) := by
    have hMeq : (scaleM T : ℝ) = (28800 : ℝ) * (T : ℝ) ^ 4 := by exact_mod_cast scaleM_eq T
    have hreq : (scaleR T : ℝ) = 20 * (T : ℝ) := by exact_mod_cast scaleR_def T
    push_cast
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hM_pos.ne'), Real.log_pow, hMeq,
      Real.log_mul (by norm_num) (pow_ne_zero 4 hT_pos.ne'), Real.log_pow, hreq]
    ring
  have hlog_lt : Real.log ((8 * (scaleM T) ^ (scaleR T) : ℕ) : ℝ) < Real.log (N : ℝ) := by
    rw [hlog_lhs]
    have hbrack : Real.log (28800 : ℝ) + 4 * Real.log (T : ℝ) <
        15 * Real.log (Real.log (N : ℝ)) := by
      linarith
    have h20T_pos : (0 : ℝ) < 20 * (T : ℝ) := by positivity
    have hterm1 : 20 * (T : ℝ) * (Real.log (28800 : ℝ) + 4 * Real.log (T : ℝ)) <
        20 * (T : ℝ) * (15 * Real.log (Real.log (N : ℝ))) :=
      mul_lt_mul_of_pos_left hbrack h20T_pos
    have hterm2 : 20 * (T : ℝ) * (15 * Real.log (Real.log (N : ℝ))) <
        (1 / 2 : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hT_lt hloglogN_pos
      have hcalc : 20 * ((1 / 600 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) *
          (15 * Real.log (Real.log (N : ℝ))) = (1 / 2 : ℝ) * Real.log (N : ℝ) := by
        field_simp [hloglogN_pos.ne']
        ring
      linarith
    linarith
  have hreal_lt : ((8 * (scaleM T) ^ (scaleR T) : ℕ) : ℝ) < (N : ℝ) :=
    (Real.log_lt_log_iff hlhs_pos hN_pos).mp hlog_lt
  exact_mod_cast hreal_lt

/-- Main interval-conditional uniformity testing lower bound (`thm:stat-ht-intcond-main`):
for every `N ≥ 8 * 28800^20`, `ε ∈ (0, 1/8]`, and randomized interval-conditional algorithm `A`
that `ε`-tests uniformity on `Fin N` with success probability at least `2 / 3`,
`eq(A, U_N) ≥ (1 / 7200) * (ln N / ln ln N)`. -/
theorem interval_cond_uniformity_lower_bound {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (hN : minAlphabetSize ≤ N) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ epsZero)
    (A : RandIntervalAlgorithm N Ω) (hA : A.TestsUniformity ε) :
    ENNReal.ofReal (lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ≤
      A.expectedQueries (uniformFin N) := by
  by_contra hlt
  rw [not_le] at hlt
  have hne_top : A.expectedQueries (uniformFin N) ≠ ⊤ := hlt.ne_top
  set Qexp : ℝ := (A.expectedQueries (uniformFin N)).toReal
  have hQ_nonneg : 0 ≤ Qexp := ENNReal.toReal_nonneg
  have hQ_eq : A.expectedQueries (uniformFin N) = ENNReal.ofReal Qexp :=
    (ENNReal.ofReal_toReal hne_top).symm
  have h22_le : (22 : ℕ) ≤ N := le_trans (by unfold minAlphabetSize; norm_num) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hexp1_lt : Real.exp 1 < (2.75 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_lt_N : Real.exp (Real.exp 1) < (N : ℝ) := by
    have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 3 < (2.75 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    have h22R : (22 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h22_le
    linarith [show (2.75 : ℝ) ^ 3 < 22 by norm_num]
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_trans (Real.exp_pos 1) ((Real.lt_log_iff_exp_lt hN_pos).mpr hexp_lt_N)
  have hone_lt_loglogN : 1 < Real.log (Real.log (N : ℝ)) :=
    (Real.lt_log_iff_exp_lt hlogN_pos).mpr ((Real.lt_log_iff_exp_lt hN_pos).mpr hexp_lt_N)
  have hbound_pos :
      0 < lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    rw [lowerConst_def]
    positivity
  have hQ_lt :
      Qexp < lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    have hof : ENNReal.ofReal Qexp <
        ENNReal.ofReal (lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) :=
      hQ_eq ▸ hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hbound_pos).mp hof
  set T : ℕ := max 1 (Nat.floor (12 * Qexp))
  have hT : 1 ≤ T := le_max_left 1 _
  have h12Q_lt : 12 * Qexp < ((T + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one (12 * Qexp)
    have hle : (Nat.floor (12 * Qexp) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (12 * Qexp))
    push_cast
    linarith
  have hN_scale : 8 * (scaleM T) ^ (scaleR T) ≤ N := by
    by_cases hfl0 : Nat.floor (12 * Qexp) = 0
    · have hT1 : T = 1 := by simp [T, hfl0]
      have hMr : 8 * (scaleM 1) ^ (scaleR 1) = minAlphabetSize := by
        simp [scaleM_eq, scaleR_def, minAlphabetSize_def]
      rw [hT1, hMr]
      exact hN
    · have hfl1 : 1 ≤ Nat.floor (12 * Qexp) := Nat.one_le_iff_ne_zero.mpr hfl0
      have hT_eq : T = Nat.floor (12 * Qexp) := by simp [T, hfl1]
      have hT_le_12Q : (T : ℝ) ≤ 12 * Qexp := by
        rw [hT_eq]
        exact Nat.floor_le (by linarith)
      have hT_lt : (T : ℝ) <
          (1 / 600 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
        have h1 :
            12 * Qexp < 12 * (lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) := by
          linarith
        rw [lowerConst_def] at h1
        linarith
      exact (mul_scaleM_pow_lt_of_bound hN hT hT_lt).le
  let Θ := Σ j : Fin (scaleR T), Fin N × (Fin (blockCount N T j.val) → Bool)
  let μθ : Θ → (Fin N → ℝ) := fun θ ↦ blockDist N T θ.fst.val θ.snd.fst θ.snd.snd
  let wθ : Θ → ℝ := fun θ ↦
    (1 : ℝ) / ((scaleR T : ℝ) * (N : ℝ) * (2 : ℝ) ^ (blockCount N T θ.fst.val))
  have hwθ_nonneg : ∀ θ : Θ, 0 ≤ wθ θ := fun _ ↦ by positivity
  have hrpos : (0 : ℝ) < scaleR T := Nat.cast_pos.mpr (by have := one_le_scaleR hT; omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hwθ_sum : ∑ θ : Θ, wθ θ = 1 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ j : Fin (scaleR T),
        (∑ p : Fin N × (Fin (blockCount N T j.val) → Bool), wθ ⟨j, p⟩) =
          (1 : ℝ) / (scaleR T : ℝ) := by
      intro j
      simp only [wθ, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hrpos.ne', hNpos.ne']
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hrpos.ne']
  have hθ_prob : ∀ θ : Θ, _root_.Statistics.IsFiniteProbDist (μθ θ) := fun θ ↦
    isFiniteProbDist_blockDist hT hN_scale θ.fst.isLt θ.snd.fst θ.snd.snd
  have hθ_rej : ∀ θ : Θ, (2 / 3 : ℝ) ≤ A.rejectProb (μθ θ) := by
    intro θ
    refine hA.right (μθ θ) (hθ_prob θ) ?_
    have h18 := one_eighth_lt_finiteTVDist_blockDist hT hN_scale θ.fst.isLt θ.snd.fst θ.snd.snd
    rw [epsZero_def] at hε1
    linarith
  have hpoint_ω : ∀ ω : Ω,
      (1 / 2 : ℝ) * (acceptProb (A.strategy ω) (uniformFin N) -
          contProb (A.strategy ω) (uniformFin N) T +
        ∑ θ : Θ, wθ θ * rejectProb (A.strategy ω) (μθ θ)) ≤ (11 / 20 : ℝ) := by
    intro ω
    let S := A.strategy ω
    let S' := truncStrategy T S
    let dec : (Fin T → Fin N) → Bool := fun τ ↦
      decide (haltOutcome S' (List.ofFn τ) = some true)
    have hdec_false : ∀ τ : Fin T → Fin N,
        dec τ = false ↔ haltOutcome S' (List.ofFn τ) = some false := by
      intro τ
      have hlen : (List.ofFn τ).length = T := List.length_ofFn
      have hne := haltOutcome_truncStrategy_ne_none T S hlen
      cases hres : haltOutcome S' (List.ofFn τ) with
      | none => exact absurd hres hne
      | some b => cases b <;> simp [dec, hres]
    have hacc_eq :
        haltProb S' (uniformFin N) T true =
          ∑ τ : Fin T → Fin N,
            if dec τ = true then transcriptDist S (uniformFin N) T τ else 0 := by
      rw [haltProb_def, transcriptDist_truncStrategy T S (uniformFin N)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp [dec]
    have hrej_eq :
        ∑ θ : Θ, wθ θ * haltProb S' (μθ θ) T false =
          ∑ τ : Fin T → Fin N,
            if dec τ = false then fullMixtureTranscript T S τ else 0 := by
      have hsum_τ :
          ∑ θ : Θ, wθ θ * haltProb S' (μθ θ) T false =
            ∑ τ : Fin T → Fin N,
              if dec τ = false then ∑ θ : Θ, wθ θ * transcriptDist S (μθ θ) T τ else 0 := by
        have h1 : ∀ θ : Θ, wθ θ * haltProb S' (μθ θ) T false =
            ∑ τ : Fin T → Fin N,
              if dec τ = false then wθ θ * transcriptDist S (μθ θ) T τ else 0 := by
          intro θ
          rw [haltProb_def, transcriptDist_truncStrategy T S (μθ θ), Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          simp only [hdec_false τ]
          split_ifs <;> simp
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases hdt : dec τ = false <;> simp [hdt]
      rw [hsum_τ]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs
      · simp only [fullMixtureTranscript_def, scaleMixtureTranscript_def, Θ]
        rw [Fintype.sum_sigma]
        simp only [wθ, μθ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum]
        ring
      · rfl
    have hsucc_eq :
        (1 / 2 : ℝ) * (haltProb S' (uniformFin N) T true +
            ∑ θ : Θ, wθ θ * haltProb S' (μθ θ) T false) =
          _root_.Statistics.binaryDistinguishSuccess
            (fullMixtureTranscript T S) (transcriptDist S (uniformFin N) T) dec := by
      rw [_root_.Statistics.binaryDistinguishSuccess_def, hacc_eq, hrej_eq]
      ring
    have hlecam := _root_.Statistics.binaryDistinguishSuccess_le
      (isFiniteProbDist_fullMixtureTranscript hT hN_scale S)
      (isFiniteProbDist_transcriptDist S isFiniteProbDist_uniformFin T) dec
    have hindist := finiteTVDist_transcriptDist_uniformFin_le hT hN_scale S
    rw [_root_.Statistics.finiteTVDist_comm] at hindist
    have hupper : (1 / 2 : ℝ) * (haltProb S' (uniformFin N) T true +
        ∑ θ : Θ, wθ θ * haltProb S' (μθ θ) T false) ≤ (11 / 20 : ℝ) := by
      linarith
    have hacc_sub := acceptProb_sub_contProb_le T S isFiniteProbDist_uniformFin
    have hrej_sub : ∑ θ : Θ, wθ θ * rejectProb S (μθ θ) ≤
        ∑ θ : Θ, wθ θ * haltProb S' (μθ θ) T false :=
      Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
        (rejectProb_le_haltProb_truncStrategy T S (hθ_prob θ)) (hwθ_nonneg θ)
    linarith
  have hint_diff :
      Integrable (fun ω : Ω ↦
        acceptProb (A.strategy ω) (uniformFin N) - contProb (A.strategy ω) (uniformFin N) T)
        A.prob :=
    (integrable_acceptProb A isFiniteProbDist_uniformFin).sub
      (integrable_contProb A isFiniteProbDist_uniformFin T)
  have hint_sum :
      Integrable (fun ω : Ω ↦ ∑ θ : Θ, wθ θ * rejectProb (A.strategy ω) (μθ θ)) A.prob :=
    integrable_finset_sum Finset.univ fun θ _ ↦ (integrable_rejectProb A (hθ_prob θ)).const_mul _
  have hint_lhs :
      Integrable (fun ω : Ω ↦ (1 / 2 : ℝ) * (acceptProb (A.strategy ω) (uniformFin N) -
          contProb (A.strategy ω) (uniformFin N) T +
        ∑ θ : Θ, wθ θ * rejectProb (A.strategy ω) (μθ θ))) A.prob :=
    (hint_diff.add hint_sum).const_mul (1 / 2 : ℝ)
  have hint_mono := MeasureTheory.integral_mono hint_lhs (integrable_const (11 / 20 : ℝ)) hpoint_ω
  have hint_const : ∫ _ω : Ω, (11 / 20 : ℝ) ∂A.prob = (11 / 20 : ℝ) := by simp
  have hint_eq :
      (∫ ω : Ω, (1 / 2 : ℝ) * (acceptProb (A.strategy ω) (uniformFin N) -
            contProb (A.strategy ω) (uniformFin N) T +
          ∑ θ : Θ, wθ θ * rejectProb (A.strategy ω) (μθ θ)) ∂A.prob) =
        (1 / 2 : ℝ) * (A.acceptProb (uniformFin N) -
            (∫ ω : Ω, contProb (A.strategy ω) (uniformFin N) T ∂A.prob) +
          ∑ θ : Θ, wθ θ * A.rejectProb (μθ θ)) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hint_diff hint_sum,
      MeasureTheory.integral_sub
        (integrable_acceptProb A isFiniteProbDist_uniformFin)
        (integrable_contProb A isFiniteProbDist_uniformFin T),
      integral_finset_sum_eq Finset.univ fun θ _ ↦
        (integrable_rejectProb A (hθ_prob θ)).const_mul (wθ θ)]
    congr 1
    simp only [MeasureTheory.integral_const_mul]
    rfl
  rw [hint_const, hint_eq] at hint_mono
  have hcont_lt : (∫ ω : Ω, contProb (A.strategy ω) (uniformFin N) T ∂A.prob) < (1 / 12 : ℝ) := by
    have hmarkov := rand_contProb_integral_le A isFiniteProbDist_uniformFin T hQ_nonneg hQ_eq.le
    have hT1pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
    have hdiv_lt : Qexp / ((T + 1 : ℕ) : ℝ) < (1 / 12 : ℝ) := by
      rw [div_lt_div_iff₀ hT1pos (by norm_num)]
      linarith
    linarith
  have hrej_mix : (2 / 3 : ℝ) ≤ ∑ θ : Θ, wθ θ * A.rejectProb (μθ θ) := by
    calc
      (2 / 3 : ℝ) = ∑ θ : Θ, wθ θ * (2 / 3 : ℝ) := by
          rw [← Finset.sum_mul, hwθ_sum, one_mul]
      _ ≤ ∑ θ : Θ, wθ θ * A.rejectProb (μθ θ) :=
          Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hθ_rej θ) (hwθ_nonneg θ)
  have hacc_ge : (2 / 3 : ℝ) ≤ A.acceptProb (uniformFin N) := hA.left
  linarith

/-- Worst-case expected-query lower bound corollary (`thm:stat-ht-intcond-main`):
the supremum of `eq(A, μ)` over `μ = U_N` and distributions `μ` with `d_TV(μ, U_N) > ε` is at
least `(1 / 7200) * (ln N / ln ln N)`. -/
theorem interval_cond_uniformity_worst_case_lower_bound {N : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω] (hN : minAlphabetSize ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ epsZero)
    (A : RandIntervalAlgorithm N Ω) (hA : A.TestsUniformity ε) :
    ENNReal.ofReal (lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ≤
      ⨆ (μ : Fin N → ℝ) (_ : μ = uniformFin N ∨
          (_root_.Statistics.IsFiniteProbDist μ ∧
            ε < _root_.Statistics.finiteTVDist μ (uniformFin N))),
        A.expectedQueries μ :=
  le_iSup₂_of_le (uniformFin N) (Or.inl rfl)
    (interval_cond_uniformity_lower_bound hN hε0 hε1 A hA)

/-- Comparison between natural and base-`2` iterated logarithmic quotients
(`rem:stat-ht-intcond-log2`): for `N ≥ 16`, `0 < ln ln N`, `0 < log₂ log₂ N`, and
`log₂ N / log₂ log₂ N < ln N / ln ln N`. -/
theorem logb2_div_logb2_logb2_lt {N : ℕ} (hN : 16 ≤ N) :
    0 < Real.log (Real.log (N : ℝ)) ∧
      0 < Real.logb 2 (Real.logb 2 (N : ℝ)) ∧
      Real.logb 2 (N : ℝ) / Real.logb 2 (Real.logb 2 (N : ℝ)) <
        Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp1_lt : Real.exp 1 < (N : ℝ) := by
    have hlt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hone_lt_logN : 1 < Real.log (N : ℝ) := (Real.lt_log_iff_exp_lt hNpos).mpr hexp1_lt
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hone_lt_logN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_e
  have hloglog2_neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2_pos hlog2_lt1
  have hlogb2_logb2_eq :
      Real.logb 2 (Real.logb 2 (N : ℝ)) =
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) / Real.log 2 := by
    simp only [Real.logb]
    rw [Real.log_div hlogN_pos.ne' hlog2_pos.ne']
  have hdenom_pos : 0 < Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) := by linarith
  have hlogb2_logb2_pos : 0 < Real.logb 2 (Real.logb 2 (N : ℝ)) := by
    rw [hlogb2_logb2_eq]
    exact div_pos hdenom_pos hlog2_pos
  have hratio_eq :
      Real.logb 2 (N : ℝ) / Real.logb 2 (Real.logb 2 (N : ℝ)) =
        Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) := by
    rw [hlogb2_logb2_eq, Real.logb]
    field_simp [hlog2_pos.ne']
  have hlt_ratio :
      Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) <
        Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
    div_lt_div_of_pos_left hlogN_pos hloglogN_pos (by linarith)
  exact ⟨hloglogN_pos, hlogb2_logb2_pos, hratio_eq ▸ hlt_ratio⟩

/-- Base-`2` logarithm reformulation (`rem:stat-ht-intcond-log2`):
under the hypotheses of `interval_cond_uniformity_lower_bound`,
`eq(A, U_N) ≥ (1 / 7200) * (log₂ N / log₂ log₂ N)`. -/
theorem interval_cond_uniformity_lower_bound_logb2 {N : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω] (hN : minAlphabetSize ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ epsZero)
    (A : RandIntervalAlgorithm N Ω) (hA : A.TestsUniformity ε) :
    ENNReal.ofReal
        (lowerConst * (Real.logb 2 (N : ℝ) / Real.logb 2 (Real.logb 2 (N : ℝ)))) ≤
      A.expectedQueries (uniformFin N) := by
  have h16 : 16 ≤ N := le_trans (by unfold minAlphabetSize; norm_num) hN
  have hlt := (logb2_div_logb2_logb2_lt h16).right.right
  have hle_ofReal :
      ENNReal.ofReal (lowerConst * (Real.logb 2 (N : ℝ) / Real.logb 2 (Real.logb 2 (N : ℝ)))) ≤
        ENNReal.ofReal (lowerConst * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) := by
    apply ENNReal.ofReal_le_ofReal
    rw [lowerConst_def]
    linarith
  exact le_trans hle_ofReal (interval_cond_uniformity_lower_bound hN hε0 hε1 A hA)

/-! ### Non-vacuity checks -/

private theorem neZero_minAlphabetSize : NeZero minAlphabetSize :=
  ⟨by unfold minAlphabetSize; positivity⟩

example :
    ∃ (N : ℕ) (hN : NeZero N) (S : DetIntervalStrategy N),
      @_root_.Statistics.IsFiniteProbDist (Fin 1 → Fin N) _
          (@transcriptDist N hN S (uniformFin N) 1) ∧
        _root_.Statistics.finiteTVDist (@transcriptDist N hN S (uniformFin N) 1)
          (@fullMixtureTranscript N hN 1 S) ≤ (1 / 10 : ℝ) := by
  have hN : 8 * (scaleM 1) ^ (scaleR 1) ≤ minAlphabetSize := by
    simp [scaleM_eq, scaleR_def, minAlphabetSize_def]
  let S : DetIntervalStrategy minAlphabetSize := fun _ ↦ Sum.inl true
  refine ⟨minAlphabetSize, neZero_minAlphabetSize, S, ?_, ?_⟩
  · exact @isFiniteProbDist_transcriptDist minAlphabetSize neZero_minAlphabetSize S
      (uniformFin minAlphabetSize)
      (@isFiniteProbDist_uniformFin minAlphabetSize neZero_minAlphabetSize) 1
  · exact @finiteTVDist_transcriptDist_uniformFin_le minAlphabetSize 1 neZero_minAlphabetSize le_rfl
      hN S

example :
    ∃ (N : ℕ) (_ : NeZero N) (μ : Fin N → ℝ),
      minAlphabetSize ≤ N ∧
      _root_.Statistics.IsFiniteProbDist μ ∧
      epsZero < _root_.Statistics.finiteTVDist μ (uniformFin N) := by
  have hN : 8 * (scaleM 1) ^ (scaleR 1) ≤ minAlphabetSize := by
    simp [scaleM_eq, scaleR_def, minAlphabetSize_def]
  let z : Fin minAlphabetSize := ⟨0, by unfold minAlphabetSize; positivity⟩
  refine ⟨minAlphabetSize, neZero_minAlphabetSize,
    blockDist minAlphabetSize 1 0 z (fun _ ↦ true), le_rfl, ?_, ?_⟩
  · exact @isFiniteProbDist_blockDist minAlphabetSize 1 0 neZero_minAlphabetSize le_rfl hN
      (by simp [scaleR_def]) z (fun _ ↦ true)
  · simpa [epsZero_def] using
      @one_eighth_lt_finiteTVDist_blockDist minAlphabetSize 1 0 neZero_minAlphabetSize le_rfl hN
        (by simp [scaleR_def]) z (fun _ ↦ true)

end PaperLib.Statistics.HypothesisTesting

end
