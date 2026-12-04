/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.Duren.Lattice
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count

import Mathlib.Analysis.MeanInequalities

/-!
# Discrete `ℓ^p` Embeddings and Japanese-Bracket Symbol Summability

This module establishes discrete monotonicity of $\ell^p$ norms on counting-measure spaces and
Japanese-bracket decay and weighted symbol $\ell^r$-to-$\ell^\beta$ transfer on full lattices
$L \subset E$ in finite-dimensional real normed spaces.

## Main declarations

### Discrete $\ell^p$ embedding
* `PaperLib.Duren.tsum_rpow_le_rpow_tsum`: discrete monotonicity
  $(\sum_i f(i)^q)^{1/q} \le (\sum_i f(i)^p)^{1/p}$ for $0 < p \le q$.
* `PaperLib.MeasureTheory.eLpNorm_count_le_of_le`:
  `eLpNorm f q Measure.count ≤ eLpNorm f p Measure.count` for $0 < p \le q \le \infty$.

### Japanese-bracket summability on full lattices
* `PaperLib.Duren.summable_japaneseBracket_rpow_neg_lattice`: summability of
  $(1 + \|\kappa\|^2)^{-s/2}$ over a full lattice $L \subset E$ for $s > \dim E$.
* `PaperLib.Duren.lattice_symbol_eLpNorm_lt_top`: weighted $\ell^r$-to-$\ell^\beta$ transfer and
  uniform boundedness for symbols on a full lattice whenever $\beta > r d / (d + \gamma r)$.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace PaperLib

/-! ### Discrete `ℓ^p ↪ ℓ^q` Embedding -/

section DiscreteLpEmbedding

namespace Duren

/-- Discrete monotonicity of $\ell^p$ norms on an arbitrary index type: for $0 < p \le q$ and
nonnegative $f : \iota \to \mathbb{R}$, summability of $f^p$ implies summability of $f^q$ and
$(\sum_i f(i)^q)^{1/q} \le (\sum_i f(i)^p)^{1/p}$. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} {f : ι → ℝ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hf : ∀ i, 0 ≤ f i) (hsum : Summable fun i ↦ f i ^ p) :
    Summable (fun i ↦ f i ^ q) ∧
      (∑' i, f i ^ q) ^ (1 / q) ≤ (∑' i, f i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  have htsum_nn : 0 ≤ ∑' i, f i ^ p := tsum_nonneg fun i ↦ Real.rpow_nonneg (hf i) p
  rcases eq_or_lt_of_le htsum_nn with hzero | hpos
  · have hf0 : ∀ i, f i = 0 := fun i ↦ by
      have hle := hsum.le_tsum i fun j _ ↦ Real.rpow_nonneg (hf j) p
      by_contra hne
      linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne (hf i) (Ne.symm hne)) p]
    have hfq0 : ∀ i, f i ^ q = 0 := fun i ↦ by rw [hf0 i, Real.zero_rpow hq.ne']
    refine ⟨summable_zero.congr fun i ↦ (hfq0 i).symm, ?_⟩
    rw [tsum_congr hfq0, tsum_zero, ← hzero, Real.zero_rpow (one_div_ne_zero hq.ne'),
      Real.zero_rpow (one_div_ne_zero hp.ne')]
  · set S : ℝ := (∑' i, f i ^ p) ^ (1 / p)
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hpos _
    have hSp : S ^ p = ∑' i, f i ^ p := by
      simp only [S]; rw [← Real.rpow_mul htsum_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hle_S : ∀ i, f i ≤ S := fun i ↦ by
      have h1 : f i ^ p ≤ S ^ p := by
        rw [hSp]; exact hsum.le_tsum i fun j _ ↦ Real.rpow_nonneg (hf j) p
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hf i) p) h1 (one_div_nonneg.mpr hp.le)
      rwa [← Real.rpow_mul (hf i), mul_one_div_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at h2
    have hratio : ∀ i, (f i / S) ^ q ≤ (f i / S) ^ p := fun i ↦
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hf i) hS_pos.le)
        ((div_le_one hS_pos).mpr (hle_S i)) hp.le hpq
    have hdom : ∀ i, f i ^ q ≤ S ^ (q - p) * f i ^ p := fun i ↦ by
      have h1 := hratio i
      rw [Real.div_rpow (hf i) hS_pos.le, Real.div_rpow (hf i) hS_pos.le] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hS_pos q).le
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos q).ne'] at h2
      refine h2.trans_eq ?_
      rw [div_mul_eq_mul_div, mul_comm (f i ^ p), mul_div_assoc, Real.rpow_sub hS_pos]; ring
    have hsum_q : Summable (fun i ↦ f i ^ q) :=
      Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (hf i) q) hdom
        (hsum.mul_left (S ^ (q - p)))
    refine ⟨hsum_q, ?_⟩
    have hsum_div_q : Summable fun i ↦ (f i / S) ^ q :=
      (hsum_q.div_const (S ^ q)).congr fun i ↦ (Real.div_rpow (hf i) hS_pos.le q).symm
    have hsum_div_p : Summable fun i ↦ (f i / S) ^ p :=
      (hsum.div_const (S ^ p)).congr fun i ↦ (Real.div_rpow (hf i) hS_pos.le p).symm
    have htsum_div : ∑' i, (f i / S) ^ q ≤ 1 := by
      calc ∑' i, (f i / S) ^ q
          ≤ ∑' i, (f i / S) ^ p := hsum_div_q.tsum_le_tsum hratio hsum_div_p
        _ = (∑' i, f i ^ p) / S ^ p := by simp_rw [Real.div_rpow (hf _) hS_pos.le, tsum_div_const]
        _ = 1 := by rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
    have htsum_q_le : ∑' i, f i ^ q ≤ S ^ q := by
      have heq : ∑' i, (f i / S) ^ q = (∑' i, f i ^ q) / S ^ q := by
        simp_rw [Real.div_rpow (hf _) hS_pos.le, tsum_div_const]
      rwa [heq, div_le_one (Real.rpow_pos_of_pos hS_pos q)] at htsum_div
    calc (∑' i, f i ^ q) ^ (1 / q)
        ≤ (S ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (tsum_nonneg fun i ↦ Real.rpow_nonneg (hf i) q) htsum_q_le
            (one_div_nonneg.mpr hq.le)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

end Duren

/-- Monotonicity of `Measure.count` `L^p` seminorms: for $0 < p \le q \le \infty$,
`eLpNorm f q Measure.count ≤ eLpNorm f p Measure.count`. -/
theorem MeasureTheory.eLpNorm_count_le_of_le {ι E : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [NormedAddCommGroup E]
    {f : ι → E} {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    eLpNorm f q Measure.count ≤ eLpNorm f p Measure.count := by
  rcases eq_or_ne (eLpNorm f p Measure.count) ∞ with htop | hfin
  · rw [htop]; exact le_top
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [top_le_iff.mp hpq]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_count_top, eLpNorm_count_eq_tsum hp hp_top]
    refine iSup_le fun i ↦ ?_
    calc ‖f i‖ₑ = (‖f i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ (∑' j, ‖f j‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (le_tsum (fun j ↦ ‖f j‖ₑ ^ p.toReal) i)
            (one_div_nonneg.mpr hp_pos.le)
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) hpq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hsum_p : Summable fun i ↦ ‖f i‖ ^ p.toReal :=
      (memℓp_gen_iff hp_pos).mp <|
        (memℓp_iff_eLpNorm_count_lt_top hp).mpr (lt_top_iff_ne_top.mpr hfin)
    obtain ⟨hsum_q, hle⟩ := Duren.tsum_rpow_le_rpow_tsum hp_pos (ENNReal.toReal_mono hq_top hpq)
      (fun i ↦ norm_nonneg (f i)) hsum_p
    rw [eLpNorm_count_eq_tsum hq0 hq_top, eLpNorm_count_eq_tsum hp hp_top]
    have hrew : ∀ {r : ℝ}, 0 < r → Summable (fun i ↦ ‖f i‖ ^ r) →
        (∑' i, ‖f i‖ₑ ^ r) ^ (1 / r) = ENNReal.ofReal ((∑' i, ‖f i‖ ^ r) ^ (1 / r)) := by
      intro r hr hsum_r
      rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg _) r)
        (one_div_nonneg.mpr hr.le),
        ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (norm_nonneg _) r) hsum_r]
      congr 1
      exact tsum_congr fun i ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
    rw [hrew hq_pos hsum_q, hrew hp_pos hsum_p]
    exact ENNReal.ofReal_le_ofReal hle

end DiscreteLpEmbedding

/-! ### Japanese-Bracket Symbol Summability on Full Lattices -/

namespace Duren

section JapaneseBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Summability of the Japanese-bracket decay weight $(1 + \|\kappa\|^2)^{-s/2}$ over any full
lattice `L` in a finite-dimensional real normed space `E`, whenever $s > \dim E$. -/
theorem summable_japaneseBracket_rpow_neg_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Summable fun κ : L ↦ (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2) := by
  set d : ℕ := Module.finrank ℝ E
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  obtain ⟨C, hC, hcard⟩ := exists_card_lattice_closedBall_le L
  have hnn : ∀ κ : L, 0 ≤ (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2) := fun _ ↦
    Real.rpow_nonneg (by positivity) _
  let shell : ℕ → Set L := fun k ↦
    if k = 0 then {κ : L | ‖(κ : E)‖ < 1}
    else {κ : L | (2 : ℝ) ^ (k - 1) ≤ ‖(κ : E)‖ ∧ ‖(κ : E)‖ < (2 : ℝ) ^ k}
  have hshell_sub : ∀ k, shell k ⊆ {κ : L | ‖(κ : E)‖ ≤ (2 : ℝ) ^ k} := fun k κ hκ ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [shell, ↓reduceIte, Set.mem_ofPred_eq] at hκ
      simpa only [Set.mem_ofPred_eq, pow_zero] using hκ.le
    · simp only [shell, hk, ↓reduceIte, Set.mem_ofPred_eq] at hκ
      exact Set.mem_ofPred_eq.mpr hκ.2.le
  have hshell_fin : ∀ k, (shell k).Finite := fun k ↦
    (finite_lattice_closedBall L ((2 : ℝ) ^ k)).subset (hshell_sub k)
  have hshell_cover : ∀ κ : L, ∃ k : ℕ, κ ∈ shell k := fun κ ↦ by
    by_cases h1 : ‖(κ : E)‖ < 1
    · exact ⟨0, by simp [shell, h1]⟩
    · push Not at h1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hnorm_pos : 0 < ‖(κ : E)‖ := zero_lt_one.trans_le h1
      set m : ℕ := Nat.floor (Real.log ‖(κ : E)‖ / Real.log 2)
      refine ⟨m + 1, ?_⟩
      simp only [shell, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_ofPred_eq]
      have hfl : (m : ℝ) * Real.log 2 ≤ Real.log ‖(κ : E)‖ :=
        (le_div_iff₀ hlog2_pos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg h1) hlog2_pos.le))
      have hlt : Real.log ‖(κ : E)‖ < ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h := (div_lt_iff₀ hlog2_pos).mp
          (Nat.lt_floor_add_one (Real.log ‖(κ : E)‖ / Real.log 2))
        push_cast; linarith
      constructor
      · calc (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; ring_nf
          _ ≤ Real.exp (Real.log ‖(κ : E)‖) := Real.exp_le_exp.mpr hfl
          _ = ‖(κ : E)‖ := Real.exp_log hnorm_pos
      · calc ‖(κ : E)‖ = Real.exp (Real.log ‖(κ : E)‖) := (Real.exp_log hnorm_pos).symm
          _ < Real.exp (((m + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlt
          _ = (2 : ℝ) ^ (m + 1) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; ring_nf
  have hshell_bound : ∀ k : ℕ,
      ∑' κ : L, ENNReal.ofReal ((shell k).indicator (fun κ ↦ (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) κ) ≤
        ENNReal.ofReal ((C * (2 : ℝ) ^ s) * ((2 : ℝ) ^ ((d : ℝ) - s)) ^ k) := by
    intro k
    have hfin_tsum : ∑' κ : L,
        ENNReal.ofReal ((shell k).indicator (fun κ ↦ (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) κ) =
        ENNReal.ofReal (∑ κ ∈ (hshell_fin k).toFinset, (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) := by
      rw [tsum_eq_sum (s := (hshell_fin k).toFinset) fun κ hκ ↦ by
        rw [Set.Finite.mem_toFinset] at hκ; rw [Set.indicator_of_notMem hκ, ENNReal.ofReal_zero],
        ENNReal.ofReal_sum_of_nonneg fun κ _ ↦ hnn κ]
      exact Finset.sum_congr rfl fun κ hκ ↦ by
        rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset (hshell_fin k)).mp hκ)]
    rw [hfin_tsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm_le : ∀ κ ∈ (hshell_fin k).toFinset,
        (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2) ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ k := fun κ hκ ↦ by
      rw [Set.Finite.mem_toFinset] at hκ
      rcases eq_or_ne k 0 with rfl | hk
      · rw [pow_zero, mul_one]
        exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg ‖(κ : E)‖])
          (by linarith)).trans <| by rw [Real.one_rpow]; exact Real.one_le_rpow one_le_two hs_pos.le
      · simp only [shell, hk, ↓reduceIte, Set.mem_ofPred_eq] at hκ
        have hlow : ((2 : ℝ) ^ (k - 1)) ^ 2 ≤ 1 + ‖(κ : E)‖ ^ 2 := by
          linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1)) hκ.1 2]
        calc (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)
            ≤ (((2 : ℝ) ^ (k - 1)) ^ 2) ^ (-s / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
          _ = ((2 : ℝ) ^ (k - 1)) ^ (-s) := by
              rw [show (((2 : ℝ) ^ (k - 1)) ^ 2) = ((2 : ℝ) ^ (k - 1)) ^ (2 : ℝ) by norm_cast,
                ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ = (2 : ℝ) ^ (-s * ((k - 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
          _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ k := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
              congr 1; rw [Nat.cast_sub (Nat.pos_of_ne_zero hk), Nat.cast_one]; ring
    have hcard_k : ((hshell_fin k).toFinset.card : ℝ) ≤ C * ((2 : ℝ) ^ k) ^ d := by
      have hle1 := Set.ncard_le_ncard (hshell_sub k) (finite_lattice_closedBall L ((2 : ℝ) ^ k))
      rw [Set.ncard_eq_toFinset_card _ (hshell_fin k)] at hle1
      exact (Nat.cast_le.mpr hle1).trans (hcard ((2 : ℝ) ^ k) (one_le_pow₀ one_le_two))
    calc ∑ κ ∈ (hshell_fin k).toFinset, (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)
        ≤ ((hshell_fin k).toFinset.card : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ k) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
      _ ≤ (C * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ k) :=
          mul_le_mul_of_nonneg_right hcard_k (by positivity)
      _ = (C * (2 : ℝ) ^ s) * (((2 : ℝ) ^ (d : ℝ)) ^ k * ((2 : ℝ) ^ (-s)) ^ k) := by
          rw [← pow_mul, mul_comm k d, pow_mul, Real.rpow_natCast]; ring
      _ = (C * (2 : ℝ) ^ s) * ((2 : ℝ) ^ ((d : ℝ) - s)) ^ k := by
          rw [← mul_pow, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
  have hgeom_sum : Summable fun k : ℕ ↦ (C * (2 : ℝ) ^ s) * ((2 : ℝ) ^ ((d : ℝ) - s)) ^ k :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs))).mul_left _
  have hle_sum :
      ∑' κ : L, ENNReal.ofReal ((1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) ≤
      ∑' k : ℕ, ∑' κ : L,
        ENNReal.ofReal ((shell k).indicator (fun κ ↦ (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) κ) := by
    rw [tsum_comm]
    refine tsum_le_tsum fun κ ↦ ?_
    obtain ⟨k₀, hk₀⟩ := hshell_cover κ
    simpa only [Set.indicator_of_mem hk₀] using le_tsum
      (fun k : ℕ ↦ ENNReal.ofReal ((shell k).indicator (fun κ ↦ (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) κ))
      k₀
  have hlt_top : ∑' κ : L, ENNReal.ofReal ((1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) < ∞ :=
    (hle_sum.trans <| (tsum_le_tsum hshell_bound).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_sum).symm).trans_lt
      ENNReal.ofReal_lt_top
  have hnn_sum : Summable fun κ : L ↦ Real.toNNReal ((1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [ENNReal.ofReal] using hlt_top.ne)
  exact (NNReal.summable_coe.mpr hnn_sum).congr fun κ ↦ Real.coe_toNNReal _ (hnn κ)

/-- Weighted $\ell^r$-to-$\ell^\beta$ symbol transfer on a full lattice `L` in a
finite-dimensional real normed space `E`: if $1 \le r$, $\gamma > 0$, and
$(1 + \|\kappa\|^2)^{\gamma/2} \|\sigma(\kappa)\| \in \ell^r(L)$, then for every
$\beta > r d / (d + \gamma r)$ (where $d = \dim E$), we have $\sigma \in \ell^\beta(L)$,
`BddAbove (Set.range (fun κ ↦ ‖σ κ‖))`, and `eLpNorm σ (ENNReal.ofReal β) Measure.count < ∞`. -/
theorem lattice_symbol_eLpNorm_lt_top (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {σ : L → ℂ} {r γ β : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ)
    (hσ : Summable fun κ : L ↦ ((1 + ‖(κ : E)‖ ^ 2) ^ (γ / 2) * ‖σ κ‖) ^ r)
    (hβ : r * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + γ * r) < β) :
    Summable (fun κ : L ↦ ‖σ κ‖ ^ β) ∧
      BddAbove (Set.range fun κ : L ↦ ‖σ κ‖) ∧
      eLpNorm σ (ENNReal.ofReal β) Measure.count < ∞ := by
  have _ : Countable L := countable_of_discrete_submodule L
  set d : ℕ := Module.finrank ℝ E
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hdenom_pos : 0 < (d : ℝ) + γ * r := by positivity
  have hβ_pos : 0 < β := lt_of_le_of_lt (div_nonneg (by positivity) hdenom_pos.le) hβ
  have hsum_β : Summable fun κ : L ↦ ‖σ κ‖ ^ β := by
    rcases le_or_gt r β with hrβ | hβr
    · have hsum_r : Summable fun κ : L ↦ ‖σ κ‖ ^ r :=
        Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
          (fun κ ↦ Real.rpow_le_rpow (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
            (Real.one_le_rpow (by linarith [sq_nonneg ‖(κ : E)‖]) (by positivity))) hr_pos.le) hσ
      exact (tsum_rpow_le_rpow_tsum hr_pos hrβ (fun _ ↦ norm_nonneg _) hsum_r).1
    · have hrb_pos : 0 < r - β := sub_pos.mpr hβr
      set p : ℝ := r / β
      set q : ℝ := r / (r - β)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hβ_pos).mpr hβr, ?_⟩
        simp only [p, q]; field_simp [hr_pos.ne', hβ_pos.ne', hrb_pos.ne']; ring
      set s : ℝ := γ * β * r / (r - β)
      have hs_gt : (d : ℝ) < s := (lt_div_iff₀ hrb_pos).mpr (by
        have h1 := (div_lt_iff₀ hdenom_pos).mp hβ; nlinarith)
      have hjb := summable_japaneseBracket_rpow_neg_lattice L hs_gt
      have hdom : ∀ κ : L, ‖σ κ‖ ^ β ≤
          ((1 + ‖(κ : E)‖ ^ 2) ^ (γ / 2) * ‖σ κ‖) ^ r / p +
            (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2) / q := fun κ ↦ by
        set w : ℝ := (1 + ‖(κ : E)‖ ^ 2) ^ (γ / 2)
        have hw_pos : 0 < w := Real.rpow_pos_of_pos (by positivity) _
        rw [show ‖σ κ‖ ^ β = (w * ‖σ κ‖) ^ β * w ^ (-β) by
          rw [Real.mul_rpow hw_pos.le (norm_nonneg _), mul_right_comm,
            ← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, one_mul]]
        refine (Real.young_inequality_of_nonneg (a := (w * ‖σ κ‖) ^ β) (b := w ^ (-β))
          (Real.rpow_nonneg (by positivity) β) (Real.rpow_nonneg hw_pos.le (-β)) hpq).trans_eq ?_
        have h1 : ((w * ‖σ κ‖) ^ β) ^ p = (w * ‖σ κ‖) ^ r := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; simp only [p]; field_simp [hβ_pos.ne']
        have h2 : (w ^ (-β)) ^ q = (1 + ‖(κ : E)‖ ^ 2) ^ (-s / 2) := by
          rw [← Real.rpow_mul hw_pos.le]; simp only [w]; rw [← Real.rpow_mul (by positivity)]
          congr 1; simp only [q, s]; field_simp [hrb_pos.ne']
        rw [h1, h2]
      exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) β) hdom
        ((hσ.div_const p).add (hjb.div_const q))
  have hbdd : BddAbove (Set.range fun κ : L ↦ ‖σ κ‖) := by
    refine ⟨(∑' κ : L, ‖σ κ‖ ^ β) ^ (1 / β), ?_⟩
    rintro _ ⟨κ, rfl⟩
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) β)
      (hsum_β.le_tsum κ fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) β) (one_div_nonneg.mpr hβ_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hβ_pos.ne', Real.rpow_one] at h2
  have heLp : eLpNorm σ (ENNReal.ofReal β) Measure.count < ∞ := by
    rw [← memℓp_iff_eLpNorm_count_lt_top (ENNReal.ofReal_pos.mpr hβ_pos).ne']
    have htoReal : (ENNReal.ofReal β).toReal = β := ENNReal.toReal_ofReal hβ_pos.le
    rwa [memℓp_gen_iff (by rwa [htoReal]), htoReal]
  exact ⟨hsum_β, hbdd, heLp⟩

end JapaneseBracket

end Duren

end PaperLib
