module

public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log

/-!
# Dyadic Variation Decompositions and Rademacher–Menshov Inequality

This module complements `PaperLib.Dynamics.NilfactorGowers.VariationalTransfer` with the
three dyadic decomposition theorems used in the proof of
`MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`:

1. `jump_dyadic_decomp_le`: splits $\lambda$-jumps on $\{N \ge 2^{k_0}\}$ into dyadic jumps along
   $2^k$ plus `shortTwoVar k₀`.
2. `oscillation_dyadic_decomp_le`: splits truncated oscillation along $\{N \ge 1\}$ into two
   dyadic oscillations plus `shortTwoVar 0`.
3. `rVariationSeminorm_two_Icc_dyadic_le`: Rademacher–Menshov inequality controlling $2$-variation
   on $[M, M + 2^L]$ by the sum of level-$\ell$ dyadic $\ell^2$ square functions.
-/

@[expose] public section

open Filter Set MeasureTheory MeasureTheory.VariationalTransfer
open scoped ENNReal NNReal Topology

namespace MeasureTheory.VariationalTransfer

section DyadicDecompositions

/-- Helper: `ENat` cast monotonicity to `ℝ≥0∞`. -/
private lemma natCast_le_toENNReal_of_le {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) ≤ x) :
    (n : ℝ≥0∞) ≤ x.toENNReal := by
  cases x with
  | top => simp
  | coe m =>
    rw [ENat.toENNReal_coe]
    exact Nat.cast_le.mpr (Nat.cast_le.mp h)

/-- Dyadic + short $2$-variation decomposition for $\lambda$-jumps along $\{N \ge 2^{k_0}\}$. -/
theorem jump_dyadic_decomp_le (k₀ : ℕ) {lam : ℝ} (hlam : 0 < lam) (a : ℕ → ℂ) :
    ENNReal.ofReal (3 * lam) *
        (jumpCountingFunction {N : ℕ | 2 ^ k₀ ≤ N} (3 * lam) a).toENNReal ^ (1 / 2 : ℝ) ≤
      3 * (ENNReal.ofReal lam *
        (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^ (1 / 2 : ℝ)) +
      6 * shortTwoVar k₀ a := by
  classical
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h20 : (0 : ℝ) < 2 := by norm_num
  suffices hchain : ∀ (J : ℕ) (_ : 1 ≤ J) (s t : Fin J → ℕ),
      IsJumpChain {N : ℕ | 2 ^ k₀ ≤ N} (3 * lam) a J s t →
      ENNReal.ofReal (3 * lam) * (J : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
        3 * (ENNReal.ofReal lam *
          (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^ (1 / 2 : ℝ)) +
        6 * shortTwoVar k₀ a by
    have hJ : ∀ n : ℕ, (n : ℕ∞) ≤ jumpCountingFunction {N : ℕ | 2 ^ k₀ ≤ N} (3 * lam) a →
        ENNReal.ofReal (3 * lam) * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
          3 * (ENNReal.ofReal lam *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^
              (1 / 2 : ℝ)) + 6 * shortTwoVar k₀ a := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have hlt : ((n - 1 : ℕ) : ℕ∞) < jumpCountingFunction {N : ℕ | 2 ^ k₀ ≤ N} (3 * lam) a :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.sub_lt hn0 zero_lt_one)) hn
        rw [jumpCountingFunction_def] at hlt
        simp only [lt_iSup_iff] at hlt
        obtain ⟨J, hJ1, s, t, hc, hltJ⟩ := hlt
        have hnJ : n ≤ J := by have := Nat.cast_lt.mp hltJ; omega
        have hstep : ENNReal.ofReal (3 * lam) * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (3 * lam) * (J : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
          gcongr
        exact hstep.trans (hchain J hJ1 s t hc)
    rcases eq_or_ne (jumpCountingFunction {N : ℕ | 2 ^ k₀ ≤ N} (3 * lam) a) ⊤ with htop | hne
    · rw [htop, ENat.toENNReal_top, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      by_contra hlt_top
      have hfin : 3 * (ENNReal.ofReal lam *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^
              (1 / 2 : ℝ)) + 6 * shortTwoVar k₀ a ≠ ⊤ :=
        fun h ↦ hlt_top (by rw [h])
      set R := 3 * (ENNReal.ofReal lam *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^
              (1 / 2 : ℝ)) + 6 * shortTwoVar k₀ a
      obtain ⟨N, hN⟩ := exists_nat_gt ((R.toReal / (3 * lam)) ^ 2)
      have hleN := hJ N (htop ▸ le_top)
      have hR_ge : (3 * lam) * Real.sqrt N ≤ R.toReal := by
        have h1 := ENNReal.toReal_mono hfin hleN
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow] at h1
        exact h1
      have hsq : Real.sqrt N ≤ R.toReal / (3 * lam) := (le_div_iff₀' (by positivity)).mpr hR_ge
      have hN_le : (N : ℝ) ≤ (R.toReal / (3 * lam)) ^ 2 := by
        calc (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
          _ ≤ (R.toReal / (3 * lam)) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg N]) hsq
      linarith
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn, ENat.toENNReal_coe]
      exact hJ n (hn ▸ le_rfl)
  intro J _ s t hc
  have hs_pos : ∀ j : Fin J, 1 ≤ s j := fun j ↦
    (Nat.one_le_two_pow).trans (hc.1 j).1
  have ht_pos : ∀ j : Fin J, 1 ≤ t j := fun j ↦
    (hs_pos j).trans (hc.2.1 j).le
  let kj : Fin J → ℕ := fun j ↦ Nat.log 2 (s j)
  let mj : Fin J → ℕ := fun j ↦ Nat.log 2 (t j)
  have hkj_ge : ∀ j : Fin J, k₀ ≤ kj j := fun j ↦
    Nat.le_log_of_pow_le (by norm_num) (hc.1 j).1
  have hmj_ge : ∀ j : Fin J, k₀ ≤ mj j := fun j ↦
    Nat.le_log_of_pow_le (by norm_num) (hc.1 j).2
  have hkm : ∀ j : Fin J, kj j ≤ mj j := fun j ↦
    Nat.log_mono_right (hc.2.1 j).le
  have hmk_le : ∀ i j : Fin J, i < j → mj i ≤ kj j := fun i j hij ↦
    Nat.log_mono_right (hc.2.2.1 i j hij)
  have hs_mem : ∀ j : Fin J, s j ∈ Set.Ico (2 ^ kj j) (2 ^ (kj j + 1)) := fun j ↦
    ⟨Nat.pow_log_le_self 2 (by have := hs_pos j; omega),
      Nat.lt_pow_succ_log_self (by norm_num) (s j)⟩
  have ht_mem : ∀ j : Fin J, t j ∈ Set.Ico (2 ^ mj j) (2 ^ (mj j + 1)) := fun j ↦
    ⟨Nat.pow_log_le_self 2 (by have := ht_pos j; omega),
      Nat.lt_pow_succ_log_self (by norm_num) (t j)⟩
  set S1 : Finset (Fin J) := Finset.univ.filter fun j ↦ kj j = mj j
  set S2a : Finset (Fin J) := Finset.univ.filter fun j ↦
    kj j < mj j ∧ lam < ‖a (2 ^ mj j) - a (2 ^ kj j)‖
  set S2b : Finset (Fin J) := Finset.univ.filter fun j ↦
    kj j < mj j ∧ lam < ‖a (s j) - a (2 ^ kj j)‖
  set S2c : Finset (Fin J) := Finset.univ.filter fun j ↦
    kj j < mj j ∧ lam < ‖a (t j) - a (2 ^ mj j)‖
  have hcov : ∀ j : Fin J, j ∈ S1 ∨ j ∈ S2a ∨ j ∈ S2b ∨ j ∈ S2c := fun j ↦ by
    rcases eq_or_lt_of_le (hkm j) with heq | hlt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
    · right
      by_contra hnot
      push Not at hnot
      have h1 : ‖a (2 ^ mj j) - a (2 ^ kj j)‖ ≤ lam :=
        not_lt.mp fun h ↦ hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, h⟩)
      have h2 : ‖a (s j) - a (2 ^ kj j)‖ ≤ lam :=
        not_lt.mp fun h ↦ hnot.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, h⟩)
      have h3 : ‖a (t j) - a (2 ^ mj j)‖ ≤ lam :=
        not_lt.mp fun h ↦ hnot.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, h⟩)
      have htri : ‖a (t j) - a (s j)‖ ≤
          ‖a (t j) - a (2 ^ mj j)‖ + ‖a (2 ^ mj j) - a (2 ^ kj j)‖ +
            ‖a (s j) - a (2 ^ kj j)‖ := by
        have heq : a (t j) - a (s j) =
            (a (t j) - a (2 ^ mj j)) + (a (2 ^ mj j) - a (2 ^ kj j)) -
              (a (s j) - a (2 ^ kj j)) := by ring
        rw [heq]
        calc ‖(a (t j) - a (2 ^ mj j)) + (a (2 ^ mj j) - a (2 ^ kj j)) -
                (a (s j) - a (2 ^ kj j))‖
            ≤ ‖(a (t j) - a (2 ^ mj j)) + (a (2 ^ mj j) - a (2 ^ kj j))‖ +
                ‖a (s j) - a (2 ^ kj j)‖ := norm_sub_le _ _
          _ ≤ ‖a (t j) - a (2 ^ mj j)‖ + ‖a (2 ^ mj j) - a (2 ^ kj j)‖ +
                ‖a (s j) - a (2 ^ kj j)‖ := by gcongr; exact norm_add_le _ _
      linarith [hc.2.2.2 j]
  have hcard : J ≤ S1.card + S2a.card + S2b.card + S2c.card := by
    calc J = (Finset.univ : Finset (Fin J)).card := by simp
      _ ≤ (S1 ∪ (S2a ∪ (S2b ∪ S2c))).card := Finset.card_le_card fun j _ ↦ by
          rcases hcov j with h | h | h | h <;> simp [h]
      _ ≤ S1.card + (S2a ∪ (S2b ∪ S2c)).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2a.card + (S2b ∪ S2c).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ S1.card + (S2a.card + (S2b.card + S2c.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = S1.card + S2a.card + S2b.card + S2c.card := by omega
  have hS2a : (S2a.card : ℝ≥0∞) ≤
      (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal := by
    refine natCast_le_toENNReal_of_le ?_
    rcases Nat.eq_zero_or_pos S2a.card with h0 | hpos
    · simp [h0]
    · let e : Fin S2a.card ≃o S2a := S2a.orderIsoOfFin rfl
      have hc' : IsJumpChain {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k)) S2a.card
          (fun i ↦ kj (e i).1) (fun i ↦ mj (e i).1) := by
        refine ⟨fun i ↦ ⟨hkj_ge _, hmj_ge _⟩,
          fun i ↦ (Finset.mem_filter.mp (e i).2).2.1,
          fun i j hij ↦ hmk_le _ _ (e.strictMono hij),
          fun i ↦ (Finset.mem_filter.mp (e i).2).2.2⟩
      rw [jumpCountingFunction_def]
      exact le_iSup_of_le S2a.card <| le_iSup_of_le hpos <|
        le_iSup_of_le (fun i ↦ kj (e i).1) <| le_iSup_of_le (fun i ↦ mj (e i).1) <|
        le_iSup_of_le hc' le_rfl
  have hS1 : ENNReal.ofReal (lam ^ (2 : ℝ)) * (S1.card : ℝ≥0∞) ≤ shortTwoVar k₀ a ^ (2 : ℝ) := by
    have hfib : ∀ k : ℕ,
        ENNReal.ofReal (lam ^ (2 : ℝ)) * ((S1.filter fun j ↦ kj j = k).card : ℝ≥0∞) ≤
          if k₀ ≤ k then rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ)
          else 0 := fun k ↦ by
      set Sk := S1.filter fun j ↦ kj j = k
      rcases Nat.eq_zero_or_pos Sk.card with h0 | hpos
      · simp [h0]
      · obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hpos
        have hk0 : k₀ ≤ k := (Finset.mem_filter.mp hj0).2 ▸ hkj_ge j0
        simp only [hk0, ↓reduceIte]
        let e : Fin Sk.card ≃o Sk := Sk.orderIsoOfFin rfl
        have hc' : IsJumpChain (Set.Ico (2 ^ k) (2 ^ (k + 1))) lam a Sk.card
            (fun i ↦ s (e i).1) (fun i ↦ t (e i).1) := by
          refine ⟨fun i ↦ ?_, fun i ↦ hc.2.1 _, fun i j hij ↦ hc.2.2.1 _ _ (e.strictMono hij),
            fun i ↦ by linarith [hc.2.2.2 (e i).1]⟩
          have hk_eq : kj (e i).1 = k := (Finset.mem_filter.mp (e i).2).2
          have hm_eq : mj (e i).1 = k :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).2.symm.trans hk_eq
          exact ⟨by simpa only [hk_eq] using hs_mem (e i).1,
            by simpa only [hm_eq] using ht_mem (e i).1⟩
        have hle_j : (Sk.card : ℝ≥0∞) ≤
            (jumpCountingFunction (Set.Ico (2 ^ k) (2 ^ (k + 1))) lam a).toENNReal := by
          refine natCast_le_toENNReal_of_le ?_
          rw [jumpCountingFunction_def]
          exact le_iSup_of_le Sk.card <| le_iSup_of_le hpos <|
            le_iSup_of_le (fun i ↦ s (e i).1) <| le_iSup_of_le (fun i ↦ t (e i).1) <|
            le_iSup_of_le hc' le_rfl
        have hstep : ENNReal.ofReal (lam ^ (2 : ℝ)) * (Sk.card : ℝ≥0∞) ≤
            ENNReal.ofReal (lam ^ (2 : ℝ)) *
              (jumpCountingFunction (Set.Ico (2 ^ k) (2 ^ (k + 1))) lam a).toENNReal := by
          gcongr
        exact hstep.trans
          (rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow _ h20 hlam a)
    have hcard_fib : (S1.card : ℝ≥0∞) =
        ∑ k ∈ S1.image kj, ((S1.filter fun j ↦ kj j = k).card : ℝ≥0∞) := by
      rw [← Nat.cast_sum, Finset.card_eq_sum_card_image kj S1]
    rw [hcard_fib, Finset.mul_sum, shortTwoVar_def, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact (Finset.sum_le_sum fun k _ ↦ hfib k).trans (sum_le_tsum _)
  have hS2b : ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2b.card : ℝ≥0∞) ≤ shortTwoVar k₀ a ^ (2 : ℝ) := by
    have hinj : Set.InjOn kj (S2b : Set (Fin J)) := fun i hi j hj heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : kj i < mj i := (Finset.mem_filter.mp hi).2.1
        have h2 : mj i ≤ kj j := hmk_le i j hlt
        omega
      · have h1 : kj j < mj j := (Finset.mem_filter.mp hj).2.1
        have h2 : mj j ≤ kj i := hmk_le j i hgt
        omega
    rw [shortTwoVar_def, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2b.card : ℝ≥0∞)
        = ∑ _j ∈ S2b, ENNReal.ofReal (lam ^ (2 : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ j ∈ S2b, (if k₀ ≤ kj j then
            rVariationSeminorm (Set.Ico (2 ^ kj j) (2 ^ (kj j + 1))) 2 a ^ (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [hkj_ge j, ↓reduceIte]
          have hgt : lam < ‖a (s j) - a (2 ^ kj j)‖ := (Finset.mem_filter.mp hj).2.2
          have h2m : 2 ^ kj j ∈ Set.Ico (2 ^ kj j) (2 ^ (kj j + 1)) :=
            ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)⟩
          have hle := ofReal_norm_sub_le_rVariationSeminorm
            (Set.Ico (2 ^ kj j) (2 ^ (kj j + 1))) h20 a (hs_mem j) h2m
          rw [← ENNReal.ofReal_rpow_of_pos hlam]
          exact ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hgt.le).trans hle) h20.le
      _ = ∑ k ∈ S2b.image kj, (if k₀ ≤ k then
            rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ) else 0) :=
          (Finset.sum_image (f := fun k ↦ if k₀ ≤ k then
            rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ) else 0)
            fun i hi j hj h ↦ hinj hi hj h).symm
      _ ≤ _ := sum_le_tsum _
  have hS2c : ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2c.card : ℝ≥0∞) ≤ shortTwoVar k₀ a ^ (2 : ℝ) := by
    have hinj : Set.InjOn mj (S2c : Set (Fin J)) := fun i hi j hj heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : mj i ≤ kj j := hmk_le i j hlt
        have h2 : kj j < mj j := (Finset.mem_filter.mp hj).2.1
        omega
      · have h1 : mj j ≤ kj i := hmk_le j i hgt
        have h2 : kj i < mj i := (Finset.mem_filter.mp hi).2.1
        omega
    rw [shortTwoVar_def, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2c.card : ℝ≥0∞)
        = ∑ _j ∈ S2c, ENNReal.ofReal (lam ^ (2 : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ j ∈ S2c, (if k₀ ≤ mj j then
            rVariationSeminorm (Set.Ico (2 ^ mj j) (2 ^ (mj j + 1))) 2 a ^ (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [hmj_ge j, ↓reduceIte]
          have hgt : lam < ‖a (t j) - a (2 ^ mj j)‖ := (Finset.mem_filter.mp hj).2.2
          have h2m : 2 ^ mj j ∈ Set.Ico (2 ^ mj j) (2 ^ (mj j + 1)) :=
            ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)⟩
          have hle := ofReal_norm_sub_le_rVariationSeminorm
            (Set.Ico (2 ^ mj j) (2 ^ (mj j + 1))) h20 a (ht_mem j) h2m
          rw [← ENNReal.ofReal_rpow_of_pos hlam]
          exact ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hgt.le).trans hle) h20.le
      _ = ∑ k ∈ S2c.image mj, (if k₀ ≤ k then
            rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ) else 0) :=
          (Finset.sum_image (f := fun k ↦ if k₀ ≤ k then
            rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ) else 0)
            fun i hi j hj h ↦ hinj hi hj h).symm
      _ ≤ _ := sum_le_tsum _
  have hsq : ENNReal.ofReal (lam ^ (2 : ℝ)) * (J : ℝ≥0∞) ≤
      ENNReal.ofReal (lam ^ (2 : ℝ)) *
        (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal +
      4 * shortTwoVar k₀ a ^ (2 : ℝ) := by
    calc ENNReal.ofReal (lam ^ (2 : ℝ)) * (J : ℝ≥0∞)
        ≤ ENNReal.ofReal (lam ^ (2 : ℝ)) *
            ((S1.card : ℝ≥0∞) + (S2a.card : ℝ≥0∞) + (S2b.card : ℝ≥0∞) + (S2c.card : ℝ≥0∞)) := by
          gcongr; exact_mod_cast hcard
      _ = ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2a.card : ℝ≥0∞) +
            (ENNReal.ofReal (lam ^ (2 : ℝ)) * (S1.card : ℝ≥0∞) +
              ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2b.card : ℝ≥0∞) +
              ENNReal.ofReal (lam ^ (2 : ℝ)) * (S2c.card : ℝ≥0∞)) := by ring
      _ ≤ ENNReal.ofReal (lam ^ (2 : ℝ)) *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal +
            (shortTwoVar k₀ a ^ (2 : ℝ) + shortTwoVar k₀ a ^ (2 : ℝ) +
              shortTwoVar k₀ a ^ (2 : ℝ)) := by
          gcongr
      _ ≤ ENNReal.ofReal (lam ^ (2 : ℝ)) *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal +
            4 * shortTwoVar k₀ a ^ (2 : ℝ) := by
          have h34 : shortTwoVar k₀ a ^ (2 : ℝ) + shortTwoVar k₀ a ^ (2 : ℝ) +
              shortTwoVar k₀ a ^ (2 : ℝ) ≤ 4 * shortTwoVar k₀ a ^ (2 : ℝ) := by
            calc shortTwoVar k₀ a ^ (2 : ℝ) + shortTwoVar k₀ a ^ (2 : ℝ) +
                  shortTwoVar k₀ a ^ (2 : ℝ)
                = 3 * shortTwoVar k₀ a ^ (2 : ℝ) := by ring
              _ ≤ 4 * shortTwoVar k₀ a ^ (2 : ℝ) := by gcongr; norm_num
          gcongr
  have hsqrt : ENNReal.ofReal lam * (J : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal lam *
        (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^ (1 / 2 : ℝ) +
      2 * shortTwoVar k₀ a := by
    calc ENNReal.ofReal lam * (J : ℝ≥0∞) ^ (1 / 2 : ℝ)
        = (ENNReal.ofReal (lam ^ (2 : ℝ)) * (J : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h12, ← ENNReal.ofReal_rpow_of_pos hlam,
            ← ENNReal.rpow_mul]; norm_num
      _ ≤ (ENNReal.ofReal (lam ^ (2 : ℝ)) *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal +
            4 * shortTwoVar k₀ a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq h12
      _ ≤ (ENNReal.ofReal (lam ^ (2 : ℝ)) *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal) ^
              (1 / 2 : ℝ) +
            (4 * shortTwoVar k₀ a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ h12 (by norm_num)
      _ = ENNReal.ofReal lam *
            (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^
              (1 / 2 : ℝ) +
            2 * shortTwoVar k₀ a := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h12, ENNReal.mul_rpow_of_nonneg _ _ h12,
            ← ENNReal.ofReal_rpow_of_pos hlam, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
            show (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 by
              rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
              norm_num]
  calc ENNReal.ofReal (3 * lam) * (J : ℝ≥0∞) ^ (1 / 2 : ℝ)
      = 3 * (ENNReal.ofReal lam * (J : ℝ≥0∞) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), show ENNReal.ofReal 3 = 3 by norm_num,
          mul_assoc]
    _ ≤ 3 * (ENNReal.ofReal lam *
          (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^ (1 / 2 : ℝ) +
          2 * shortTwoVar k₀ a) := by gcongr
    _ = 3 * (ENNReal.ofReal lam *
          (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ a (2 ^ k))).toENNReal ^ (1 / 2 : ℝ)) +
          6 * shortTwoVar k₀ a := by ring

/-- Dyadic + short $2$-variation decomposition for truncated oscillation along `{N | 1 ≤ N}`:
every strictly increasing `seq : Fin (J + 1) → ℕ` with `2 ≤ seq j` decomposes into two dyadic
oscillations (even/odd long blocks) plus `shortTwoVar 0 a`. -/
theorem oscillation_dyadic_decomp_le {J : ℕ} (_hJ : 1 ≤ J) {seq : Fin (J + 1) → ℕ}
    (hseq : StrictMono seq) (h2 : ∀ j, 2 ≤ seq j) :
    ∃ (J₁ J₂ : ℕ) (seq₁ : Fin (J₁ + 1) → ℕ) (seq₂ : Fin (J₂ + 1) → ℕ),
      StrictMono seq₁ ∧ StrictMono seq₂ ∧ (∀ j, 1 ≤ seq₁ j) ∧ (∀ j, 1 ≤ seq₂ j) ∧
      ∀ a : ℕ → ℂ,
        oscillationOperator {N : ℕ | 1 ≤ N} J seq a ≤
          2 * oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) +
          2 * oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) +
          6 * shortTwoVar 0 a := by
  classical
  let rj : Fin J → ℕ := fun j ↦ Nat.log 2 (seq j.castSucc)
  let lj : Fin J → ℕ := fun j ↦ Nat.log 2 (seq j.succ)
  have hrj_pos : ∀ j : Fin J, 1 ≤ rj j := fun j ↦
    Nat.le_log_of_pow_le (by norm_num) (by simpa using h2 j.castSucc)
  have hrl : ∀ j : Fin J, rj j ≤ lj j := fun j ↦
    Nat.log_mono_right (hseq j.castSucc_lt_succ).le
  set Sshort : Finset (Fin J) := Finset.univ.filter fun j ↦ rj j = lj j
  set Slong : Finset (Fin J) := Finset.univ.filter fun j ↦ rj j < lj j
  let eL : Fin Slong.card ≃o Slong := Slong.orderIsoOfFin rfl
  set SevenIdx : Finset (Fin Slong.card) := Finset.univ.filter fun t ↦ t.1 % 2 = 0
  set SoddIdx : Finset (Fin Slong.card) := Finset.univ.filter fun t ↦ t.1 % 2 = 1
  have hbuild : ∀ (P : Finset (Fin Slong.card)),
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ < t₂ → t₁.1 + 1 < t₂.1) →
      ∃ (Jp : ℕ) (seqp : Fin (Jp + 1) → ℕ),
        StrictMono seqp ∧ (∀ i, 1 ≤ seqp i) ∧
        ∀ a : ℕ → ℂ,
          (∑ t ∈ P, ⨆ (N : ℕ) (_ : seq (eL t).1.castSucc ≤ N ∧
              N < seq (eL t).1.succ ∧ 1 ≤ N),
              ENNReal.ofReal ‖a N - a (seq (eL t).1.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            oscillationOperator {k : ℕ | 1 ≤ k} Jp seqp (fun k ↦ a (2 ^ k)) +
            2 * shortTwoVar 0 a := by
    intro P hPsep
    let eP : Fin P.card ≃o P := P.orderIsoOfFin rfl
    let seqp : Fin (P.card + 1) → ℕ := fun i ↦
      if hi : i.1 < P.card then rj (eL (eP ⟨i.1, hi⟩).1).1
      else if h0 : 0 < P.card then lj (eL (eP ⟨P.card - 1, Nat.sub_lt h0 zero_lt_one⟩).1).1 + 1
      else 1
    have hstep_lt : ∀ (i : Fin P.card),
        lj (eL (eP i).1).1 < seqp i.succ := fun i ↦ by
      dsimp only [seqp]
      by_cases hi : i.1 + 1 < P.card
      · simp only [Fin.val_succ, hi, ↓reduceDIte]
        have hlt_P : (eP i).1 < (eP ⟨i.1 + 1, hi⟩).1 :=
          eP.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        have hgap : (eP i).1.1 + 1 < (eP ⟨i.1 + 1, hi⟩).1.1 :=
          hPsep _ (eP i).2 _ (eP ⟨i.1 + 1, hi⟩).2 hlt_P
        let mid : Fin Slong.card := ⟨(eP i).1.1 + 1, by omega⟩
        have h1 : (eL (eP i).1).1 < (eL mid).1 :=
          eL.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        have h2' : (eL mid).1 < (eL (eP ⟨i.1 + 1, hi⟩).1).1 :=
          eL.strictMono (Fin.mk_lt_mk.mpr hgap)
        have hle1 : lj (eL (eP i).1).1 ≤ rj (eL mid).1 :=
          Nat.log_mono_right (hseq.monotone (Fin.succ_le_castSucc_iff.mpr h1))
        have hlt2 : rj (eL mid).1 < lj (eL mid).1 := (Finset.mem_filter.mp (eL mid).2).2
        have hle3 : lj (eL mid).1 ≤ rj (eL (eP ⟨i.1 + 1, hi⟩).1).1 :=
          Nat.log_mono_right (hseq.monotone (Fin.succ_le_castSucc_iff.mpr h2'))
        omega
      · have hpos : 0 < P.card := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        have heq : i.1 = P.card - 1 := by omega
        simp only [Fin.val_succ, hi, ↓reduceDIte, hpos]
        have hfin : (⟨P.card - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin P.card) = i :=
          Fin.ext heq.symm
        rw [hfin]; omega
    have hseqp_mono : StrictMono seqp := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      have hcur : seqp i.castSucc = rj (eL (eP i).1).1 := by
        simp only [seqp, Fin.val_castSucc, i.2, ↓reduceDIte]
      have hlt1 : rj (eL (eP i).1).1 < lj (eL (eP i).1).1 :=
        (Finset.mem_filter.mp (eL (eP i).1).2).2
      rw [hcur]
      exact hlt1.trans (hstep_lt i)
    have hseqp_ge1 : ∀ i, 1 ≤ seqp i := fun i ↦ by
      dsimp only [seqp]
      split_ifs
      · exact hrj_pos _
      · omega
      · exact le_rfl
    refine ⟨P.card, seqp, hseqp_mono, hseqp_ge1, fun a ↦ ?_⟩
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h20 : (0 : ℝ) < 2 := by norm_num
    have hsum_eq :
        (∑ t ∈ P, ⨆ (N : ℕ) (_ : seq (eL t).1.castSucc ≤ N ∧
            N < seq (eL t).1.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq (eL t).1.castSucc)‖ ^ (2 : ℝ)) =
        ∑ i : Fin P.card, ⨆ (N : ℕ) (_ : seq (eL (eP i).1).1.castSucc ≤ N ∧
            N < seq (eL (eP i).1).1.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq (eL (eP i).1).1.castSucc)‖ ^ (2 : ℝ) := by
      rw [← Finset.sum_coe_sort P, ← eP.toEquiv.sum_comp]
      rfl
    rw [hsum_eq]
    set u1 : Fin P.card → ℝ≥0∞ := fun i ↦
      (⨆ (m : ℕ) (_ : seqp i.castSucc ≤ m ∧ m < seqp i.succ ∧ 1 ≤ m),
        ENNReal.ofReal ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    set u2 : Fin P.card → ℝ≥0∞ := fun i ↦
      (∑ m ∈ Finset.Ico (seqp i.castSucc) (seqp i.succ),
        rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    set u3 : Fin P.card → ℝ≥0∞ := fun i ↦
      rVariationSeminorm (Set.Ico (2 ^ seqp i.castSucc) (2 ^ (seqp i.castSucc + 1))) 2 a
    have hterm : ∀ i : Fin P.card,
        (⨆ (N : ℕ) (_ : seq (eL (eP i).1).1.castSucc ≤ N ∧
            N < seq (eL (eP i).1).1.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq (eL (eP i).1).1.castSucc)‖ ^ (2 : ℝ)) ≤
          (u1 i + (u2 i + u3 i)) ^ (2 : ℝ) := fun i ↦ by
      refine iSup_le fun N ↦ iSup_le fun hN ↦ ENNReal.rpow_le_rpow ?_ h20.le
      set j := (eL (eP i).1).1
      set m := Nat.log 2 N
      have hseqp_i : seqp i.castSucc = rj j := by
        simp only [seqp, Fin.val_castSucc, i.2, ↓reduceDIte, j]
      have hm_lo : seqp i.castSucc ≤ m := by
        rw [hseqp_i]; exact Nat.log_mono_right hN.1
      have hm_hi : m < seqp i.succ :=
        (Nat.log_mono_right hN.2.1.le).trans_lt (hstep_lt i)
      have hm_pos : 1 ≤ m := (hseqp_ge1 i.castSucc).trans hm_lo
      have hN_mem : N ∈ Set.Ico (2 ^ m) (2 ^ (m + 1)) :=
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) N⟩
      have h2m_mem : 2 ^ m ∈ Set.Ico (2 ^ m) (2 ^ (m + 1)) :=
        ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)⟩
      have hseq_mem : seq j.castSucc ∈
          Set.Ico (2 ^ seqp i.castSucc) (2 ^ (seqp i.castSucc + 1)) := by
        rw [hseqp_i]
        exact ⟨Nat.pow_log_le_self 2 (by have := h2 j.castSucc; omega),
          Nat.lt_pow_succ_log_self (by norm_num) (seq j.castSucc)⟩
      have h2r_mem : 2 ^ seqp i.castSucc ∈
          Set.Ico (2 ^ seqp i.castSucc) (2 ^ (seqp i.castSucc + 1)) :=
        ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)⟩
      have htri : ‖a N - a (seq j.castSucc)‖ ≤
          ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖ +
          (‖a N - a (2 ^ m)‖ + ‖a (2 ^ seqp i.castSucc) - a (seq j.castSucc)‖) := by
        have heq : a N - a (seq j.castSucc) =
            (a (2 ^ m) - a (2 ^ seqp i.castSucc)) +
              ((a N - a (2 ^ m)) + (a (2 ^ seqp i.castSucc) - a (seq j.castSucc))) := by ring
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      have hb1 : ENNReal.ofReal ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖ ≤ u1 i := by
        have hle : ENNReal.ofReal ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖ ^ (2 : ℝ) ≤
            ⨆ (m' : ℕ) (_ : seqp i.castSucc ≤ m' ∧ m' < seqp i.succ ∧ 1 ≤ m'),
              ENNReal.ofReal ‖a (2 ^ m') - a (2 ^ seqp i.castSucc)‖ ^ (2 : ℝ) :=
          le_iSup_of_le m <| le_iSup_of_le ⟨hm_lo, hm_hi, hm_pos⟩ le_rfl
        calc ENNReal.ofReal ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖
            = (ENNReal.ofReal ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ u1 i := ENNReal.rpow_le_rpow hle h12
      have hb2 : ENNReal.ofReal ‖a N - a (2 ^ m)‖ ≤ u2 i := by
        have hv := ofReal_norm_sub_le_rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1)))
          h20 a hN_mem h2m_mem
        have hle : rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a ^ (2 : ℝ) ≤
            ∑ m' ∈ Finset.Ico (seqp i.castSucc) (seqp i.succ),
              rVariationSeminorm (Set.Ico (2 ^ m') (2 ^ (m' + 1))) 2 a ^ (2 : ℝ) :=
          Finset.single_le_sum
            (f := fun m' ↦ rVariationSeminorm (Set.Ico (2 ^ m') (2 ^ (m' + 1))) 2 a ^ (2 : ℝ))
            (fun _ _ ↦ bot_le) (Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩)
        calc ENNReal.ofReal ‖a N - a (2 ^ m)‖
            ≤ rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a := hv
          _ = (rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ u2 i := ENNReal.rpow_le_rpow hle h12
      have hb3 : ENNReal.ofReal ‖a (2 ^ seqp i.castSucc) - a (seq j.castSucc)‖ ≤ u3 i :=
        ofReal_norm_sub_le_rVariationSeminorm _ h20 a h2r_mem hseq_mem
      calc ENNReal.ofReal ‖a N - a (seq j.castSucc)‖
          ≤ ENNReal.ofReal ‖a (2 ^ m) - a (2 ^ seqp i.castSucc)‖ +
              (ENNReal.ofReal ‖a N - a (2 ^ m)‖ +
                ENNReal.ofReal ‖a (2 ^ seqp i.castSucc) - a (seq j.castSucc)‖) := by
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
            exact ENNReal.ofReal_le_ofReal htri
        _ ≤ u1 i + (u2 i + u3 i) := add_le_add hb1 (add_le_add hb2 hb3)
    have hu1 : (∑ i : Fin P.card, u1 i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        oscillationOperator {k : ℕ | 1 ≤ k} P.card seqp (fun k ↦ a (2 ^ k)) := by
      rw [oscillationOperator_def]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u1]; rw [← ENNReal.rpow_mul]; norm_num
    have hu2 : (∑ i : Fin P.card, u2 i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ shortTwoVar 0 a := by
      rw [shortTwoVar_def]
      refine ENNReal.rpow_le_rpow ?_ h12
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin P.card)) : Set (Fin P.card))
          (fun i ↦ Finset.Ico (seqp i.castSucc) (seqp i.succ)) := fun i _ j _ hij ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hmi hmj
        rw [Finset.mem_Ico] at hmi hmj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have := hseqp_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
        · have := hseqp_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt); omega
      calc ∑ i : Fin P.card, u2 i ^ (2 : ℝ)
          = ∑ i : Fin P.card, ∑ m ∈ Finset.Ico (seqp i.castSucc) (seqp i.succ),
              rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a ^ (2 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [u2]; rw [← ENNReal.rpow_mul]; norm_num
        _ = ∑ m ∈ Finset.univ.biUnion (fun i : Fin P.card ↦
              Finset.Ico (seqp i.castSucc) (seqp i.succ)),
              (if 0 ≤ m then rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a ^ (2 : ℝ)
                else 0) := by
            rw [Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun m _ ↦ by simp
        _ ≤ _ := sum_le_tsum _
    have hu3 : (∑ i : Fin P.card, u3 i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ shortTwoVar 0 a := by
      rw [shortTwoVar_def]
      refine ENNReal.rpow_le_rpow ?_ h12
      have hinj : Function.Injective (fun i : Fin P.card ↦ seqp i.castSucc) := fun _ _ h ↦
        Fin.castSucc_injective _ (hseqp_mono.injective h)
      calc ∑ i : Fin P.card, u3 i ^ (2 : ℝ)
          = ∑ m ∈ Finset.univ.image (fun i : Fin P.card ↦ seqp i.castSucc),
              (if 0 ≤ m then rVariationSeminorm (Set.Ico (2 ^ m) (2 ^ (m + 1))) 2 a ^ (2 : ℝ)
                else 0) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [u3]
        _ ≤ _ := sum_le_tsum _
    calc (∑ i : Fin P.card, ⨆ (N : ℕ) (_ : seq (eL (eP i).1).1.castSucc ≤ N ∧
            N < seq (eL (eP i).1).1.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq (eL (eP i).1).1.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (∑ i : Fin P.card, (u1 i + (u2 i + u3 i)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hterm i) h12
      _ ≤ (∑ i : Fin P.card, u1 i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
            ((∑ i : Fin P.card, u2 i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
              (∑ i : Fin P.card, u3 i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
          (ENNReal.Lp_add_le Finset.univ u1 (fun i ↦ u2 i + u3 i) (by norm_num)).trans
            (add_le_add_right (ENNReal.Lp_add_le Finset.univ u2 u3 (by norm_num)) _)
      _ ≤ oscillationOperator {k : ℕ | 1 ≤ k} P.card seqp (fun k ↦ a (2 ^ k)) +
            (shortTwoVar 0 a + shortTwoVar 0 a) := by
          rw [hu1]; exact add_le_add_right (add_le_add hu2 hu3) _
      _ = oscillationOperator {k : ℕ | 1 ≤ k} P.card seqp (fun k ↦ a (2 ^ k)) +
            2 * shortTwoVar 0 a := by rw [two_mul]
  obtain ⟨J₁, seq₁, hmono₁, hge₁, hbound₁⟩ := hbuild SevenIdx fun t₁ h1 t₂ h2 hlt ↦ by
    have hp1 : t₁.1 % 2 = 0 := (Finset.mem_filter.mp h1).2
    have hp2 : t₂.1 % 2 = 0 := (Finset.mem_filter.mp h2).2
    have : t₁.1 < t₂.1 := hlt
    omega
  obtain ⟨J₂, seq₂, hmono₂, hge₂, hbound₂⟩ := hbuild SoddIdx fun t₁ h1 t₂ h2 hlt ↦ by
    have hp1 : t₁.1 % 2 = 1 := (Finset.mem_filter.mp h1).2
    have hp2 : t₂.1 % 2 = 1 := (Finset.mem_filter.mp h2).2
    have : t₁.1 < t₂.1 := hlt
    omega
  refine ⟨J₁, J₂, seq₁, seq₂, hmono₁, hmono₂, hge₁, hge₂, fun a ↦ ?_⟩
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hshort : (∑ j ∈ Sshort, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
      ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ shortTwoVar 0 a := by
    rw [shortTwoVar_def]
    refine ENNReal.rpow_le_rpow ?_ h12
    have hfib : ∀ k : ℕ,
        ∑ j ∈ Sshort.filter fun j ↦ rj j = k,
          (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ≤
          if 0 ≤ k then rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ)
          else 0 := fun k ↦ by
      simp only [Nat.zero_le, ↓reduceIte]
      set Sk := Sshort.filter fun j ↦ rj j = k
      rcases Nat.eq_zero_or_pos Sk.card with h0 | hpos
      · simp [Finset.card_eq_zero.mp h0]
      · let eK : Fin Sk.card ≃o Sk := Sk.orderIsoOfFin rfl
        let seqK : Fin (Sk.card + 1) → ℕ := fun i ↦
          if hi : i.1 < Sk.card then seq (eK ⟨i.1, hi⟩).1.castSucc
          else seq (eK ⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩).1.succ
        have hseqK_mono : StrictMono seqK := by
          intro i₁ i₂ hlt
          dsimp only [seqK]
          by_cases h1 : i₁.1 < Sk.card <;> by_cases h2' : i₂.1 < Sk.card
          · simp only [h1, h2', ↓reduceDIte]
            exact hseq (Fin.castSucc_lt_castSucc_iff.mpr (eK.strictMono (Fin.mk_lt_mk.mpr hlt)))
          · simp only [h1, h2', ↓reduceDIte]
            have hle : (eK ⟨i₁.1, h1⟩).1 ≤ (eK ⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩).1 :=
              eK.monotone (Fin.mk_le_mk.mpr (by omega))
            exact hseq (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hle)
              Fin.castSucc_lt_succ)
          · omega
          · omega
        have hseqK_mem : ∀ i : Fin (Sk.card + 1), seqK i ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) := by
          intro i
          dsimp only [seqK]
          by_cases hi : i.1 < Sk.card
          · simp only [hi, ↓reduceDIte]
            have hrk : rj (eK ⟨i.1, hi⟩).1 = k := (Finset.mem_filter.mp (eK ⟨i.1, hi⟩).2).2
            rw [← hrk]
            have hpos_s : 2 ≤ seq (eK ⟨i.1, hi⟩).1.castSucc := h2 _
            exact ⟨Nat.pow_log_le_self 2 (by omega),
              Nat.lt_pow_succ_log_self (by norm_num) _⟩
          · simp only [hi, ↓reduceDIte]
            have hmemf := Finset.mem_filter.mp
              (eK ⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩).2
            have hlk : lj (eK ⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩).1 = k :=
              (Finset.mem_filter.mp hmemf.1).2.symm.trans hmemf.2
            rw [← hlk]
            have hpos_s : 2 ≤ seq (eK ⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩).1.succ := h2 _
            exact ⟨Nat.pow_log_le_self 2 (by omega),
              Nat.lt_pow_succ_log_self (by norm_num) _⟩
        have hosc := oscillationOperator_le_rVariationSeminorm_two
          (Set.Ico (2 ^ k) (2 ^ (k + 1))) Sk.card hseqK_mono hseqK_mem a
        rw [oscillationOperator_def] at hosc
        have hpow := ENNReal.rpow_le_rpow hosc (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
        refine le_trans ?_ hpow
        rw [← Finset.sum_coe_sort Sk, ← eK.toEquiv.sum_comp]
        refine Finset.sum_le_sum fun i _ ↦ iSup_le fun N ↦ iSup_le fun hN ↦ ?_
        have hlo : seqK i.castSucc ≤ N := by
          simpa only [seqK, Fin.val_castSucc, i.2, ↓reduceDIte, RelIso.coe_fn_toEquiv] using hN.1
        have hhi : N < seqK i.succ := by
          dsimp only [seqK]
          by_cases hi : i.1 + 1 < Sk.card
          · simp only [Fin.val_succ, hi, ↓reduceDIte]
            have hlt_e : (eK i).1 < (eK ⟨i.1 + 1, hi⟩).1 :=
              eK.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
            exact hN.2.1.trans_le (hseq.monotone (Fin.succ_le_castSucc_iff.mpr hlt_e))
          · simp only [Fin.val_succ, hi, ↓reduceDIte]
            have hfin : (⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin Sk.card) = i :=
              Fin.ext (by dsimp only; have := i.2; omega)
            rw [hfin]; exact hN.2.1
        have hN_mem : N ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) :=
          ⟨(hseqK_mem i.castSucc).1.trans hlo, hhi.trans (hseqK_mem i.succ).2⟩
        have hcast : seqK i.castSucc = seq (eK i).1.castSucc := by
          simp only [seqK, Fin.val_castSucc, i.2, ↓reduceDIte]
        simp only [RelIso.coe_fn_toEquiv]
        rw [← hcast]
        exact le_iSup_of_le N <| le_iSup_of_le ⟨hlo, hhi, hN_mem⟩ le_rfl
    have hpart : ∑ j ∈ Sshort,
        (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
          ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) =
        ∑ k ∈ Sshort.image rj, ∑ j ∈ Sshort.filter fun j ↦ rj j = k,
          (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) :=
      (Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem rj hj) _).symm
    rw [hpart]
    exact (Finset.sum_le_sum fun k _ ↦ hfib k).trans (sum_le_tsum _)
  have hsplit :
      (∑ j : Fin J, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) =
      (∑ j ∈ Sshort, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) +
      ((∑ t ∈ SevenIdx, ⨆ (N : ℕ) (_ : seq (eL t).1.castSucc ≤ N ∧
          N < seq (eL t).1.succ ∧ 1 ≤ N),
          ENNReal.ofReal ‖a N - a (seq (eL t).1.castSucc)‖ ^ (2 : ℝ)) +
       (∑ t ∈ SoddIdx, ⨆ (N : ℕ) (_ : seq (eL t).1.castSucc ≤ N ∧
          N < seq (eL t).1.succ ∧ 1 ≤ N),
          ENNReal.ofReal ‖a N - a (seq (eL t).1.castSucc)‖ ^ (2 : ℝ))) := by
    have hunion1 : (Finset.univ : Finset (Fin J)) = Sshort ∪ Slong := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Sshort, Slong,
        true_and, true_iff]
      exact eq_or_lt_of_le (hrl j)
    have hdisj1 : Disjoint Sshort Slong := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hunion2 : (Finset.univ : Finset (Fin Slong.card)) = SevenIdx ∪ SoddIdx := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, SevenIdx, SoddIdx,
        true_and, true_iff]; omega
    have hdisj2 : Disjoint SevenIdx SoddIdx := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    rw [hunion1, Finset.sum_union hdisj1]
    congr 1
    rw [← Finset.sum_coe_sort Slong, ← eL.toEquiv.sum_comp, hunion2, Finset.sum_union hdisj2]
    rfl
  rw [oscillationOperator_def]
  change (∑ j : Fin J, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
      ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ _
  rw [hsplit]
  calc _ ≤ (∑ j ∈ Sshort, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ 1 ≤ N),
            ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          ((∑ t ∈ SevenIdx, ⨆ (N : ℕ) (_ : seq (eL t).1.castSucc ≤ N ∧
              N < seq (eL t).1.succ ∧ 1 ≤ N),
              ENNReal.ofReal ‖a N - a (seq (eL t).1.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
           (∑ t ∈ SoddIdx, ⨆ (N : ℕ) (_ : seq (eL t).1.castSucc ≤ N ∧
              N < seq (eL t).1.succ ∧ 1 ≤ N),
              ENNReal.ofReal ‖a N - a (seq (eL t).1.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        (ENNReal.rpow_add_le_add_rpow _ _ h12 (by norm_num)).trans
          (add_le_add_right (ENNReal.rpow_add_le_add_rpow _ _ h12 (by norm_num)) _)
    _ ≤ shortTwoVar 0 a +
          ((oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) +
              2 * shortTwoVar 0 a) +
           (oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) +
              2 * shortTwoVar 0 a)) :=
        add_le_add hshort (add_le_add (hbound₁ a) (hbound₂ a))
    _ ≤ 2 * oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) +
          2 * oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) +
          6 * shortTwoVar 0 a := by
        have h1 : oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) ≤
            2 * oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) :=
          le_mul_of_one_le_left' (by norm_num)
        have h2' : oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) ≤
            2 * oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) :=
          le_mul_of_one_le_left' (by norm_num)
        have h3 : shortTwoVar 0 a + (2 * shortTwoVar 0 a + 2 * shortTwoVar 0 a) ≤
            6 * shortTwoVar 0 a := by
          calc shortTwoVar 0 a + (2 * shortTwoVar 0 a + 2 * shortTwoVar 0 a)
              = 5 * shortTwoVar 0 a := by ring
            _ ≤ 6 * shortTwoVar 0 a := by gcongr; norm_num
        calc shortTwoVar 0 a +
              ((oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) +
                  2 * shortTwoVar 0 a) +
               (oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) +
                  2 * shortTwoVar 0 a))
            = oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) +
                oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) +
                (shortTwoVar 0 a + (2 * shortTwoVar 0 a + 2 * shortTwoVar 0 a)) := by ring
          _ ≤ 2 * oscillationOperator {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ a (2 ^ k)) +
                2 * oscillationOperator {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ a (2 ^ k)) +
                6 * shortTwoVar 0 a := add_le_add (add_le_add h1 h2') h3

/-- Canonical dyadic interval decomposition of `[u, v] ⊆ [0, 2^L]` into dyadic subintervals
`[m * 2^(L - l), (m + 1) * 2^(L - l)]` (`0 ≤ l ≤ L`, `0 ≤ m < 2^l`), using at most `2` intervals
per level `l` (and at most `1` per level when `u = 0` or `v = 2^L`). -/
private def dyadicPath : (L : ℕ) → ℕ → ℕ → Finset (ℕ × ℕ)
  | 0, u, v => if u = 0 ∧ v = 1 then {(0, 0)} else ∅
  | L + 1, u, v =>
      if u = v then ∅
      else if u = 0 ∧ v = 2 ^ (L + 1) then {(0, 0)}
      else if v ≤ 2 ^ L then
        (dyadicPath L u v).image fun p ↦ (p.1 + 1, p.2)
      else if 2 ^ L ≤ u then
        (dyadicPath L (u - 2 ^ L) (v - 2 ^ L)).image fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1)
      else
        ((dyadicPath L u (2 ^ L)).image fun p ↦ (p.1 + 1, p.2)) ∪
        ((dyadicPath L 0 (v - 2 ^ L)).image fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1))

private lemma dyadicPath_mem_bounds : ∀ (L u v : ℕ), u ≤ v → v ≤ 2 ^ L →
    ∀ p ∈ dyadicPath L u v,
      p.1 ≤ L ∧ p.2 < 2 ^ p.1 ∧
      u ≤ p.2 * 2 ^ (L - p.1) ∧ (p.2 + 1) * 2 ^ (L - p.1) ≤ v := by
  intro L
  induction L with
  | zero =>
    intro u v huv hv p hp
    simp only [dyadicPath] at hp
    split_ifs at hp with h
    · rw [Finset.mem_singleton] at hp; subst hp
      refine ⟨le_rfl, by norm_num, by simp [h.1], by simp [h.2]⟩
    · simp at hp
  | succ L ih =>
    intro u v huv hv p hp
    simp only [dyadicPath] at hp
    split_ifs at hp with heq hfull hle hge
    · simp at hp
    · rw [Finset.mem_singleton] at hp; subst hp
      refine ⟨Nat.zero_le _, by norm_num, by simp [hfull.1], by simp [hfull.2]⟩
    · rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hl, hm, hu', hv'⟩ := ih u v huv hle q hq
      have hsub : L + 1 - (q.1 + 1) = L - q.1 := by omega
      refine ⟨by omega, ?_, by rw [hsub]; exact hu', by rw [hsub]; exact hv'⟩
      calc q.2 < 2 ^ q.1 := hm
        _ < 2 ^ (q.1 + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    · rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      obtain ⟨hl, hm, hu', hv''⟩ := ih (u - 2 ^ L) (v - 2 ^ L) (by omega) hv' q hq
      have hsub : L + 1 - (q.1 + 1) = L - q.1 := by omega
      have hpow : 2 ^ q.1 * 2 ^ (L - q.1) = 2 ^ L := by
        rw [← pow_add, Nat.add_sub_of_le hl]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · dsimp only
        have hq2 : 2 ^ (q.1 + 1) = 2 ^ q.1 + 2 ^ q.1 := by ring
        omega
      · dsimp only; rw [hsub, add_mul, hpow]; omega
      · dsimp only
        rw [hsub, show q.2 + 2 ^ q.1 + 1 = (q.2 + 1) + 2 ^ q.1 by omega, add_mul, hpow]; omega
    · rw [Finset.mem_union] at hp
      rcases hp with hp | hp
      · rw [Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        obtain ⟨hl, hm, hu', hv'⟩ := ih u (2 ^ L) (by omega) le_rfl q hq
        have hsub : L + 1 - (q.1 + 1) = L - q.1 := by omega
        refine ⟨by omega, ?_, by rw [hsub]; exact hu', ?_⟩
        · calc q.2 < 2 ^ q.1 := hm
            _ < 2 ^ (q.1 + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
        · dsimp only; rw [hsub]; omega
      · rw [Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
        have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
        obtain ⟨hl, hm, hu', hv''⟩ := ih 0 (v - 2 ^ L) (Nat.zero_le _) hv' q hq
        have hsub : L + 1 - (q.1 + 1) = L - q.1 := by omega
        have hpow : 2 ^ q.1 * 2 ^ (L - q.1) = 2 ^ L := by
          rw [← pow_add, Nat.add_sub_of_le hl]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · dsimp only
          have hq2 : 2 ^ (q.1 + 1) = 2 ^ q.1 + 2 ^ q.1 := by ring
          omega
        · dsimp only; rw [hsub, add_mul, hpow]; omega
        · dsimp only
          rw [hsub, show q.2 + 2 ^ q.1 + 1 = (q.2 + 1) + 2 ^ q.1 by omega, add_mul, hpow]; omega

private lemma dyadicPath_sum_eq : ∀ (L M u v : ℕ) (a : ℕ → ℂ), u ≤ v → v ≤ 2 ^ L →
    ∑ p ∈ dyadicPath L u v,
      (a (M + (p.2 + 1) * 2 ^ (L - p.1)) - a (M + p.2 * 2 ^ (L - p.1))) =
    a (M + v) - a (M + u) := by
  intro L
  induction L with
  | zero =>
    intro M u v a huv hv
    simp only [dyadicPath]
    split_ifs with h
    · simp [h.1, h.2]
    · have : u = v := by omega
      simp [this]
  | succ L ih =>
    intro M u v a huv hv
    simp only [dyadicPath]
    split_ifs with heq hfull hle hge
    · simp [heq]
    · simp [hfull.1, hfull.2]
    · rw [Finset.sum_image (g := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) fun _ _ _ _ h ↦ by
        simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2]
      have hcongr : ∀ q ∈ dyadicPath L u v,
          a (M + (q.2 + 1) * 2 ^ (L + 1 - (q.1 + 1))) -
            a (M + q.2 * 2 ^ (L + 1 - (q.1 + 1))) =
          a (M + (q.2 + 1) * 2 ^ (L - q.1)) - a (M + q.2 * 2 ^ (L - q.1)) := fun _ _ ↦ by
        simp only [Nat.add_sub_add_right]
      rw [Finset.sum_congr rfl hcongr]
      exact ih M u v a huv hle
    · rw [Finset.sum_image (g := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2 + 2 ^ p.1)) fun _ _ _ _ h ↦ by
        simp only [Prod.mk.injEq, add_left_inj] at h
        exact Prod.ext h.1 (by rw [h.1] at h; omega)]
      have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      have hcongr : ∀ q ∈ dyadicPath L (u - 2 ^ L) (v - 2 ^ L),
          a (M + (q.2 + 2 ^ q.1 + 1) * 2 ^ (L + 1 - (q.1 + 1))) -
            a (M + (q.2 + 2 ^ q.1) * 2 ^ (L + 1 - (q.1 + 1))) =
          a ((M + 2 ^ L) + (q.2 + 1) * 2 ^ (L - q.1)) -
            a ((M + 2 ^ L) + q.2 * 2 ^ (L - q.1)) := fun q hq ↦ by
        have hl := (dyadicPath_mem_bounds L _ _ (by omega) hv' q hq).1
        have hpow : 2 ^ q.1 * 2 ^ (L - q.1) = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hl]
        have h1 : M + (q.2 + 2 ^ q.1 + 1) * 2 ^ (L + 1 - (q.1 + 1)) =
            (M + 2 ^ L) + (q.2 + 1) * 2 ^ (L - q.1) := by
          rw [Nat.add_sub_add_right, show q.2 + 2 ^ q.1 + 1 = (q.2 + 1) + 2 ^ q.1 by omega,
            add_mul, hpow]; omega
        have h2 : M + (q.2 + 2 ^ q.1) * 2 ^ (L + 1 - (q.1 + 1)) =
            (M + 2 ^ L) + q.2 * 2 ^ (L - q.1) := by
          rw [Nat.add_sub_add_right, add_mul, hpow]; omega
        rw [h1, h2]
      rw [Finset.sum_congr rfl hcongr, ih (M + 2 ^ L) (u - 2 ^ L) (v - 2 ^ L) a (by omega) hv']
      have h1 : M + 2 ^ L + (v - 2 ^ L) = M + v := by omega
      have h2 : M + 2 ^ L + (u - 2 ^ L) = M + u := by omega
      rw [h1, h2]
    · have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      have hdisj : Disjoint
          ((dyadicPath L u (2 ^ L)).image fun p ↦ (p.1 + 1, p.2))
          ((dyadicPath L 0 (v - 2 ^ L)).image fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_image] at hp1 hp2
        obtain ⟨q1, hq1, rfl⟩ := hp1
        obtain ⟨q2, _, hqeq⟩ := hp2
        have hfst : q2.1 = q1.1 := Nat.succ.inj (congrArg Prod.fst hqeq)
        have hsnd : q2.2 + 2 ^ q2.1 = q1.2 := congrArg Prod.snd hqeq
        have hm1 := (dyadicPath_mem_bounds L u (2 ^ L) (by omega) le_rfl q1 hq1).2.1
        rw [hfst] at hsnd; omega
      rw [Finset.sum_union hdisj,
        Finset.sum_image (g := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) fun _ _ _ _ h ↦ by
          simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2,
        Finset.sum_image (g := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2 + 2 ^ p.1)) fun _ _ _ _ h ↦ by
          simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext h.1 (by rw [h.1] at h; omega)]
      have hcongr1 : ∀ q ∈ dyadicPath L u (2 ^ L),
          a (M + (q.2 + 1) * 2 ^ (L + 1 - (q.1 + 1))) -
            a (M + q.2 * 2 ^ (L + 1 - (q.1 + 1))) =
          a (M + (q.2 + 1) * 2 ^ (L - q.1)) - a (M + q.2 * 2 ^ (L - q.1)) := fun _ _ ↦ by
        simp only [Nat.add_sub_add_right]
      have hcongr2 : ∀ q ∈ dyadicPath L 0 (v - 2 ^ L),
          a (M + (q.2 + 2 ^ q.1 + 1) * 2 ^ (L + 1 - (q.1 + 1))) -
            a (M + (q.2 + 2 ^ q.1) * 2 ^ (L + 1 - (q.1 + 1))) =
          a ((M + 2 ^ L) + (q.2 + 1) * 2 ^ (L - q.1)) -
            a ((M + 2 ^ L) + q.2 * 2 ^ (L - q.1)) := fun q hq ↦ by
        have hl := (dyadicPath_mem_bounds L 0 (v - 2 ^ L) (Nat.zero_le _) hv' q hq).1
        have hpow : 2 ^ q.1 * 2 ^ (L - q.1) = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hl]
        have h1 : M + (q.2 + 2 ^ q.1 + 1) * 2 ^ (L + 1 - (q.1 + 1)) =
            (M + 2 ^ L) + (q.2 + 1) * 2 ^ (L - q.1) := by
          rw [Nat.add_sub_add_right, show q.2 + 2 ^ q.1 + 1 = (q.2 + 1) + 2 ^ q.1 by omega,
            add_mul, hpow]; omega
        have h2 : M + (q.2 + 2 ^ q.1) * 2 ^ (L + 1 - (q.1 + 1)) =
            (M + 2 ^ L) + q.2 * 2 ^ (L - q.1) := by
          rw [Nat.add_sub_add_right, add_mul, hpow]; omega
        rw [h1, h2]
      rw [Finset.sum_congr rfl hcongr1, Finset.sum_congr rfl hcongr2,
        ih M u (2 ^ L) a (by omega) le_rfl,
        ih (M + 2 ^ L) 0 (v - 2 ^ L) a (Nat.zero_le _) hv']
      have hv_eq : M + 2 ^ L + (v - 2 ^ L) = M + v := by omega
      rw [hv_eq, add_zero]; ring

private lemma filter_image_shift_zero_empty (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    ((S.image fun p ↦ (p.1 + 1, f p)).filter (·.1 = 0)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_image] at hp
  obtain ⟨q, _, rfl⟩ := hp
  simp

private lemma filter_image_shift_card_le (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (l : ℕ) :
    ((S.image fun p ↦ (p.1 + 1, f p)).filter (·.1 = l + 1)).card ≤
      (S.filter (·.1 = l)).card := by
  calc _ ≤ ((S.filter (·.1 = l)).image fun p ↦ (p.1 + 1, f p)).card := by
        refine Finset.card_le_card fun p hp ↦ ?_
        rw [Finset.mem_filter, Finset.mem_image] at hp
        obtain ⟨⟨q, hq, rfl⟩, hql⟩ := hp
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, by omega⟩, rfl⟩
    _ ≤ (S.filter (·.1 = l)).card := Finset.card_image_le

private lemma dyadicPath_level_card_le_one : ∀ (L u v : ℕ), u ≤ v → v ≤ 2 ^ L →
    (u = 0 ∨ v = 2 ^ L) → ∀ l : ℕ, ((dyadicPath L u v).filter (·.1 = l)).card ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro u v _ _ _ l
    simp only [dyadicPath]
    split_ifs
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · simp
  | succ L ih =>
    intro u v huv hv hbd l
    simp only [dyadicPath]
    split_ifs with heq hfull hle hge
    · simp
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · have hbd' : u = 0 ∨ v = 2 ^ L := by
        rcases hbd with rfl | rfl
        · exact Or.inl rfl
        · exfalso
          have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
          have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
          omega
      rcases l with _ | l
      · rw [filter_image_shift_zero_empty]; simp
      · exact (filter_image_shift_card_le _ (·.2) l).trans (ih u v huv hle hbd' l)
    · have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      have hbd' : u - 2 ^ L = 0 ∨ v - 2 ^ L = 2 ^ L := by
        rcases hbd with rfl | rfl
        · exfalso; have : 0 < 2 ^ L := Nat.two_pow_pos L; omega
        · right; omega
      rcases l with _ | l
      · rw [filter_image_shift_zero_empty]; simp
      · exact (filter_image_shift_card_le _ (fun p ↦ p.2 + 2 ^ p.1) l).trans
          (ih (u - 2 ^ L) (v - 2 ^ L) (by omega) hv' hbd' l)
    · have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      rcases hbd with rfl | rfl
      · have hleft : dyadicPath L 0 (2 ^ L) = {(0, 0)} := by
          cases L with
          | zero => simp [dyadicPath]
          | succ L' => simp [dyadicPath, Nat.ne_of_lt (Nat.two_pow_pos (L' + 1))]
        have hright_ge1 : ∀ q ∈ dyadicPath L 0 (v - 2 ^ L), 1 ≤ q.1 := by
          intro q hq
          by_contra h0
          have hq0 : q.1 = 0 := by omega
          have hb := dyadicPath_mem_bounds L 0 (v - 2 ^ L) (Nat.zero_le _) hv' q hq
          rw [hq0, Nat.sub_zero] at hb
          have hq2 : q.2 = 0 := by have := hb.2.1; simp at this; omega
          rw [hq2] at hb
          have : 2 ^ L ≤ v - 2 ^ L := by simpa using hb.2.2.2
          exact hfull ⟨rfl, by omega⟩
        rw [hleft, Finset.image_singleton]
        rcases l with _ | l
        · have hempty : (({(1, 0)} ∪ (dyadicPath L 0 (v - 2 ^ L)).image
              fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1)).filter (·.1 = 0)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp
            rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hp
            rcases hp with rfl | ⟨q, _, rfl⟩ <;> simp
          rw [hempty]; simp
        · rcases l with _ | l'
          · have hsub : (({(1, 0)} ∪ (dyadicPath L 0 (v - 2 ^ L)).image
                fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1)).filter (·.1 = 1)) ⊆ {(1, 0)} := by
              intro p hp
              rw [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_image] at hp
              rcases hp.1 with rfl | ⟨q, hq, rfl⟩
              · exact Finset.mem_singleton_self _
              · exfalso; have := hright_ge1 q hq; dsimp at hp; omega
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : (({(1, 0)} ∪ (dyadicPath L 0 (v - 2 ^ L)).image
                fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1)).filter (·.1 = l' + 2)) ⊆
                ((dyadicPath L 0 (v - 2 ^ L)).image
                  fun p ↦ (p.1 + 1, p.2 + 2 ^ p.1)).filter (·.1 = l' + 2) := by
              intro p hp
              rw [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hp
              rcases hp.1 with rfl | hmem
              · exfalso; dsimp at hp; omega
              · exact Finset.mem_filter.mpr ⟨hmem, hp.2⟩
            exact (Finset.card_le_card hsub).trans <|
              (filter_image_shift_card_le _ _ (l' + 1)).trans
                (ih 0 (v - 2 ^ L) (Nat.zero_le _) hv' (Or.inl rfl) (l' + 1))
      · have hv_sub : 2 ^ (L + 1) - 2 ^ L = 2 ^ L := by omega
        have hright : dyadicPath L 0 (2 ^ (L + 1) - 2 ^ L) = {(0, 0)} := by
          rw [hv_sub]
          cases L with
          | zero => simp [dyadicPath]
          | succ L' => simp [dyadicPath, Nat.ne_of_lt (Nat.two_pow_pos (L' + 1))]
        have hleft_ge1 : ∀ q ∈ dyadicPath L u (2 ^ L), 1 ≤ q.1 := by
          intro q hq
          by_contra h0
          have hq0 : q.1 = 0 := by omega
          have hb := dyadicPath_mem_bounds L u (2 ^ L) (by omega) le_rfl q hq
          rw [hq0, Nat.sub_zero] at hb
          have hq2 : q.2 = 0 := by have := hb.2.1; simp at this; omega
          rw [hq2] at hb
          have : u = 0 := by have := hb.2.2.1; simp at this; omega
          exact hfull ⟨this, rfl⟩
        rw [hright, Finset.image_singleton]
        have hsing : ((0, 0).1 + 1, (0, 0).2 + 2 ^ (0, 0).1) = (1, 1) := by norm_num
        rw [hsing]
        rcases l with _ | l
        · have hempty : ((((dyadicPath L u (2 ^ L)).image fun p ↦ (p.1 + 1, p.2)) ∪
              {(1, 1)}).filter (·.1 = 0)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp
            rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hp
            rcases hp with ⟨q, _, rfl⟩ | rfl <;> simp
          rw [hempty]; simp
        · rcases l with _ | l'
          · have hsub : ((((dyadicPath L u (2 ^ L)).image fun p ↦ (p.1 + 1, p.2)) ∪
                {(1, 1)}).filter (·.1 = 1)) ⊆ {(1, 1)} := by
              intro p hp
              rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image,
                Finset.mem_singleton] at hp
              rcases hp.1 with ⟨q, hq, rfl⟩ | rfl
              · exfalso; have := hleft_ge1 q hq; dsimp at hp; omega
              · exact Finset.mem_singleton_self _
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : ((((dyadicPath L u (2 ^ L)).image fun p ↦ (p.1 + 1, p.2)) ∪
                {(1, 1)}).filter (·.1 = l' + 2)) ⊆
                ((dyadicPath L u (2 ^ L)).image fun p ↦ (p.1 + 1, p.2)).filter
                  (·.1 = l' + 2) := by
              intro p hp
              rw [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hp
              rcases hp.1 with hmem | rfl
              · exact Finset.mem_filter.mpr ⟨hmem, hp.2⟩
              · exfalso; dsimp at hp; omega
            exact (Finset.card_le_card hsub).trans <|
              (filter_image_shift_card_le _ _ (l' + 1)).trans
                (ih u (2 ^ L) (by omega) le_rfl (Or.inr rfl) (l' + 1))

private lemma dyadicPath_level_card_le_two : ∀ (L u v : ℕ), u ≤ v → v ≤ 2 ^ L →
    ∀ l : ℕ, ((dyadicPath L u v).filter (·.1 = l)).card ≤ 2 := by
  intro L
  induction L with
  | zero =>
    intro u v _ _ l
    simp only [dyadicPath]
    split_ifs
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · simp
  | succ L ih =>
    intro u v huv hv l
    simp only [dyadicPath]
    split_ifs with heq hfull hle hge
    · simp
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · rcases l with _ | l
      · rw [filter_image_shift_zero_empty]; simp
      · exact (filter_image_shift_card_le _ (·.2) l).trans (ih u v huv hle l)
    · have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      rcases l with _ | l
      · rw [filter_image_shift_zero_empty]; simp
      · exact (filter_image_shift_card_le _ (fun p ↦ p.2 + 2 ^ p.1) l).trans
          (ih (u - 2 ^ L) (v - 2 ^ L) (by omega) hv' l)
    · have h2L : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
      have hv' : v - 2 ^ L ≤ 2 ^ L := by omega
      rw [Finset.filter_union]
      refine (Finset.card_union_le _ _).trans ?_
      rcases l with _ | l
      · rw [filter_image_shift_zero_empty, filter_image_shift_zero_empty]; simp
      · have h1 := (filter_image_shift_card_le (dyadicPath L u (2 ^ L)) (·.2) l).trans
          (dyadicPath_level_card_le_one L u (2 ^ L) (by omega) le_rfl (Or.inr rfl) l)
        have h2 := (filter_image_shift_card_le (dyadicPath L 0 (v - 2 ^ L))
          (fun p ↦ p.2 + 2 ^ p.1) l).trans
          (dyadicPath_level_card_le_one L 0 (v - 2 ^ L) (Nat.zero_le _) hv' (Or.inl rfl) l)
        omega

/-- **Rademacher–Menshov inequality** for $2$-variation on a dyadic interval $[M, M + 2^L]$:
`V^2([M, M + 2^L], a) ≤ 2 * ∑_{l=0}^L (∑_{m=0}^{2^l - 1} |Δ_{l, m} a|^2)^(1/2)`. -/
theorem rVariationSeminorm_two_Icc_dyadic_le (M L : ℕ) (a : ℕ → ℂ) :
    rVariationSeminorm (Set.Icc M (M + 2 ^ L)) 2 a ≤
      2 * ∑ l ∈ Finset.range (L + 1),
        (∑ m ∈ Finset.range (2 ^ l),
          ENNReal.ofReal ‖a (M + (m + 1) * 2 ^ (L - l)) - a (M + m * 2 ^ (L - l))‖ ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := by
  classical
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h20 : (0 : ℝ) < 2 := by norm_num
  let Δ : ℕ × ℕ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ‖a (M + (p.2 + 1) * 2 ^ (L - p.1)) - a (M + p.2 * 2 ^ (L - p.1))‖
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  let Pj : Fin K → Finset (ℕ × ℕ) := fun j ↦ dyadicPath L (s j.castSucc - M) (s j.succ - M)
  have hPj_bds : ∀ (j : Fin K) (p : ℕ × ℕ), p ∈ Pj j →
      p.1 ≤ L ∧ p.2 < 2 ^ p.1 ∧
      s j.castSucc - M ≤ p.2 * 2 ^ (L - p.1) ∧ (p.2 + 1) * 2 ^ (L - p.1) ≤ s j.succ - M := by
    intro j p hp
    rcases hmem j.castSucc with ⟨h1l, h1u⟩
    rcases hmem j.succ with ⟨h2l, h2u⟩
    have hlt := hs j.castSucc_lt_succ
    exact dyadicPath_mem_bounds L _ _ (by omega) (by omega) p hp
  have hstep : ∀ j : Fin K,
      ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ≤
        ∑ l ∈ Finset.range (L + 1), ∑ p ∈ (Pj j).filter (·.1 = l), Δ p := fun j ↦ by
    rcases hmem j.castSucc with ⟨h1l, h1u⟩
    rcases hmem j.succ with ⟨h2l, h2u⟩
    have hlt := hs j.castSucc_lt_succ
    have hsum := dyadicPath_sum_eq L M (s j.castSucc - M) (s j.succ - M) a (by omega) (by omega)
    have heq1 : M + (s j.succ - M) = s j.succ := by omega
    have heq2 : M + (s j.castSucc - M) = s j.castSucc := by omega
    rw [heq1, heq2] at hsum
    calc ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖
        = ENNReal.ofReal ‖∑ p ∈ Pj j,
            (a (M + (p.2 + 1) * 2 ^ (L - p.1)) - a (M + p.2 * 2 ^ (L - p.1)))‖ := by rw [hsum]
      _ ≤ ENNReal.ofReal (∑ p ∈ Pj j,
            ‖a (M + (p.2 + 1) * 2 ^ (L - p.1)) - a (M + p.2 * 2 ^ (L - p.1))‖) :=
          ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ p ∈ Pj j, Δ p := ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      _ = ∑ l ∈ Finset.range (L + 1), ∑ p ∈ (Pj j).filter (·.1 = l), Δ p :=
          (Finset.sum_fiberwise_of_maps_to (fun p hp ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hPj_bds j p hp).1)) _).symm
  have hmink : ∀ (S : Finset ℕ) (f : ℕ → Fin K → ℝ≥0∞),
      (∑ j : Fin K, (∑ l ∈ S, f l j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ∑ l ∈ S, (∑ j : Fin K, f l j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun S f ↦ by
    induction S using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos h20]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (ENNReal.Lp_add_le Finset.univ (f a) (fun j ↦ ∑ l ∈ s, f l j) (by norm_num)).trans
        (add_le_add_right ih _)
  have hlevel : ∀ l ∈ Finset.range (L + 1),
      (∑ j : Fin K, (∑ p ∈ (Pj j).filter (·.1 = l), Δ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        2 * (∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun l hl ↦ by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K))
        (fun j ↦ (Pj j).filter (·.1 = l)) := fun i _ j _ hij ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpi hpj
      have hbi := hPj_bds i p (Finset.mem_filter.mp hpi).1
      have hbj := hPj_bds j p (Finset.mem_filter.mp hpj).1
      have hpos : 0 < 2 ^ (L - p.1) := Nat.two_pow_pos _
      have hstep_p : p.2 * 2 ^ (L - p.1) + 2 ^ (L - p.1) = (p.2 + 1) * 2 ^ (L - p.1) := by ring
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : s i.succ ≤ s j.castSucc := hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        have := hbi.2.2.2; have := hbj.2.2.1; omega
      · have hle : s j.succ ≤ s i.castSucc := hs.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        have := hbj.2.2.2; have := hbi.2.2.1; omega
    have hsq_j : ∀ j : Fin K,
        (∑ p ∈ (Pj j).filter (·.1 = l), Δ p) ^ (2 : ℝ) ≤
          4 * ∑ p ∈ (Pj j).filter (·.1 = l), Δ p ^ (2 : ℝ) := fun j ↦ by
      have hcard : ((Pj j).filter (·.1 = l)).card ≤ 2 := by
        rcases hmem j.castSucc with ⟨h1l, h1u⟩
        rcases hmem j.succ with ⟨h2l, h2u⟩
        have hlt := hs j.castSucc_lt_succ
        exact dyadicPath_level_card_le_two L _ _ (by omega) (by omega) l
      set F := (Pj j).filter (·.1 = l)
      rcases Nat.eq_zero_or_pos F.card with h0 | hpos
      · simp [Finset.card_eq_zero.mp h0, ENNReal.zero_rpow_of_pos h20]
      · rcases Nat.eq_or_lt_of_le hcard with h2c | hlt2
        · obtain ⟨p1, p2, hne, hF⟩ := Finset.card_eq_two.mp h2c
          rw [hF, Finset.sum_pair hne, Finset.sum_pair hne]
          calc (Δ p1 + Δ p2) ^ (2 : ℝ)
              ≤ (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) * (Δ p1 ^ (2 : ℝ) + Δ p2 ^ (2 : ℝ)) :=
                ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
            _ ≤ 4 * (Δ p1 ^ (2 : ℝ) + Δ p2 ^ (2 : ℝ)) := by gcongr; norm_num
        · have h1c : F.card = 1 := by omega
          obtain ⟨p1, hF⟩ := Finset.card_eq_one.mp h1c
          rw [hF]
          simp only [Finset.sum_singleton]
          exact le_mul_of_one_le_left' (by norm_num)
    have hsub : (Finset.univ.biUnion fun j : Fin K ↦ (Pj j).filter (·.1 = l)) ⊆
        (Finset.range (2 ^ l)).image fun m ↦ (l, m) := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨j, _, hpj⟩ := hp
      obtain ⟨hpP, hpl⟩ := Finset.mem_filter.mp hpj
      have hbm := (hPj_bds j p hpP).2.1
      rw [hpl] at hbm
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hbm, Prod.ext hpl.symm rfl⟩
    have hsum_le : ∑ j : Fin K, (∑ p ∈ (Pj j).filter (·.1 = l), Δ p) ^ (2 : ℝ) ≤
        4 * ∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ) := by
      calc _ ≤ ∑ j : Fin K, 4 * ∑ p ∈ (Pj j).filter (·.1 = l), Δ p ^ (2 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hsq_j j
        _ = 4 * ∑ j : Fin K, ∑ p ∈ (Pj j).filter (·.1 = l), Δ p ^ (2 : ℝ) := by
            rw [← Finset.mul_sum]
        _ = 4 * ∑ p ∈ Finset.univ.biUnion (fun j : Fin K ↦ (Pj j).filter (·.1 = l)),
              Δ p ^ (2 : ℝ) := by rw [Finset.sum_biUnion hdisj]
        _ ≤ 4 * ∑ p ∈ (Finset.range (2 ^ l)).image (fun m ↦ (l, m)), Δ p ^ (2 : ℝ) := by
            gcongr
        _ = 4 * ∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.snd h]
    calc (∑ j : Fin K, (∑ p ∈ (Pj j).filter (·.1 = l), Δ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (4 * ∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsum_le h12
      _ = 2 * (∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h12,
            show (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 by
              rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num]
  calc (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ j : Fin K, (∑ l ∈ Finset.range (L + 1),
          ∑ p ∈ (Pj j).filter (·.1 = l), Δ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦
          ENNReal.rpow_le_rpow (hstep j) h20.le) h12
    _ ≤ ∑ l ∈ Finset.range (L + 1),
          (∑ j : Fin K, (∑ p ∈ (Pj j).filter (·.1 = l), Δ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        hmink _ _
    _ ≤ ∑ l ∈ Finset.range (L + 1),
          2 * (∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun l hl ↦ hlevel l hl
    _ = 2 * ∑ l ∈ Finset.range (L + 1),
          (∑ m ∈ Finset.range (2 ^ l), Δ (l, m) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Finset.mul_sum]

end DyadicDecompositions

end MeasureTheory.VariationalTransfer
