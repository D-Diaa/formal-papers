/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.LogRank.Basic
public import PaperLib.Combinatorics.SetFamily.CrossIntersecting

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Equivalences and Forward Reductions for the Log-Rank Conjecture

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the classical Nisan--Wigderson equivalence between the deterministic communication
complexity log-rank conjecture (`Matrix.LogRankConjecture`) and the monochromatic subrectangle
density conjecture (`Matrix.NisanWigdersonConjecture`), Sgall's intersection-matrix reduction to
the cross-intersecting set-family conjecture (`Finset.CrossIntersectingConjecture`), and a concrete
`Fin 4` identity-matrix density example.

## Main results

- `PaperLib.Matrix.logRankConjecture_imp_nisanWigdersonConjecture`: forward Nisan--Wigderson
  implication from `Matrix.LogRankConjecture` to `Matrix.NisanWigdersonConjecture`.
- `PaperLib.Matrix.nisanWigdersonConjecture_iff_logRankConjecture`: the Nisan--Wigderson
  equivalence `Matrix.NisanWigdersonConjecture ↔ Matrix.LogRankConjecture`.
- `PaperLib.Matrix.nisanWigdersonConjecture_imp_crossIntersectingConjecture`: Sgall's forward
  reduction from `Matrix.NisanWigdersonConjecture` to `Finset.CrossIntersectingConjecture`.
- `PaperLib.Matrix.logRankConjecture_imp_crossIntersectingConjecture`: corollary reducing
  `Finset.CrossIntersectingConjecture` to `Matrix.LogRankConjecture`.
- `PaperLib.Matrix.exists_isZeroOne_dense_isMonochromaticRect`: concrete `{0, 1}`-matrix example
  on `Fin 4` with `rank = binaryRank = 4` admitting a `1 / 4`-density monochromatic subrectangle.

## References

- L. Lovász and M. Saks, *Lattices, Möbius functions and communication complexity*, Proc. 29th IEEE
  Symposium on Foundations of Computer Science (FOCS 1988); *J. Comput. System Sci.* (1993).
- N. Nisan and A. Wigderson, *On rank vs. communication complexity*, *Combinatorica* (1995).
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997.
- J. Sgall, *Bounds on pairs of families with restricted intersections*, *Combinatorica* (1999).
- S. Lovett (2021) and N. Singer and M. Sudan (2022), cross-intersecting set-family formulation.
- B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*, Cambridge University Press, 1986, ISBN 0521330599.
- S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, ISBN 978-3-031-41025-3.

## Tags

communication complexity, log-rank conjecture, Nisan--Wigderson equivalence, Sgall reduction
-/

public section

open scoped BigOperators
open Matrix

namespace PaperLib.Matrix

private lemma one_le_logb_two_max_two (k : ℕ) : (1 : ℝ) ≤ Real.logb 2 (max k 2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (max k 2 : ℝ) := by exact_mod_cast le_max_right k 2
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (max k 2 : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

private lemma logb_two_max_le_two_mul_of_le_add_one {a b : ℕ} (hab : a ≤ b + 1) :
    Real.logb 2 (max a 2 : ℝ) ≤ 2 * Real.logb 2 (max b 2 : ℝ) := by
  have ha_pos : (0 : ℝ) < (max a 2 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (le_max_right a 2)
  have hb_pos : (0 : ℝ) < (max b 2 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (le_max_right b 2)
  have hmax : max a 2 ≤ 2 * max b 2 := by omega
  have hmaxR : (max a 2 : ℝ) ≤ 2 * (max b 2 : ℝ) := by exact_mod_cast hmax
  have hb_ge : 1 ≤ Real.logb 2 (max b 2 : ℝ) := one_le_logb_two_max_two b
  calc Real.logb 2 (max a 2 : ℝ)
      ≤ Real.logb 2 (2 * (max b 2 : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) ha_pos hmaxR
    _ = 1 + Real.logb 2 (max b 2 : ℝ) := by
        rw [Real.logb_mul (by norm_num) hb_pos.ne', Real.logb_self_eq_one (by norm_num)]
    _ ≤ 2 * Real.logb 2 (max b 2 : ℝ) := by linarith

private lemma logb_two_max_rpow_le_of_le_add_one {a b : ℕ} {c : ℝ}
    (hab : a ≤ b + 1) (hc : 0 ≤ c) :
    (Real.logb 2 (max a 2 : ℝ)) ^ c ≤ (2 : ℝ) ^ c * (Real.logb 2 (max b 2 : ℝ)) ^ c := by
  calc (Real.logb 2 (max a 2 : ℝ)) ^ c
      ≤ (2 * Real.logb 2 (max b 2 : ℝ)) ^ c :=
        Real.rpow_le_rpow (zero_le_one.trans (one_le_logb_two_max_two a))
          (logb_two_max_le_two_mul_of_le_add_one hab) hc
    _ = (2 : ℝ) ^ c * (Real.logb 2 (max b 2 : ℝ)) ^ c :=
        Real.mul_rpow (by norm_num) (zero_le_one.trans (one_le_logb_two_max_two b))

section NisanWigdersonEquiv

private lemma rank_zoComplement_le_add_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.zoComplement.rank ≤ M.rank + 1 := by
  have hsub : M.zoComplement = of (fun _ _ ↦ (1 : ℝ)) - M := by
    ext i j
    simp [zoComplement_apply]
  have hones_rank : (of (fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ))).rank ≤ 1 := by
    have hv : of (fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) =
        vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
      ext i j
      simp [vecMulVec_apply]
    rw [hv]
    exact rank_vecMulVec_le _ _
  rw [hsub, sub_eq_add_neg]
  calc (of (fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) + -M).rank
      ≤ (of (fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ))).rank + (-M).rank :=
        rank_add_le _ _
    _ ≤ 1 + M.rank := by rw [rank_neg]; exact Nat.add_le_add_right hones_rank _
    _ = M.rank + 1 := Nat.add_comm _ _

private lemma exists_rect_of_two_mul_onesCount {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hm : 0 < m) (hn : 0 < n) {E : ℝ}
    (hbin : (M.binaryRank : ℝ) ≤ (2 : ℝ) ^ E)
    (hmaj : m * n ≤ 2 * ((Finset.univ : Finset (Fin m × Fin n)).filter
      fun p ↦ M p.1 p.2 = 1).card) :
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
      M.IsMonochromaticRect (A : Set (Fin m)) (B : Set (Fin n)) ∧
      (2 : ℝ) ^ (-(1 + E)) * ((m : ℝ) * (n : ℝ)) ≤ (A.card : ℝ) * (B.card : ℝ) := by
  classical
  -- Step 1: Decompose the `1`-entries into `p = M.binaryRank` disjoint rectangles.
  let ones := (Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ M p.1 p.2 = 1
  have hones_pos : 0 < ones.card := by
    have hmn : 0 < m * n := Nat.mul_pos hm hn
    change m * n ≤ 2 * ones.card at hmaj
    omega
  set p := M.binaryRank
  obtain ⟨A₀, B₀, hP⟩ := exists_isOnesRectPartition_binaryRank M
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hones_pos
    obtain ⟨l, _⟩ := hP.exists_mem (Finset.mem_filter.mp hq).2
    exact Fin.elim0 (hpz ▸ l)
  let Af : Fin p → Finset (Fin m) := fun l ↦ Finset.univ.filter fun i ↦ i ∈ A₀ l
  let Bf : Fin p → Finset (Fin n) := fun l ↦ Finset.univ.filter fun j ↦ j ∈ B₀ l
  -- Step 2: Average rectangle size over the `p` partition terms.
  have hcover : ones ⊆ Finset.univ.biUnion fun l : Fin p ↦ Af l ×ˢ Bf l := by
    intro q hq
    obtain ⟨l, hi, hj⟩ := hP.exists_mem (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩
  have hsum_card : ones.card ≤ ∑ l : Fin p, (Af l).card * (Bf l).card := by
    calc ones.card ≤ (Finset.univ.biUnion fun l : Fin p ↦ Af l ×ˢ Bf l).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ l : Fin p, (Af l ×ˢ Bf l).card := Finset.card_biUnion_le
      _ = ∑ l : Fin p, (Af l).card * (Bf l).card :=
          Finset.sum_congr rfl fun l _ ↦ Finset.card_product _ _
  have hsum_real : (ones.card : ℝ) ≤ ∑ l : Fin p, ((Af l).card : ℝ) * ((Bf l).card : ℝ) := by
    exact_mod_cast hsum_card
  have hex_l : ∃ l : Fin p,
      (ones.card : ℝ) ≤ (p : ℝ) * (((Af l).card : ℝ) * ((Bf l).card : ℝ)) := by
    by_contra! hlt
    have hbad : (∑ l : Fin p, ((Af l).card : ℝ) * ((Bf l).card : ℝ)) < (ones.card : ℝ) := by
      calc (∑ l : Fin p, ((Af l).card : ℝ) * ((Bf l).card : ℝ))
          < ∑ _l : Fin p, (ones.card : ℝ) / (p : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩ fun l _ ↦ ?_
            have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
            exact (lt_div_iff₀ hpR).mpr (by linarith [hlt l])
        _ = (ones.card : ℝ) := by
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ hp0
    linarith
  obtain ⟨l, hl⟩ := hex_l
  -- Step 3: Conclude monochromaticity and the `2 ^ (-(1 + E))` density lower bound.
  have hmono : M.IsMonochromaticRect (Af l : Set (Fin m)) (Bf l : Set (Fin n)) := by
    refine isMonochromaticRect_of_forall_eq (c := 1) fun i hi j hj ↦ ?_
    simp only [Af, Bf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hP.apply_eq_one hi hj
  refine ⟨Af l, Bf l, hmono, ?_⟩
  have h2p_le : (2 : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ (1 + E) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hbin (by norm_num)
  have h2p_pos : (0 : ℝ) < (2 : ℝ) * (p : ℝ) := by exact_mod_cast (by omega : 0 < 2 * p)
  have hmajR : (m : ℝ) * (n : ℝ) ≤ 2 * (ones.card : ℝ) := by exact_mod_cast hmaj
  have hdiv : (2 : ℝ) ^ (-(1 + E)) ≤ 1 / ((2 : ℝ) * (p : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_le_one_div_of_le h2p_pos h2p_le
  have hmn_nn : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by positivity
  calc (2 : ℝ) ^ (-(1 + E)) * ((m : ℝ) * (n : ℝ))
      ≤ (1 / ((2 : ℝ) * (p : ℝ))) * ((m : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv hmn_nn
    _ ≤ (1 / ((2 : ℝ) * (p : ℝ))) * (2 * (ones.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hmajR (by positivity)
    _ = (ones.card : ℝ) / (p : ℝ) := by
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        field_simp [hp0]
    _ ≤ ((Af l).card : ℝ) * ((Bf l).card : ℝ) := by
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
        exact (div_le_iff₀ hpR).mpr (by linarith)

/-- `Matrix.LogRankConjecture` implies `Matrix.NisanWigdersonConjecture`. -/
theorem logRankConjecture_imp_nisanWigdersonConjecture :
    LogRankConjecture → NisanWigdersonConjecture := by
  rw [logRankConjecture_iff, nisanWigdersonConjecture_iff]
  rintro ⟨C₀, hC₀, c₀, hc₀, hmain⟩
  refine ⟨C₀ * (2 : ℝ) ^ c₀ + 1, by positivity, c₀, hc₀, fun m n M hM ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; exact ⟨∅, ∅, by simp, by simp⟩
  by_cases hn : n = 0
  · subst hn; exact ⟨∅, ∅, by simp, by simp⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let L := Real.logb 2 (max M.rank 2 : ℝ)
  have hL1 : 1 ≤ L := one_le_logb_two_max_two M.rank
  have hLc1 : 1 ≤ L ^ c₀ := Real.one_le_rpow hL1 hc₀.le
  -- Step 1: Partition `Fin m × Fin n` into `1`-entries and `0`-entries to locate a majority.
  let ones := (Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ M p.1 p.2 = 1
  let zeros := (Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ M p.1 p.2 = 0
  have hcover : (Finset.univ : Finset (Fin m × Fin n)) ⊆ ones ∪ zeros := fun q _ ↦ by
    rcases hM q.1 q.2 with h0 | h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  have hsum_tot : m * n ≤ ones.card + zeros.card := by
    calc m * n = (Finset.univ : Finset (Fin m × Fin n)).card := by simp
      _ ≤ (ones ∪ zeros).card := Finset.card_le_card hcover
      _ ≤ ones.card + zeros.card := Finset.card_union_le _ _
  -- Step 2: Average over the binary-rank partition of `M` or `M.zoComplement`.
  rcases le_or_gt (m * n) (2 * ones.card) with h1maj | _
  · obtain ⟨A, B, hmono, hdens⟩ :=
      exists_rect_of_two_mul_onesCount hm_pos hn_pos (hmain m n M hM) h1maj
    refine ⟨A, B, hmono, le_trans ?_ hdens⟩
    have hexp : -(C₀ * (2 : ℝ) ^ c₀ + 1) * L ^ c₀ ≤ -(1 + C₀ * L ^ c₀) := by
      have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ c₀ := Real.one_le_rpow (by norm_num) hc₀.le
      nlinarith [mul_le_mul_of_nonneg_left h2c hC₀.le,
        mul_le_mul_of_nonneg_left hLc1 hC₀.le]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  · have h0maj : m * n ≤ 2 * zeros.card := by omega
    let M' := M.zoComplement
    have hzeros_eq : zeros =
        (Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ M' p.1 p.2 = 1 := by
      ext q
      simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, M', zoComplement_apply]
      exact ⟨fun h0 ↦ by linarith, fun h1 ↦ by linarith⟩
    have h0maj' : m * n ≤ 2 * ((Finset.univ : Finset (Fin m × Fin n)).filter
        fun p ↦ M' p.1 p.2 = 1).card := hzeros_eq ▸ h0maj
    have hbin' : (M'.binaryRank : ℝ) ≤ (2 : ℝ) ^ (C₀ * (2 : ℝ) ^ c₀ * L ^ c₀) := by
      have hpow' : (Real.logb 2 (max M'.rank 2 : ℝ)) ^ c₀ ≤ (2 : ℝ) ^ c₀ * L ^ c₀ :=
        logb_two_max_rpow_le_of_le_add_one (rank_zoComplement_le_add_one M) hc₀.le
      have hexp' : C₀ * (Real.logb 2 (max M'.rank 2 : ℝ)) ^ c₀ ≤ C₀ * (2 : ℝ) ^ c₀ * L ^ c₀ := by
        calc C₀ * (Real.logb 2 (max M'.rank 2 : ℝ)) ^ c₀
            ≤ C₀ * ((2 : ℝ) ^ c₀ * L ^ c₀) := by gcongr
          _ = C₀ * (2 : ℝ) ^ c₀ * L ^ c₀ := by ring
      exact (hmain m n M' hM.zoComplement).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp')
    obtain ⟨A, B, hmono', hdens⟩ :=
      exists_rect_of_two_mul_onesCount hm_pos hn_pos hbin' h0maj'
    refine ⟨A, B, (isMonochromaticRect_zoComplement_iff M _ _).mp hmono', le_trans ?_ hdens⟩
    have hexp : -(C₀ * (2 : ℝ) ^ c₀ + 1) * L ^ c₀ ≤ -(1 + C₀ * (2 : ℝ) ^ c₀ * L ^ c₀) := by
      nlinarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    exact mul_le_mul_of_nonneg_right hpow (by positivity)

private lemma logb_two_three_halves_ge_half : (1 / 2 : ℝ) ≤ Real.logb 2 (3 / 2 : ℝ) := by
  have h2_le : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h1 : (1 : ℝ) ≤ 2 * Real.logb 2 (3 / 2 : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((3 / 2 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2_le
      _ = 2 * Real.logb 2 (3 / 2 : ℝ) := by rw [Real.logb_pow]; norm_num
  linarith

private lemma one_add_two_rpow_le {E : ℝ} (hE : 0 ≤ E) : 1 + (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (1 + E) := by
  have h1e : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

private lemma exp_half_nonneg {L c₀ C₁ : ℝ} (hL : 1 ≤ L) (hC₁ : 0 < C₁) :
    0 ≤ C₁ * L ^ (c₀ + 1) - C₁ / 2 * L ^ c₀ := by
  have hL_pow : L ^ c₀ ≤ L ^ (c₀ + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    exact le_mul_of_one_le_right (by positivity) hL
  nlinarith [show 0 ≤ L ^ c₀ by positivity]

private lemma binaryRank_le_one_of_rank_le_one {α β K : Type*} [Fintype α] [Fintype β] [Field K]
    {M : Matrix α β K} (hM : M.IsZeroOne) (hr : M.rank ≤ 1) : M.binaryRank ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with h0 | h1
  · rw [hM.binaryRank_eq_zero_of_rank_eq_zero h0]
    omega
  · rw [hM.binaryRank_eq_one_of_rank_eq_one h1]

private lemma card_coe_set_compl {γ : Type*} [Fintype γ] [DecidableEq γ] (U : Finset γ) :
    Fintype.card ↥((U : Set γ)ᶜ : Set γ) = Fintype.card γ - U.card := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Uᶜ)) fun _ ↦ by simp),
    Fintype.card_coe, Finset.card_compl]

private lemma nisanWigderson_child_exponent_le {r r' : ℕ} {C₁ c₀ : ℝ}
    (hr'2 : 2 ≤ r') (h3r' : 3 * r' ≤ 2 * r) (hC₁ : 0 < C₁) (hc₀ : 0 ≤ c₀) :
    C₁ * (Real.logb 2 (max r' 2 : ℝ)) ^ (c₀ + 1) ≤
      C₁ * (Real.logb 2 (max r 2 : ℝ)) ^ (c₀ + 1) -
        (C₁ / 2) * (Real.logb 2 (max r 2 : ℝ)) ^ c₀ := by
  have hr3 : 3 ≤ r := by omega
  let L := Real.logb 2 (max r 2 : ℝ)
  let L' := Real.logb 2 (max r' 2 : ℝ)
  have hL'_ge : 1 ≤ L' := one_le_logb_two_max_two r'
  have hL_ge : 1 ≤ L := one_le_logb_two_max_two r
  have hL'_nn : 0 ≤ L' := zero_le_one.trans hL'_ge
  have hmax_r : (max r 2 : ℝ) = (r : ℝ) := by exact_mod_cast max_eq_left (by omega : 2 ≤ r)
  have hmax_r' : (max r' 2 : ℝ) = (r' : ℝ) := by exact_mod_cast max_eq_left hr'2
  have hr'_le_two_thirds : (r' : ℝ) ≤ (2 / 3 : ℝ) * (r : ℝ) := by
    have hR : (3 : ℝ) * (r' : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast h3r'
    linarith
  have hL'_le : L' ≤ L - 1 / 2 := by
    have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    calc L' = Real.logb 2 (r' : ℝ) := by simp [L', hmax_r']
      _ ≤ Real.logb 2 ((2 / 3 : ℝ) * (r : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hr'_pos hr'_le_two_thirds
      _ = Real.logb 2 (2 / 3 : ℝ) + Real.logb 2 (r : ℝ) :=
          Real.logb_mul (by norm_num) hr_pos.ne'
      _ = -Real.logb 2 (3 / 2 : ℝ) + L := by
          rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.logb_inv]
          dsimp only [L]; rw [hmax_r]
      _ ≤ L - 1 / 2 := by linarith [logb_two_three_halves_ge_half]
  have hL'c₀ : L' ^ c₀ ≤ L ^ c₀ :=
    Real.rpow_le_rpow hL'_nn (by linarith) hc₀
  have hL'c₁ : L' ^ (c₀ + 1) ≤ L ^ (c₀ + 1) - (1 / 2 : ℝ) * L ^ c₀ := by
    calc L' ^ (c₀ + 1) = L' ^ c₀ * L' := by
          rw [Real.rpow_add (zero_lt_one.trans_le hL'_ge), Real.rpow_one]
      _ ≤ L ^ c₀ * (L - 1 / 2) := by gcongr
      _ = L ^ c₀ * L - (1 / 2 : ℝ) * L ^ c₀ := by ring
      _ = L ^ (c₀ + 1) - (1 / 2 : ℝ) * L ^ c₀ := by
          rw [Real.rpow_add (zero_lt_one.trans_le hL_ge), Real.rpow_one]
  calc C₁ * L' ^ (c₀ + 1)
      ≤ C₁ * (L ^ (c₀ + 1) - (1 / 2 : ℝ) * L ^ c₀) := by gcongr
    _ = C₁ * L ^ (c₀ + 1) - (C₁ / 2) * L ^ c₀ := by ring

private lemma nisanWigderson_base_zero_area {r K : ℕ} {δ : ℝ} (hδ_lt : δ < 1)
    (hK : (2 : ℝ) * (r : ℝ) + 1 ≤ (K : ℝ) * δ)
    {α' β' : Type*} [Fintype α'] [Fintype β'] {A : Matrix α' β' ℝ} (hA : A.IsZeroOne)
    (harea : (Fintype.card α' : ℝ) * (Fintype.card β' : ℝ) ≤ (1 - δ) ^ K * (2 : ℝ) ^ (2 * r)) :
    A.binaryRank = 0 := by
  have h1mδ : (1 - δ) ^ K ≤ Real.exp (-(K : ℝ) * δ) := by
    have h0 : 0 ≤ 1 - δ := by linarith
    have hexp1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    calc (1 - δ) ^ K ≤ (Real.exp (-δ)) ^ K := pow_le_pow_left₀ h0 hexp1 K
      _ = Real.exp (-(K : ℝ) * δ) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2pow_le : (2 : ℝ) ^ (2 * r) ≤ Real.exp (2 * (r : ℝ)) := by
    calc (2 : ℝ) ^ (2 * r) ≤ (Real.exp 1) ^ (2 * r) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) (2 * r)
      _ = Real.exp (2 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hlt1 : (Fintype.card α' : ℝ) * (Fintype.card β' : ℝ) < 1 := by
    calc (Fintype.card α' : ℝ) * (Fintype.card β' : ℝ)
        ≤ (1 - δ) ^ K * (2 : ℝ) ^ (2 * r) := harea
      _ ≤ Real.exp (-(K : ℝ) * δ) * Real.exp (2 * (r : ℝ)) := by gcongr
      _ = Real.exp (-(K : ℝ) * δ + 2 * (r : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hzero : Fintype.card α' * Fintype.card β' = 0 := by
    have hnat : Fintype.card α' * Fintype.card β' < 1 := by exact_mod_cast hlt1
    omega
  rcases Nat.mul_eq_zero.mp hzero with hα0 | hβ0
  · have : IsEmpty α' := Fintype.card_eq_zero_iff.mp hα0
    exact hA.binaryRank_eq_zero_of_rank_eq_zero (by simpa using A.rank_le_card_height)
  · have : IsEmpty β' := Fintype.card_eq_zero_iff.mp hβ0
    exact hA.binaryRank_eq_zero_of_rank_eq_zero (by simpa using A.rank_le_card_width)

private lemma nisanWigderson_area_shrink {r K t : ℕ} (ht : t + 1 ≤ K) {δ area RS X : ℝ}
    (hδ_lt : δ < 1) (hRS : δ * area ≤ RS)
    (harea : area ≤ (1 - δ) ^ (K - (t + 1)) * (2 : ℝ) ^ (2 * r))
    (hX : X + RS ≤ area) :
    X ≤ (1 - δ) ^ (K - t) * (2 : ℝ) ^ (2 * r) := by
  have hpow_succ : (1 - δ) ^ (K - t) = (1 - δ) * (1 - δ) ^ (K - (t + 1)) := by
    rw [show K - t = (K - (t + 1)) + 1 from by omega, pow_succ']
  calc X ≤ area - RS := by linarith
    _ ≤ (1 - δ) * area := by linarith
    _ ≤ (1 - δ) * ((1 - δ) ^ (K - (t + 1)) * (2 : ℝ) ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left harea (by linarith)
    _ = (1 - δ) ^ (K - t) * (2 : ℝ) ^ (2 * r) := by rw [hpow_succ]; ring

private lemma nisanWigderson_numSteps_le {r : ℕ} {C c c₀ : ℝ} (hC : 0 < C) (hc₀ : 1 ≤ c₀)
    (hcc₀ : c ≤ c₀) :
    let L := Real.logb 2 (max r 2 : ℝ)
    let δ := (2 : ℝ) ^ (-C * L ^ c)
    (Nat.ceil (((2 * (r : ℝ) : ℝ) + 1) / δ) : ℝ) ≤ (2 : ℝ) ^ ((C + 4) * L ^ c₀) := by
  intro L δ
  have hL_ge : 1 ≤ L := one_le_logb_two_max_two r
  have hceil_lt : (Nat.ceil (((2 * (r : ℝ) : ℝ) + 1) / δ) : ℝ) <
      ((2 * (r : ℝ) + 1) / δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr_le_pow : (r : ℝ) ≤ (2 : ℝ) ^ L := by
    have hmax_pos : (0 : ℝ) < (max r 2 : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (le_max_right r 2)
    have h1 : (r : ℝ) ≤ (max r 2 : ℝ) := by exact_mod_cast le_max_left r 2
    calc (r : ℝ) ≤ (max r 2 : ℝ) := h1
      _ = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hmax_pos).symm
  have h2r1 : 2 * (r : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 2) := by
    calc 2 * (r : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ L + (2 : ℝ) ^ L := by
          linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (zero_le_one.trans hL_ge)]
      _ = 3 * (2 : ℝ) ^ L := by ring
      _ ≤ 4 * (2 : ℝ) ^ L := by linarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
      _ = (2 : ℝ) ^ (L + 2) := by rw [Real.rpow_add (by norm_num)]; norm_num; ring
  have hinv_δ : 1 / δ = (2 : ℝ) ^ (C * L ^ c) := by
    rw [one_div, ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hdiv_le : (2 * (r : ℝ) + 1) / δ ≤ (2 : ℝ) ^ (L + 2 + C * L ^ c) := by
    rw [div_eq_mul_one_div, hinv_δ]
    calc (2 * (r : ℝ) + 1) * (2 : ℝ) ^ (C * L ^ c)
        ≤ (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ (C * L ^ c) :=
          mul_le_mul_of_nonneg_right h2r1 (by positivity)
      _ = (2 : ℝ) ^ (L + 2 + C * L ^ c) := (Real.rpow_add (by norm_num) _ _).symm
  have hK_le' :
      (Nat.ceil (((2 * (r : ℝ) : ℝ) + 1) / δ) : ℝ) ≤ (2 : ℝ) ^ (L + 3 + C * L ^ c) := by
    have h1e : (1 : ℝ) ≤ (2 : ℝ) ^ (L + 2 + C * L ^ c) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h2eq : (2 : ℝ) ^ (L + 3 + C * L ^ c) = 2 * (2 : ℝ) ^ (L + 2 + C * L ^ c) := by
      rw [show L + 3 + C * L ^ c = 1 + (L + 2 + C * L ^ c) from by ring,
        Real.rpow_add (by norm_num) 1 (L + 2 + C * L ^ c), Real.rpow_one]
    linarith [hceil_lt, hdiv_le]
  refine hK_le'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hL_c₀ : L ≤ L ^ c₀ := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ c₀ := Real.rpow_le_rpow_of_exponent_le hL_ge hc₀
  have hLc_c₀ : L ^ c ≤ L ^ c₀ := Real.rpow_le_rpow_of_exponent_le hL_ge hcc₀
  nlinarith [mul_le_mul_of_nonneg_left hLc_c₀ hC.le, Real.one_le_rpow hL_ge (by positivity)]

private lemma nisanWigderson_binaryRank_ind {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hnw : ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℝ), M.IsZeroOne →
      ∃ (A : Finset α) (B : Finset β), M.IsMonochromaticRect (A : Set α) (B : Set β) ∧
        (2 : ℝ) ^ (-C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) *
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) ≤ (A.card : ℝ) * (B.card : ℝ)) :
    ∀ r : ℕ, ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℝ),
      M.IsZeroOne → M.rank ≤ r →
      (M.binaryRank : ℝ) ≤
        (2 : ℝ) ^ ((2 * C + 10) * (Real.logb 2 (max r 2 : ℝ)) ^ (max c 1 + 1)) := by
  classical
  set c₀ := max c 1
  set C₁ := 2 * C + 10
  set c₁ := c₀ + 1
  have hc₀ : 1 ≤ c₀ := le_max_right c 1
  have hcc₀ : c ≤ c₀ := le_max_left c 1
  have hC₁ : 0 < C₁ := by positivity
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro α β _ _ M hM hr
    have hL_ge : 1 ≤ Real.logb 2 (max r 2 : ℝ) := one_le_logb_two_max_two r
    -- Step 1: Base case `r ≤ 1`.
    rcases le_or_gt r 1 with hr1 | hr2
    · have hbinR : (M.binaryRank : ℝ) ≤ 1 := by
        exact_mod_cast binaryRank_le_one_of_rank_le_one hM (hr.trans hr1)
      exact hbinR.trans (Real.one_le_rpow (by norm_num) (by positivity))
    -- Step 2: Deduplicate rows and columns so total area is at most `2 ^ (2 * r)`.
    · let M₀ := M.dedupRows.dedupCols
      have hM₀_zo : M₀.IsZeroOne :=
        (dedupCols_isZeroOne_iff _).mpr ((dedupRows_isZeroOne_iff _).mpr hM)
      have hM₀_rank : M₀.rank ≤ r := by rwa [dedupCols_rank, dedupRows_rank]
      have hM₀_bin : M₀.binaryRank = M.binaryRank := by
        rw [dedupCols_binaryRank, dedupRows_binaryRank]
      have hcard_row : (Finset.univ.image M.row).card ≤ 2 ^ r :=
        hM.card_image_row_le_two_pow_rank.trans (Nat.pow_le_pow_right (by decide) hr)
      have hcard_col : (Finset.univ.image M.dedupRowsᵀ).card ≤ 2 ^ r := by
        have h := ((dedupRows_isZeroOne_iff M).mpr hM).card_image_col_le_two_pow_rank
        rw [dedupRows_rank] at h
        exact h.trans (Nat.pow_le_pow_right (by decide) hr)
      have hcard_prod : (Fintype.card ↥(Finset.univ.image M.row) : ℝ) *
          (Fintype.card ↥(Finset.univ.image M.dedupRowsᵀ) : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
        have hnat : Fintype.card ↥(Finset.univ.image M.row) *
            Fintype.card ↥(Finset.univ.image M.dedupRowsᵀ) ≤ 2 ^ (2 * r) := by
          simp only [Fintype.card_coe]
          calc (Finset.univ.image M.row).card * (Finset.univ.image M.dedupRowsᵀ).card
              ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul hcard_row hcard_col
            _ = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
        exact_mod_cast hnat
      -- Step 3: Set up rank-halving child bound at `r' = (r + 1) / 2` and step budget `K`.
      let L := Real.logb 2 (max r 2 : ℝ)
      have hE_nn : 0 ≤ C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀ := exp_half_nonneg hL_ge hC₁
      let δ : ℝ := (2 : ℝ) ^ (-C * L ^ c)
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt_one : δ < 1 := by
        have hexp : -C * L ^ c < 0 := by
          have : 0 < L ^ c := Real.rpow_pos_of_pos (by positivity) c
          nlinarith
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
      let K : ℕ := Nat.ceil (((2 * (r : ℝ) : ℝ) + 1) / δ)
      let r' : ℕ := (r + 1) / 2
      have hr'_lt : r' < r := by omega
      have hchild_bound : ∀ {α₁ β₁ : Type} [Fintype α₁] [Fintype β₁] (B : Matrix α₁ β₁ ℝ),
          B.IsZeroOne → B.rank ≤ r' →
          (B.binaryRank : ℝ) ≤ (2 : ℝ) ^ (C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) := by
        intro α₁ β₁ _ _ B hB hBr
        by_cases hr'2 : r' ≤ 1
        · have hB1R : (B.binaryRank : ℝ) ≤ 1 := by
            exact_mod_cast binaryRank_le_one_of_rank_le_one hB (hBr.trans hr'2)
          exact hB1R.trans (Real.one_le_rpow (by norm_num) hE_nn)
        · have hhexp := nisanWigderson_child_exponent_le
            (r := r) (r' := r') (by omega) (by omega) hC₁ (by positivity : 0 ≤ c₀)
          exact (ih r' hr'_lt B hB hBr).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hhexp)
      -- Step 4: Induct on `t ≤ K` steps of peeling off dense monochromatic subrectangles.
      have hstep_t : ∀ t : ℕ, t ≤ K → ∀ {α' β' : Type} [Fintype α'] [Fintype β']
          (A : Matrix α' β' ℝ), A.IsZeroOne → A.rank ≤ r →
          (Fintype.card α' : ℝ) * (Fintype.card β' : ℝ) ≤ (1 - δ) ^ (K - t) * (2 : ℝ) ^ (2 * r) →
          (A.binaryRank : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) := by
        intro t ht
        induction t with
        | zero =>
          intro α' β' _ _ A hA _ harea
          have hKδ : (2 : ℝ) * (r : ℝ) + 1 ≤ (K : ℝ) * δ :=
            (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
          rw [Nat.sub_zero] at harea
          rw [nisanWigderson_base_zero_area hδ_lt_one hKδ hA harea]
          simp
        | succ t iht =>
          intro α' β' _ _ A hA hAr harea
          have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) :=
            Real.one_le_rpow (by norm_num) (by linarith)
          rcases le_or_gt A.rank 1 with hAr1 | _
          · have hAbin1R : (A.binaryRank : ℝ) ≤ 1 := by
              exact_mod_cast binaryRank_le_one_of_rank_le_one hA hAr1
            have ht_nn : (0 : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) := by
              positivity
            push_cast
            linarith
          · obtain ⟨R, S, hmono, hRS⟩ := hnw A hA
            have hδA : δ ≤ (2 : ℝ) ^ (-C * (Real.logb 2 (max A.rank 2 : ℝ)) ^ c) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hmax_le : (max A.rank 2 : ℝ) ≤ (max r 2 : ℝ) := by
                exact_mod_cast max_le_max_right 2 hAr
              have hA_pos : (0 : ℝ) < (max A.rank 2 : ℝ) := by
                exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (le_max_right A.rank 2)
              have hlogA : Real.logb 2 (max A.rank 2 : ℝ) ≤ L :=
                Real.logb_le_logb_of_le (by norm_num) hA_pos hmax_le
              have hpowA : (Real.logb 2 (max A.rank 2 : ℝ)) ^ c ≤ L ^ c :=
                Real.rpow_le_rpow (zero_le_one.trans (one_le_logb_two_max_two A.rank)) hlogA hc.le
              nlinarith
            have hRSδ : δ * ((Fintype.card α' : ℝ) * (Fintype.card β' : ℝ)) ≤
                (R.card : ℝ) * (S.card : ℝ) :=
              (mul_le_mul_of_nonneg_right hδA (by positivity)).trans hRS
            let A₁₂ := A.submatrix ((↑) : ↥(R : Set α') → α')
              ((↑) : ↥((S : Set β')ᶜ : Set β') → β')
            let A₂₁ := A.submatrix ((↑) : ↥((R : Set α')ᶜ : Set α') → α')
              ((↑) : ↥(S : Set β') → β')
            have hsum_rk : A₁₂.rank + A₂₁.rank ≤ r + 1 :=
              (rank_submatrix_add_le_of_isMonochromaticRect hmono).trans
                (Nat.add_le_add_right hAr 1)
            have hR_le : R.card ≤ Fintype.card α' := Finset.card_le_univ _
            have hS_le : S.card ≤ Fintype.card β' := Finset.card_le_univ _
            have hpow_half : 1 + (2 : ℝ) ^ (C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) ≤
                (2 : ℝ) ^ (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) := by
              simpa [add_sub_assoc] using one_add_two_rpow_le hE_nn
            rcases le_or_gt A₁₂.rank r' with hr12 | _
            · let A₂u := A.submatrix ((↑) : ↥((R : Set α')ᶜ : Set α') → α') (id : β' → β')
              have hsplit := binaryRank_le_one_add_of_isMonochromaticRect_rows hA hmono
              have hA₁₂_b := hchild_bound A₁₂ (hA.submatrix _ _) hr12
              have hA₂u_area :
                  (Fintype.card ↥((R : Set α')ᶜ : Set α') : ℝ) * (Fintype.card β' : ℝ) ≤
                    (1 - δ) ^ (K - t) * (2 : ℝ) ^ (2 * r) := by
                refine nisanWigderson_area_shrink ht hδ_lt_one hRSδ harea ?_
                have hnat : Fintype.card ↥((R : Set α')ᶜ : Set α') * Fintype.card β' +
                    R.card * S.card ≤ Fintype.card α' * Fintype.card β' := by
                  rw [card_coe_set_compl R]
                  calc (Fintype.card α' - R.card) * Fintype.card β' + R.card * S.card
                      ≤ (Fintype.card α' - R.card) * Fintype.card β' +
                          R.card * Fintype.card β' :=
                        Nat.add_le_add_left (Nat.mul_le_mul_left _ hS_le) _
                    _ = Fintype.card α' * Fintype.card β' := by
                        rw [← Nat.add_mul, Nat.sub_add_cancel hR_le]
                exact_mod_cast hnat
              have hA₂u_b := iht (by omega) A₂u (hA.submatrix _ _)
                ((rank_submatrix_le A _ _).trans hAr) hA₂u_area
              have hsplitR :
                  (A.binaryRank : ℝ) ≤ 1 + (A₁₂.binaryRank : ℝ) + (A₂u.binaryRank : ℝ) := by
                exact_mod_cast hsplit
              push_cast
              linarith
            · have hr21 : A₂₁.rank ≤ r' := by omega
              let A₁u := A.submatrix (id : α' → α') ((↑) : ↥((S : Set β')ᶜ : Set β') → β')
              have hsplit : A.binaryRank ≤ 1 + A₂₁.binaryRank + A₁u.binaryRank :=
                binaryRank_le_one_add_of_isMonochromaticRect_cols hA hmono
              have hA₂₁_b := hchild_bound A₂₁ (hA.submatrix _ _) hr21
              have hA₁u_area :
                  (Fintype.card α' : ℝ) * (Fintype.card ↥((S : Set β')ᶜ : Set β') : ℝ) ≤
                    (1 - δ) ^ (K - t) * (2 : ℝ) ^ (2 * r) := by
                refine nisanWigderson_area_shrink ht hδ_lt_one hRSδ harea ?_
                have hnat : Fintype.card α' * Fintype.card ↥((S : Set β')ᶜ : Set β') +
                    R.card * S.card ≤ Fintype.card α' * Fintype.card β' := by
                  rw [card_coe_set_compl S]
                  calc Fintype.card α' * (Fintype.card β' - S.card) + R.card * S.card
                      ≤ Fintype.card α' * (Fintype.card β' - S.card) +
                          Fintype.card α' * S.card :=
                        Nat.add_le_add_left (Nat.mul_le_mul_right _ hR_le) _
                    _ = Fintype.card α' * Fintype.card β' := by
                        rw [← Nat.mul_add, Nat.sub_add_cancel hS_le]
                exact_mod_cast hnat
              have hA₁u_b := iht (by omega) A₁u (hA.submatrix _ _)
                ((rank_submatrix_le A _ _).trans hAr) hA₁u_area
              have hsplitR :
                  (A.binaryRank : ℝ) ≤ 1 + (A₂₁.binaryRank : ℝ) + (A₁u.binaryRank : ℝ) := by
                exact_mod_cast hsplit
              push_cast
              linarith
      -- Step 5: Evaluate at `t = K` and combine with `K ≤ 2 ^ ((C + 4) * L ^ c₀)`.
      have hM₀_area : (Fintype.card ↥(Finset.univ.image M.row) : ℝ) *
          (Fintype.card ↥(Finset.univ.image M.dedupRowsᵀ) : ℝ) ≤
          (1 - δ) ^ (K - K) * (2 : ℝ) ^ (2 * r) := by
        rw [Nat.sub_self, pow_zero, one_mul]
        exact hcard_prod
      have hM₀_res := hstep_t K le_rfl M₀ hM₀_zo hM₀_rank hM₀_area
      rw [hM₀_bin] at hM₀_res
      have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ ((C + 4) * L ^ c₀) :=
        nisanWigderson_numSteps_le hC hc₀ hcc₀
      calc (M.binaryRank : ℝ)
          ≤ (K : ℝ) * (2 : ℝ) ^ (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) := hM₀_res
        _ ≤ (2 : ℝ) ^ ((C + 4) * L ^ c₀) * (2 : ℝ) ^ (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (2 : ℝ) ^ ((C + 4) * L ^ c₀ + (1 + C₁ * L ^ c₁ - (C₁ / 2) * L ^ c₀)) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (C₁ * L ^ c₁) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h1_c₀ : 1 ≤ L ^ c₀ := Real.one_le_rpow hL_ge (by positivity)
            dsimp [C₁]
            linarith

/-- **Nisan--Wigderson equivalence**: `Matrix.NisanWigdersonConjecture` holds if and only if
`Matrix.LogRankConjecture` holds. -/
theorem nisanWigdersonConjecture_iff_logRankConjecture :
    NisanWigdersonConjecture ↔ LogRankConjecture := by
  refine ⟨fun hnw ↦ ?_, logRankConjecture_imp_nisanWigdersonConjecture⟩
  obtain ⟨C, hC, c, hc, hmain⟩ := nisanWigdersonConjecture_iff_fintype.{0, 0}.mp hnw
  exact logRankConjecture_iff.mpr ⟨2 * C + 10, by positivity, max c 1 + 1, by positivity,
    fun m n M hM ↦ nisanWigderson_binaryRank_ind hC hc hmain M.rank M hM le_rfl⟩

end NisanWigdersonEquiv

section CrossIntersectingEquiv

private lemma isCrossIntersectingOf_of_interBoolMatrix_monochromatic {d a' b' : ℕ}
    {𝒮 𝒯 : Finset (Finset (Fin d))}
    (hST' : Set.IsCrossIntersectingOf {a', b'} (𝒮 : Set (Finset (Fin d)))
      (𝒯 : Set (Finset (Fin d))))
    {A : Finset 𝒮} {B : Finset 𝒯}
    (hmono : (Finset.interBoolMatrix (fun s : 𝒮 ↦ s.1) (fun t : 𝒯 ↦ t.1) b' ℝ).IsMonochromaticRect
      (A : Set 𝒮) (B : Set 𝒯)) :
    Set.IsCrossIntersectingOf {a'}
        ((A.image Subtype.val : Finset (Finset (Fin d))) : Set (Finset (Fin d)))
        ((B.image Subtype.val : Finset (Finset (Fin d))) : Set (Finset (Fin d))) ∨
      Set.IsCrossIntersectingOf {b'}
        ((A.image Subtype.val : Finset (Finset (Fin d))) : Set (Finset (Fin d)))
        ((B.image Subtype.val : Finset (Finset (Fin d))) : Set (Finset (Fin d))) := by
  let M : Matrix 𝒮 𝒯 ℝ := Finset.interBoolMatrix (fun s : 𝒮 ↦ s.1) (fun t : 𝒯 ↦ t.1) b' ℝ
  have hMzo : M.IsZeroOne := Finset.isZeroOne_interBoolMatrix _ _ b' ℝ
  by_cases hA0 : A = ∅
  · refine Or.inl ?_
    simp [hA0]
  · by_cases hB0 : B = ∅
    · refine Or.inl ?_
      simp [hB0]
    · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
      by_cases h1 : M s₀ t₀ = 1
      · refine Or.inr ?_
        rw [Set.isCrossIntersectingOf_singleton_iff]
        intro s hs t ht
        rw [Finset.mem_coe, Finset.mem_image] at hs ht
        obtain ⟨s', hs', rfl⟩ := hs
        obtain ⟨t', ht', rfl⟩ := ht
        have heq := (isMonochromaticRect_iff.mp hmono hs' hs₀ ht' ht₀).trans h1
        simp only [Finset.interBoolMatrix_apply] at heq
        split_ifs at heq with hcard_eq
        · exact hcard_eq
        · exact False.elim (zero_ne_one heq)
      · have h0 : M s₀ t₀ = 0 := (hMzo s₀ t₀).resolve_right h1
        refine Or.inl ?_
        rw [Set.isCrossIntersectingOf_singleton_iff]
        intro s hs t ht
        rw [Finset.mem_coe, Finset.mem_image] at hs ht
        obtain ⟨s', hs', rfl⟩ := hs
        obtain ⟨t', ht', rfl⟩ := ht
        have heq := (isMonochromaticRect_iff.mp hmono hs' hs₀ ht' ht₀).trans h0
        simp only [Finset.interBoolMatrix_apply] at heq
        have hne : (s'.1 ∩ t'.1).card ≠ b' := by
          intro hcb
          simp only [hcb, ↓reduceIte] at heq
          exact one_ne_zero heq
        rcases Set.isCrossIntersectingOf_pair_iff.mp hST' s'.2 t'.2 with ha' | hb'
        · exact ha'
        · exact absurd hb' hne

/-- `Matrix.NisanWigdersonConjecture` implies `Finset.CrossIntersectingConjecture`. -/
theorem nisanWigdersonConjecture_imp_crossIntersectingConjecture :
    NisanWigdersonConjecture → Finset.CrossIntersectingConjecture := by
  intro hnw
  obtain ⟨C, hC, c, hc, hmain⟩ := nisanWigdersonConjecture_iff_fintype.{0, 0}.mp hnw
  rw [Finset.crossIntersectingConjecture_iff]
  refine ⟨C * (2 : ℝ) ^ c, by positivity, c, hc, fun d a b _ha _hb 𝒮 𝒯 hST ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    refine ⟨𝒮, Finset.Subset.rfl, 𝒯, Finset.Subset.rfl, Or.inl (by simpa using hST), ?_⟩
    have hlog_ge : 1 ≤ Real.logb 2 (max d 2 : ℝ) := one_le_logb_two_max_two d
    have hpow_le : (2 : ℝ) ^ (-(C * (2 : ℝ) ^ c) * (Real.logb 2 (max d 2 : ℝ)) ^ c) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have : 0 ≤ C * (2 : ℝ) ^ c * (Real.logb 2 (max d 2 : ℝ)) ^ c := by positivity
      linarith
    exact mul_le_of_le_one_left (by positivity) hpow_le
  · -- Step 1: Order `a' < b'` and bound the rank of Sgall's Boolean indicator matrix `M`.
    let a' := min a b
    let b' := max a b
    have hab' : a' < b' := by omega
    have hST' : Set.IsCrossIntersectingOf {a', b'} (𝒮 : Set (Finset (Fin d)))
        (𝒯 : Set (Finset (Fin d))) := by
      have hpair : ({a', b'} : Set ℕ) = {a, b} := by
        rcases le_total a b with h | h
        · simp [a', b', min_eq_left h, max_eq_right h]
        · rw [Set.pair_comm]; simp [a', b', min_eq_right h, max_eq_left h]
      rwa [hpair]
    let M : Matrix 𝒮 𝒯 ℝ := Finset.interBoolMatrix (fun s : 𝒮 ↦ s.1) (fun t : 𝒯 ↦ t.1) b' ℝ
    have hMzo : M.IsZeroOne := Finset.isZeroOne_interBoolMatrix _ _ b' ℝ
    have hcard_rank :
        (Finset.interCardMatrix (fun s : 𝒮 ↦ s.1) (fun t : 𝒯 ↦ t.1) ℝ).rank ≤ d := by
      simpa using Finset.rank_interCardMatrix_le (K := ℝ) (fun s : 𝒮 ↦ s.1) (fun t : 𝒯 ↦ t.1)
    have hrange : Set.IsCrossIntersectingOf {a', b'}
        (Set.range fun s : 𝒮 ↦ s.1) (Set.range fun t : 𝒯 ↦ t.1) := by
      refine hST'.mono ?_ ?_ <;> rintro _ ⟨x, rfl⟩ <;> exact x.2
    have hMrank : M.rank ≤ d + 1 :=
      (Finset.rank_interBoolMatrix_le_rank_interCardMatrix_add_one_of_charZero
        hab' hrange).trans (Nat.add_le_add_right hcard_rank 1)
    -- Step 2: Apply the Nisan--Wigderson rectangle density bound to `M` and pull back to `𝒮, 𝒯`.
    obtain ⟨A, B, hmono, hcard⟩ := hmain M hMzo
    let 𝒜 : Finset (Finset (Fin d)) := A.image Subtype.val
    let ℬ : Finset (Finset (Fin d)) := B.image Subtype.val
    have h𝒜sub : 𝒜 ⊆ 𝒮 := fun s hs ↦ by
      obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hs; exact s'.2
    have hℬsub : ℬ ⊆ 𝒯 := fun t ht ↦ by
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp ht; exact t'.2
    have h𝒜card : 𝒜.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hℬcard : ℬ.card = B.card := Finset.card_image_of_injective B Subtype.val_injective
    have hdens : (2 : ℝ) ^ (-(C * (2 : ℝ) ^ c) * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
        ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := by
      have hpow_le : (Real.logb 2 (max M.rank 2 : ℝ)) ^ c ≤
          (2 : ℝ) ^ c * (Real.logb 2 (max d 2 : ℝ)) ^ c :=
        logb_two_max_rpow_le_of_le_add_one hMrank hc.le
      have hexp : -(C * (2 : ℝ) ^ c) * (Real.logb 2 (max d 2 : ℝ)) ^ c ≤
          -C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c := by
        nlinarith [mul_le_mul_of_nonneg_left hpow_le hC.le]
      have h2le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      have hcard' : (2 : ℝ) ^ (-C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) *
          ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := by
        simpa [h𝒜card, hℬcard, Fintype.card_coe] using hcard
      exact (mul_le_mul_of_nonneg_right h2le (by positivity)).trans hcard'
    -- Step 3: Monochromaticity of `A × B` forces `{a}`- or `{b}`-cross-intersection.
    have hcross_ab' :
        Set.IsCrossIntersectingOf {a'} (𝒜 : Set (Finset (Fin d)))
          (ℬ : Set (Finset (Fin d))) ∨
        Set.IsCrossIntersectingOf {b'} (𝒜 : Set (Finset (Fin d)))
          (ℬ : Set (Finset (Fin d))) :=
      isCrossIntersectingOf_of_interBoolMatrix_monochromatic hST' hmono
    have hcross : Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d)))
          (ℬ : Set (Finset (Fin d))) ∨
        Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
          (ℬ : Set (Finset (Fin d))) := by
      rcases le_total a b with h | h
      · simpa [a', b', min_eq_left h, max_eq_right h] using hcross_ab'
      · rw [or_comm]
        simpa [a', b', min_eq_right h, max_eq_left h] using hcross_ab'
    exact ⟨𝒜, h𝒜sub, ℬ, hℬsub, hcross, hdens⟩

/-- `Matrix.LogRankConjecture` implies `Finset.CrossIntersectingConjecture` via the classical
Nisan--Wigderson equivalence and Sgall's intersection-matrix rank bound. -/
theorem logRankConjecture_imp_crossIntersectingConjecture :
    LogRankConjecture → Finset.CrossIntersectingConjecture :=
  fun h ↦ nisanWigdersonConjecture_imp_crossIntersectingConjecture
    (nisanWigdersonConjecture_iff_logRankConjecture.mpr h)

end CrossIntersectingEquiv

section Witnesses

-- Concrete separation and non-vacuity check on `Matrix.cyclicAdjFour`: it is a `{0, 1}`-matrix
-- with linear rank `3`, binary rank `4`, and a monochromatic `0`-rectangle `{0, 1} × {3}`.
example :
    cyclicAdjFour.IsZeroOne ∧ cyclicAdjFour.rank = 3 ∧
      cyclicAdjFour.binaryRank = 4 ∧
      cyclicAdjFour.IsMonochromaticRect ({0, 1} : Set (Fin 4)) ({3} : Set (Fin 4)) := by
  have hcw := cyclicAdjFour_rank_and_binaryRank
  refine ⟨hcw.1.isZeroOne, hcw.2.2.1, hcw.2.2.2.2.1, ?_⟩
  refine isMonochromaticRect_of_forall_eq (c := 0) fun i hi j hj ↦ ?_
  have hj3 : j = 3 := by simpa using hj
  subst hj3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl <;> norm_num [cyclicAdjFour_apply]

/-- Concrete witness of a `{0, 1}`-matrix (`4 × 4` identity) with `rank = binaryRank = 4` that
nevertheless admits a monochromatic subrectangle of density `1 / 4`. -/
theorem exists_isZeroOne_dense_isMonochromaticRect :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsZeroOne ∧ M.rank = 4 ∧ M.binaryRank = 4 ∧
      ∃ (A B : Finset (Fin 4)), M.IsMonochromaticRect (A : Set (Fin 4)) (B : Set (Fin 4)) ∧
        (Fintype.card (Fin 4) : ℝ) * (Fintype.card (Fin 4) : ℝ) / 4 ≤
          (A.card : ℝ) * (B.card : ℝ) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hMzo : M.IsZeroOne := isZeroOne_iff.mpr fun i j ↦ by
    by_cases h : i = j <;> simp [M, h]
  have hMrk : M.rank = 4 := by
    change (1 : Matrix (Fin 4) (Fin 4) ℝ).rank = 4
    simp
  have hMbin : M.binaryRank = 4 := by
    refine le_antisymm ?_ ?_
    · refine (binaryRank_le_iff_exists_isOnesRectPartition M 4).mpr
        ⟨fun l ↦ {l}, fun l ↦ {l}, (isOnesRectPartition_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · intro l i j hi hj
        rw [Set.mem_singleton_iff] at hi hj
        simp [M, hi, hj]
      · intro l₁ l₂ i j hi₁ _ hi₂ _
        rw [Set.mem_singleton_iff] at hi₁ hi₂
        exact hi₁.symm.trans hi₂
      · intro i j hij
        have heq : i = j := by
          by_contra hne
          simp [M, hne] at hij
        exact ⟨i, rfl, heq ▸ rfl⟩
    · have hle : M.rank ≤ M.binaryRank := hMzo.rank_le_binaryRank
      omega
  refine ⟨M, hMzo, hMrk, hMbin, {0, 1}, {2, 3}, ?_, by norm_num⟩
  refine isMonochromaticRect_of_forall_eq (c := 0) fun i hi j hj ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hne : i ≠ j := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  simp [M, hne]

end Witnesses

end PaperLib.Matrix
