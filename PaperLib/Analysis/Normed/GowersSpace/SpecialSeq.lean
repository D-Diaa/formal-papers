module

public import PaperLib.Analysis.Normed.GowersSpace.ExactPair

/-!
# Special Sequences, Rademacher Sign Averaging, and Off-Diagonal Splitting

This module proves the coded special-sequence upper bound (Application 2 of the block-induction
engine) together with the two Rademacher averaging lemmas needed for tightness by support and the
diagonal-plus-strictly-singular decomposition on `GowersSpace 𝕜` (Gowers 1994, Lemmas 7–9 & §4):

1. **Special-sequence norm upper bound** (`specialFamily_norm_sum_le`): for
   `k = lacunarySeq (3 * a)` (`1 ≤ a`) and any `k`-tuple of exact-pair vectors
   `exactPairVec (v i)` whose lengths `M i` are `sigma`-coded from valid root averages `g i`
   disjoint from all `exactPairVec (v j)`,
   `‖∑ i : Fin k, exactPairVec (v i)‖ ≤ 90601 * (k / f(k))`.
2. **Rademacher sign averaging** (`exists_signs_sum_pairFunc_ge`, `norm_sum_signs_eq_of_disjoint`):
   existence of `±1` signs preserving pairing sums against nonnegative functionals `g i` while
   leaving the norm of a disjointly supported block sum unchanged.
3. **Off-diagonal subset splitting** (`exists_subset_offDiag_norm_ge`): for any bounded linear
   operator `S` on `GowersSpace 𝕜` with zero diagonal on `gowersBasis 𝕜` and any vector `x`
   supported on a finite set `I`, some subset `E ⊆ I` satisfies
   `(1 / 4) * ‖coordProj I (S x)‖ ≤ ‖coordProj (I \ E) (S (coordProj E x))‖`.

## Main results

- `PaperLib.GowersTight.specialFamily_norm_sum_le`: Application 2 upper bound on the norm of a
  `sigma`-coded special family of exact-pair vectors.
- `PaperLib.GowersTight.exists_signs_sum_pairFunc_ge`,
  `PaperLib.GowersTight.norm_sum_signs_eq_of_disjoint`: Rademacher sign averaging for pairings and
  disjoint-support norm invariance.
- `PaperLib.GowersTight.exists_subset_offDiag_norm_ge`: off-diagonal coordinate subset splitting
  for zero-diagonal bounded linear operators.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators

namespace PaperLib.GowersTight

section SpecialSeqAPI

/-! ### Section 1: Outer Cutoff Helper and Special-Sequence Norm Bound (Application 2) -/

private theorem seqVal_exactPairVec_eq_zero_of_all {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {v : Fin M → GowersSpace 𝕜} {n : ℕ} (h : ∀ r : Fin M, seqVal (v r) n = 0) :
    seqVal (exactPairVec v) n = 0 := by
  rw [exactPairVec_def, seqVal_smul, seqVal_finset_sum,
    Finset.sum_eq_zero fun r _ ↦ h r, mul_zero]

private theorem outer_cutoff_split_le {𝕜 : Type*} [RCLike 𝕜] {k L : ℕ} (hk_pos : 0 < k)
    {M : Fin k → ℕ} {P Q : Fin k → ℕ}
    {N_ris : ∀ i : Fin k, Fin (M i) → ℕ}
    {U : Fin k → GowersSpace 𝕜}
    (hU_norm : ∀ i : Fin k, ‖U i‖ ≤ 301)
    (hU_supp : ∀ (i : Fin k) (n : ℕ), n ∉ Finset.Icc (P i) (Q i) → seqVal (U i) n = 0)
    (hl1_outer : ∀ (i : Fin k) (r : Fin (M i)),
      (∑ s ∈ Finset.univ.filter (· < i),
        ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (U s) n‖) ^ (2 : ℕ) ≤
      schlumprechtWeight (N_ris i r))
    {φ : PreFunc} (hφ : IsValidFunc φ) {W : ℝ} (hW : 1 ≤ W)
    (hl1_div : ∀ (S_lt : Finset ℕ) (x : GowersSpace 𝕜),
      (∀ n, n ∉ S_lt → seqVal x n = 0) →
      pairFunc φ x ≤ (∑ n ∈ S_lt, ‖seqVal x n‖) / W)
    (hsqrt_le_W : ∀ (i : Fin k) (r : Fin (M i)),
      N_ris i r < L → Real.sqrt (schlumprechtWeight (N_ris i r)) ≤ W)
    (S : Set ℕ) (Sub : Finset (Fin k))
    (h_ge_L : ∀ i ∈ Sub, (∀ r : Fin (M i), L ≤ N_ris i r) →
      pairFunc φ (coordProj S (U i)) ≤ 1 / (k : ℝ)) :
    pairFunc φ (∑ i ∈ Sub, coordProj S (U i)) ≤ 303 := by
  classical
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let Low : Finset (Fin k) := Sub.filter fun i ↦ ∃ r : Fin (M i), N_ris i r < L
  let High : Finset (Fin k) := Sub.filter fun i ↦ ¬ ∃ r : Fin (M i), N_ris i r < L
  have hpart : (∑ i ∈ Sub, coordProj S (U i)) =
      (∑ i ∈ Low, coordProj S (U i)) + (∑ i ∈ High, coordProj S (U i)) :=
    (Finset.sum_filter_add_sum_filter_not Sub (fun i ↦ ∃ r : Fin (M i), N_ris i r < L) _).symm
  have hHigh_le : pairFunc φ (∑ i ∈ High, coordProj S (U i)) ≤ 1 := by
    have hcard_H : High.card ≤ k :=
      (Finset.card_le_card (Finset.subset_univ High)).trans_eq (Finset.card_fin k)
    calc pairFunc φ (∑ i ∈ High, coordProj S (U i))
        ≤ ∑ i ∈ High, pairFunc φ (coordProj S (U i)) := pairFunc_finset_sum_le High φ _
      _ ≤ ∑ _i ∈ High, (1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ h_ge_L i (Finset.mem_filter.mp hi).1 fun r ↦ ?_
          have hnot := (Finset.mem_filter.mp hi).2
          by_contra hlt
          exact hnot ⟨r, not_le.mp hlt⟩
      _ = (High.card : ℝ) * (1 / (k : ℝ)) := by simp
      _ ≤ (k : ℝ) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_H) (by positivity)
      _ = 1 := mul_one_div_cancel hk_real_pos.ne'
  have hLow_le : pairFunc φ (∑ i ∈ Low, coordProj S (U i)) ≤ 302 := by
    by_cases hne : Low.Nonempty
    · let i_max : Fin k := Low.max' hne
      have hi_mem : i_max ∈ Low := Low.max'_mem hne
      obtain ⟨r₀, hr₀⟩ := (Finset.mem_filter.mp hi_mem).2
      let Low_lt : Finset (Fin k) := Low.erase i_max
      have heq_low : (∑ i ∈ Low, coordProj S (U i)) =
          coordProj S (U i_max) + ∑ s ∈ Low_lt, coordProj S (U s) :=
        (Finset.add_sum_erase Low (fun i ↦ coordProj S (U i)) hi_mem).symm
      have hmax_le : pairFunc φ (coordProj S (U i_max)) ≤ 301 :=
        (pairFunc_le_norm hφ _).trans ((norm_coordProj_le S _).trans (hU_norm i_max))
      let S_lt : Finset ℕ := Low_lt.biUnion fun s ↦ Finset.Icc (P s) (Q s)
      have hsupp_lt : ∀ n, n ∉ S_lt → seqVal (∑ s ∈ Low_lt, coordProj S (U s)) n = 0 := by
        intro n hn
        rw [seqVal_finset_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [seqVal_coordProj, seqRestrict_apply]
        split_ifs
        · exact hU_supp s n fun hns ↦ hn (Finset.mem_biUnion.mpr ⟨s, hs, hns⟩)
        · rfl
      have hl1_sum_le : ∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, coordProj S (U s)) n‖ ≤
          Real.sqrt (schlumprechtWeight (N_ris i_max r₀)) := by
        have hsub_lt : Low_lt ⊆ Finset.univ.filter (· < i_max) := by
          intro s hs
          obtain ⟨hs_ne, hs_low⟩ := Finset.mem_erase.mp hs
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, lt_of_le_of_ne (Low.le_max' s hs_low) hs_ne⟩
        have hsum_norm : ∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, coordProj S (U s)) n‖ ≤
            ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (U s) n‖ := by
          calc ∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, coordProj S (U s)) n‖
              ≤ ∑ n ∈ S_lt, ∑ s ∈ Low_lt, ‖seqVal (coordProj S (U s)) n‖ := by
                refine Finset.sum_le_sum fun n _ ↦ ?_
                rw [seqVal_finset_sum]
                exact norm_sum_le Low_lt _
            _ = ∑ s ∈ Low_lt, ∑ n ∈ S_lt, ‖seqVal (coordProj S (U s)) n‖ := Finset.sum_comm
            _ = ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (coordProj S (U s)) n‖ := by
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                symm
                refine Finset.sum_subset
                  (fun n hn ↦ Finset.mem_biUnion.mpr ⟨s, hs, hn⟩) fun n _ hnot ↦ ?_
                rw [seqVal_coordProj, seqRestrict_apply]
                split_ifs
                · rw [hU_supp s n hnot, norm_zero]
                · exact norm_zero
            _ ≤ ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (U s) n‖ := by
                refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
                rw [seqVal_coordProj, seqRestrict_apply]
                split_ifs
                · exact le_rfl
                · simp
        have hle_filt : ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (U s) n‖ ≤
            ∑ s ∈ Finset.univ.filter (· < i_max),
              ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (U s) n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_lt
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hsqrt_sq := Real.sqrt_le_sqrt (hl1_outer i_max r₀)
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          at hsqrt_sq
        exact (hsum_norm.trans hle_filt).trans hsqrt_sq
      have hlt_le : pairFunc φ (∑ s ∈ Low_lt, coordProj S (U s)) ≤ 1 := by
        calc pairFunc φ (∑ s ∈ Low_lt, coordProj S (U s))
            ≤ (∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, coordProj S (U s)) n‖) / W :=
              hl1_div S_lt _ hsupp_lt
          _ ≤ Real.sqrt (schlumprechtWeight (N_ris i_max r₀)) / W :=
              div_le_div_of_nonneg_right hl1_sum_le hW_pos.le
          _ ≤ 1 := (div_le_one hW_pos).mpr (hsqrt_le_W i_max r₀ hr₀)
      rw [heq_low]
      exact (pairFunc_add_le φ _ _).trans (by linarith)
    · have hem : Low = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hem, Finset.sum_empty, pairFunc_def]
      simp
  rw [hpart]
  exact (pairFunc_add_le φ _ _).trans (by linarith)

private theorem specialFamily_avg_gt_le {𝕜 : Type*} [RCLike 𝕜] {k k₀ : ℕ}
    (hk0 : 0 < k) (hk_big : (1000 : ℝ) ≤ (k : ℝ))
    {M : Fin k → ℕ} (hM_mem : ∀ i : Fin k, M i ∈ JSet)
    (hM_mono : StrictMono M) (hk_lt_M : ∀ i : Fin k, k < M i)
    (h6kM_le_pow4 : ∀ i : Fin k,
      6 * (k : ℝ) * schlumprechtWeight (M i) ≤ ((M i : ℝ) + 1) ^ (4 : ℕ))
    {P Q : Fin k → ℕ}
    {N_ris p_ris q_ris : ∀ i : Fin k, Fin (M i) → ℕ}
    {v : ∀ i : Fin k, Fin (M i) → GowersSpace 𝕜}
    (hv : ∀ i : Fin k, IsRIS (N_ris i) (p_ris i) (q_ris i) (v i))
    (hU_norm : ∀ i : Fin k, ‖exactPairVec (v i)‖ ≤ 301)
    (hU_supp : ∀ (i : Fin k) (n : ℕ),
      n ∉ Finset.Icc (P i) (Q i) → seqVal (exactPairVec (v i)) n = 0)
    (hl1_outer : ∀ (i : Fin k) (r : Fin (M i)),
      (∑ s ∈ Finset.univ.filter (· < i),
        ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (exactPairVec (v s)) n‖) ^ (2 : ℕ) ≤
      schlumprechtWeight (N_ris i r))
    (S' : Set ℕ) (I : Finset (Fin k)) (hI_gt : 2 ^ (224 * (k₀ + 1)) < I.card)
    (m : ℕ) (hm_gt : I.card < m) (cs : Fin m → PreFunc)
    (hval : ∀ r : Fin m, IsValidFunc (cs r)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.avg m cs) (∑ i ∈ I, coordProj S' (exactPairVec (v i))) ≤
      8 * 301 * ((I.card : ℝ) / schlumprechtWeight I.card) := by
  classical
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hM1 : ∀ i : Fin k, 1 ≤ M i := fun i ↦ le_trans hk0 (hk_lt_M i).le
  let U : Fin k → GowersSpace 𝕜 := fun i ↦ exactPairVec (v i)
  have hI1 : 1 ≤ I.card := le_trans Nat.one_le_two_pow hI_gt.le
  have hm2 : 2 ≤ m := by omega
  have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos (by omega)
  have hfI_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI1
  have hdiv1 : 1 ≤ (I.card : ℝ) / schlumprechtWeight I.card :=
    one_le_div_schlumprechtWeight hI1
  let SubRes : Finset (Fin k) := I.filter fun i ↦
    schlumprechtWeight m < (1 / 16 : ℝ) * schlumprechtWeight (M i)
  let Rest : Finset (Fin k) := I.filter fun i ↦
    ¬ schlumprechtWeight m < (1 / 16 : ℝ) * schlumprechtWeight (M i)
  let Res : Finset (Fin k) := Rest.filter fun i ↦
    schlumprechtWeight m ≤ ((M i : ℝ) + 1) ^ (4 : ℕ)
  let Super : Finset (Fin k) := Rest.filter fun i ↦
    ¬ schlumprechtWeight m ≤ ((M i : ℝ) + 1) ^ (4 : ℕ)
  have hpart1 : (∑ i ∈ I, coordProj S' (U i)) =
      (∑ i ∈ SubRes, coordProj S' (U i)) + (∑ i ∈ Rest, coordProj S' (U i)) :=
    (Finset.sum_filter_add_sum_filter_not I _ _).symm
  have hpart2 : (∑ i ∈ Rest, coordProj S' (U i)) =
      (∑ i ∈ Res, coordProj S' (U i)) + (∑ i ∈ Super, coordProj S' (U i)) :=
    (Finset.sum_filter_add_sum_filter_not Rest _ _).symm
  have hSubRes_le : pairFunc (.avg m cs) (∑ i ∈ SubRes, coordProj S' (U i)) ≤
      360 * ((I.card : ℝ) / schlumprechtWeight I.card) := by
    have hterm : ∀ i ∈ SubRes, pairFunc (.avg m cs) (coordProj S' (U i)) ≤
        360 / schlumprechtWeight m := by
      intro i hi
      have hsmall_i : schlumprechtWeight m < (1 / 16 : ℝ) * schlumprechtWeight (M i) :=
        (Finset.mem_filter.mp hi).2
      have hmM : m ≤ M i := by
        by_contra hgt_m
        have hge := schlumprechtWeight_mono (not_le.mp hgt_m).le
        have hfM_pos := schlumprechtWeight_pos (hM1 i)
        linarith
      rw [coordProj_exactPairVec]
      exact pairFunc_avg_exactPairVec_le_of_small (hM_mem i) ((hv i).coordProj S') hm2 hmM
        hsmall_i hval hblk
    have hdiv_le : (I.card : ℝ) / schlumprechtWeight m ≤
        (I.card : ℝ) / schlumprechtWeight I.card :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfI_pos
        (schlumprechtWeight_strictMono hm_gt).le
    calc pairFunc (.avg m cs) (∑ i ∈ SubRes, coordProj S' (U i))
        ≤ ∑ i ∈ SubRes, pairFunc (.avg m cs) (coordProj S' (U i)) :=
          pairFunc_finset_sum_le SubRes _ _
      _ ≤ ∑ _i ∈ SubRes, (360 / schlumprechtWeight m) := Finset.sum_le_sum hterm
      _ = (SubRes.card : ℝ) * (360 / schlumprechtWeight m) := by simp
      _ ≤ (I.card : ℝ) * (360 / schlumprechtWeight m) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ I))) (by positivity)
      _ = 360 * ((I.card : ℝ) / schlumprechtWeight m) := by ring
      _ ≤ 360 * ((I.card : ℝ) / schlumprechtWeight I.card) :=
          mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
  have hRes_le : pairFunc (.avg m cs) (∑ i ∈ Res, coordProj S' (U i)) ≤ 301 := by
    have hcard_Res : Res.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      by_contra hne
      have hgap : ∀ {a₁ a₂ : Fin k}, a₁ < a₂ → a₁ ∈ Res → a₂ ∈ Res → False := by
        intro a₁ a₂ hlt ha₁ ha₂
        have hpow4_m : schlumprechtWeight m ≤ ((M a₁ : ℝ) + 1) ^ (4 : ℕ) :=
          (Finset.mem_filter.mp ha₁).2
        have hge16 : (1 / 16 : ℝ) * schlumprechtWeight (M a₂) ≤ schlumprechtWeight m :=
          not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
        have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt
          (Or.inr (hM_mem a₁)) (Or.inr (hM_mem a₂)) (hM_mono hlt)
        have h16_pow4 : 16 * ((M a₁ : ℝ) + 1) ^ (4 : ℕ) ≤ ((M a₁ : ℝ) + 1) ^ (8 : ℕ) := by
          have hM_ge : (16 : ℝ) ≤ (M a₁ : ℝ) + 1 := by
            have hkM : (k : ℝ) ≤ (M a₁ : ℝ) := Nat.cast_le.mpr (hk_lt_M a₁).le
            linarith
          have h4 : (16 : ℝ) ≤ ((M a₁ : ℝ) + 1) ^ (4 : ℕ) := by
            have h1 : (16 : ℝ) ≤ ((M a₁ : ℝ) + 1) ^ (1 : ℕ) := by simpa using hM_ge
            exact h1.trans
              (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num))
          calc 16 * ((M a₁ : ℝ) + 1) ^ (4 : ℕ)
              ≤ ((M a₁ : ℝ) + 1) ^ (4 : ℕ) * ((M a₁ : ℝ) + 1) ^ (4 : ℕ) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = ((M a₁ : ℝ) + 1) ^ (8 : ℕ) := by ring
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hgap hlt hi₁ hi₂
      · exact hgap hgt hi₂ hi₁
    calc pairFunc (.avg m cs) (∑ i ∈ Res, coordProj S' (U i))
        ≤ ∑ i ∈ Res, pairFunc (.avg m cs) (coordProj S' (U i)) :=
          pairFunc_finset_sum_le Res _ _
      _ ≤ ∑ _i ∈ Res, (301 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (pairFunc_le_norm (IsValidFunc.avg m cs hm2 hval hblk) _).trans
            ((norm_coordProj_le S' _).trans (hU_norm i))
      _ = (Res.card : ℝ) * 301 := by simp
      _ ≤ 1 * 301 := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact_mod_cast hcard_Res
      _ = 301 := one_mul 301
  have hSuper_le : pairFunc (.avg m cs) (∑ i ∈ Super, coordProj S' (U i)) ≤ 303 :=
    outer_cutoff_split_le (L := m) hk0 hU_norm hU_supp hl1_outer
      (IsValidFunc.avg m cs hm2 hval hblk)
      (one_le_schlumprechtWeight (le_trans (by norm_num) hm2))
      (fun S_lt x hx ↦ by
        rw [pairFunc_def]
        exact evalFunc_avg_le_norm_l1_div hval hblk (w := fun n ↦ ‖seqVal x n‖)
          (fun _ ↦ norm_nonneg _) S_lt fun n hn ↦ by rw [hx n hn, norm_zero])
      (fun i r hr ↦ by
        have hsq : Real.sqrt (schlumprechtWeight (N_ris i r)) ≤
            schlumprechtWeight (N_ris i r) := by
          rcases Nat.eq_zero_or_pos (N_ris i r) with hz | hpos
          · simp [hz]
          · have hf1 : 1 ≤ schlumprechtWeight (N_ris i r) := one_le_schlumprechtWeight hpos
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith
        exact hsq.trans (schlumprechtWeight_mono hr.le))
      S' Super
      (fun i hi hge_N ↦ by
        have hfm_gt : ((M i : ℝ) + 1) ^ (4 : ℕ) < schlumprechtWeight m :=
          not_le.mp (Finset.mem_filter.mp hi).2
        rw [coordProj_exactPairVec]
        refine (pairFunc_avg_exactPairVec_le_of_le_N (le_trans (by norm_num) hm2) (hM1 i)
          ((hv i).coordProj S') hge_N hval hblk).trans ?_
        rw [div_le_div_iff₀ hfm_pos hk_real_pos]
        have h6 := h6kM_le_pow4 i
        linarith)
  have hsum_3 : pairFunc (.avg m cs) (∑ i ∈ I, coordProj S' (U i)) ≤
      pairFunc (.avg m cs) (∑ i ∈ SubRes, coordProj S' (U i)) +
        (pairFunc (.avg m cs) (∑ i ∈ Res, coordProj S' (U i)) +
          pairFunc (.avg m cs) (∑ i ∈ Super, coordProj S' (U i))) := by
    rw [hpart1, hpart2]
    exact (pairFunc_add_le _ _ _).trans (add_le_add le_rfl (pairFunc_add_le _ _ _))
  linarith

private theorem specialFamily_tail_mismatch_le {𝕜 : Type*} [RCLike 𝕜] {a k : ℕ}
    (hk0 : 0 < k) (hk_mem : k ∈ KSet) (hk_big : (1000 : ℝ) ≤ (k : ℝ))
    {M : Fin k → ℕ} {g : Fin k → PreFunc}
    (hM0 : ∀ hk : 0 < k, M ⟨0, hk⟩ = lacunarySeq (3 * a + 1))
    (hM_step : ∀ (s : ℕ) (hs : s + 1 < k),
      M ⟨s + 1, hs⟩ = sigma ⟨s + 1, fun r : Fin (s + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hs⟩⟩)
    (hM_mem : ∀ i : Fin k, M i ∈ JSet)
    (hk_lt_M0 : k < M ⟨0, hk0⟩)
    (hM0_le : ∀ i : Fin k, M ⟨0, hk0⟩ ≤ M i)
    (hfM_le_M : ∀ i : Fin k, schlumprechtWeight (M i) ≤ (M i : ℝ))
    (h6kM_le_pow4 : ∀ i : Fin k,
      6 * (k : ℝ) * schlumprechtWeight (M i) ≤ ((M i : ℝ) + 1) ^ (4 : ℕ))
    {N_ris p_ris q_ris : ∀ i : Fin k, Fin (M i) → ℕ}
    {v : ∀ i : Fin k, Fin (M i) → GowersSpace 𝕜}
    (hv : ∀ i : Fin k, IsRIS (N_ris i) (p_ris i) (q_ris i) (v i))
    {cs : Fin k → PreFunc}
    (hval_cs : ∀ s : Fin k, IsValidFunc (cs s))
    (h0_cs : ∀ hk : 0 < k, ∃ j₁ ∈ JInit, k < j₁ ∧ IsAvgRoot j₁ (cs ⟨0, hk⟩))
    (hstep_cs : ∀ (s : ℕ) (hs : s + 1 < k),
      IsAvgRoot (sigma ⟨s + 1, fun r : Fin (s + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 hs⟩⟩)
        (cs ⟨s + 1, hs⟩))
    {s₀ s : Fin k} (hs₀_ne : cs s₀ ≠ g s₀) (hs_gt : s₀ < s) (S' : Set ℕ) (j : Fin k) :
    pairFunc (cs s) (coordProj S' (exactPairVec (v j))) ≤ 2 / (k : ℝ) := by
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hM1 : ∀ i : Fin k, 1 ≤ M i := fun i ↦
    le_trans hk0 (lt_of_lt_of_le hk_lt_M0 (hM0_le i)).le
  obtain ⟨hms_J, hk_lt_ms, sub, hcs_eq⟩ := (IsValidFunc.special_weights h0_cs hstep_cs).1 s
  have hm_ne_M : avgLen (cs s) ≠ M j := by
    intro heq_m
    have hs_lt_val : s₀.1 < s.1 := hs_gt
    have hs_pos : 0 < s.1 := lt_of_le_of_lt (Nat.zero_le s₀.1) hs_lt_val
    let t : ℕ := s.1 - 1
    have ht_eq : t + 1 = s.1 := Nat.sub_add_cancel hs_pos
    have ht : t + 1 < k := ht_eq.symm ▸ s.2
    have hs_mk : s = ⟨t + 1, ht⟩ := Fin.ext ht_eq.symm
    have hms_sig : avgLen (cs s) =
        sigma ⟨t + 1, fun r : Fin (t + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 ht⟩⟩ := by
      rw [hs_mk]
      exact (hstep_cs t ht).avgLen_eq
    rcases j with ⟨u, hu⟩
    rcases u with _ | w
    · have hMj0 : M ⟨0, hu⟩ ∈ JInit := by
        rw [hM0 hu]
        exact lacunarySeq_mem_jInit a
      have hms_step : avgLen (cs s) ∈ JStep := hms_sig ▸ sigma_mem_jStep _
      exact Set.disjoint_left.mp disjoint_jInit_jStep hMj0 (heq_m ▸ hms_step)
    · have hMw_sig : M ⟨w + 1, hu⟩ =
          sigma ⟨w + 1, fun r : Fin (w + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hu⟩⟩ :=
        hM_step w hu
      have hsig_eq :
          sigma ⟨t + 1, fun r : Fin (t + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 ht⟩⟩ =
          sigma ⟨w + 1, fun r : Fin (w + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hu⟩⟩ :=
        hms_sig.symm.trans (heq_m.trans hMw_sig)
      have htw : w = t := by
        have hfst : t + 1 = w + 1 := congrArg Sigma.fst (sigma_injective hsig_eq)
        omega
      subst htw
      have hfn_eq :
          (fun r : Fin (t + 1) ↦ cs ⟨r.1, Nat.lt_trans r.2 ht⟩) =
          (fun r : Fin (t + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hu⟩) :=
        eq_of_heq (Sigma.mk.inj_iff.mp (sigma_injective hsig_eq)).2
      have hs₀_lt_t : s₀.1 < t + 1 := ht_eq.symm ▸ hs_lt_val
      have heval := congrFun hfn_eq ⟨s₀.1, hs₀_lt_t⟩
      exact hs₀_ne heval
  have hcs_val : IsValidFunc (.avg (avgLen (cs s)) sub) := hcs_eq ▸ hval_cs s
  have hms2 : 2 ≤ avgLen (cs s) := by
    cases hcs_val with
    | avg _ _ hm2 _ _ => exact hm2
  have hval_sub : ∀ r : Fin (avgLen (cs s)), IsValidFunc (sub r) := by
    cases hcs_val with
    | avg _ _ _ hv_s _ => exact hv_s
  have hblk_sub : PairwiseBlockLt sub := by
    cases hcs_val with
    | avg _ _ _ _ hb_s => exact hb_s
  have hms_pos : 0 < schlumprechtWeight (avgLen (cs s)) := schlumprechtWeight_pos (by omega)
  rw [hcs_eq, coordProj_exactPairVec]
  rcases lt_or_gt_of_ne hm_ne_M with hlt_m | hgt_m
  · have hpow8_M := pow_eight_lt_schlumprechtWeight_of_lt
      (Or.inr hms_J) (Or.inr (hM_mem j)) hlt_m
    have hpow8_k := pow_eight_lt_schlumprechtWeight_of_lt
      (Or.inl hk_mem) (Or.inr hms_J) hk_lt_ms
    have hfm_small : schlumprechtWeight (avgLen (cs s)) <
        (1 / 16 : ℝ) * schlumprechtWeight (M j) := by
      have hfms_le : schlumprechtWeight (avgLen (cs s)) ≤ (avgLen (cs s) : ℝ) := by
        have h1 := one_le_div_schlumprechtWeight (by omega : 1 ≤ avgLen (cs s))
        rwa [one_le_div hms_pos] at h1
      have h16m : 16 * (avgLen (cs s) : ℝ) < ((avgLen (cs s) : ℝ) + 1) ^ (8 : ℕ) := by
        have hsq : ((avgLen (cs s) : ℝ) + 1) ^ (2 : ℕ) ≤
            ((avgLen (cs s) : ℝ) + 1) ^ (8 : ℕ) :=
          pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
        have hm_big : (1000 : ℝ) ≤ (avgLen (cs s) : ℝ) :=
          hk_big.trans (Nat.cast_le.mpr hk_lt_ms.le)
        nlinarith
      linarith
    refine (pairFunc_avg_exactPairVec_le_of_small (hM_mem j) ((hv j).coordProj S')
      hms2 hlt_m.le hfm_small hval_sub hblk_sub).trans ?_
    rw [div_le_div_iff₀ hms_pos hk_real_pos]
    have h360k : 360 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ (8 : ℕ) := by
      have hsq : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ (8 : ℕ) :=
        pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
      nlinarith
    linarith
  · refine (pairFunc_avg_exactPairVec_le_of_gt (hM_mem j) ((hv j).coordProj S')
      hgt_m hval_sub hblk_sub).trans ?_
    have hterm1 : 2 * (schlumprechtWeight (M j) / (M j : ℝ)) ≤ 1 / (k : ℝ) := by
      have hmono_div := div_schlumprechtWeight_mono (hM1 ⟨0, hk0⟩) (hM0_le j)
      have hM0_big : 2 ^ (224 * (0 + 1)) ≤ M ⟨0, hk0⟩ := by
        rw [hM0 hk0, lacunarySeq_succ]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hl : 224 ≤ lacunarySeq (3 * a) + 1 :=
          le_trans (by norm_num) (Nat.le_succ_of_le (two_pow_200_le_lacunarySeq _))
        exact hl.trans (Nat.le_self_pow (by norm_num) _)
      have hmul0 := mul_sqrt_le_div_schlumprechtWeight hM0_big
      rw [Nat.cast_zero, zero_add, mul_one] at hmul0
      have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((M ⟨0, hk0⟩ : ℝ) + 1) := by
        rw [Real.le_sqrt hk_real_pos.le (by positivity)]
        have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt
          (Or.inl hk_mem) (Or.inr (hM_mem ⟨0, hk0⟩)) hk_lt_M0
        have hsq : (k : ℝ) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ (8 : ℕ) := by
          have h1 : (k : ℝ) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hk_real_pos.le (by linarith) 2
          exact h1.trans
            (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num))
        have hfM0 := hfM_le_M ⟨0, hk0⟩
        linarith
      have h2k_le : 2 * (k : ℝ) ≤ (M j : ℝ) / schlumprechtWeight (M j) := by
        have h20 : 2 * (k : ℝ) ≤ 2 * Real.sqrt ((M ⟨0, hk0⟩ : ℝ) + 1) := by linarith
        exact (h20.trans hmul0).trans hmono_div
      have hMj1 : 1 ≤ M j := hM1 j
      have hMj_pos : (0 : ℝ) < (M j : ℝ) := by positivity
      have hfMj_pos : 0 < schlumprechtWeight (M j) := schlumprechtWeight_pos (hM1 j)
      rw [mul_div_assoc', div_le_div_iff₀ hMj_pos hk_real_pos]
      have hmul_eq := (le_div_iff₀ hfMj_pos).mp h2k_le
      linarith
    have hterm2 :
        6 * (schlumprechtWeight (M j) / schlumprechtWeight (avgLen (cs s))) ≤
          1 / (k : ℝ) := by
      have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt
        (Or.inr (hM_mem j)) (Or.inr hms_J) hgt_m
      have h48 : ((M j : ℝ) + 1) ^ (4 : ℕ) ≤ ((M j : ℝ) + 1) ^ (8 : ℕ) :=
        pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
      have h6 := h6kM_le_pow4 j
      rw [mul_div_assoc', div_le_div_iff₀ hms_pos hk_real_pos]
      linarith
    have hadd : (1 / (k : ℝ)) + (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
    linarith

private theorem specialFamily_special_eq_le {𝕜 : Type*} [RCLike 𝕜] {a k k₀ : ℕ}
    (hk0 : 0 < k) (hk_mem : k ∈ KSet) (hk_big : (1000 : ℝ) ≤ (k : ℝ))
    {M : Fin k → ℕ} {g : Fin k → PreFunc}
    (hM0 : ∀ hk : 0 < k, M ⟨0, hk⟩ = lacunarySeq (3 * a + 1))
    (hM_step : ∀ (s : ℕ) (hs : s + 1 < k),
      M ⟨s + 1, hs⟩ = sigma ⟨s + 1, fun r : Fin (s + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hs⟩⟩)
    (hM_mem : ∀ i : Fin k, M i ∈ JSet)
    (hk_lt_M0 : k < M ⟨0, hk0⟩)
    (hM0_le : ∀ i : Fin k, M ⟨0, hk0⟩ ≤ M i)
    (hfM_le_M : ∀ i : Fin k, schlumprechtWeight (M i) ≤ (M i : ℝ))
    (h6kM_le_pow4 : ∀ i : Fin k,
      6 * (k : ℝ) * schlumprechtWeight (M i) ≤ ((M i : ℝ) + 1) ^ (4 : ℕ))
    {P Q : Fin k → ℕ} (hPQ_succ : ∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → Q i₁ < P i₂)
    {N_ris p_ris q_ris : ∀ i : Fin k, Fin (M i) → ℕ}
    {v : ∀ i : Fin k, Fin (M i) → GowersSpace 𝕜}
    (hv : ∀ i : Fin k, IsRIS (N_ris i) (p_ris i) (q_ris i) (v i))
    (hU_supp : ∀ (i : Fin k) (n : ℕ),
      n ∉ Finset.Icc (P i) (Q i) → seqVal (exactPairVec (v i)) n = 0)
    (hdisj_g : ∀ (s j : Fin k) (n : ℕ),
      n ∈ suppFunc (g s) → seqVal (exactPairVec (v j)) n = 0)
    (cs : Fin k → PreFunc) (hspec : IsValidFunc (.special k cs))
    (ih : ∀ (i : Fin k) (S' : Set ℕ) (I' : Finset (Fin k)), 1 ≤ I'.card →
      pairFunc (cs i) (∑ r ∈ I', coordProj S' (exactPairVec (v r))) ≤
        300 * 301 * ((I'.card : ℝ) / schlumprechtWeight I'.card) +
          301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
            (I'.card : ℝ) / (schlumprechtWeight I'.card) ^ (2 : ℕ))
    (S' : Set ℕ) (I : Finset (Fin k)) (hI1 : 1 ≤ I.card) :
    pairFunc (.special k cs) (∑ j ∈ I, coordProj S' (exactPairVec (v j))) ≤
      300 * 301 * ((I.card : ℝ) / schlumprechtWeight I.card) +
        301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
          (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
  classical
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfI_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI1
  have hdiv1 : 1 ≤ (I.card : ℝ) / schlumprechtWeight I.card :=
    one_le_div_schlumprechtWeight hI1
  have hB_nn : 0 ≤ 301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
      (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by positivity
  cases hspec with
  | special _ _ _ hval_cs h0_cs hstep_cs hblk_cs =>
    have hsqrt_gt10 : 10 < Real.sqrt (schlumprechtWeight k) :=
      ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk_mem
    have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k) := lt_trans (by norm_num) hsqrt_gt10
    have hinv_sqrt : 1 / Real.sqrt (schlumprechtWeight k) ≤ (1 / 10 : ℝ) := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
      linarith
    set X : GowersSpace 𝕜 := ∑ j ∈ I, coordProj S' (exactPairVec (v j))
    set Diff : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦ cs s ≠ g s
    have hzero_same : ∀ s : Fin k, s ∉ Diff → pairFunc (cs s) X = 0 := by
      intro s hs_not
      have hs_eq : cs s = g s := by
        by_contra hne
        exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
      rw [hs_eq, pairFunc_def]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hXn : seqVal X n = 0 := by
        rw [seqVal_finset_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [seqVal_coordProj, seqRestrict_apply]
        split_ifs
        · exact hdisj_g s j n hn
        · rfl
      rw [hXn, norm_zero, mul_zero]
    have hsum_Diff : ∑ s : Fin k, pairFunc (cs s) X = ∑ s ∈ Diff, pairFunc (cs s) X :=
      (Finset.sum_subset (Finset.subset_univ Diff) fun s _ hs ↦ hzero_same s hs).symm
    by_cases hDiff : Diff.Nonempty
    · set s₀ : Fin k := Diff.min' hDiff
      have hs₀_mem : s₀ ∈ Diff := Diff.min'_mem hDiff
      have hs₀_ne : cs s₀ ≠ g s₀ := (Finset.mem_filter.mp hs₀_mem).2
      set Tail : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦ s₀ < s
      have hDiff_sub : Diff ⊆ insert s₀ Tail := by
        intro s hs
        rcases eq_or_lt_of_le (Diff.min'_le s hs) with heq | hlt
        · exact heq ▸ Finset.mem_insert_self s₀ Tail
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩)
      have hnot_mem_Tail : s₀ ∉ Tail := by simp [Tail]
      have hDiff_le : ∑ s ∈ Diff, pairFunc (cs s) X ≤
          pairFunc (cs s₀) X + ∑ s ∈ Tail, pairFunc (cs s) X := by
        calc ∑ s ∈ Diff, pairFunc (cs s) X
            ≤ ∑ s ∈ insert s₀ Tail, pairFunc (cs s) X :=
              Finset.sum_le_sum_of_subset_of_nonneg hDiff_sub fun _ _ _ ↦ pairFunc_nonneg _ _
          _ = pairFunc (cs s₀) X + ∑ s ∈ Tail, pairFunc (cs s) X :=
              Finset.sum_insert hnot_mem_Tail
      have htail_mismatch : ∀ s ∈ Tail, ∀ j : Fin k,
          pairFunc (cs s) (coordProj S' (exactPairVec (v j))) ≤ 2 / (k : ℝ) := fun s hs j ↦
        specialFamily_tail_mismatch_le hk0 hk_mem hk_big hM0 hM_step hM_mem hk_lt_M0 hM0_le
          hfM_le_M h6kM_le_pow4 hv hval_cs h0_cs hstep_cs hs₀_ne (Finset.mem_filter.mp hs).2 S' j
      set Overlap : Finset (Fin k × Fin k) :=
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦
          (hullIcc (suppFunc (cs p.1)) ∩ hullIcc (Finset.Icc (P p.2) (Q p.2))).Nonempty
      have hOverlap_card : Overlap.card ≤ k + k :=
        bipartite_hullIcc_overlap_card_le
          (fun s ↦ suppFunc (cs s))
          (fun _ _ hlt ↦ pairwiseBlockLt_iff.mp hblk_cs hlt)
          (fun j ↦ Finset.Icc (P j) (Q j))
          (fun _ _ hlt x hx y hy ↦
            lt_of_le_of_lt (Finset.mem_Icc.mp hx).2
              (lt_of_lt_of_le (hPQ_succ hlt) (Finset.mem_Icc.mp hy).1))
      have hTail_sum : ∑ s ∈ Tail, pairFunc (cs s) X ≤ 4 := by
        set Pairs : Finset (Fin k × Fin k) := (Tail ×ˢ I).filter (· ∈ Overlap)
        have hPairs_sub : Pairs ⊆ Overlap := fun p hp ↦ (Finset.mem_filter.mp hp).2
        have hzero_out : ∀ p ∈ Tail ×ˢ I, p ∉ Overlap →
            pairFunc (cs p.1) (coordProj S' (exactPairVec (v p.2))) = 0 := by
          intro p _ hp_not
          have hnot_ne :
              ¬ (hullIcc (suppFunc (cs p.1)) ∩
                  hullIcc (Finset.Icc (P p.2) (Q p.2))).Nonempty :=
            fun hne ↦ hp_not (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)
          have hdisj_hull : Disjoint (hullIcc (suppFunc (cs p.1)))
              (hullIcc (Finset.Icc (P p.2) (Q p.2))) :=
            Finset.not_nonempty_iff_eq_empty.mp hnot_ne |> Finset.disjoint_iff_inter_eq_empty.mpr
          have hdisj_supp : Disjoint (suppFunc (cs p.1)) (Finset.Icc (P p.2) (Q p.2)) :=
            Disjoint.mono (subset_hullIcc _) (subset_hullIcc _) hdisj_hull
          refine pairFunc_eq_zero_of_disjoint hdisj_supp fun n hn ↦ ?_
          rw [seqVal_coordProj, seqRestrict_apply]
          split_ifs
          · exact hU_supp p.2 n hn
          · rfl
        calc ∑ s ∈ Tail, pairFunc (cs s) X
            ≤ ∑ s ∈ Tail, ∑ j ∈ I, pairFunc (cs s) (coordProj S' (exactPairVec (v j))) :=
              Finset.sum_le_sum fun s _ ↦ pairFunc_finset_sum_le I (cs s) _
          _ = ∑ p ∈ Tail ×ˢ I, pairFunc (cs p.1) (coordProj S' (exactPairVec (v p.2))) :=
              (Finset.sum_product Tail I fun p ↦
                pairFunc (cs p.1) (coordProj S' (exactPairVec (v p.2)))).symm
          _ = ∑ p ∈ Pairs, pairFunc (cs p.1) (coordProj S' (exactPairVec (v p.2))) := by
              symm
              exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦
                hzero_out p hp fun hov ↦ hnot (Finset.mem_filter.mpr ⟨hp, hov⟩)
          _ ≤ ∑ _p ∈ Pairs, (2 / (k : ℝ)) := Finset.sum_le_sum fun p hp ↦
              htail_mismatch p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 p.2
          _ = (Pairs.card : ℝ) * (2 / (k : ℝ)) := by simp
          _ ≤ (2 * (k : ℝ)) * (2 / (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : Pairs.card ≤ k + k := (Finset.card_le_card hPairs_sub).trans hOverlap_card
              have hcr : (Pairs.card : ℝ) ≤ (k : ℝ) + (k : ℝ) := by exact_mod_cast hc
              linarith
          _ = 4 := by
              field_simp [hk_real_pos.ne']
              ring
      have hih0 := ih s₀ S' I hI1
      rw [pairFunc_special hk_mem, hsum_Diff]
      calc (1 / Real.sqrt (schlumprechtWeight k)) * ∑ s ∈ Diff, pairFunc (cs s) X
          ≤ (1 / 10 : ℝ) * (pairFunc (cs s₀) X + 4) :=
            mul_le_mul hinv_sqrt (hDiff_le.trans (add_le_add le_rfl hTail_sum))
              (Finset.sum_nonneg fun _ _ ↦ pairFunc_nonneg _ _) (by norm_num)
        _ ≤ (1 / 10 : ℝ) *
              (300 * 301 * ((I.card : ℝ) / schlumprechtWeight I.card) +
                301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
                  (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) + 4) :=
            mul_le_mul_of_nonneg_left (add_le_add hih0 le_rfl) (by norm_num)
        _ = 9030 * ((I.card : ℝ) / schlumprechtWeight I.card) +
              (1 / 10 : ℝ) * (301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
                (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ)) + (2 / 5 : ℝ) := by
            ring
        _ ≤ 300 * 301 * ((I.card : ℝ) / schlumprechtWeight I.card) +
              301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
                (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
            linarith
    · have hem : Diff = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDiff
      rw [pairFunc_special hk_mem, hsum_Diff, hem, Finset.sum_empty, mul_zero]
      positivity

private theorem specialFamily_special_gt_le {𝕜 : Type*} [RCLike 𝕜] {k k₁ k' : ℕ}
    (hk0 : 0 < k) (hk_mem : k ∈ KSet) (hk_big : (1000 : ℝ) ≤ (k : ℝ))
    (hk₁_mem : k₁ ∈ KSet) (hk_lt_k₁ : k < k₁)
    (hk' : k' ∈ KSet) (hk₁_le : k₁ ≤ k')
    {M : Fin k → ℕ} (hM_mem : ∀ i : Fin k, M i ∈ JSet)
    (hk_lt_M : ∀ i : Fin k, k < M i)
    (h6kM_le_pow4 : ∀ i : Fin k,
      6 * (k : ℝ) * schlumprechtWeight (M i) ≤ ((M i : ℝ) + 1) ^ (4 : ℕ))
    {P Q : Fin k → ℕ}
    {N_ris p_ris q_ris : ∀ i : Fin k, Fin (M i) → ℕ}
    {v : ∀ i : Fin k, Fin (M i) → GowersSpace 𝕜}
    (hv : ∀ i : Fin k, IsRIS (N_ris i) (p_ris i) (q_ris i) (v i))
    (hU_norm : ∀ i : Fin k, ‖exactPairVec (v i)‖ ≤ 301)
    (hU_supp : ∀ (i : Fin k) (n : ℕ),
      n ∉ Finset.Icc (P i) (Q i) → seqVal (exactPairVec (v i)) n = 0)
    (hl1_outer : ∀ (i : Fin k) (r : Fin (M i)),
      (∑ s ∈ Finset.univ.filter (· < i),
        ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (exactPairVec (v s)) n‖) ^ (2 : ℕ) ≤
      schlumprechtWeight (N_ris i r))
    (cs : Fin k' → PreFunc) (hspec : IsValidFunc (.special k' cs))
    (S' : Set ℕ) (I : Finset (Fin k)) :
    pairFunc (.special k' cs) (∑ i ∈ I, coordProj S' (exactPairVec (v i))) ≤ 304 := by
  classical
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hM1 : ∀ i : Fin k, 1 ≤ M i := fun i ↦ le_trans hk0 (hk_lt_M i).le
  let U : Fin k → GowersSpace 𝕜 := fun i ↦ exactPairVec (v i)
  have hval_cs : ∀ s : Fin k', IsValidFunc (cs s) := by
    cases hspec with
    | special _ _ _ hv_c _ _ _ => exact hv_c
  have hblk_cs : PairwiseBlockLt cs := by
    cases hspec with
    | special _ _ _ _ _ _ hb_c => exact hb_c
  have hsqrt_gt10 : 10 < Real.sqrt (schlumprechtWeight k') :=
    ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk'
  have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k') := lt_trans (by norm_num) hsqrt_gt10
  have hpow4_lt_sqrt : ((k : ℝ) + 1) ^ (4 : ℕ) < Real.sqrt (schlumprechtWeight k') := by
    have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt
      (Or.inl hk_mem) (Or.inl hk₁_mem) hk_lt_k₁
    have hfk₁_le : schlumprechtWeight k₁ ≤ schlumprechtWeight k' := schlumprechtWeight_mono hk₁_le
    rw [Real.lt_sqrt (by positivity)]
    have h8 : (((k : ℝ) + 1) ^ (4 : ℕ)) ^ (2 : ℕ) = ((k : ℝ) + 1) ^ (8 : ℕ) := by ring
    linarith
  let GtM : Finset (Fin k) := I.filter fun i ↦ k' < M i
  let LtM : Finset (Fin k) := I.filter fun i ↦ ¬ k' < M i
  have hpart : (∑ i ∈ I, coordProj S' (U i)) =
      (∑ i ∈ GtM, coordProj S' (U i)) + (∑ i ∈ LtM, coordProj S' (U i)) :=
    (Finset.sum_filter_add_sum_filter_not I _ _).symm
  have hGtM_le : pairFunc (.special k' cs) (∑ i ∈ GtM, coordProj S' (U i)) ≤ 1 := by
    have hcard_G : GtM.card ≤ k :=
      (Finset.card_le_card (Finset.subset_univ GtM)).trans_eq (Finset.card_fin k)
    have h700 : 700 / Real.sqrt (schlumprechtWeight k') ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hsqrt_pos hk_real_pos]
      have h700k : 700 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ (4 : ℕ) := by
        have hsq : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ (4 : ℕ) :=
          pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
        nlinarith
      linarith
    calc pairFunc (.special k' cs) (∑ i ∈ GtM, coordProj S' (U i))
        ≤ ∑ i ∈ GtM, pairFunc (.special k' cs) (coordProj S' (U i)) :=
          pairFunc_finset_sum_le GtM _ _
      _ ≤ ∑ _i ∈ GtM, (1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [coordProj_exactPairVec]
          exact (pairFunc_special_exactPairVec_le_of_lt hk' (hM_mem i)
            (Finset.mem_filter.mp hi).2 ((hv i).coordProj S') hspec).trans h700
      _ = (GtM.card : ℝ) * (1 / (k : ℝ)) := by simp
      _ ≤ (k : ℝ) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_G) (by positivity)
      _ = 1 := mul_one_div_cancel hk_real_pos.ne'
  have hLtM_le : pairFunc (.special k' cs) (∑ i ∈ LtM, coordProj S' (U i)) ≤ 303 :=
    outer_cutoff_split_le (L := k') hk0 hU_norm hU_supp hl1_outer hspec (by linarith)
      (fun S_lt x hx ↦ by
        rw [pairFunc_def]
        exact evalFunc_special_le_norm_l1_div hval_cs hblk_cs
          (w := fun n ↦ ‖seqVal x n‖) (fun _ ↦ norm_nonneg _) S_lt
          fun n hn ↦ by rw [hx n hn, norm_zero])
      (fun _ _ hr ↦ Real.sqrt_le_sqrt (schlumprechtWeight_mono hr.le))
      S' LtM
      (fun i hi hge_N ↦ by
        have hMi_le : M i ≤ k' := not_lt.mp (Finset.mem_filter.mp hi).2
        have hMi_ne : M i ≠ k' := fun heq ↦
          Set.disjoint_left.mp disjoint_kSet_jSet hk' (heq ▸ hM_mem i)
        have hMi_lt : M i < k' := lt_of_le_of_ne hMi_le hMi_ne
        have hpow4_M : ((M i : ℝ) + 1) ^ (4 : ℕ) < Real.sqrt (schlumprechtWeight k') := by
          have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt
            (Or.inr (hM_mem i)) (Or.inl hk') hMi_lt
          rw [Real.lt_sqrt (by positivity)]
          have h8 : (((M i : ℝ) + 1) ^ (4 : ℕ)) ^ (2 : ℕ) = ((M i : ℝ) + 1) ^ (8 : ℕ) := by ring
          linarith
        rw [coordProj_exactPairVec]
        refine (pairFunc_special_exactPairVec_le_of_le_N hk' (hM1 i)
          ((hv i).coordProj S') hge_N hval_cs hblk_cs).trans ?_
        rw [div_le_div_iff₀ hsqrt_pos hk_real_pos]
        have h6 := h6kM_le_pow4 i
        linarith)
  rw [hpart]
  exact (pairFunc_add_le _ _ _).trans (by linarith)

/-- Coded special-sequence norm upper bound (Application 2): for `k = lacunarySeq (3 * a)` (`1 ≤ a`)
and any `k`-tuple of RIS exact-pair vectors `exactPairVec (v i)` whose lengths `M i` are
`sigma`-coded from root averages `g i` disjoint from all `exactPairVec (v j)`,
`‖∑ i : Fin k, exactPairVec (v i)‖ ≤ 90601 * (k / f(k))`. -/
theorem specialFamily_norm_sum_le {𝕜 : Type*} [RCLike 𝕜] {a k : ℕ} (ha : 1 ≤ a)
    (hk_eq : k = lacunarySeq (3 * a))
    (M : Fin k → ℕ) (g : Fin k → PreFunc)
    (hM0 : ∀ hk0 : 0 < k, M ⟨0, hk0⟩ = lacunarySeq (3 * a + 1))
    (hM_step : ∀ (s : ℕ) (hs : s + 1 < k),
      M ⟨s + 1, hs⟩ = sigma ⟨s + 1, fun r : Fin (s + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hs⟩⟩)
    (hg_root : ∀ i : Fin k, IsAvgRoot (M i) (g i))
    (P Q : Fin k → ℕ) (hPQ : ∀ i : Fin k, P i ≤ Q i)
    (hPQ_succ : ∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → Q i₁ < P i₂)
    (N_ris p_ris q_ris : ∀ i : Fin k, Fin (M i) → ℕ)
    (v : ∀ i : Fin k, Fin (M i) → GowersSpace 𝕜)
    (hv : ∀ i : Fin k, IsRIS (N_ris i) (p_ris i) (q_ris i) (v i))
    (hsupp_outer : ∀ (i : Fin k) (r : Fin (M i)) (n : ℕ),
      n ∉ Finset.Icc (P i) (Q i) → seqVal (v i r) n = 0)
    (hl1_outer : ∀ (i : Fin k) (r : Fin (M i)),
      (∑ s ∈ Finset.univ.filter (· < i),
        ∑ n ∈ Finset.Icc (P s) (Q s), ‖seqVal (exactPairVec (v s)) n‖) ^ (2 : ℕ) ≤
      schlumprechtWeight (N_ris i r))
    (hdisj_g : ∀ (s j : Fin k) (n : ℕ),
      n ∈ suppFunc (g s) → seqVal (exactPairVec (v j)) n = 0) :
    ‖∑ i : Fin k, exactPairVec (v i)‖ ≤ 90601 * ((k : ℝ) / schlumprechtWeight k) := by
  classical
  have hk_mem : k ∈ KSet := hk_eq ▸ lacunarySeq_mem_kSet a
  have hk_ge200 : 2 ^ 200 ≤ k := hk_eq ▸ two_pow_200_le_lacunarySeq (3 * a)
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk_ge200
  have hk1 : 1 ≤ k := hk0
  have hk_big : (1000 : ℝ) ≤ (k : ℝ) := by
    have hnat : 1000 ≤ k := le_trans (by norm_num) hk_ge200
    exact_mod_cast hnat
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let k₀ : ℕ := lacunarySeq (3 * (a - 1))
  let k₁ : ℕ := lacunarySeq (3 * (a + 1))
  have hk₀_mem : k₀ ∈ KSet := lacunarySeq_mem_kSet (a - 1)
  have hk₁_mem : k₁ ∈ KSet := lacunarySeq_mem_kSet (a + 1)
  have hk₀_lt_k : k₀ < k := by
    rw [hk_eq]
    exact lacunarySeq_strictMono (by omega)
  have hk_lt_k₁ : k < k₁ := by
    rw [hk_eq]
    exact lacunarySeq_strictMono (by omega)
  have hM_mem : ∀ i : Fin k, M i ∈ JSet := by
    intro ⟨s, hs⟩
    rcases s with _ | t
    · rw [hM0 hs]
      exact mem_jSet_of_mem_jInit (lacunarySeq_mem_jInit a)
    · rw [hM_step t hs]
      exact mem_jSet_of_mem_jStep (sigma_mem_jStep _)
  have hM_mono : StrictMono M := by
    intro ⟨u, hu⟩ ⟨w, hw⟩ (huw : u < w)
    have hstep_lt : ∀ (s : ℕ) (hs : s + 1 < k),
        M ⟨s, Nat.lt_of_succ_lt hs⟩ < M ⟨s + 1, hs⟩ := by
      intro s hs
      rw [hM_step s hs, ← (hg_root ⟨s, Nat.lt_of_succ_lt hs⟩).avgLen_eq]
      exact sigma_gt_max_avgLen ⟨s + 1, fun r : Fin (s + 1) ↦ g ⟨r.1, Nat.lt_trans r.2 hs⟩⟩
        ⟨s, Nat.lt_succ_self s⟩
    induction w, huw using Nat.le_induction with
    | base => exact hstep_lt u hw
    | succ m _ ih => exact lt_trans (ih (Nat.lt_of_succ_lt hw)) (hstep_lt m hw)
  have hk_lt_M0 : k < M ⟨0, hk0⟩ := by
    rw [hM0 hk0, hk_eq]
    exact lacunarySeq_strictMono (by omega)
  have hM0_le : ∀ i : Fin k, M ⟨0, hk0⟩ ≤ M i := fun i ↦
    hM_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hk_lt_M : ∀ i : Fin k, k < M i := fun i ↦ lt_of_lt_of_le hk_lt_M0 (hM0_le i)
  have hM1 : ∀ i : Fin k, 1 ≤ M i := fun i ↦ le_trans hk1 (hk_lt_M i).le
  let U : Fin k → GowersSpace 𝕜 := fun i ↦ exactPairVec (v i)
  have hU_norm : ∀ i : Fin k, ‖U i‖ ≤ 301 := fun i ↦ norm_exactPairVec_le (hM_mem i) (hv i)
  have hU_supp : ∀ (i : Fin k) (n : ℕ), n ∉ Finset.Icc (P i) (Q i) → seqVal (U i) n = 0 :=
    fun i n hn ↦ seqVal_exactPairVec_eq_zero_of_all fun r ↦ hsupp_outer i r n hn
  have hfM_le_M : ∀ i : Fin k, schlumprechtWeight (M i) ≤ (M i : ℝ) := by
    intro i
    have h1 := one_le_div_schlumprechtWeight (hM1 i)
    rwa [one_le_div (schlumprechtWeight_pos (hM1 i))] at h1
  have hfk_le_k : schlumprechtWeight k ≤ (k : ℝ) := by
    have h1 := one_le_div_schlumprechtWeight hk1
    rwa [one_le_div (schlumprechtWeight_pos hk1)] at h1
  have h6kM_le_pow4 : ∀ i : Fin k,
      6 * (k : ℝ) * schlumprechtWeight (M i) ≤ ((M i : ℝ) + 1) ^ (4 : ℕ) := by
    intro i
    have hkM_real : (k : ℝ) ≤ (M i : ℝ) := Nat.cast_le.mpr (hk_lt_M i).le
    have hM_big : (1000 : ℝ) ≤ (M i : ℝ) := hk_big.trans hkM_real
    have hfM := hfM_le_M i
    nlinarith [sq_nonneg (M i : ℝ)]
  have hfN0_sq_le : (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) ≤
      schlumprechtWeight k := by
    have hfN0_le : schlumprechtWeight (2 ^ (224 * (k₀ + 1))) ≤ ((224 * (k₀ + 1) + 1 : ℕ) : ℝ) :=
      schlumprechtWeight_le_of_lt_two_pow (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
    have hk₀_ge : (225 : ℝ) ≤ (k₀ : ℝ) := by
      have hnat : 225 ≤ k₀ := le_trans (by norm_num) (two_pow_200_le_lacunarySeq _)
      exact_mod_cast hnat
    have hlin_le_sq : ((224 * (k₀ + 1) + 1 : ℕ) : ℝ) ≤ ((k₀ : ℝ) + 1) ^ (2 : ℕ) := by
      push_cast
      nlinarith
    have hstep1 : (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) ≤
        (((k₀ : ℝ) + 1) ^ (2 : ℕ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (schlumprechtWeight_nonneg _) (hfN0_le.trans hlin_le_sq) 2
    have hpow4 : (((k₀ : ℝ) + 1) ^ (2 : ℕ)) ^ (2 : ℕ) = ((k₀ : ℝ) + 1) ^ (4 : ℕ) := by ring
    rw [hpow4] at hstep1
    exact (hstep1.trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num))).trans
      (pow_eight_lt_schlumprechtWeight_of_lt (Or.inl hk₀_mem) (Or.inl hk_mem) hk₀_lt_k).le
  have hfk_pos : 0 < schlumprechtWeight k := schlumprechtWeight_pos hk1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨Ψ, hΨ, hgt⟩ := exists_validFunc_pairFunc_gt (∑ i : Fin k, U i)
    (sub_lt_self ‖∑ i : Fin k, U i‖ hε)
  have hcard_univ : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
  have hΨ_bd := abstract_block_pairFunc_le P Q hPQ hPQ_succ U hU_supp (by norm_num) hU_norm k₀
    (fun S' i m hm hmk cs hval hblk ↦ by
      have hmM : m ≤ M i := hmk.trans (hk_lt_M i).le
      have hfm_small : schlumprechtWeight m < (1 / 16 : ℝ) * schlumprechtWeight (M i) := by
        have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt
          (Or.inl hk_mem) (Or.inr (hM_mem i)) (hk_lt_M i)
        have hfm_le : schlumprechtWeight m ≤ (k : ℝ) :=
          (schlumprechtWeight_mono hmk).trans hfk_le_k
        have h16k : 16 * (k : ℝ) < ((k : ℝ) + 1) ^ (8 : ℕ) := by
          have hsq : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ (8 : ℕ) :=
            pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
          nlinarith
        linarith
      rw [coordProj_exactPairVec]
      exact (pairFunc_avg_exactPairVec_le_of_small (hM_mem i) ((hv i).coordProj S') hm hmM
        hfm_small hval hblk).trans
        (div_le_div_of_nonneg_right (by norm_num) (schlumprechtWeight_nonneg m)))
    (specialFamily_avg_gt_le hk0 hk_big hM_mem hM_mono hk_lt_M h6kM_le_pow4
      hv hU_norm hU_supp hl1_outer)
    (fun k' hk' hk'_gt cs hspec ih S' I hI_gt ↦ by
      have hI1 : 1 ≤ I.card := le_trans Nat.one_le_two_pow hI_gt.le
      obtain ⟨d, hd⟩ := mem_kSet_iff.mp hk'
      have had : a ≤ d := by
        by_contra hlt_d
        have hle_k₀ : lacunarySeq (3 * d) ≤ k₀ := lacunarySeq_strictMono.monotone (by omega)
        rw [hd] at hle_k₀
        omega
      rcases eq_or_lt_of_le had with rfl | ha_lt_d
      · have hk_eq' : k = k' := hk_eq.trans hd
        cases hk_eq'
        exact specialFamily_special_eq_le hk0 hk_mem hk_big hM0 hM_step hM_mem hk_lt_M0 hM0_le
          hfM_le_M h6kM_le_pow4 hPQ_succ hv hU_supp hdisj_g cs hspec ih S' I hI1
      · have hk₁_le : k₁ ≤ k' := by
          rw [← hd]
          exact lacunarySeq_strictMono.monotone (by omega)
        have h304 := specialFamily_special_gt_le hk0 hk_mem hk_big hk₁_mem hk_lt_k₁ hk' hk₁_le
          hM_mem hk_lt_M h6kM_le_pow4 hv hU_norm hU_supp hl1_outer cs hspec S' I
        have hfI_pos : 0 < schlumprechtWeight I.card := schlumprechtWeight_pos hI1
        have hdiv1 : 1 ≤ (I.card : ℝ) / schlumprechtWeight I.card :=
          one_le_div_schlumprechtWeight hI1
        have hB_nn : 0 ≤ 301 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
            (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by positivity
        linarith)
    hΨ Set.univ Finset.univ (hcard_univ.symm ▸ hk1)
  simp only [coordProj_univ, hcard_univ] at hΨ_bd
  have hΨ_le : pairFunc Ψ (∑ i : Fin k, U i) ≤ 90601 * ((k : ℝ) / schlumprechtWeight k) := by
    calc pairFunc Ψ (∑ i : Fin k, U i)
        ≤ 300 * 301 * ((k : ℝ) / schlumprechtWeight k) +
            301 * schlumprechtWeight k * (k : ℝ) / (schlumprechtWeight k) ^ (2 : ℕ) :=
          hΨ_bd.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfN0_sq_le (by norm_num)) hk_real_pos.le)
            (pow_nonneg hfk_pos.le 2)))
      _ = 90601 * ((k : ℝ) / schlumprechtWeight k) := by
          field_simp [hfk_pos.ne']
          ring
  linarith

/-! ### Section 2: Rademacher Sign Averaging and Disjoint Sign Symmetry -/

private theorem norm_boolSign {𝕜 : Type*} [RCLike 𝕜] (b : Bool) :
    ‖(if b then (1 : 𝕜) else -1)‖ = 1 := by
  cases b
  · simp
  · simp

private theorem sum_bool_norm_ge {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (z : Fin m → 𝕜) (i : Fin m) :
    ((2 : ℝ) ^ m) * ‖z i‖ ≤
      ∑ ε : Fin m → Bool, ‖∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) * z j‖ := by
  classical
  let F : (Fin m → Bool) → ℝ := fun ε ↦
    ‖∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) * z j‖
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun ε ↦ Function.update ε i (!ε i)
  have hflip_idem : ∀ ε : Fin m → Bool, flip (flip ε) = ε := by
    intro ε
    ext j
    by_cases hji : j = i
    · subst hji
      simp [flip]
    · simp [flip, hji]
  have hsum_flip : ∑ ε : Fin m → Bool, F (flip ε) = ∑ ε : Fin m → Bool, F ε :=
    Finset.sum_bijective flip
      ⟨fun ε₁ ε₂ h ↦ by
        have h' := congrArg flip h
        rwa [hflip_idem, hflip_idem] at h',
       fun ε ↦ ⟨flip ε, hflip_idem ε⟩⟩
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hpair : ∀ ε : Fin m → Bool, 2 * ‖z i‖ ≤ F ε + F (flip ε) := by
    intro ε
    let s : 𝕜 := if ε i then 1 else -1
    let rest : 𝕜 := ∑ j ∈ Finset.univ.erase i, (if ε j then (1 : 𝕜) else -1) * z j
    have h1 : (∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) * z j) = s * z i + rest :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (if ε j then (1 : 𝕜) else -1) * z j)
        (Finset.mem_univ i)).symm
    have h2 : (∑ j : Fin m, (if (flip ε) j then (1 : 𝕜) else -1) * z j) = -s * z i + rest := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ (if (flip ε) j then (1 : 𝕜) else -1) * z j) (Finset.mem_univ i)]
      congr 1
      · have hfi : (flip ε) i = !ε i := Function.update_self i (!ε i) ε
        rw [hfi]
        dsimp only [s]
        cases ε i
        · simp
        · simp
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [flip, Function.update_of_ne hji]
    have hdiff : (s * z i + rest) - (-s * z i + rest) = algebraMap ℝ 𝕜 2 * (s * z i) := by
      rw [map_ofNat]
      ring
    have hnorm_diff : ‖(s * z i + rest) - (-s * z i + rest)‖ = 2 * ‖z i‖ := by
      rw [hdiff, norm_mul, norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos zero_lt_two,
        norm_boolSign (ε i), one_mul]
    have htri := norm_sub_le (s * z i + rest) (-s * z i + rest)
    dsimp only [F]
    rw [h1, h2]
    linarith
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    simp
  have hsum2 : ((2 : ℝ) ^ m) * (2 * ‖z i‖) ≤ 2 * ∑ ε : Fin m → Bool, F ε := by
    calc ((2 : ℝ) ^ m) * (2 * ‖z i‖)
        = ∑ _ε : Fin m → Bool, (2 * ‖z i‖) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ ε : Fin m → Bool, (F ε + F (flip ε)) := Finset.sum_le_sum fun ε _ ↦ hpair ε
      _ = (∑ ε : Fin m → Bool, F ε) + ∑ ε : Fin m → Bool, F (flip ε) := Finset.sum_add_distrib
      _ = 2 * ∑ ε : Fin m → Bool, F ε := by
          rw [hsum_flip]
          ring
  linarith

/-- Rademacher sign averaging for nonnegative functionals: for any `g : Fin m → PreFunc` and
`W : Fin m → GowersSpace 𝕜`, there exist signs `ε : Fin m → Bool` with
`∑ i, pairFunc (g i) (W i) ≤ ∑ i, pairFunc (g i) (∑ j, (if ε j then 1 else -1) • W j)`. -/
theorem exists_signs_sum_pairFunc_ge {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (g : Fin m → PreFunc) (W : Fin m → GowersSpace 𝕜) :
    ∃ ε : Fin m → Bool,
      ∑ i : Fin m, pairFunc (g i) (W i) ≤
        ∑ i : Fin m, pairFunc (g i) (∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) • W j) := by
  classical
  have havg : ((2 : ℝ) ^ m) * (∑ i : Fin m, pairFunc (g i) (W i)) ≤
      ∑ ε : Fin m → Bool,
        ∑ i : Fin m, pairFunc (g i) (∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) • W j) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pairFunc_def, Finset.mul_sum]
    have hrhs : (∑ x : Fin m → Bool,
        pairFunc (g i) (∑ j : Fin m, (if x j then (1 : 𝕜) else -1) • W j)) =
        ∑ n ∈ suppFunc (g i), evalFunc (g i) n *
          ∑ x : Fin m → Bool,
            ‖∑ j : Fin m, (if x j then (1 : 𝕜) else -1) * seqVal (W j) n‖ := by
      simp_rw [pairFunc_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [seqVal_finset_sum]
      congr 1
    rw [hrhs]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    calc ((2 : ℝ) ^ m) * (evalFunc (g i) n * ‖seqVal (W i) n‖)
        = evalFunc (g i) n * (((2 : ℝ) ^ m) * ‖seqVal (W i) n‖) := by ring
      _ ≤ evalFunc (g i) n *
            ∑ x : Fin m → Bool,
              ‖∑ j : Fin m, (if x j then (1 : 𝕜) else -1) * seqVal (W j) n‖ :=
          mul_le_mul_of_nonneg_left (sum_bool_norm_ge (fun j ↦ seqVal (W j) n) i)
            (evalFunc_nonneg (g i) n)
  by_contra hno
  push Not at hno
  have hne : (Finset.univ : Finset (Fin m → Bool)).Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun ε _ ↦ hno ε
  have hconst : (∑ _ε : Fin m → Bool, ∑ i : Fin m, pairFunc (g i) (W i)) =
      ((2 : ℝ) ^ m) * ∑ i : Fin m, pairFunc (g i) (W i) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  linarith

/-- Sign invariance of the norm of a sum of pairwise disjointly supported vectors in
`GowersSpace 𝕜`. -/
theorem norm_sum_signs_eq_of_disjoint {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {S : Fin m → Finset ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {U : Fin m → GowersSpace 𝕜}
    (hsupp : ∀ (i : Fin m) (n : ℕ), n ∉ S i → seqVal (U i) n = 0)
    (ε : Fin m → Bool) :
    ‖∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) • U j‖ = ‖∑ j : Fin m, U j‖ := by
  have hcoord : ∀ n : ℕ,
      ‖seqVal (∑ j : Fin m, (if ε j then (1 : 𝕜) else -1) • U j) n‖ =
      ‖seqVal (∑ j : Fin m, U j) n‖ := by
    intro n
    rw [seqVal_finset_sum, seqVal_finset_sum]
    by_cases hex : ∃ j₀ : Fin m, n ∈ S j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      have hnot_other : ∀ j : Fin m, j ≠ j₀ → n ∉ S j := fun j hne hnj ↦
        Finset.disjoint_left.mp (hdisj hne) hnj hj₀
      rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
      · rw [seqVal_smul, norm_mul, norm_boolSign (ε j₀), one_mul]
      · intro j _ hne
        exact hsupp j n (hnot_other j hne)
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
      · intro j _ hne
        rw [seqVal_smul, hsupp j n (hnot_other j hne), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    · push Not at hex
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j _
        exact hsupp j n (hex j)
      · intro j _
        rw [seqVal_smul, hsupp j n (hex j), mul_zero]
  exact le_antisymm
    (norm_le_of_coord_norm_le fun n ↦ (hcoord n).le)
    (norm_le_of_coord_norm_le fun n ↦ (hcoord n).ge)

/-! ### Section 3: Rademacher Off-Diagonal Subset Splitting -/

private theorem coordProj_finset_eq_sum_basis {𝕜 : Type*} [RCLike 𝕜] (E : Finset ℕ)
    (x : GowersSpace 𝕜) :
    coordProj (E : Set ℕ) x = ∑ j ∈ E, seqVal x j • gowersBasis 𝕜 j := by
  ext n
  classical
  rw [seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
  by_cases hnE : n ∈ (E : Set ℕ)
  · have hnE' : n ∈ E := Finset.mem_coe.mp hnE
    simp only [hnE, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hjn
      rw [seqVal_smul, gowersBasis_apply, seqVal_basisVec, Pi.single_eq_of_ne (Ne.symm hjn),
        mul_zero]
    · intro hnot
      exact absurd hnE' hnot
  · have hnE' : n ∉ E := fun h ↦ hnE (Finset.mem_coe.mpr h)
    simp only [hnE, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnj : n ≠ j := fun h ↦ hnE' (h ▸ hj)
    rw [seqVal_smul, gowersBasis_apply, seqVal_basisVec, Pi.single_eq_of_ne hnj, mul_zero]

/-- Off-diagonal subset splitting for zero-diagonal operators: if `S` has zero diagonal with
respect to `gowersBasis 𝕜` and `x` vanishes outside `I`, then some `E ∈ I.powerset` satisfies
`(1 / 4) * ‖coordProj I (S x)‖ ≤ ‖coordProj (I \ E) (S (coordProj E x))‖`. -/
theorem exists_subset_offDiag_norm_ge {𝕜 : Type*} [RCLike 𝕜]
    (S : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜)
    (hdiag : ∀ n : ℕ, seqVal (S (gowersBasis 𝕜 n)) n = 0)
    (I : Finset ℕ) {x : GowersSpace 𝕜} (hx : ∀ n : ℕ, n ∉ I → seqVal x n = 0) :
    ∃ E ∈ I.powerset,
      (1 / 4 : ℝ) * ‖coordProj (I : Set ℕ) (S x)‖ ≤
        ‖coordProj ((I \ E : Finset ℕ) : Set ℕ) (S (coordProj (E : Set ℕ) x))‖ := by
  classical
  have hx_eq : coordProj (I : Set ℕ) x = x := by
    ext n
    rw [seqVal_coordProj, seqRestrict_apply]
    split_ifs with hnI
    · rfl
    · exact (hx n (fun h ↦ hnI (Finset.mem_coe.mpr h))).symm
  have hx_sum : x = ∑ j ∈ I, seqVal x j • gowersBasis 𝕜 j := by
    conv_lhs => rw [← hx_eq]
    exact coordProj_finset_eq_sum_basis I x
  by_cases hcard : I.card ≤ 1
  · refine ⟨∅, Finset.empty_mem_powerset I, ?_⟩
    have hproj0 : coordProj (I : Set ℕ) (S x) = 0 := by
      ext n
      rw [seqVal_coordProj, seqRestrict_apply, seqVal_zero]
      split_ifs with hnI
      · have hnI' : n ∈ I := Finset.mem_coe.mp hnI
        rw [hx_sum, map_sum, seqVal_finset_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjn : j = n := Finset.card_le_one.mp hcard j hj n hnI'
        subst hjn
        rw [map_smul, seqVal_smul, hdiag j, mul_zero]
      · rfl
    rw [hproj0, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hcard2 : 2 ≤ I.card := by omega
    have hid : algebraMap ℝ 𝕜 ((2 : ℝ) ^ I.card) • coordProj (I : Set ℕ) (S x) =
        algebraMap ℝ 𝕜 4 • ∑ E ∈ I.powerset,
          coordProj ((I \ E : Finset ℕ) : Set ℕ) (S (coordProj (E : Set ℕ) x)) := by
      ext n
      rw [seqVal_smul, seqVal_smul, seqVal_finset_sum, seqVal_coordProj, seqRestrict_apply]
      by_cases hnI : n ∈ (I : Set ℕ)
      · have hnI' : n ∈ I := Finset.mem_coe.mp hnI
        simp only [hnI, ↓reduceIte]
        have hlhs : seqVal (S x) n =
            ∑ j ∈ I.erase n, seqVal x j * seqVal (S (gowersBasis 𝕜 j)) n := by
          conv_lhs => rw [hx_sum]
          rw [map_sum, seqVal_finset_sum, ← Finset.add_sum_erase I _ hnI']
          have hdiag_n : seqVal (S (seqVal x n • gowersBasis 𝕜 n)) n = 0 := by
            rw [map_smul, seqVal_smul, hdiag n, mul_zero]
          rw [hdiag_n, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, seqVal_smul]
        have hrhs : (∑ E ∈ I.powerset,
            seqVal (coordProj ((I \ E : Finset ℕ) : Set ℕ) (S (coordProj (E : Set ℕ) x))) n) =
            ∑ j ∈ I.erase n,
              ((2 : 𝕜) ^ (I.card - 2)) * (seqVal x j * seqVal (S (gowersBasis 𝕜 j)) n) := by
          have hterm_E : ∀ E ∈ I.powerset,
              seqVal (coordProj ((I \ E : Finset ℕ) : Set ℕ) (S (coordProj (E : Set ℕ) x))) n =
              ∑ j ∈ I.erase n,
                if j ∈ E ∧ n ∉ E then seqVal x j * seqVal (S (gowersBasis 𝕜 j)) n else 0 := by
            intro E hE
            have hE_sub : E ⊆ I := Finset.mem_powerset.mp hE
            rw [seqVal_coordProj, seqRestrict_apply]
            by_cases hnE : n ∈ E
            · have hnot_sdiff : n ∉ ((I \ E : Finset ℕ) : Set ℕ) := by
                simp [hnE]
              simp only [hnot_sdiff, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp [hnE]
            · have hmem_sdiff : n ∈ ((I \ E : Finset ℕ) : Set ℕ) :=
                Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hnI', hnE⟩)
              simp only [hmem_sdiff, ↓reduceIte, hnE, not_false_eq_true, and_true]
              rw [coordProj_finset_eq_sum_basis E x, map_sum, seqVal_finset_sum]
              have hE_sub_erase : E ⊆ I.erase n := fun j hjE ↦
                Finset.mem_erase.mpr ⟨fun hjn ↦ hnE (hjn ▸ hjE), hE_sub hjE⟩
              rw [← Finset.sum_filter]
              have hfilt_eq : (I.erase n).filter (· ∈ E) = E := by
                ext j
                simp only [Finset.mem_filter]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE_sub_erase h, h⟩⟩
              rw [hfilt_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, seqVal_smul]
          rw [Finset.sum_congr rfl hterm_E, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hj_ne_n : j ≠ n := (Finset.mem_erase.mp hj).1
          have hjI : j ∈ I := (Finset.mem_erase.mp hj).2
          have hcard_bij : (I.powerset.filter (fun E ↦ j ∈ E ∧ n ∉ E)).card =
              (((I.erase n).erase j).powerset).card := by
            symm
            refine Finset.card_bij (fun B _ ↦ insert j B) ?_ ?_ ?_
            · intro B hB
              have hB_sub : B ⊆ (I.erase n).erase j := Finset.mem_powerset.mp hB
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun u hu ↦ ?_,
                Finset.mem_insert_self j B, ?_⟩
              · rcases Finset.mem_insert.mp hu with rfl | huB
                · exact hjI
                · exact Finset.erase_subset n I (Finset.erase_subset j (I.erase n) (hB_sub huB))
              · intro hn_ins
                rcases Finset.mem_insert.mp hn_ins with hnj | hnB
                · exact hj_ne_n hnj.symm
                · exact (Finset.mem_erase.mp (Finset.erase_subset j (I.erase n) (hB_sub hnB))).1 rfl
            · intro B₁ hB₁ B₂ hB₂ heq
              have hj₁ : j ∉ B₁ := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₁ h)).1 rfl
              have hj₂ : j ∉ B₂ := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₂ h)).1 rfl
              have her := congrArg (fun s : Finset ℕ ↦ s.erase j) heq
              simpa [Finset.erase_insert hj₁, Finset.erase_insert hj₂] using her
            · intro E hE
              obtain ⟨hE_pow, hjE, hnE⟩ := Finset.mem_filter.mp hE
              have hE_sub : E ⊆ I := Finset.mem_powerset.mp hE_pow
              refine ⟨E.erase j, Finset.mem_powerset.mpr fun u hu ↦ ?_, Finset.insert_erase hjE⟩
              obtain ⟨huj, huE⟩ := Finset.mem_erase.mp hu
              exact Finset.mem_erase.mpr
                ⟨huj, Finset.mem_erase.mpr ⟨fun hun ↦ hnE (hun ▸ huE), hE_sub huE⟩⟩
          rw [hcard_bij, Finset.card_powerset, Finset.card_erase_of_mem hj,
            Finset.card_erase_of_mem hnI']
          have hsub2 : I.card - 1 - 1 = I.card - 2 := by omega
          rw [hsub2, Nat.cast_pow, Nat.cast_ofNat]
        rw [hlhs, hrhs, ← Finset.mul_sum, ← mul_assoc]
        congr 1
        have hpow_split : I.card = 2 + (I.card - 2) := by omega
        rw [map_pow, map_ofNat, map_ofNat]
        conv_lhs => rw [hpow_split, pow_add]
        ring
      · simp only [hnI, ↓reduceIte, mul_zero]
        symm
        rw [mul_eq_zero]
        refine Or.inr (Finset.sum_eq_zero fun E _ ↦ ?_)
        rw [seqVal_coordProj, seqRestrict_apply]
        have hnot : n ∉ ((I \ E : Finset ℕ) : Set ℕ) := fun h ↦
          hnI (Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp h)).1)
        simp only [hnot, ↓reduceIte]
    have hnorm_id := congrArg norm hid
    rw [norm_smul, norm_smul, norm_algebraMap', norm_algebraMap', Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)] at hnorm_id
    have hsum_ge : ((2 : ℝ) ^ I.card) * ‖coordProj (I : Set ℕ) (S x)‖ ≤
        4 * ∑ E ∈ I.powerset,
          ‖coordProj ((I \ E : Finset ℕ) : Set ℕ) (S (coordProj (E : Set ℕ) x))‖ :=
      hnorm_id.le.trans (mul_le_mul_of_nonneg_left (norm_sum_le I.powerset _) (by norm_num))
    by_contra hno
    push Not at hno
    have hne : I.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset I⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hno
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
    linarith

end SpecialSeqAPI

end PaperLib.GowersTight
