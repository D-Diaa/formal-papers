module

public import PaperLib.Analysis.Normed.GowersSpace.Estimates

/-!
# Rapidly Increasing Sequences and Exact-Pair Vectors in Gowers' Space

This module specializes the abstract block-induction engine of `Estimates` to rapidly increasing
sequences (RIS) of `(N r, 2)`-$\ell_1$ block averages and establishes the norm and weight-mismatch
estimates for exact-pair vectors `(f(M) / M) • ∑ r : Fin M, v r` (Gowers 1994, Lemmas 5–6):

1. **Rapidly increasing sequences** (`IsRIS`, `IsRIS.coordProj`, `ris_pairFunc_le`): stability under
   `coordProj S` and the Application 1 upper bound `pairFunc Ψ (∑ r ∈ I, coordProj S (v r)) ≤
   300 * (n / f(n)) + f(M) * n / (f(n))^2` for every `M ∈ JSet`.
2. **Exact-pair vectors and mismatch decay** (`exactPairVec`, `norm_exactPairVec_le`,
   `pairFunc_avg_exactPairVec_le_of_small`, `pairFunc_avg_exactPairVec_le_of_gt`,
   `pairFunc_special_exactPairVec_le_of_lt`, `pairFunc_special_exactPairVec_le_of_le_N`):
   uniform norm bound `‖exactPairVec v‖ ≤ 301` and off-weight decay under `.avg m` (`m ≠ M`) and
   `.special k'` (`k' ∈ KSet`).

## Main definitions

- `PaperLib.GowersTight.IsRIS`: rapidly increasing sequence of `(N r, 2)`-block averages.
- `PaperLib.GowersTight.exactPairVec`: exact-pair vector `(f(M) / M) • ∑ r : Fin M, v r`.

## Main results

- `PaperLib.GowersTight.IsRIS.coordProj`, `PaperLib.GowersTight.ris_pairFunc_le`: coordinate
  projection stability and Application 1 pairing upper bound for rapidly increasing sequences.
- `PaperLib.GowersTight.norm_exactPairVec_le`: uniform norm bound `‖exactPairVec v‖ ≤ 301`.
- `PaperLib.GowersTight.pairFunc_avg_exactPairVec_le_of_small`,
  `PaperLib.GowersTight.pairFunc_avg_exactPairVec_le_of_gt`,
  `PaperLib.GowersTight.pairFunc_avg_exactPairVec_le_of_le_N`,
  `PaperLib.GowersTight.pairFunc_special_exactPairVec_le_of_lt`,
  `PaperLib.GowersTight.pairFunc_special_exactPairVec_le_of_le_N`: off-weight mismatch decay under
  average and special functionals.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators

namespace PaperLib.GowersTight

section ExactPairAPI

/-! ### Section 1: Rapidly Increasing Sequences and Cutoff Splitting -/

/-- Rapidly increasing sequence (RIS) of `(N r, 2)`-block averages of length `M` on strictly
successive intervals `Finset.Icc (p r) (q r)`. -/
def IsRIS {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (N : Fin M → ℕ) (p q : Fin M → ℕ)
    (v : Fin M → GowersSpace 𝕜) : Prop :=
  (∀ r : Fin M, M ≤ N r ∧ IsL1Avg (N r) (v r)) ∧
  (∀ r : Fin M, p r ≤ q r) ∧
  (∀ ⦃r₁ r₂ : Fin M⦄, r₁ < r₂ → q r₁ < p r₂ ∧ N r₁ < N r₂) ∧
  (∀ (r : Fin M) (n : ℕ), n ∉ Finset.Icc (p r) (q r) → seqVal (v r) n = 0) ∧
  (∀ r : Fin M,
    (∑ s ∈ Finset.univ.filter (· < r),
      ∑ n ∈ Finset.Icc (p s) (q s), ‖seqVal (v s) n‖) ^ (2 : ℕ) ≤
    schlumprechtWeight (N r))

/-- Constructor for `IsRIS` from its five structural hypotheses. -/
theorem IsRIS.of_parts {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} {N p q : Fin M → ℕ}
    {v : Fin M → GowersSpace 𝕜}
    (havg : ∀ r : Fin M, M ≤ N r ∧ IsL1Avg (N r) (v r))
    (hpq : ∀ r : Fin M, p r ≤ q r)
    (hsucc : ∀ ⦃r₁ r₂ : Fin M⦄, r₁ < r₂ → q r₁ < p r₂ ∧ N r₁ < N r₂)
    (hsupp : ∀ (r : Fin M) (n : ℕ), n ∉ Finset.Icc (p r) (q r) → seqVal (v r) n = 0)
    (hl1 : ∀ r : Fin M,
      (∑ s ∈ Finset.univ.filter (· < r),
        ∑ n ∈ Finset.Icc (p s) (q s), ‖seqVal (v s) n‖) ^ (2 : ℕ) ≤
      schlumprechtWeight (N r)) :
    IsRIS N p q v :=
  ⟨havg, hpq, hsucc, hsupp, hl1⟩

/-- Producer for `IsRIS`: a single unit basis vector `basisVec 𝕜 n` forms a `1`-term RIS. -/
theorem isRIS_single (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsRIS (fun _ : Fin 1 ↦ 1) (fun _ ↦ n) (fun _ ↦ n) (fun _ ↦ basisVec 𝕜 n) := by
  refine ⟨fun _ ↦ ⟨le_rfl, isL1Avg_basisVec 𝕜 n⟩, fun _ ↦ le_rfl, fun r₁ r₂ hlt ↦ ?_,
    fun _ m hm ↦ ?_, fun r ↦ ?_⟩
  · omega
  · have hmn : m ≠ n := fun h ↦ hm (Finset.mem_Icc.mpr ⟨h.ge, h.le⟩)
    rw [seqVal_basisVec, Pi.single_eq_of_ne hmn]
  · have hem : (Finset.univ.filter (· < r) : Finset (Fin 1)) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hem, Finset.sum_empty, zero_pow (by norm_num)]
    exact schlumprechtWeight_nonneg 1

/-- Coordinate projections `coordProj S` preserve `IsRIS`. -/
theorem IsRIS.coordProj {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ) {M : ℕ} {N p q : Fin M → ℕ}
    {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v) :
    IsRIS N p q (fun r ↦ PaperLib.GowersTight.coordProj S (v r)) := by
  obtain ⟨havg, hpq, hsucc, hsupp, hl1⟩ := hv
  refine ⟨fun r ↦ ⟨(havg r).1, (havg r).2.coordProj S⟩, hpq, hsucc, fun r n hn ↦ ?_, fun r ↦ ?_⟩
  · classical
    rw [seqVal_coordProj, seqRestrict_apply]
    split_ifs
    · exact hsupp r n hn
    · rfl
  · refine (pow_le_pow_left₀ (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun n _ ↦
      norm_nonneg _) (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun n _ ↦ ?_) 2).trans (hl1 r)
    classical
    rw [seqVal_coordProj, seqRestrict_apply]
    split_ifs
    · exact le_rfl
    · simp

/-- Multiplying each block of an RIS by a unit-norm scalar preserves `IsRIS`. -/
theorem IsRIS.smul_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} {N p q : Fin M → ℕ}
    {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v) {c : Fin M → 𝕜}
    (hc : ∀ r : Fin M, ‖c r‖ = 1) :
    IsRIS N p q (fun r ↦ c r • v r) := by
  obtain ⟨havg, hpq, hsucc, hsupp, hl1⟩ := hv
  refine ⟨fun r ↦ ⟨(havg r).1, (havg r).2.smul_of_norm_le_one (hc r).le⟩, hpq, hsucc,
    fun r n hn ↦ ?_, fun r ↦ ?_⟩
  · rw [seqVal_smul, hsupp r n hn, mul_zero]
  · refine (le_of_eq ?_).trans (hl1 r)
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [seqVal_smul, norm_mul, hc s, one_mul]

private theorem ris_cutoff_split_le {𝕜 : Type*} [RCLike 𝕜] {M L : ℕ} {N p q : Fin M → ℕ}
    {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v)
    {φ : PreFunc} (hφ : IsValidFunc φ) {W : ℝ} (hW : 1 ≤ W)
    (hl1_div : ∀ (S_lt : Finset ℕ) (x : GowersSpace 𝕜),
      (∀ n, n ∉ S_lt → seqVal x n = 0) →
      pairFunc φ x ≤ (∑ n ∈ S_lt, ‖seqVal x n‖) / W)
    (hsqrt_le_W : ∀ r : Fin M, N r < L → Real.sqrt (schlumprechtWeight (N r)) ≤ W)
    (h_ge_L : ∀ r : Fin M, L ≤ N r → pairFunc φ (v r) ≤ 6 / W)
    (I : Finset (Fin M)) :
    pairFunc φ (∑ r ∈ I, v r) ≤ 2 + 6 * (I.card : ℝ) / W := by
  classical
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  let Low : Finset (Fin M) := I.filter fun r ↦ N r < L
  let High : Finset (Fin M) := I.filter fun r ↦ L ≤ N r
  have hpart : (∑ r ∈ I, v r) = (∑ r ∈ Low, v r) + (∑ r ∈ High, v r) := by
    have hnot : High = I.filter fun r ↦ ¬ N r < L := by
      ext r
      simp [High]
    rw [hnot]
    exact (Finset.sum_filter_add_sum_filter_not I (fun r ↦ N r < L) v).symm
  have hHigh_le : pairFunc φ (∑ r ∈ High, v r) ≤ 6 * (I.card : ℝ) / W := by
    calc pairFunc φ (∑ r ∈ High, v r)
        ≤ ∑ r ∈ High, pairFunc φ (v r) := pairFunc_finset_sum_le High φ v
      _ ≤ ∑ _r ∈ High, (6 / W) :=
          Finset.sum_le_sum fun r hr ↦ h_ge_L r (Finset.mem_filter.mp hr).2
      _ = (High.card : ℝ) * (6 / W) := by simp
      _ ≤ (I.card : ℝ) * (6 / W) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ I))) (by positivity)
      _ = 6 * (I.card : ℝ) / W := by ring
  have hLow_le : pairFunc φ (∑ r ∈ Low, v r) ≤ 2 := by
    by_cases hne : Low.Nonempty
    · let r_max : Fin M := Low.max' hne
      have hr_mem : r_max ∈ Low := Low.max'_mem hne
      let Low_lt : Finset (Fin M) := Low.erase r_max
      have heq_low : (∑ r ∈ Low, v r) = v r_max + ∑ s ∈ Low_lt, v s :=
        (Finset.add_sum_erase Low v hr_mem).symm
      have hmax_le : pairFunc φ (v r_max) ≤ 1 :=
        (pairFunc_le_norm hφ (v r_max)).trans (hv.1 r_max).2.norm_le_one
      let S_lt : Finset ℕ := Low_lt.biUnion fun s ↦ Finset.Icc (p s) (q s)
      have hsupp_lt : ∀ n, n ∉ S_lt → seqVal (∑ s ∈ Low_lt, v s) n = 0 := by
        intro n hn
        rw [seqVal_finset_sum]
        refine Finset.sum_eq_zero fun s hs ↦ hv.2.2.2.1 s n fun hns ↦
          hn (Finset.mem_biUnion.mpr ⟨s, hs, hns⟩)
      have hl1_sum_le : ∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, v s) n‖ ≤
          Real.sqrt (schlumprechtWeight (N r_max)) := by
        have hsub_lt : Low_lt ⊆ Finset.univ.filter (· < r_max) := by
          intro s hs
          obtain ⟨hs_ne, hs_low⟩ := Finset.mem_erase.mp hs
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, lt_of_le_of_ne (Low.le_max' s hs_low) hs_ne⟩
        have hsum_norm : ∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, v s) n‖ ≤
            ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (p s) (q s), ‖seqVal (v s) n‖ := by
          calc ∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, v s) n‖
              ≤ ∑ n ∈ S_lt, ∑ s ∈ Low_lt, ‖seqVal (v s) n‖ := by
                refine Finset.sum_le_sum fun n _ ↦ ?_
                rw [seqVal_finset_sum]
                exact norm_sum_le Low_lt _
            _ = ∑ s ∈ Low_lt, ∑ n ∈ S_lt, ‖seqVal (v s) n‖ := Finset.sum_comm
            _ = ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (p s) (q s), ‖seqVal (v s) n‖ := by
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                symm
                refine Finset.sum_subset
                  (fun n hn ↦ Finset.mem_biUnion.mpr ⟨s, hs, hn⟩) fun n _ hnot ↦ ?_
                rw [hv.2.2.2.1 s n hnot, norm_zero]
        have hle_filt : ∑ s ∈ Low_lt, ∑ n ∈ Finset.Icc (p s) (q s), ‖seqVal (v s) n‖ ≤
            ∑ s ∈ Finset.univ.filter (· < r_max),
              ∑ n ∈ Finset.Icc (p s) (q s), ‖seqVal (v s) n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_lt
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hsq := hv.2.2.2.2 r_max
        have hsqrt_sq := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          at hsqrt_sq
        exact (hsum_norm.trans hle_filt).trans hsqrt_sq
      have hlt_le : pairFunc φ (∑ s ∈ Low_lt, v s) ≤ 1 := by
        calc pairFunc φ (∑ s ∈ Low_lt, v s)
            ≤ (∑ n ∈ S_lt, ‖seqVal (∑ s ∈ Low_lt, v s) n‖) / W :=
              hl1_div S_lt _ hsupp_lt
          _ ≤ Real.sqrt (schlumprechtWeight (N r_max)) / W :=
              div_le_div_of_nonneg_right hl1_sum_le hW_pos.le
          _ ≤ 1 := (div_le_one hW_pos).mpr (hsqrt_le_W r_max (Finset.mem_filter.mp hr_mem).2)
      rw [heq_low]
      exact (pairFunc_add_le φ _ _).trans (by linarith)
    · have hem : Low = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hem, Finset.sum_empty, pairFunc_def]
      simp
  rw [hpart]
  exact (pairFunc_add_le φ _ _).trans (by linarith)

private theorem pairFunc_avg_le_six_div_of_isL1Avg {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ}
    {u : GowersSpace 𝕜} (hu : IsL1Avg N u) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {cs : Fin m → PreFunc} (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.avg m cs) u ≤ 6 / schlumprechtWeight m := by
  rw [pairFunc_avg hm1]
  calc (1 / schlumprechtWeight m) * ∑ s : Fin m, pairFunc (cs s) u
      ≤ (1 / schlumprechtWeight m) * 6 :=
        mul_le_mul_of_nonneg_left (sum_pairFunc_le_six_of_isL1Avg hu hmN hval hblk)
          (one_div_nonneg.mpr (schlumprechtWeight_nonneg m))
    _ = 6 / schlumprechtWeight m := by ring

private theorem pairFunc_special_le_six_div_of_isL1Avg {𝕜 : Type*} [RCLike 𝕜] {N k' : ℕ}
    (hk' : k' ∈ KSet) {u : GowersSpace 𝕜} (hu : IsL1Avg N u) (hkN : k' ≤ N)
    {cs : Fin k' → PreFunc} (hval : ∀ i : Fin k', IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.special k' cs) u ≤ 6 / Real.sqrt (schlumprechtWeight k') := by
  rw [pairFunc_special hk']
  calc (1 / Real.sqrt (schlumprechtWeight k')) * ∑ s : Fin k', pairFunc (cs s) u
      ≤ (1 / Real.sqrt (schlumprechtWeight k')) * 6 :=
        mul_le_mul_of_nonneg_left (sum_pairFunc_le_six_of_isL1Avg hu hkN hval hblk)
          (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 6 / Real.sqrt (schlumprechtWeight k') := by ring

private theorem ris_avg_cutoff_le {𝕜 : Type*} [RCLike 𝕜] {M m : ℕ} {N p q : Fin M → ℕ}
    {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v) (hm2 : 2 ≤ m)
    {cs : Fin m → PreFunc} (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs)
    (I : Finset (Fin M)) :
    pairFunc (.avg m cs) (∑ r ∈ I, v r) ≤ 2 + 6 * (I.card : ℝ) / schlumprechtWeight m := by
  exact ris_cutoff_split_le hv (IsValidFunc.avg m cs hm2 hval hblk)
    (one_le_schlumprechtWeight (by omega))
    (fun S_lt x hx ↦ by
      rw [pairFunc_def]
      exact evalFunc_avg_le_norm_l1_div hval hblk (fun _ ↦ norm_nonneg _) S_lt
        fun n hn ↦ by rw [hx n hn, norm_zero])
    (fun r hr ↦ by
      have hf_ge1 : 1 ≤ schlumprechtWeight (N r) := one_le_schlumprechtWeight (hv.1 r).2.one_le
      have hsq : Real.sqrt (schlumprechtWeight (N r)) ≤ schlumprechtWeight (N r) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      exact hsq.trans (schlumprechtWeight_mono hr.le))
    (fun r hr ↦ pairFunc_avg_le_six_div_of_isL1Avg (hv.1 r).2 (by omega) hr hval hblk)
    I

private theorem jSet_index_of_mem {M : ℕ} (hM : M ∈ JSet) :
    ∃ (b : ℕ), 1 ≤ b ∧ M = lacunarySeq b ∧
      lacunarySeq (3 * (b / 3)) < M ∧ M < lacunarySeq (3 * (b / 3 + 1)) := by
  rw [mem_jSet_iff, mem_jInit_iff, mem_jStep_iff] at hM
  rcases hM with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨3 * c + 1, by omega, rfl, ?_, ?_⟩
    · have hd : 3 * ((3 * c + 1) / 3) = 3 * c := by omega
      rw [hd]
      exact lacunarySeq_strictMono (by omega)
    · have hd : 3 * ((3 * c + 1) / 3 + 1) = 3 * (c + 1) := by omega
      rw [hd]
      exact lacunarySeq_strictMono (by omega)
  · refine ⟨3 * c + 2, by omega, rfl, ?_, ?_⟩
    · have hd : 3 * ((3 * c + 2) / 3) = 3 * c := by omega
      rw [hd]
      exact lacunarySeq_strictMono (by omega)
    · have hd : 3 * ((3 * c + 2) / 3 + 1) = 3 * (c + 1) := by omega
      rw [hd]
      exact lacunarySeq_strictMono (by omega)

/-! ### Section 2: Application 1, Exact-Pair Vectors, and Mismatch Bounds -/

/-- Exact-pair RIS bound (Application 1): for `M ∈ JSet`, every valid `Ψ` satisfies
`pairFunc Ψ (∑ r ∈ I, coordProj S (v r)) ≤ 300 * (n / f(n)) + f(M) * n / (f(n))^2`. -/
theorem ris_pairFunc_le {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (hM : M ∈ JSet)
    {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v)
    {Ψ : PreFunc} (hΨ : IsValidFunc Ψ) (S : Set ℕ) (I : Finset (Fin M)) (hI : 1 ≤ I.card) :
    pairFunc Ψ (∑ r ∈ I, coordProj S (v r)) ≤
      300 * ((I.card : ℝ) / schlumprechtWeight I.card) +
        schlumprechtWeight M * (I.card : ℝ) / (schlumprechtWeight I.card) ^ (2 : ℕ) := by
  obtain ⟨b, _, _, hk₀_lt, hM_lt_k₁⟩ := jSet_index_of_mem hM
  let k₀ : ℕ := lacunarySeq (3 * (b / 3))
  let k₁ : ℕ := lacunarySeq (3 * (b / 3 + 1))
  have hk₀_mem : k₀ ∈ KSet := lacunarySeq_mem_kSet (b / 3)
  have hk₁_mem : k₁ ∈ KSet := lacunarySeq_mem_kSet (b / 3 + 1)
  have hmain := abstract_block_pairFunc_le p q hv.2.1 (fun _ _ hlt ↦ (hv.2.2.1 hlt).1)
    v hv.2.2.2.1 le_rfl (fun r ↦ (hv.1 r).2.norm_le_one) k₀
    (fun S' r m hm hmM cs hval hblk ↦ by
      rw [mul_one]
      exact pairFunc_avg_le_six_div_of_isL1Avg ((hv.1 r).2.coordProj S')
        (by omega) (hmM.trans (hv.1 r).1) hval hblk)
    (fun S' J hJ_gt m hm_gt cs hval hblk ↦ by
      have hJ1 : 1 ≤ J.card := le_trans Nat.one_le_two_pow hJ_gt.le
      have hcut := ris_avg_cutoff_le (hv.coordProj S') (by omega) hval hblk J
      have hfJ_lt_m : schlumprechtWeight J.card < schlumprechtWeight m :=
        schlumprechtWeight_strictMono hm_gt
      have hfJ_pos : 0 < schlumprechtWeight J.card := schlumprechtWeight_pos hJ1
      have hdiv1 : 1 ≤ (J.card : ℝ) / schlumprechtWeight J.card :=
        one_le_div_schlumprechtWeight hJ1
      have hdiv_le : (J.card : ℝ) / schlumprechtWeight m ≤
          (J.card : ℝ) / schlumprechtWeight J.card :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfJ_pos hfJ_lt_m.le
      have h6 : 6 * (J.card : ℝ) / schlumprechtWeight m =
          6 * ((J.card : ℝ) / schlumprechtWeight m) := mul_div_assoc 6 _ _
      rw [h6] at hcut
      linarith)
    (fun k' hk' hk'_gt cs hspec _ S' J hJ_gt ↦ by
      obtain ⟨d, hd⟩ := mem_kSet_iff.mp hk'
      have hk₁_le : k₁ ≤ k' := by
        rw [← hd]
        have hd_ge : b / 3 + 1 ≤ d := by
          by_contra hlt_d
          have hle_k₀ : lacunarySeq (3 * d) ≤ k₀ :=
            lacunarySeq_strictMono.monotone (by omega)
          rw [hd] at hle_k₀
          omega
        exact lacunarySeq_strictMono.monotone (by omega)
      have hval_cs : ∀ i : Fin k', IsValidFunc (cs i) := by
        cases hspec with
        | special _ _ _ hv_c _ _ _ => exact hv_c
      have hblk : PairwiseBlockLt cs := by
        cases hspec with
        | special _ _ _ _ _ _ hb_c => exact hb_c
      have hsqrt_gt10 : 10 < Real.sqrt (schlumprechtWeight k') :=
        ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk'
      have hcut := ris_cutoff_split_le (hv.coordProj S') hspec (by linarith)
        (fun S_lt x hx ↦ by
          rw [pairFunc_def]
          exact evalFunc_special_le_norm_l1_div hval_cs hblk (fun _ ↦ norm_nonneg _) S_lt
            fun n hn ↦ by rw [hx n hn, norm_zero])
        (fun r hr ↦ Real.sqrt_le_sqrt (schlumprechtWeight_mono hr.le))
        (fun r hr ↦ pairFunc_special_le_six_div_of_isL1Avg hk' ((hv.1 r).2.coordProj S')
          hr hval_cs hblk)
        J
      have hJ1 : 1 ≤ J.card := le_trans Nat.one_le_two_pow hJ_gt.le
      have hfJ_pos : 0 < schlumprechtWeight J.card := schlumprechtWeight_pos hJ1
      have hJ_le_M : J.card ≤ M :=
        (Finset.card_le_card (Finset.subset_univ J)).trans_eq (Finset.card_fin M)
      have hM_lt_sqrt : (M : ℝ) < Real.sqrt (schlumprechtWeight k') := by
        have hpow8 := pow_eight_lt_schlumprechtWeight_of_lt (Or.inr hM) (Or.inl hk₁_mem) hM_lt_k₁
        have hfk₁_le : schlumprechtWeight k₁ ≤ schlumprechtWeight k' :=
          schlumprechtWeight_mono hk₁_le
        rw [Real.lt_sqrt (Nat.cast_nonneg M)]
        have hsq_le8 : (M : ℝ) ^ (2 : ℕ) ≤ ((M : ℝ) + 1) ^ (8 : ℕ) := by
          have h1 : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
          have h2 : ((M : ℝ) + 1) ^ (2 : ℕ) ≤ ((M : ℝ) + 1) ^ (8 : ℕ) :=
            pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg M)) (by norm_num)
          exact (pow_le_pow_left₀ (Nat.cast_nonneg M) h1 2).trans h2
        linarith
      have hfJ_le_sqrt : schlumprechtWeight J.card ≤ Real.sqrt (schlumprechtWeight k') := by
        have hfJ_le_J : schlumprechtWeight J.card ≤ (J.card : ℝ) := by
          have h1 := one_le_div_schlumprechtWeight hJ1
          rwa [one_le_div hfJ_pos] at h1
        exact hfJ_le_J.trans ((Nat.cast_le.mpr hJ_le_M).trans hM_lt_sqrt.le)
      have hdiv1 : 1 ≤ (J.card : ℝ) / schlumprechtWeight J.card :=
        one_le_div_schlumprechtWeight hJ1
      have hdiv_le : (J.card : ℝ) / Real.sqrt (schlumprechtWeight k') ≤
          (J.card : ℝ) / schlumprechtWeight J.card :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hfJ_pos hfJ_le_sqrt
      have h6 : 6 * (J.card : ℝ) / Real.sqrt (schlumprechtWeight k') =
          6 * ((J.card : ℝ) / Real.sqrt (schlumprechtWeight k')) := mul_div_assoc 6 _ _
      rw [h6] at hcut
      have hB_nn : 0 ≤ 1 * (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) *
          (J.card : ℝ) / (schlumprechtWeight J.card) ^ (2 : ℕ) := by positivity
      linarith)
    hΨ S I hI
  refine hmain.trans ?_
  rw [mul_one, one_mul]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (pow_nonneg (schlumprechtWeight_nonneg _) 2))
  have hfN0_le : schlumprechtWeight (2 ^ (224 * (k₀ + 1))) ≤ ((224 * (k₀ + 1) + 1 : ℕ) : ℝ) :=
    schlumprechtWeight_le_of_lt_two_pow (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hk₀_ge : (225 : ℝ) ≤ (k₀ : ℝ) := by
    have hnat : 225 ≤ k₀ := le_trans (by norm_num) (two_pow_200_le_lacunarySeq _)
    exact_mod_cast hnat
  have hlin_le_sq : ((224 * (k₀ + 1) + 1 : ℕ) : ℝ) ≤ ((k₀ : ℝ) + 1) ^ (2 : ℕ) := by
    push_cast
    nlinarith
  have hsq_le_pow8 : (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) ≤
      ((k₀ : ℝ) + 1) ^ (8 : ℕ) := by
    have hstep1 : (schlumprechtWeight (2 ^ (224 * (k₀ + 1)))) ^ (2 : ℕ) ≤
        (((k₀ : ℝ) + 1) ^ (2 : ℕ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (schlumprechtWeight_nonneg _) (hfN0_le.trans hlin_le_sq) 2
    have hpow4 : (((k₀ : ℝ) + 1) ^ (2 : ℕ)) ^ (2 : ℕ) = ((k₀ : ℝ) + 1) ^ (4 : ℕ) := by ring
    rw [hpow4] at hstep1
    exact hstep1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  exact hsq_le_pow8.trans
    (pow_eight_lt_schlumprechtWeight_of_lt (Or.inl hk₀_mem) (Or.inr hM) hk₀_lt).le

/-- Exact-pair normalized block sum `(f(M) / M) • ∑ r : Fin M, v r`. -/
def exactPairVec {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (v : Fin M → GowersSpace 𝕜) : GowersSpace 𝕜 :=
  algebraMap ℝ 𝕜 (schlumprechtWeight M / (M : ℝ)) • ∑ r : Fin M, v r

/-- Definitional formula for `exactPairVec`. -/
theorem exactPairVec_def {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (v : Fin M → GowersSpace 𝕜) :
    exactPairVec v = algebraMap ℝ 𝕜 (schlumprechtWeight M / (M : ℝ)) • ∑ r : Fin M, v r := by
  rfl

/-- Coordinate projections commute with `exactPairVec`. -/
theorem coordProj_exactPairVec {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ) {M : ℕ}
    (v : Fin M → GowersSpace 𝕜) :
    coordProj S (exactPairVec v) = exactPairVec (fun r ↦ coordProj S (v r)) := by
  rw [exactPairVec, exactPairVec, map_smul, map_sum]

/-- Every exact-pair vector of length `M ∈ JSet` generated by an RIS has norm at most `301`. -/
theorem norm_exactPairVec_le {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} (hM : M ∈ JSet)
    {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v) :
    ‖exactPairVec v‖ ≤ 301 := by
  obtain ⟨b, _, hMb, _, _⟩ := jSet_index_of_mem hM
  have hM1 : 1 ≤ M := le_trans Nat.one_le_two_pow (hMb ▸ two_pow_200_le_lacunarySeq b)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨Ψ, hΨ, hgt⟩ := exists_validFunc_pairFunc_gt (exactPairVec v)
    (sub_lt_self ‖exactPairVec v‖ hε)
  have hpair_eq : pairFunc Ψ (exactPairVec v) =
      (schlumprechtWeight M / (M : ℝ)) *
        pairFunc Ψ (∑ r ∈ (Finset.univ : Finset (Fin M)), coordProj Set.univ (v r)) := by
    simp only [coordProj_univ]
    rw [exactPairVec, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
      abs_of_pos (div_pos hfM_pos hM_pos)]
  have hcard_univ : (Finset.univ : Finset (Fin M)).card = M := Finset.card_fin M
  have hris := ris_pairFunc_le hM hv hΨ Set.univ Finset.univ (hcard_univ.symm ▸ hM1)
  rw [hcard_univ] at hris
  have hmul : pairFunc Ψ (exactPairVec v) ≤ 301 := by
    rw [hpair_eq]
    calc (schlumprechtWeight M / (M : ℝ)) *
          pairFunc Ψ (∑ r : Fin M, coordProj Set.univ (v r))
        ≤ (schlumprechtWeight M / (M : ℝ)) *
            (300 * ((M : ℝ) / schlumprechtWeight M) +
              schlumprechtWeight M * (M : ℝ) / (schlumprechtWeight M) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hris (by positivity)
      _ = 301 := by
          field_simp [hM_pos.ne', hfM_pos.ne']
          ring
  linarith

/-- Mismatch bound (1): when `M ∈ JSet`, `2 ≤ m ≤ M`, and `f(m) < (1 / 16) * f(M)`,
`pairFunc (.avg m cs) (exactPairVec v) ≤ 360 / f(m)`. -/
theorem pairFunc_avg_exactPairVec_le_of_small {𝕜 : Type*} [RCLike 𝕜] {M m : ℕ} (hM : M ∈ JSet)
    {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v)
    (hm2 : 2 ≤ m) (hmM : m ≤ M)
    (hfm_small : schlumprechtWeight m < (1 / 16 : ℝ) * schlumprechtWeight M)
    {cs : Fin m → PreFunc} (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.avg m cs) (exactPairVec v) ≤ 360 / schlumprechtWeight m := by
  classical
  obtain ⟨b, _, hMb, _, _⟩ := jSet_index_of_mem hM
  have hM224 : 2 ^ 224 ≤ M := by
    have hb0 : M = lacunarySeq ((b - 1) + 1) := by
      rw [hMb]
      congr 1
      omega
    rw [hb0, lacunarySeq_succ]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hl0 : 2 ^ 200 ≤ lacunarySeq (b - 1) := two_pow_200_le_lacunarySeq _
    have hp8 : lacunarySeq (b - 1) + 1 ≤ (lacunarySeq (b - 1) + 1) ^ 8 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have hM1 : 1 ≤ M := le_trans Nat.one_le_two_pow hM224
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos (by omega)
  obtain ⟨I_in, I_hit, hcard_in, hcard_hit, hsplit⟩ :=
    split_blocks_against_children p q hv.2.1 (fun _ _ hlt ↦ (hv.2.2.1 hlt).1)
      v hv.2.2.2.1 cs hblk Set.univ Finset.univ
  simp only [coordProj_univ] at hsplit
  rw [Finset.card_fin M] at hcard_in
  have hm_le_div : (m : ℝ) ≤ (M : ℝ) / schlumprechtWeight M := by
    have hm_sum := sum_lt_pow_le_div_schlumprechtWeight hM224 hfm_small
      (Finset.univ : Finset (Fin m)) (Finset.card_fin m).le (fun _ ↦ 1) (fun _ _ ↦ by
        rw [schlumprechtWeight_one]
        have hfM_gt16 : 16 < schlumprechtWeight M := by
          have := one_le_schlumprechtWeight (by omega : 1 ≤ m)
          linarith
        linarith)
    simpa using hm_sum
  have hhit_sum : ∑ r ∈ I_hit, pairFunc (.avg m cs) (v r) ≤
      (12 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) := by
    calc ∑ r ∈ I_hit, pairFunc (.avg m cs) (v r)
        ≤ ∑ _r ∈ I_hit, (6 / schlumprechtWeight m) :=
          Finset.sum_le_sum fun r _ ↦
            pairFunc_avg_le_six_div_of_isL1Avg (hv.1 r).2 (by omega) (hmM.trans (hv.1 r).1)
              hval hblk
      _ = (I_hit.card : ℝ) * (6 / schlumprechtWeight m) := by simp
      _ ≤ (2 * (m : ℝ)) * (6 / schlumprechtWeight m) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard_hit
      _ = (12 / schlumprechtWeight m) * (m : ℝ) := by ring
      _ ≤ (12 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) :=
          mul_le_mul_of_nonneg_left hm_le_div (by positivity)
  let Large : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    (7 / 8 : ℝ) * schlumprechtWeight M ≤ schlumprechtWeight (I_in i).card
  let Small : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    ¬ (7 / 8 : ℝ) * schlumprechtWeight M ≤ schlumprechtWeight (I_in i).card
  have hLarge_sum : ∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r) ≤
      345 * ((M : ℝ) / schlumprechtWeight M) := by
    have hterm : ∀ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r) ≤
        (345 / schlumprechtWeight M) * ((I_in i).card : ℝ) := by
      intro i hi
      have hf_ge : (7 / 8 : ℝ) * schlumprechtWeight M ≤
          schlumprechtWeight (I_in i).card := (Finset.mem_filter.mp hi).2
      have hf_pos : 0 < schlumprechtWeight (I_in i).card := lt_of_lt_of_le (by positivity) hf_ge
      have hni1 : 1 ≤ (I_in i).card := one_le_of_schlumprechtWeight_pos hf_pos
      have hris := ris_pairFunc_le hM hv (hval i) Set.univ (I_in i) hni1
      simp only [coordProj_univ] at hris
      have hinv1 : 1 / schlumprechtWeight (I_in i).card ≤ (8 / 7 : ℝ) / schlumprechtWeight M := by
        rw [div_le_div_iff₀ hf_pos hfM_pos]
        linarith
      have hinv2 : schlumprechtWeight M / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) ≤
          (64 / 49 : ℝ) / schlumprechtWeight M := by
        rw [div_le_div_iff₀ (pow_pos hf_pos 2) hfM_pos]
        have hsq : ((7 / 8 : ℝ) * schlumprechtWeight M) ^ (2 : ℕ) ≤
            (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hf_ge 2
        linarith
      calc pairFunc (cs i) (∑ r ∈ I_in i, v r)
          ≤ 300 * ((I_in i).card : ℝ) * (1 / schlumprechtWeight (I_in i).card) +
              ((I_in i).card : ℝ) *
                (schlumprechtWeight M / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ)) := by
            refine hris.trans_eq ?_
            ring
        _ ≤ 300 * ((I_in i).card : ℝ) * ((8 / 7 : ℝ) / schlumprechtWeight M) +
              ((I_in i).card : ℝ) * ((64 / 49 : ℝ) / schlumprechtWeight M) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hinv1 (by positivity))
              (mul_le_mul_of_nonneg_left hinv2 (Nat.cast_nonneg _))
        _ ≤ (345 / schlumprechtWeight M) * ((I_in i).card : ℝ) := by
            have h1 : (0 : ℝ) ≤ ((I_in i).card : ℝ) / schlumprechtWeight M := by positivity
            have heq_l : 300 * ((I_in i).card : ℝ) * ((8 / 7 : ℝ) / schlumprechtWeight M) +
                ((I_in i).card : ℝ) * ((64 / 49 : ℝ) / schlumprechtWeight M) =
                (16864 / 49 : ℝ) * (((I_in i).card : ℝ) / schlumprechtWeight M) := by ring
            have heq_r : (345 / schlumprechtWeight M) * ((I_in i).card : ℝ) =
                345 * (((I_in i).card : ℝ) / schlumprechtWeight M) := by ring
            rw [heq_l, heq_r]
            linarith
    have hsum_L : ∑ i ∈ Large, ((I_in i).card : ℝ) ≤ (M : ℝ) := by
      calc ∑ i ∈ Large, ((I_in i).card : ℝ)
          ≤ ∑ i : Fin m, ((I_in i).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ (M : ℝ) := by
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr hcard_in
    calc ∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)
        ≤ ∑ i ∈ Large, (345 / schlumprechtWeight M) * ((I_in i).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (345 / schlumprechtWeight M) * ∑ i ∈ Large, ((I_in i).card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (345 / schlumprechtWeight M) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_L (by positivity)
      _ = 345 * ((M : ℝ) / schlumprechtWeight M) := by ring
  have hSmall_sum : ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r) ≤
      (M : ℝ) / schlumprechtWeight M := by
    have hcard_S : Small.card ≤ m :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin m)
    have hpow := sum_lt_pow_le_div_schlumprechtWeight hM224 hfm_small Small hcard_S
      (fun i ↦ (I_in i).card) (fun i hi ↦ not_le.mp (Finset.mem_filter.mp hi).2)
    calc ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r)
        ≤ ∑ i ∈ Small, ((I_in i).card : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc pairFunc (cs i) (∑ r ∈ I_in i, v r)
              ≤ ‖∑ r ∈ I_in i, v r‖ := pairFunc_le_norm (hval i) _
            _ ≤ ∑ r ∈ I_in i, ‖v r‖ := norm_sum_le (I_in i) _
            _ ≤ ∑ _r ∈ I_in i, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ (hv.1 r).2.norm_le_one
            _ = ((I_in i).card : ℝ) := by simp
      _ ≤ (M : ℝ) / schlumprechtWeight M := hpow
  have hraw : pairFunc (.avg m cs) (∑ r : Fin M, v r) ≤
      (358 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) := by
    have hexp : pairFunc (.avg m cs) (∑ r : Fin M, v r) ≤
        (1 / schlumprechtWeight m) *
          ((∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
            (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r))) +
        ∑ r ∈ I_hit, pairFunc (.avg m cs) (v r) := by
      dsimp only [Large, Small]
      rw [Finset.sum_filter_add_sum_filter_not, pairFunc_avg (by omega)]
      calc (1 / schlumprechtWeight m) * ∑ i : Fin m, pairFunc (cs i) (∑ r : Fin M, v r)
          ≤ (1 / schlumprechtWeight m) *
              ∑ i : Fin m, (pairFunc (cs i) (∑ r ∈ I_in i, v r) +
                ∑ r ∈ I_hit, pairFunc (cs i) (v r)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsplit i)
              (one_div_nonneg.mpr hfm_pos.le)
        _ = (1 / schlumprechtWeight m) * (∑ i : Fin m, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
              ∑ r ∈ I_hit, pairFunc (.avg m cs) (v r) := by
            rw [Finset.sum_add_distrib, mul_add]
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ (pairFunc_avg (by omega) cs (v r)).symm
    have hin : (1 / schlumprechtWeight m) *
        ((∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
          (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r))) ≤
        (346 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) := by
      calc (1 / schlumprechtWeight m) *
            ((∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
              (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r)))
          ≤ (1 / schlumprechtWeight m) * (346 * ((M : ℝ) / schlumprechtWeight M)) :=
            mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hfm_pos.le)
        _ = (346 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) := by ring
    calc pairFunc (.avg m cs) (∑ r : Fin M, v r)
        ≤ (346 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) +
            (12 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) :=
          hexp.trans (add_le_add hin hhit_sum)
      _ = (358 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M) := by ring
  rw [exactPairVec, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
    abs_of_pos (div_pos hfM_pos hM_pos)]
  calc (schlumprechtWeight M / (M : ℝ)) * pairFunc (.avg m cs) (∑ r : Fin M, v r)
      ≤ (schlumprechtWeight M / (M : ℝ)) *
          ((358 / schlumprechtWeight m) * ((M : ℝ) / schlumprechtWeight M)) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = 358 / schlumprechtWeight m := by
        field_simp [hM_pos.ne', hfM_pos.ne', hfm_pos.ne']
    _ ≤ 360 / schlumprechtWeight m :=
        div_le_div_of_nonneg_right (by norm_num) hfm_pos.le

/-- Mismatch bound (2): when `M ∈ JSet` and `M < m`,
`pairFunc (.avg m cs) (exactPairVec v) ≤ 2 * (f(M) / M) + 6 * (f(M) / f(m))`. -/
theorem pairFunc_avg_exactPairVec_le_of_gt {𝕜 : Type*} [RCLike 𝕜] {M m : ℕ} (hM : M ∈ JSet)
    {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v) (hMm : M < m)
    {cs : Fin m → PreFunc} (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.avg m cs) (exactPairVec v) ≤
      2 * (schlumprechtWeight M / (M : ℝ)) + 6 * (schlumprechtWeight M / schlumprechtWeight m) := by
  obtain ⟨b, _, hMb, _, _⟩ := jSet_index_of_mem hM
  have hM1 : 1 ≤ M := le_trans Nat.one_le_two_pow (hMb ▸ two_pow_200_le_lacunarySeq b)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos (by omega)
  have hcut := ris_avg_cutoff_le hv (by omega) hval hblk Finset.univ
  rw [Finset.card_fin M] at hcut
  rw [exactPairVec, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
    abs_of_pos (div_pos hfM_pos hM_pos)]
  calc (schlumprechtWeight M / (M : ℝ)) * pairFunc (.avg m cs) (∑ r : Fin M, v r)
      ≤ (schlumprechtWeight M / (M : ℝ)) * (2 + 6 * (M : ℝ) / schlumprechtWeight m) :=
        mul_le_mul_of_nonneg_left hcut (by positivity)
    _ = 2 * (schlumprechtWeight M / (M : ℝ)) +
          6 * (schlumprechtWeight M / schlumprechtWeight m) := by
        field_simp [hM_pos.ne', hfm_pos.ne']

/-- Mismatch bound (2b): when `1 ≤ m`, `1 ≤ M`, and `m ≤ N r` for all `r : Fin M`,
`pairFunc (.avg m cs) (exactPairVec v) ≤ 6 * f(M) / f(m)`. -/
theorem pairFunc_avg_exactPairVec_le_of_le_N {𝕜 : Type*} [RCLike 𝕜] {m M : ℕ}
    (hm1 : 1 ≤ m) (hM1 : 1 ≤ M) {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜}
    (hv : IsRIS N p q v) (hle : ∀ r : Fin M, m ≤ N r) {cs : Fin m → PreFunc}
    (hval : ∀ i : Fin m, IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.avg m cs) (exactPairVec v) ≤
      6 * schlumprechtWeight M / schlumprechtWeight m := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos hm1
  rw [exactPairVec, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
    abs_of_pos (div_pos hfM_pos hM_pos)]
  calc (schlumprechtWeight M / (M : ℝ)) * pairFunc (.avg m cs) (∑ r : Fin M, v r)
      ≤ (schlumprechtWeight M / (M : ℝ)) * ∑ r : Fin M, pairFunc (.avg m cs) (v r) :=
        mul_le_mul_of_nonneg_left (pairFunc_finset_sum_le Finset.univ _ v) (by positivity)
    _ ≤ (schlumprechtWeight M / (M : ℝ)) * ∑ _r : Fin M, (6 / schlumprechtWeight m) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦
            pairFunc_avg_le_six_div_of_isL1Avg (hv.1 r).2 hm1 (hle r) hval hblk)
          (by positivity)
    _ = 6 * schlumprechtWeight M / schlumprechtWeight m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_pos.ne', hfm_pos.ne']

/-- Mismatch bound (3a): when `k' ∈ KSet`, `M ∈ JSet`, and `k' < M`, every valid `.special k' cs`
satisfies `pairFunc (.special k' cs) (exactPairVec v) ≤ 700 / √f(k')`. -/
theorem pairFunc_special_exactPairVec_le_of_lt {𝕜 : Type*} [RCLike 𝕜] {k' M : ℕ}
    (hk' : k' ∈ KSet) (hM : M ∈ JSet) (hkM : k' < M)
    {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜} (hv : IsRIS N p q v)
    {cs : Fin k' → PreFunc} (hspec : IsValidFunc (.special k' cs)) :
    pairFunc (.special k' cs) (exactPairVec v) ≤ 700 / Real.sqrt (schlumprechtWeight k') := by
  classical
  have hval : ∀ i : Fin k', IsValidFunc (cs i) := by
    cases hspec with
    | special _ _ _ hv_c _ _ _ => exact hv_c
  have hblk : PairwiseBlockLt cs := by
    cases hspec with
    | special _ _ _ _ _ _ hb_c => exact hb_c
  obtain ⟨a, ha_eq⟩ := mem_kSet_iff.mp hk'
  obtain ⟨b, _, hMb, _, _⟩ := jSet_index_of_mem hM
  have hab : 3 * a + 1 ≤ b :=
    Nat.succ_le_of_lt (lacunarySeq_strictMono.lt_iff_lt.mp (hMb ▸ ha_eq.symm ▸ hkM))
  have hM_big : 2 ^ (224 * (k' + 1)) ≤ M := by
    rw [hMb, ← ha_eq]
    refine le_trans ?_ (lacunarySeq_strictMono.monotone hab)
    rw [lacunarySeq_succ]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hl : 224 ≤ lacunarySeq (3 * a) + 1 :=
      le_trans (by norm_num) (Nat.le_succ_of_le (two_pow_200_le_lacunarySeq _))
    have hsq : (lacunarySeq (3 * a) + 1) * (lacunarySeq (3 * a) + 1) ≤
        (lacunarySeq (3 * a) + 1) ^ 8 := by
      calc (lacunarySeq (3 * a) + 1) * (lacunarySeq (3 * a) + 1)
          = (lacunarySeq (3 * a) + 1) ^ 2 := (sq _).symm
        _ ≤ (lacunarySeq (3 * a) + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact (Nat.mul_le_mul_right _ hl).trans hsq
  have hmul_sqrt := mul_sqrt_le_div_schlumprechtWeight hM_big
  have hM1 : 1 ≤ M := le_trans Nat.one_le_two_pow (hMb ▸ two_pow_200_le_lacunarySeq b)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  have hsqrt_gt10 : 10 < Real.sqrt (schlumprechtWeight k') :=
    ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk'
  have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k') := lt_trans (by norm_num) hsqrt_gt10
  obtain ⟨I_in, I_hit, hcard_in, hcard_hit, hsplit⟩ :=
    split_blocks_against_children p q hv.2.1 (fun _ _ hlt ↦ (hv.2.2.1 hlt).1)
      v hv.2.2.2.1 cs hblk Set.univ Finset.univ
  simp only [coordProj_univ] at hsplit
  rw [Finset.card_fin M] at hcard_in
  have hhit_sum : ∑ r ∈ I_hit, pairFunc (.special k' cs) (v r) ≤
      (1 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) := by
    have hsqrt_le : Real.sqrt (schlumprechtWeight k') ≤ Real.sqrt ((M : ℝ) + 1) := by
      refine Real.sqrt_le_sqrt ?_
      have hfM_le : schlumprechtWeight M ≤ (M : ℝ) := by
        have h1 := one_le_div_schlumprechtWeight hM1
        rwa [one_le_div hfM_pos] at h1
      exact (schlumprechtWeight_mono hkM.le).trans (hfM_le.trans (by linarith))
    have h1 : (I_hit.card : ℝ) * Real.sqrt (schlumprechtWeight k') ≤
        (M : ℝ) / schlumprechtWeight M := by
      have hc : (I_hit.card : ℝ) ≤ 2 * ((k' : ℝ) + 1) := by
        have hc' : (I_hit.card : ℝ) ≤ 2 * (k' : ℝ) := by exact_mod_cast hcard_hit
        linarith
      exact (mul_le_mul hc hsqrt_le hsqrt_pos.le (by positivity)).trans hmul_sqrt
    calc ∑ r ∈ I_hit, pairFunc (.special k' cs) (v r)
        ≤ ∑ _r ∈ I_hit, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦
          (pairFunc_le_norm hspec (v r)).trans (hv.1 r).2.norm_le_one
      _ = (I_hit.card : ℝ) := by simp
      _ ≤ (1 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) := by
          rwa [one_div, le_inv_mul_iff₀ hsqrt_pos, mul_comm]
  let Large : Finset (Fin k') := Finset.univ.filter fun i : Fin k' ↦
    (1 / 2 : ℝ) * schlumprechtWeight M ≤ schlumprechtWeight (I_in i).card
  let Small : Finset (Fin k') := Finset.univ.filter fun i : Fin k' ↦
    ¬ (1 / 2 : ℝ) * schlumprechtWeight M ≤ schlumprechtWeight (I_in i).card
  have hLarge_sum : ∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r) ≤
      604 * ((M : ℝ) / schlumprechtWeight M) := by
    have hterm : ∀ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r) ≤
        (604 / schlumprechtWeight M) * ((I_in i).card : ℝ) := by
      intro i hi
      have hf_ge : (1 / 2 : ℝ) * schlumprechtWeight M ≤
          schlumprechtWeight (I_in i).card := (Finset.mem_filter.mp hi).2
      have hf_pos : 0 < schlumprechtWeight (I_in i).card := lt_of_lt_of_le (by positivity) hf_ge
      have hni1 : 1 ≤ (I_in i).card := one_le_of_schlumprechtWeight_pos hf_pos
      have hris := ris_pairFunc_le hM hv (hval i) Set.univ (I_in i) hni1
      simp only [coordProj_univ] at hris
      have hinv1 : 1 / schlumprechtWeight (I_in i).card ≤ 2 / schlumprechtWeight M := by
        rw [div_le_div_iff₀ hf_pos hfM_pos]
        linarith
      have hinv2 : schlumprechtWeight M / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) ≤
          4 / schlumprechtWeight M := by
        rw [div_le_div_iff₀ (pow_pos hf_pos 2) hfM_pos]
        have hsq : ((1 / 2 : ℝ) * schlumprechtWeight M) ^ (2 : ℕ) ≤
            (schlumprechtWeight (I_in i).card) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hf_ge 2
        linarith
      calc pairFunc (cs i) (∑ r ∈ I_in i, v r)
          ≤ 300 * ((I_in i).card : ℝ) * (1 / schlumprechtWeight (I_in i).card) +
              ((I_in i).card : ℝ) *
                (schlumprechtWeight M / (schlumprechtWeight (I_in i).card) ^ (2 : ℕ)) := by
            refine hris.trans_eq ?_
            ring
        _ ≤ 300 * ((I_in i).card : ℝ) * (2 / schlumprechtWeight M) +
              ((I_in i).card : ℝ) * (4 / schlumprechtWeight M) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hinv1 (by positivity))
              (mul_le_mul_of_nonneg_left hinv2 (Nat.cast_nonneg _))
        _ = (604 / schlumprechtWeight M) * ((I_in i).card : ℝ) := by ring
    have hsum_L : ∑ i ∈ Large, ((I_in i).card : ℝ) ≤ (M : ℝ) := by
      calc ∑ i ∈ Large, ((I_in i).card : ℝ)
          ≤ ∑ i : Fin k', ((I_in i).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ (M : ℝ) := by
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr hcard_in
    calc ∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)
        ≤ ∑ i ∈ Large, (604 / schlumprechtWeight M) * ((I_in i).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (604 / schlumprechtWeight M) * ∑ i ∈ Large, ((I_in i).card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (604 / schlumprechtWeight M) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_L (by positivity)
      _ = 604 * ((M : ℝ) / schlumprechtWeight M) := by ring
  have hSmall_sum : ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r) ≤
      (M : ℝ) / schlumprechtWeight M := by
    have hcard_le_sqrt : ∀ i ∈ Small, ((I_in i).card : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) :=
      fun i hi ↦ le_sqrt_of_lt_half_schlumprechtWeight
        (not_le.mp (Finset.mem_filter.mp hi).2)
    have hc_S : (Small.card : ℝ) ≤ 2 * ((k' : ℝ) + 1) := by
      have h1 : Small.card ≤ k' :=
        (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin k')
      have h2 : (Small.card : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr h1
      have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
      linarith
    calc ∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r)
        ≤ ∑ i ∈ Small, ((I_in i).card : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc pairFunc (cs i) (∑ r ∈ I_in i, v r)
              ≤ ‖∑ r ∈ I_in i, v r‖ := pairFunc_le_norm (hval i) _
            _ ≤ ∑ r ∈ I_in i, ‖v r‖ := norm_sum_le (I_in i) _
            _ ≤ ∑ _r ∈ I_in i, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ (hv.1 r).2.norm_le_one
            _ = ((I_in i).card : ℝ) := by simp
      _ ≤ ∑ _i ∈ Small, Real.sqrt ((M : ℝ) + 1) := Finset.sum_le_sum hcard_le_sqrt
      _ = (Small.card : ℝ) * Real.sqrt ((M : ℝ) + 1) := by simp
      _ ≤ 2 * ((k' : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hc_S (Real.sqrt_nonneg _)
      _ ≤ (M : ℝ) / schlumprechtWeight M := hmul_sqrt
  have hraw : pairFunc (.special k' cs) (∑ r : Fin M, v r) ≤
      (606 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) := by
    have hexp : pairFunc (.special k' cs) (∑ r : Fin M, v r) ≤
        (1 / Real.sqrt (schlumprechtWeight k')) *
          ((∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
            (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r))) +
        ∑ r ∈ I_hit, pairFunc (.special k' cs) (v r) := by
      dsimp only [Large, Small]
      rw [Finset.sum_filter_add_sum_filter_not, pairFunc_special hk']
      calc (1 / Real.sqrt (schlumprechtWeight k')) *
            ∑ i : Fin k', pairFunc (cs i) (∑ r : Fin M, v r)
          ≤ (1 / Real.sqrt (schlumprechtWeight k')) *
              ∑ i : Fin k', (pairFunc (cs i) (∑ r ∈ I_in i, v r) +
                ∑ r ∈ I_hit, pairFunc (cs i) (v r)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsplit i)
              (one_div_nonneg.mpr hsqrt_pos.le)
        _ = (1 / Real.sqrt (schlumprechtWeight k')) *
              (∑ i : Fin k', pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
              ∑ r ∈ I_hit, pairFunc (.special k' cs) (v r) := by
            rw [Finset.sum_add_distrib, mul_add]
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ (pairFunc_special hk' cs (v r)).symm
    have hin : (1 / Real.sqrt (schlumprechtWeight k')) *
        ((∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
          (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r))) ≤
        (605 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) := by
      calc (1 / Real.sqrt (schlumprechtWeight k')) *
            ((∑ i ∈ Large, pairFunc (cs i) (∑ r ∈ I_in i, v r)) +
              (∑ i ∈ Small, pairFunc (cs i) (∑ r ∈ I_in i, v r)))
          ≤ (1 / Real.sqrt (schlumprechtWeight k')) *
              (605 * ((M : ℝ) / schlumprechtWeight M)) :=
            mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hsqrt_pos.le)
        _ = (605 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) := by
            ring
    calc pairFunc (.special k' cs) (∑ r : Fin M, v r)
        ≤ (605 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) +
            (1 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) :=
          hexp.trans (add_le_add hin hhit_sum)
      _ = (606 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M) := by ring
  rw [exactPairVec, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
    abs_of_pos (div_pos hfM_pos hM_pos)]
  calc (schlumprechtWeight M / (M : ℝ)) * pairFunc (.special k' cs) (∑ r : Fin M, v r)
      ≤ (schlumprechtWeight M / (M : ℝ)) *
          ((606 / Real.sqrt (schlumprechtWeight k')) * ((M : ℝ) / schlumprechtWeight M)) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = 606 / Real.sqrt (schlumprechtWeight k') := by
        field_simp [hM_pos.ne', hfM_pos.ne', hsqrt_pos.ne']
    _ ≤ 700 / Real.sqrt (schlumprechtWeight k') :=
        div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le

/-- Mismatch bound (3b): when `k' ∈ KSet` and `k' ≤ N r` for all `r : Fin M` (`1 ≤ M`),
`pairFunc (.special k' cs) (exactPairVec v) ≤ 6 * f(M) / √f(k')`. -/
theorem pairFunc_special_exactPairVec_le_of_le_N {𝕜 : Type*} [RCLike 𝕜] {k' M : ℕ}
    (hk' : k' ∈ KSet) (hM1 : 1 ≤ M) {N p q : Fin M → ℕ} {v : Fin M → GowersSpace 𝕜}
    (hv : IsRIS N p q v) (hle : ∀ r : Fin M, k' ≤ N r) {cs : Fin k' → PreFunc}
    (hval : ∀ i : Fin k', IsValidFunc (cs i)) (hblk : PairwiseBlockLt cs) :
    pairFunc (.special k' cs) (exactPairVec v) ≤
      6 * schlumprechtWeight M / Real.sqrt (schlumprechtWeight k') := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : 0 < schlumprechtWeight M := schlumprechtWeight_pos hM1
  have hsqrt_pos : 0 < Real.sqrt (schlumprechtWeight k') :=
    lt_trans (by norm_num) (ten_lt_sqrt_schlumprechtWeight_of_mem_kSet hk')
  rw [exactPairVec, pairFunc_smul, norm_algebraMap', Real.norm_eq_abs,
    abs_of_pos (div_pos hfM_pos hM_pos)]
  calc (schlumprechtWeight M / (M : ℝ)) * pairFunc (.special k' cs) (∑ r : Fin M, v r)
      ≤ (schlumprechtWeight M / (M : ℝ)) * ∑ r : Fin M, pairFunc (.special k' cs) (v r) :=
        mul_le_mul_of_nonneg_left (pairFunc_finset_sum_le Finset.univ _ v) (by positivity)
    _ ≤ (schlumprechtWeight M / (M : ℝ)) *
          ∑ _r : Fin M, (6 / Real.sqrt (schlumprechtWeight k')) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦
            pairFunc_special_le_six_div_of_isL1Avg hk' (hv.1 r).2 (hle r) hval hblk)
          (by positivity)
    _ = 6 * schlumprechtWeight M / Real.sqrt (schlumprechtWeight k') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_pos.ne', hsqrt_pos.ne']

end ExactPairAPI

end PaperLib.GowersTight
