/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SchauderFrame.UnconditionalFamily
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Cotype Averaging, Approximate Unconditional Frames, and Dual Stabilization

* Rademacher cotype averaging (`NormedSpace.summable_rpow_norm_le_of_hasCotype`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_le_of_hasCotype`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_block_le_of_hasCotype`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.tsum_rpow_iSup_block_le_of_hasCotype`).
* Approximate unconditional Schauder frames
  (`NormedSpace.IsApproxUnconditionalSchauderFrameFamily`, exact dual inversion, and small
  perturbation criteria).
* Berasategui--Carando seminormalized-dual stabilization via bounded `ℓ^r` surjections
  (`NormedSpace.exists_seminormalized_dual_of_lp_surjection`) and non-degenerate `[Nontrivial]`
  positive and separating witnesses.

## Main declarations

* `NormedSpace.summable_rpow_norm_le_of_hasCotype`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_le_of_hasCotype`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_block_le_of_hasCotype`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.tsum_rpow_iSup_block_le_of_hasCotype`.
* `NormedSpace.IsApproxUnconditionalSchauderFrameFamily`,
  `NormedSpace.IsApproxUnconditionalSchauderFrameFamily.exists_unconditional_dual`,
  `NormedSpace.isApproxUnconditionalSchauderFrameFamily_of_norm_sub_id_lt`,
  `NormedSpace.isApproxUnconditionalSchauderFrameFamily_of_tsum_norm_sub_lt`.
* `NormedSpace.exists_seminormalized_dual_of_lp_surjection`.
* `NormedSpace.unconditionalFrameConst_lp_two`,
  `NormedSpace.isUnconditionalSchauderFrameWith_euclidean_fin_two`,
  `NormedSpace.exists_unit_multiplier_eq_zero_real`,
  `NormedSpace.exists_schauderFrame_not_unconditional`.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal lp

namespace NormedSpace

/-! ### Rademacher cotype averaging inequalities -/

section RademacherCotype

variable {𝕜 ι κ E : Type*}

private lemma rademacherSecondMoment_le_of_forall_norm_sum_units_le
    {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀] [SeminormedAddCommGroup E]
    {y : ι₀ → E} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ε : ι₀ → ℤˣ, ‖∑ i, ε i • y i‖ ≤ M) :
    TauCeti.rademacherSecondMoment y ≤ M :=
  TauCeti.rademacherSecondMoment_le_of_sq_le hM0 <|
    Finset.expect_le Finset.univ_nonempty fun ε _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM ε) 2

theorem summable_rpow_norm_le_of_hasCotype [SeminormedAddCommGroup E]
    {q : ℝ≥0∞} {Cq : ℝ≥0} (hC : TauCeti.HasCotype E q Cq) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (y : ι → E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (F : Finset ι) (ε : F → ℤˣ), ‖∑ i : F, ε i • y i.1‖ ≤ M) :
    Summable (fun i ↦ ‖y i‖ ^ q.toReal) ∧
      (∑' i, ‖y i‖ ^ q.toReal) ^ (1 / q.toReal) ≤ Cq * M := by
  classical
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hfin (F : Finset ι) : ∑ i ∈ F, ‖y i‖ ^ q.toReal ≤ ((Cq : ℝ) * M) ^ q.toReal := by
    have hcot : ‖WithLp.toLp q (fun i : F ↦ y i.1)‖ ≤ Cq * M :=
      (hC.norm_toLp_le (fun i : F ↦ y i.1)).trans
        (mul_le_mul_of_nonneg_left
          (rademacherSecondMoment_le_of_forall_norm_sum_units_le hM0 (hM F)) Cq.2)
    rw [PiLp.norm_eq_sum hqpos] at hcot
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      hcot hqpos.le
    rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hqpos.ne'] at hpow
    simpa [Finset.sum_attach F (fun i ↦ ‖y i‖ ^ q.toReal)] using hpow
  have hsum := summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin
  refine ⟨hsum, ?_⟩
  have hroot := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hsum.tsum_le_of_sum_le hfin) (one_div_nonneg.2 hqpos.le)
  rw [one_div] at hroot ⊢; exact hroot.trans_eq (Real.rpow_rpow_inv (by positivity) hqpos.ne')

/-- **Rademacher cotype averaging for unconditional Schauder frames** over a Banach space of
Rademacher cotype `q`. -/
theorem IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_le_of_hasCotype
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {a : ι → E} {bDual : ι → StrongDual 𝕜 E}
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    {q : ℝ≥0∞} {Cq : ℝ≥0} (hC : TauCeti.HasCotype E q Cq) [Fact (1 ≤ q)] (hq : q ≠ ∞) (x : E) :
    Summable (fun i ↦ ‖bDual i x • a i‖ ^ q.toReal) ∧
      (∑' i, ‖bDual i x • a i‖ ^ q.toReal) ^ (1 / q.toReal) ≤
        2 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by
  classical
  have hM0 : 0 ≤ 2 * unconditionalFrameConst 𝕜 a bDual * ‖x‖ :=
    mul_nonneg (mul_nonneg two_pos.le (unconditionalFrameConst_nonneg a bDual)) (norm_nonneg x)
  have hM : ∀ (F : Finset ι) (ε : F → ℤˣ),
      ‖∑ i : F, ε i • (bDual i.1 x • a i.1)‖ ≤ 2 * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by
    intro F ε; let ε' : ι → ℤˣ := fun i ↦ if hi : i ∈ F then ε ⟨i, hi⟩ else 1
    have hsum : ∑ i : F, ε i • (bDual i.1 x • a i.1) =
        schauderFrameFinsetMul 𝕜 a bDual F (fun i ↦ ((ε' i : ℤ) : 𝕜)) x := by
      rw [schauderFrameFinsetMul_apply, ← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ε', i.2, Units.smul_def, Int.cast_smul_eq_zsmul]
    rw [hsum]
    exact (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right
      (opNorm_schauderFrameFinsetMul_units_le hf.opNorm_finsetSum_le_const F ε') (norm_nonneg x))
  obtain ⟨hsum, hle⟩ := summable_rpow_norm_le_of_hasCotype hC hq (fun i ↦ bDual i x • a i) hM0 hM
  exact ⟨hsum, hle.trans_eq (by ring)⟩

/-- **Block Rademacher cotype averaging** for pairwise disjoint blocks `B : κ → Set ι`. -/
theorem IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_block_le_of_hasCotype
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {a : ι → E} {bDual : ι → StrongDual 𝕜 E}
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    {q : ℝ≥0∞} {Cq : ℝ≥0} (hC : TauCeti.HasCotype E q Cq) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (B : κ → Set ι) (hB : Pairwise (Function.onFun Disjoint B)) (c : ℓ^∞(ι, 𝕜)) (x : E) :
    Summable (fun k ↦ ‖∑' i, (B k).indicator (fun j ↦ c j • bDual j x • a j) i‖ ^ q.toReal) ∧
      (∑' k, ‖∑' i, (B k).indicator (fun j ↦ c j • bDual j x • a j) i‖ ^ q.toReal) ^
        (1 / q.toReal) ≤ 4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖c‖ * ‖x‖ := by
  classical
  have hM0 : 0 ≤ 4 * unconditionalFrameConst 𝕜 a bDual * ‖c‖ * ‖x‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (unconditionalFrameConst_nonneg a bDual))
      (norm_nonneg c)) (norm_nonneg x)
  have hM : ∀ (S : Finset κ) (ε : S → ℤˣ),
      ‖∑ k : S, ε k • ∑' i, (B k.1).indicator (fun j ↦ c j • bDual j x • a j) i‖ ≤
        4 * unconditionalFrameConst 𝕜 a bDual * ‖c‖ * ‖x‖ := by
    intro S ε
    let d : ι → 𝕜 := fun i ↦ ∑ k : S, if i ∈ B k.1 then ((ε k : ℤ) : 𝕜) * c i else 0
    have hd_norm (i : ι) : ‖d i‖ ≤ ‖c‖ := by
      by_cases hmem : ∃ k : S, i ∈ B k.1
      · obtain ⟨k₀, hk₀⟩ := hmem
        have hsingle : d i = ((ε k₀ : ℤ) : 𝕜) * c i := by
          dsimp only [d]; rw [Fintype.sum_eq_single k₀ fun k hkk₀ ↦
            by simp [Set.disjoint_left.1 (hB (fun h ↦ hkk₀ (Subtype.ext h))).symm hk₀]]; simp [hk₀]
        have hε1 : ‖((ε k₀ : ℤ) : 𝕜)‖ = 1 := by
          rcases Int.units_eq_one_or (ε k₀) with h | h <;> simp [h]
        rw [hsingle, norm_mul, hε1, one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero c i
      · rw [show d i = 0 from Finset.sum_eq_zero fun k _ ↦
          by simp [show i ∉ B k.1 from fun hi ↦ hmem ⟨k, hi⟩], norm_zero]; exact norm_nonneg c
    let d_lp : ℓ^∞(ι, 𝕜) := ⟨d, memℓp_infty ⟨‖c‖, Set.forall_mem_range.2 hd_norm⟩⟩
    have hd_norm_le : ‖d_lp‖ ≤ ‖c‖ := lp.norm_le_of_forall_le (norm_nonneg c) hd_norm
    have hsum_eq : ∑ k : S, ε k • ∑' i, (B k.1).indicator (fun j ↦ c j • bDual j x • a j) i =
        unconditionalFrameMultiplier hf d_lp x := by
      have hterm (i : ι) :
          ∑ k : S, ((ε k : ℤ) : 𝕜) • (B k.1).indicator (fun j ↦ c j • bDual j x • a j) i =
            d i • bDual i x • a i := by
        dsimp only [d]; rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hi : i ∈ B k.1 <;> simp [hi, mul_smul]
      have hL := hasSum_sum (s := (Finset.univ : Finset ↥S)) fun k _ ↦
        (((hf.summable_smul c x).indicator (B k.1)).hasSum).const_smul ((ε k : ℤ) : 𝕜)
      simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜]
      exact (hL.congr_fun fun i ↦ (hterm i).symm).unique
        (hasSum_unconditionalFrameMultiplier hf d_lp x)
    rw [hsum_eq]
    have hK0 : 0 ≤ 4 * unconditionalFrameConst 𝕜 a bDual :=
      mul_nonneg (by positivity) (unconditionalFrameConst_nonneg a bDual)
    exact (((unconditionalFrameMultiplier hf d_lp).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_unconditionalFrameMultiplier_apply_le hf d_lp)
        (norm_nonneg x))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_norm_le hK0) (norm_nonneg x))
  obtain ⟨hsum, hle⟩ := summable_rpow_norm_le_of_hasCotype hC hq
    (fun k ↦ ∑' i, (B k).indicator (fun j ↦ c j • bDual j x • a j) i) hM0 hM
  exact ⟨hsum, hle.trans_eq (by ring)⟩

/-- **Block-supremum Rademacher cotype averaging** over pairwise disjoint blocks `B : κ → Set ι`
in a Banach space of Rademacher cotype `q`. -/
theorem IsUnconditionalSchauderFrameFamily.tsum_rpow_iSup_block_le_of_hasCotype
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {a : ι → E} {bDual : ι → StrongDual 𝕜 E}
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    {q : ℝ≥0∞} {Cq : ℝ≥0} (hC : TauCeti.HasCotype E q Cq) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (B : κ → Set ι) (hB : Pairwise (Function.onFun Disjoint B)) (x : E) :
    let w : κ → ℝ := fun k ↦
      ⨆ (c : {c : ℓ^∞(ι, 𝕜) // ‖c‖ ≤ 1}),
        ‖∑' i, (B k).indicator (fun j ↦ c.1 j • bDual j x • a j) i‖
    Summable (fun k ↦ w k ^ q.toReal) ∧
      (∑' k, w k ^ q.toReal) ^ (1 / q.toReal) ≤
        4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by
  classical
  intro w
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hw0 (k : κ) : 0 ≤ w k := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hK0 : 0 ≤ unconditionalFrameConst 𝕜 a bDual := unconditionalFrameConst_nonneg a bDual
  have hfin (S : Finset κ) :
      ∑ k ∈ S, w k ^ q.toReal ≤ (4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖x‖) ^ q.toReal := by
    have hδ (η : ℝ) (hη : 0 < η) :
        (∑ k ∈ S, (max (w k - η) 0) ^ q.toReal) ^ (1 / q.toReal) ≤
          4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by
      have hchoice : ∀ k : κ, ∃ c : {c : ℓ^∞(ι, 𝕜) // ‖c‖ ≤ 1},
          max (w k - η) 0 ≤ ‖∑' i, (B k).indicator (fun j ↦ c.1 j • bDual j x • a j) i‖ := by
        intro k; by_cases hwk : w k ≤ η
        · exact ⟨⟨0, by simp⟩, by simp [sub_nonpos.2 hwk]⟩
        · obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_lt_csSup
            ⟨_, Set.mem_range_self (⟨0, by simp⟩ : {c : ℓ^∞(ι, 𝕜) // ‖c‖ ≤ 1})⟩
            (show w k - η < sSup (Set.range fun c : {c : ℓ^∞(ι, 𝕜) // ‖c‖ ≤ 1} ↦
              ‖∑' i, (B k).indicator (fun j ↦ c.1 j • bDual j x • a j) i‖) from sub_lt_self _ hη)
          exact ⟨c, max_le hc.le (norm_nonneg _)⟩
      choose c hc using hchoice
      let cS_fun : ι → 𝕜 := fun i ↦ ∑ k ∈ S, if i ∈ B k then (c k).1 i else 0
      have hcS_norm (i : ι) : ‖cS_fun i‖ ≤ 1 := by
        by_cases hmem : ∃ k ∈ S, i ∈ B k
        · obtain ⟨k₀, hk₀S, hk₀B⟩ := hmem
          have hsingle : cS_fun i = (c k₀).1 i := by
            dsimp only [cS_fun]; rw [Finset.sum_eq_single k₀ (fun k _ hkk₀ ↦
              by simp [Set.disjoint_left.1 (hB hkk₀).symm hk₀B]) (fun hk₀' ↦ absurd hk₀S hk₀')]
            simp [hk₀B]
          rw [hsingle]; exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (c k₀).1 i).trans (c k₀).2
        · rw [show cS_fun i = 0 from Finset.sum_eq_zero fun k hk ↦
            by simp [show i ∉ B k from fun hi ↦ hmem ⟨k, hk, hi⟩], norm_zero]; exact zero_le_one
      let cS : ℓ^∞(ι, 𝕜) := ⟨cS_fun, memℓp_infty ⟨1, Set.forall_mem_range.2 hcS_norm⟩⟩
      have hcS_le : ‖cS‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hcS_norm
      have hblock := IsUnconditionalSchauderFrameFamily.tsum_rpow_norm_block_le_of_hasCotype
        hf hC hq B hB cS x
      have heq_k (k : κ) (hk : k ∈ S) :
          (B k).indicator (fun j ↦ cS j • bDual j x • a j) =
            (B k).indicator (fun j ↦ (c k).1 j • bDual j x • a j) := by
        ext j; by_cases hj : j ∈ B k
        · have hsingle : cS_fun j = (c k).1 j := by
            dsimp only [cS_fun]; rw [Finset.sum_eq_single k (fun k' _ hk'k ↦
              by simp [Set.disjoint_left.1 (hB hk'k).symm hj]) (fun hk' ↦ absurd hk hk')]; simp [hj]
          simp [cS, hj, hsingle]
        · simp [hj]
      have hsum_le : ∑ k ∈ S, (max (w k - η) 0) ^ q.toReal ≤
          ∑' k, ‖∑' i, (B k).indicator (fun j ↦ cS j • bDual j x • a j) i‖ ^ q.toReal :=
        (Finset.sum_le_sum fun k hk ↦ by
          rw [heq_k k hk]; exact Real.rpow_le_rpow (le_max_right _ _) (hc k) hqpos.le).trans
          (hblock.1.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      calc (∑ k ∈ S, (max (w k - η) 0) ^ q.toReal) ^ (1 / q.toReal)
          ≤ (∑' k, ‖∑' i, (B k).indicator (fun j ↦ cS j • bDual j x • a j) i‖ ^ q.toReal) ^
              (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
              hsum_le (one_div_nonneg.2 hqpos.le)
        _ ≤ 4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖cS‖ * ‖x‖ := hblock.2
        _ ≤ 4 * Cq * unconditionalFrameConst 𝕜 a bDual * 1 * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcS_le (mul_nonneg (mul_nonneg (by positivity) Cq.2) hK0))
              (norm_nonneg x)
        _ = 4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by ring
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ S, (max (w k - ((n : ℝ) + 1)⁻¹) 0) ^ q.toReal)
        atTop (𝓝 (∑ k ∈ S, w k ^ q.toReal)) := by
      have hterm (k : κ) : Tendsto (fun n : ℕ ↦ (max (w k - ((n : ℝ) + 1)⁻¹) 0) ^ q.toReal) atTop
          (𝓝 (w k ^ q.toReal)) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ max (w k - ((n : ℝ) + 1)⁻¹) 0) atTop
            (𝓝 (max (w k - 0) 0)) := (tendsto_const_nhds.sub h0).max tendsto_const_nhds
        simpa only [Function.comp_def, sub_zero, max_eq_left (hw0 k)] using
          (Real.continuousAt_rpow_const (max (w k - 0) 0) q.toReal
            (Or.inr hqpos.le)).tendsto.comp h1
      clear hδ
      induction S using Finset.induction_on with
      | empty => simp
      | insert k s hks ih => simp_rw [Finset.sum_insert hks]; exact (hterm k).add ih
    have hlim := (Real.continuousAt_rpow_const _ _
      (Or.inr (one_div_nonneg.2 hqpos.le))).tendsto.comp hsum_lim
    have hroot : (∑ k ∈ S, w k ^ q.toReal) ^ (1 / q.toReal) ≤
        4 * Cq * unconditionalFrameConst 𝕜 a bDual * ‖x‖ :=
      le_of_tendsto hlim <| Eventually.of_forall fun n ↦ hδ _ (by positivity)
    have hsum_nn : 0 ≤ ∑ k ∈ S, w k ^ q.toReal :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hw0 k) _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hroot hqpos.le
    rwa [one_div, Real.rpow_inv_rpow hsum_nn hqpos.ne'] at hpow
  have hsum := summable_of_sum_le (fun k ↦ Real.rpow_nonneg (hw0 k) _) hfin
  refine ⟨hsum, ?_⟩
  have hroot := Real.rpow_le_rpow (tsum_nonneg fun k ↦ Real.rpow_nonneg (hw0 k) _)
    (hsum.tsum_le_of_sum_le hfin) (one_div_nonneg.2 hqpos.le)
  rw [one_div] at hroot ⊢; exact hroot.trans_eq (Real.rpow_rpow_inv (by positivity) hqpos.ne')

end RademacherCotype

/-! ### Approximate unconditional frames and dual stabilization -/

section ApproximateAndSeminormalized

/-- A family `(a, bDual)` is an *unconditional approximate Schauder frame family* for `E` if
there exists `S : E ≃L[𝕜] E` such that `HasSum (fun i ↦ bDual i x • a i) (S x)` for all `x`. -/
def IsApproxUnconditionalSchauderFrameFamily (𝕜 : Type*) {ι E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  ∃ S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun i ↦ bDual i x • a i) (S x)

section

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

lemma isApproxUnconditionalSchauderFrameFamily_def :
    IsApproxUnconditionalSchauderFrameFamily 𝕜 a bDual ↔
      ∃ S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun i ↦ bDual i x • a i) (S x) := Iff.rfl

@[simp, grind =] lemma isApproxUnconditionalSchauderFrameFamily_iff :
    IsApproxUnconditionalSchauderFrameFamily 𝕜 a bDual ↔
      ∃ S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun i ↦ bDual i x • a i) (S x) := Iff.rfl

theorem IsUnconditionalSchauderFrameFamily.isApproxUnconditionalSchauderFrameFamily
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) :
    IsApproxUnconditionalSchauderFrameFamily 𝕜 a bDual :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, hf.hasSum⟩

/-- **Dual inversion for approximate unconditional Schauder frames**: if
`HasSum (fun i ↦ bDual i x • a i) (S x)` for `S : E ≃L[𝕜] E`, then `(a, bDual ∘ S⁻¹)` and
`(S⁻¹ ∘ a, bDual)` are unconditional Schauder frame families. -/
theorem isUnconditionalSchauderFrameFamily_of_hasSum_equiv (S : E ≃L[𝕜] E)
    (hS : ∀ x : E, HasSum (fun i ↦ bDual i x • a i) (S x)) :
    IsUnconditionalSchauderFrameFamily 𝕜 a (fun i ↦ (bDual i).comp S.symm.toContinuousLinearMap) ∧
      IsUnconditionalSchauderFrameFamily 𝕜 (fun i ↦ S.symm (a i)) bDual :=
  ⟨(isUnconditionalSchauderFrameFamily_iff ..).2 fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        S.apply_symm_apply] using hS (S.symm x),
   (isUnconditionalSchauderFrameFamily_iff ..).2 fun x ↦ by
      simpa only [ContinuousLinearEquiv.coe_coe, map_smul, S.symm_apply_apply] using
        (hS x).mapL (S.symm : E →L[𝕜] E)⟩

theorem IsApproxUnconditionalSchauderFrameFamily.exists_unconditional_dual
    (hf : IsApproxUnconditionalSchauderFrameFamily 𝕜 a bDual) :
    ∃ G : ι → StrongDual 𝕜 E, IsUnconditionalSchauderFrameFamily 𝕜 a G := by
  obtain ⟨S, hS⟩ := hf; exact ⟨_, (isUnconditionalSchauderFrameFamily_of_hasSum_equiv S hS).1⟩

end

theorem isApproxUnconditionalSchauderFrameFamily_of_norm_sub_id_lt
    {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {a : ι → E}
    {bDual : ι → StrongDual 𝕜 E} (S : E →L[𝕜] E)
    (hS : ∀ x : E, HasSum (fun i ↦ bDual i x • a i) (S x))
    (hnorm : ‖S - ContinuousLinearMap.id 𝕜 E‖ < 1) :
    IsApproxUnconditionalSchauderFrameFamily 𝕜 a bDual := by
  let U : (E →L[𝕜] E)ˣ := Units.oneSub ((1 : E →L[𝕜] E) - S) (by rwa [norm_sub_rev])
  let e : E ≃L[𝕜] E := ContinuousLinearEquiv.ofUnit U
  have he (x : E) : e x = S x := by change ((U : E →L[𝕜] E)) x = S x; simp [U]
  exact ⟨e, fun x ↦ (he x).symm ▸ hS x⟩

theorem isApproxUnconditionalSchauderFrameFamily_of_tsum_norm_sub_lt
    {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {a a' : ι → E}
    {bDual : ι → StrongDual 𝕜 E} (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    (hsum : Summable fun i ↦ ‖bDual i‖ * ‖a' i - a i‖)
    (hlt : ∑' i, ‖bDual i‖ * ‖a' i - a i‖ < 1) :
    IsApproxUnconditionalSchauderFrameFamily 𝕜 a' bDual := by
  have hdiff (x : E) : Summable fun i ↦ bDual i x • (a' i - a i) :=
    .of_norm_bounded (hsum.mul_right ‖x‖) fun i ↦ by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right ((bDual i).le_opNorm x) (norm_nonneg _)).trans_eq (by ring)
  let D : E →L[𝕜] E := LinearMap.mkContinuous
    { toFun x := ∑' i, bDual i x • (a' i - a i)
      map_add' x y := by simp only [map_add, add_smul]; exact (hdiff x).tsum_add (hdiff y)
      map_smul' c x := by
        simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hdiff x).tsum_const_smul c }
    (∑' i, ‖bDual i‖ * ‖a' i - a i‖) fun x ↦ le_of_tendsto' (hdiff x).hasSum.norm fun F ↦
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right ((bDual i).le_opNorm x)
          (norm_nonneg _)).trans_eq (by ring)).trans <|
      (Finset.sum_mul ..).symm.trans_le
        (mul_le_mul_of_nonneg_right (hsum.sum_le_tsum F fun _ _ ↦ by positivity) (norm_nonneg x))
  have hD_norm : ‖D‖ < 1 :=
    (LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun _ ↦ by positivity) _).trans_lt hlt
  refine isApproxUnconditionalSchauderFrameFamily_of_norm_sub_id_lt
    (ContinuousLinearMap.id 𝕜 E + D) (fun x ↦ ?_) (by simpa using hD_norm)
  simpa [D, smul_sub, add_sub_cancel] using (hf.hasSum x).add (hdiff x).hasSum

/-- **Berasategui--Carando seminormalized-dual stabilization**: from a seminormalized unconditional
approximate Schauder frame with an upper `ℓ^r` synthesis bound and a surjective continuous linear
map onto `ℓ^r`, constructs seminormalized dual functionals forming an unconditional Schauder
frame. -/
theorem exists_seminormalized_dual_of_lp_surjection
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) {g : ℕ → E} {gDual : ℕ → StrongDual 𝕜 E}
    (hg_approx : IsApproxUnconditionalSchauderFrameFamily 𝕜 g gDual)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hgc₁ : ∀ j, c₁ ≤ ‖g j‖)
    (Q : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) r) (hQ : Function.Surjective Q) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (F : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ j ∈ F, a j • g j‖ ≤ M * (∑ j ∈ F, ‖a j‖ ^ r.toReal) ^ (1 / r.toReal)) :
    ∃ (G : ℕ → StrongDual 𝕜 E) (δ B : ℝ),
      0 < δ ∧ (∀ j, δ ≤ ‖G j‖ ∧ ‖G j‖ ≤ B) ∧ IsUnconditionalSchauderFrame 𝕜 g G := by
  classical
  obtain ⟨S₀, hS₀⟩ := hg_approx
  let hDual : ℕ → StrongDual 𝕜 E := fun j ↦ (gDual j).comp S₀.symm.toContinuousLinearMap
  have hh_fam := (isUnconditionalSchauderFrameFamily_of_hasSum_equiv S₀ hS₀).1
  have hh_frame : IsUnconditionalSchauderFrame 𝕜 g hDual := hh_fam.toNat
  have hh_bdd (j : ℕ) : ‖hDual j‖ ≤ 2 * schauderFrameConst 𝕜 g hDual / c₁ := by
    have hsmul := opNorm_smulRight_le_two_mul_schauderFrameConst
      hh_frame.isSchauderFrame.bddAbove_opNorm_partialSum j
    have hnorm : ‖hDual j‖ * ‖g j‖ = ‖(hDual j).smulRight (g j)‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (le_div_iff₀ hc₁).2
      ((mul_le_mul_of_nonneg_left (hgc₁ j) (norm_nonneg _)).trans (hnorm.symm ▸ hsmul))
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr
  have hy_summable (y : lp (fun _ : ℕ ↦ 𝕜) r) : Summable fun j ↦ y j • g j := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    let δ₀ : ℝ := (ε / (M + 1)) ^ r.toReal
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 (lp.hasSum_norm hrpos y).summable δ₀
      (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨F₀, fun B hB ↦ ?_⟩
    have hB_sum : ∑ j ∈ B, ‖y j‖ ^ r.toReal < δ₀ :=
      (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hF₀ B hB)
    have hB_root : (∑ j ∈ B, ‖y j‖ ^ r.toReal) ^ (1 / r.toReal) ≤ ε / (M + 1) := by
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hB_sum.le
        (one_div_nonneg.2 hrpos.le)
      rw [one_div] at hpow ⊢
      exact hpow.trans_eq (by dsimp [δ₀]; exact Real.rpow_rpow_inv (by positivity) hrpos.ne')
    calc ‖∑ j ∈ B, y j • g j‖ ≤ M * (∑ j ∈ B, ‖y j‖ ^ r.toReal) ^ (1 / r.toReal) := hM B y
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hB_root hM0
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  have hy_norm (y : lp (fun _ : ℕ ↦ 𝕜) r) : ‖∑' j, y j • g j‖ ≤ M * ‖y‖ := by
    refine le_of_tendsto' (hy_summable y).hasSum.norm fun F ↦ ?_
    have hhas := lp.hasSum_norm hrpos y
    have hF_sum : ∑ j ∈ F, ‖y j‖ ^ r.toReal ≤ ‖y‖ ^ r.toReal := by
      simpa only [hhas.tsum_eq] using
        hhas.summable.sum_le_tsum F fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hF_root : (∑ j ∈ F, ‖y j‖ ^ r.toReal) ^ (1 / r.toReal) ≤ ‖y‖ := by
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hF_sum
        (one_div_nonneg.2 hrpos.le)
      rw [one_div] at hpow ⊢; exact hpow.trans_eq (Real.rpow_rpow_inv (norm_nonneg y) hrpos.ne')
    exact (hM F y).trans (mul_le_mul_of_nonneg_left hF_root hM0)
  let Tg : lp (fun _ : ℕ ↦ 𝕜) r →L[𝕜] E := LinearMap.mkContinuous
    { toFun y := ∑' j, y j • g j
      map_add' y z := by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hy_summable y).tsum_add (hy_summable z)
      map_smul' c y := by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hy_summable y).tsum_const_smul c } M hy_norm
  have hTg_single (j : ℕ) (c : 𝕜) : Tg (lp.single r j c) = c • g j :=
    ((hasSum_ite_eq j (c • g j)).congr_fun fun k ↦ by
      by_cases hk : k = j <;> simp [hk, lp.single_apply]).tsum_eq
  obtain ⟨CQ, hCQpos, hCQ⟩ := ContinuousLinearMap.exists_preimage_norm_le Q hQ
  let q : ℕ → StrongDual 𝕜 E := fun j ↦ (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) r j).comp Q
  have hq_lower (j : ℕ) : CQ⁻¹ ≤ ‖q j‖ := by
    obtain ⟨xj, hQxj, hxj_norm⟩ := hCQ (lp.single r j (1 : 𝕜))
    rw [lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one, mul_one] at hxj_norm
    exact (inv_le_iff_one_le_mul₀ hCQpos).2 <| calc
      (1 : ℝ) = ‖q j xj‖ := by simp [q, hQxj]
      _ ≤ ‖q j‖ * ‖xj‖ := (q j).le_opNorm xj
      _ ≤ ‖q j‖ * CQ := mul_le_mul_of_nonneg_left hxj_norm (norm_nonneg _)
  have hq_upper (j : ℕ) : ‖q j‖ ≤ ‖Q‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) r j).opNorm_le_bound zero_le_one fun y ↦ by
          simpa using lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' y j)
        (norm_nonneg Q)
  let η : ℝ := (2 * (M * ‖Q‖ + 1))⁻¹; have hηpos : 0 < η := by positivity
  let θ_fun : ℕ → 𝕜 := fun j ↦ if ‖hDual j‖ < (η / 2) * CQ⁻¹ then (η : 𝕜) else 0
  have hθ_norm (j : ℕ) : ‖θ_fun j‖ ≤ η := by
    dsimp [θ_fun]; split_ifs
    · rw [RCLike.norm_ofReal, abs_of_pos hηpos]
    · rw [norm_zero]; exact hηpos.le
  let d : ℓ^∞(ℕ, 𝕜) := ⟨θ_fun, memℓp_infty ⟨η, Set.forall_mem_range.2 hθ_norm⟩⟩
  have hd_norm : ‖d‖ ≤ η := lp.norm_le_of_forall_le hηpos.le hθ_norm
  let Eop : E →L[𝕜] E := Tg.comp ((lp.diagonalCLM d).comp Q)
  have hEop_norm : ‖Eop‖ < 1 := by
    have hTg_norm : ‖Tg‖ ≤ M := Tg.opNorm_le_bound hM0 hy_norm
    calc ‖Eop‖ ≤ ‖Tg‖ * ‖(lp.diagonalCLM (p := r) d).comp Q‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Tg‖ * (‖lp.diagonalCLM (p := r) d‖ * ‖Q‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg Tg)
      _ ≤ M * (η * ‖Q‖) := by
          rw [lp.norm_diagonalCLM]
          exact mul_le_mul hTg_norm (mul_le_mul_of_nonneg_right hd_norm (norm_nonneg Q))
            (by positivity) hM0
      _ < 1 := by
          rw [show M * (η * ‖Q‖) = (M * ‖Q‖) / (2 * (M * ‖Q‖ + 1)) from by dsimp [η]; ring,
            div_lt_one (by positivity)]; linarith [mul_nonneg hM0 (norm_nonneg Q)]
  let U : (E →L[𝕜] E)ˣ := Units.oneSub (-Eop) (by simpa using hEop_norm)
  let S : E ≃L[𝕜] E := ContinuousLinearEquiv.ofUnit U
  have hS_eq : (S : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + Eop := by
    change ((U : E →L[𝕜] E)) = ContinuousLinearMap.id 𝕜 E + Eop; simp [U, sub_neg_eq_add]; rfl
  let fDual : ℕ → StrongDual 𝕜 E := fun j ↦ hDual j + θ_fun j • q j
  have hfDual_sum (x : E) : HasSum (fun j ↦ fDual j x • g j) (S x) := by
    have h2 : HasSum (fun j ↦ (θ_fun j * q j x) • g j) (Eop x) :=
      ((lp.hasSum_single hr (lp.diagonalCLM d (Q x))).mapL Tg).congr_fun fun j ↦ by
        rw [hTg_single j, lp.diagonalCLM_apply]; rfl
    have hadd := (hh_frame.hasSum x).add h2
    have hS_x : S x = x + Eop x := by simpa using congrArg (fun L : E →L[𝕜] E ↦ L x) hS_eq
    rw [← hS_x] at hadd
    exact hadd.congr_fun fun j ↦ by simp only [fDual, add_apply, smul_apply, smul_eq_mul, add_smul]
  obtain ⟨hUncond, -⟩ := isUnconditionalSchauderFrameFamily_of_hasSum_equiv S hfDual_sum
  let G : ℕ → StrongDual 𝕜 E := fun j ↦ (fDual j).comp S.symm.toContinuousLinearMap
  let δ : ℝ := ((η / 2) * CQ⁻¹) / (‖(S : E →L[𝕜] E)‖ + 1)
  let B : ℝ := (2 * schauderFrameConst 𝕜 g hDual / c₁ + η * ‖Q‖) * ‖(S.symm : E →L[𝕜] E)‖
  refine ⟨G, δ, B, by positivity, fun j ↦ ⟨?_, ?_⟩, hUncond.toNat⟩
  · have hf_lower : (η / 2) * CQ⁻¹ ≤ ‖fDual j‖ := by
      dsimp [fDual, θ_fun]; split_ifs with hlt
      · calc (η / 2) * CQ⁻¹ = η * CQ⁻¹ - (η / 2) * CQ⁻¹ := by ring
          _ ≤ ‖(η : 𝕜) • q j‖ - ‖hDual j‖ :=
              sub_le_sub (by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hηpos]
                             exact mul_le_mul_of_nonneg_left (hq_lower j) hηpos.le) hlt.le
          _ ≤ ‖hDual j + (η : 𝕜) • q j‖ := by
              simpa only [norm_neg, sub_neg_eq_add, add_comm] using
                norm_sub_norm_le ((η : 𝕜) • q j) (-hDual j)
      · rw [zero_smul 𝕜 (q j), add_zero]; exact not_lt.1 hlt
    have hf_comp : fDual j = (G j).comp (S : E →L[𝕜] E) := by ext x; simp [G]
    exact (div_le_iff₀ (by positivity)).2 <| hf_lower.trans <| by
      rw [hf_comp]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  · have hqterm : ‖θ_fun j • q j‖ ≤ η * ‖Q‖ := by
      rw [norm_smul]; exact mul_le_mul (hθ_norm j) (hq_upper j) (norm_nonneg _) hηpos.le
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add (hh_bdd j) hqterm)) (norm_nonneg _))

end ApproximateAndSeminormalized

/-! ### Non-degenerate `[Nontrivial]` positive and separating witnesses -/

section Witnesses

private theorem lp_two_finset_sum_opNorm_le (𝕜 : Type*) [RCLike 𝕜] (F : Finset ℕ) :
    ‖schauderFrameFinsetSum 𝕜
      (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [schauderFrameFinsetSum_apply, one_mul]; refine lp.norm_mono (by norm_num) fun k ↦ ?_
  have hsum_k : (∑ n ∈ F, (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n x) •
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) k = ∑ n ∈ F, if k = n then x n else 0 := by
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.evalCLM_apply, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [hsum_k]; by_cases hk : k ∈ F
  · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by simp [Ne.symm hnk]) (fun h ↦ absurd hk h)]; simp
  · rw [Finset.sum_eq_zero fun n hn ↦ by simp [show k ≠ n from fun h ↦ hk (h ▸ hn)], norm_zero]
    exact norm_nonneg _

/-- Exact constant `1` and coordinatewise `ℓ^∞`-multiplier action for `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem unconditionalFrameConst_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    unconditionalFrameConst 𝕜
      (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) = 1 ∧
      IsUnconditionalSchauderFrameWith 𝕜
        (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) 1 ∧
      (∀ (c : ℓ^∞(ℕ, 𝕜)) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ),
        unconditionalFrameMultiplier
          (isUnconditionalSchauderFrame_lp_two 𝕜).toFamily c x i = c i * x i) := by
  have hf := isUnconditionalSchauderFrame_lp_two 𝕜
  have : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) := ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
    simpa using congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f 0) h⟩⟩
  refine ⟨le_antisymm
      (by rw [unconditionalFrameConst_def]; exact ciSup_le (lp_two_finset_sum_opNorm_le 𝕜))
      hf.one_le_unconditionalFrameConst,
    (isUnconditionalSchauderFrameWith_iff ..).2 ⟨hf, lp_two_finset_sum_opNorm_le 𝕜⟩, fun c x i ↦ ?_⟩
  have heval := (hasSum_unconditionalFrameMultiplier hf.toFamily c x).mapL
    (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
  have hcongr : (fun n ↦ (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (c n • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n x • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1)) =
      fun n ↦ if n = i then c i * x i else 0 := by
    ext n; by_cases hni : n = i
    · subst hni; simp [lp.single_apply]
    · simp [lp.single_apply, Ne.symm hni, hni]
  rw [hcongr] at heval; exact heval.unique (by simpa [eq_comm] using hasSum_ite_eq i (c i * x i))

/-- Quantitative constant `1` witness for the standard frame on `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem isUnconditionalSchauderFrameWith_euclidean_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsUnconditionalSchauderFrameWith 𝕜
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0)
      (fun n : ℕ ↦ if h : n < 2 then
        (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜)
        else 0) 1 := by
  rw [isUnconditionalSchauderFrameWith_iff]
  refine ⟨isUnconditionalSchauderFrame_euclideanSpace_fin_two 𝕜, fun F ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  rw [schauderFrameFinsetSum_apply, one_mul]
  let f : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun n ↦
    (if h : n < 2 then
      (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜)
      else 0) x •
    (if h : n < 2 then
      (PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) : EuclideanSpace 𝕜 (Fin 2)) else 0)
  have hsub : ∑ k ∈ F, f k = ∑ k ∈ F ∩ Finset.range 2, f k :=
    (Finset.sum_subset Finset.inter_subset_left fun k hk hnk ↦ by
      have hk2 : ¬ k < 2 := fun hlt ↦ hnk (Finset.mem_inter.2 ⟨hk, Finset.mem_range.2 hlt⟩)
      simp only [f, dite_eq_right hk2, zero_apply, smul_zero]).symm
  have hinter : ∑ k ∈ F ∩ Finset.range 2, f k =
      (if 0 ∈ F then f 0 else 0) + (if 1 ∈ F then f 1 else 0) := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_one]
  change ‖∑ k ∈ F, f k‖ ≤ ‖x‖
  rw [hsub, hinter, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  fin_cases j <;> by_cases h0 : 0 ∈ F <;> by_cases h1 : 1 ∈ F <;> simp [f, h0, h1]

/-- Redundant unconditional Schauder frame on `ℝ` admitting a unit `ℓ^∞`-multiplier (`∀ n, ‖c n‖
= 1`) whose multiplier operator vanishes (`unconditionalFrameMultiplier hf.toFamily c = 0`). -/
theorem exists_unit_multiplier_eq_zero_real :
    ∃ (a : ℕ → ℝ) (bDual : ℕ → StrongDual ℝ ℝ) (hf : IsUnconditionalSchauderFrame ℝ a bDual)
      (c : ℓ^∞(ℕ, ℝ)), (∀ n, ‖c n‖ = 1) ∧
        unconditionalFrameMultiplier hf.toFamily c = 0 := by
  let a : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else 0
  let bDual : ℕ → StrongDual ℝ ℝ := fun n ↦
    if n ≤ 1 then ((2 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ ℝ else 0
  have hf : IsUnconditionalSchauderFrame ℝ a bDual := by
    rw [isUnconditionalSchauderFrame_iff]; intro x
    have hsupp : ∀ n ∉ ({0, 1} : Finset ℕ), bDual n x • a n = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [a, bDual, show ¬ n ≤ 1 by omega]
    have hsum : HasSum (fun n ↦ bDual n x • a n)
        (∑ n ∈ ({0, 1} : Finset ℕ), bDual n x • a n) := hasSum_sum_of_ne_finset_zero hsupp
    have heq : ∑ n ∈ ({0, 1} : Finset ℕ), bDual n x • a n = x := by simp [a, bDual]; ring
    exact Eq.subst (motive := fun y ↦ HasSum (fun n ↦ bDual n x • a n) y) heq hsum
  let c : ℓ^∞(ℕ, ℝ) := ⟨fun n ↦ if n = 0 then 1 else -1, memℓp_infty ⟨1, Set.forall_mem_range.2
    fun n ↦ by split_ifs <;> norm_num⟩⟩
  refine ⟨a, bDual, hf, c, fun n ↦ by dsimp [c]; split_ifs <;> norm_num, ?_⟩
  apply ContinuousLinearMap.ext; intro x; simp only [unconditionalFrameMultiplier_apply, zero_apply]
  have hsupp : ∀ n ∉ ({0, 1} : Finset ℕ), c n • bDual n x • a n = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [a, bDual, show ¬ n ≤ 1 by omega]
  rw [tsum_eq_sum hsupp]; simp [c, a, bDual]

/-- Separating witness on `𝕜` (`ℝ` or `ℂ`): a Schauder frame with `a n ≠ 0` everywhere that is
NOT an unconditional Schauder frame and NOT a Besselian pair. -/
theorem exists_schauderFrame_not_unconditional (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (a : ℕ → 𝕜) (bDual : ℕ → StrongDual 𝕜 𝕜),
      (∀ n, a n ≠ 0) ∧ IsSchauderFrame 𝕜 a bDual ∧
        ¬ IsUnconditionalSchauderFrame 𝕜 a bDual ∧ ¬ IsBesselianPair 𝕜 a bDual := by
  let a : ℕ → 𝕜 := fun n ↦
    if n = 0 then 1 else if Odd n then (((n / 2 + 1 : ℕ) : ℝ) : 𝕜)⁻¹
    else -((((n / 2 : ℕ) : ℝ) : 𝕜)⁻¹)
  let bDual : ℕ → StrongDual 𝕜 𝕜 := fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜
  have ha_ne (n : ℕ) : a n ≠ 0 := by
    dsimp [a]; split_ifs with h0 hodd
    · exact one_ne_zero
    · exact inv_ne_zero (RCLike.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)))
    · have hge2 : 2 ≤ n := by
        by_contra hlt; interval_cases n <;> [exact h0 rfl; exact hodd (by decide)]
      exact neg_ne_zero.2 (inv_ne_zero (RCLike.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))))
  have hodd (m : ℕ) : ∑ n ∈ Finset.range (2 * m + 1), a n = 1 := by
    induction m with
    | zero => simp [a]
    | succ m ih =>
        rw [Nat.mul_succ, show 2 * m + 2 + 1 = (2 * m + 1 + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        simp [a, show Odd (2 * m + 1) from ⟨m, rfl⟩,
          show ¬ Odd (2 * m + 2) from fun ⟨k, hk⟩ ↦ by omega,
          show (2 * m + 1) / 2 = m by omega, show (2 * m + 2) / 2 = m + 1 by omega]
  have hf : IsSchauderFrame 𝕜 a bDual := by
    rw [isSchauderFrame_iff]; intro x
    have hdiff (N : ℕ) : ‖(∑ n ∈ Finset.range N, bDual n x • a n) - x‖ ≤
        3 * ‖x‖ / ((N : ℝ) + 1) := by
      have hfactor : ∑ n ∈ Finset.range N, bDual n x • a n = (∑ n ∈ Finset.range N, a n) * x := by
        simp only [bDual, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ mul_comm x (a n)
      rw [hfactor]; rcases N with _ | N
      · simp; linarith [norm_nonneg x]
      · rcases Nat.even_or_odd (N + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm0 : m ≠ 0 := by omega
          have heq : N + 1 = 2 * (m - 1) + 1 + 1 := by omega
          rw [heq, Finset.sum_range_succ, hodd (m - 1)]
          have hodd' : Odd (2 * (m - 1) + 1) := ⟨m - 1, rfl⟩
          have hd : (2 * (m - 1) + 1) / 2 = m - 1 := by omega
          simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hodd', hd,
            add_mul, one_mul, add_sub_cancel_left, norm_mul, norm_inv, RCLike.norm_ofReal]
          have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
          have hm_cast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast (by omega : m - 1 + 1 = m)
          rw [hm_cast, abs_of_pos hpos, inv_mul_eq_div]
          have hmN : (2 * ((m - 1 : ℕ) : ℝ) + 1 + 1 + 1 : ℝ) ≤ 3 * (m : ℝ) := by
            exact_mod_cast (by omega : 2 * (m - 1) + 1 + 1 + 1 ≤ 3 * m)
          have hle := div_le_div_of_nonneg_left
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 3) (norm_nonneg x))
            (by positivity : (0 : ℝ) < 2 * ((m - 1 : ℕ) : ℝ) + 1 + 1 + 1) hmN
          have heq3 : ‖x‖ / (m : ℝ) = 3 * ‖x‖ / (3 * (m : ℝ)) := by field_simp
          push_cast; linarith
        · rw [hm, hodd m, one_mul, sub_self, norm_zero]; positivity
    have herr : Tendsto (fun N : ℕ ↦ 3 * ‖x‖ / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (squeeze_zero_norm hdiff herr).add (tendsto_const_nhds (x := x))
  have hnot_uncond : ¬ IsUnconditionalSchauderFrame 𝕜 a bDual := by
    intro hu
    have hre : Summable (fun k : ℕ ↦ RCLike.re (bDual (2 * k + 1) 1 • a (2 * k + 1))) :=
      (((hu.summable 1).comp_injective fun i j h ↦ by omega).hasSum.mapL
        (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)).summable
    have heq : (fun k : ℕ ↦ RCLike.re (bDual (2 * k + 1) 1 • a (2 * k + 1))) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      ext k; simp only [a, bDual, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show Odd (2 * k + 1) from ⟨k, rfl⟩, show (2 * k + 1) / 2 = k by omega,
        ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, one_mul, ← RCLike.ofReal_inv,
        RCLike.ofReal_re]
    rw [heq] at hre; exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hre)
  have hnot_bess : ¬ IsBesselianPair 𝕜 a bDual := by
    intro hB
    have hs := hB.summable_smul_of_isWeaklySeqComplete
      (isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
        (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := 𝕜) (E := 𝕜)))
    refine hnot_uncond (isUnconditionalSchauderFrame_iff.2 fun x ↦ ?_)
    have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 x) := by
      simpa only [schauderFramePartialSum_apply] using hf.tendsto_partialSum x
    exact Eq.subst (motive := fun y ↦ HasSum (fun n ↦ bDual n x • a n) y)
      (tendsto_nhds_unique (hs x).hasSum.tendsto_sum_nat hlim) (hs x).hasSum
  exact ⟨a, bDual, ha_ne, hf, hnot_uncond, hnot_bess⟩

end Witnesses

end NormedSpace
