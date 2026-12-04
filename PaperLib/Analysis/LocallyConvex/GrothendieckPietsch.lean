/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Grothendieck–Pietsch Nuclearity Criterion and Grothendieck's $\pi = \varepsilon$ Theorem

This module establishes the Grothendieck–Pietsch nuclearity criterion for generalized
$\ell$-Köthe echelon spaces (`KoetheSpace 𝕜 L a`), the full equivalence for positive
$\ell^1$-Köthe spaces, separation witnesses (`rapidlyDecreasingMatrix` vs. `constOneMatrix`), and
Grothendieck's coincidence theorem $\pi = \varepsilon$ for nuclear spaces.

## Main declarations

- `KoetheSpace.isNuclearSpace_of_isGrothendieckPietsch`: every $\ell$-Köthe space
  `KoetheSpace 𝕜 L a` over a solid Banach sequence space `L` whose Köthe matrix `a` satisfies
  the Grothendieck–Pietsch condition is a nuclear space.
- `KoetheSpace.isNuclearSpace_lp_one_iff`: for a positive Köthe matrix `a`, the $\ell^1$-Köthe
  space `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a` is nuclear if and only if `a` satisfies
  `IsGrothendieckPietsch a` (equivalently, for each `k` there exists `m ≥ k` with
  `Summable (fun n ↦ a n k / a n m)`).
- `KoetheSpace.isNuclearSpace_rapidlyDecreasing`: positive witness showing that for every solid
  Banach sequence space `L`, `KoetheSpace 𝕜 L rapidlyDecreasingMatrix` is a nontrivial nuclear
  Fréchet space with the SCBS property.
- `KoetheSpace.not_isNuclearSpace_lp_one_constOne`: negative witness showing that
  `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) constOneMatrix` is nontrivial and not nuclear.
- `IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor`: Grothendieck's $\pi = \varepsilon$
  seminorm domination theorem — on any nuclear space `E`, every continuous projective
  cross-seminorm `p.projectiveTensor r` on `E ⊗[𝕜] F` is bounded by `C * (q.injectiveTensor r)`
  for some continuous seminorm `q ≥ p` on `E` and `C ≥ 0`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal TensorProduct

/-! ### Grothendieck–Pietsch nuclearity criterion for Köthe spaces -/

namespace KoetheSpace

section Sufficiency

variable {𝕜 L : Type*} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]

/-- **Grothendieck–Pietsch sufficiency for general $\ell$-Köthe spaces**: if `a` is a Köthe
matrix satisfying `IsGrothendieckPietsch a`, then `KoetheSpace 𝕜 L a` is nuclear over `𝕜`. -/
theorem isNuclearSpace_of_isGrothendieckPietsch {a : ℕ → ℕ → ℝ}
    (ha : IsKoetheMatrix a) (hgp : IsGrothendieckPietsch a) :
    IsNuclearSpace 𝕜 (KoetheSpace 𝕜 L a) := by
  classical
  refine IsNuclearSpace.of_withSeminorms (withSeminorms 𝕜 L a)
    (monotone_seminorm 𝕜 L ha).directed_le fun k ↦ ?_
  obtain ⟨m, hkm, d, hd_nonneg, hd_sum, hle⟩ := hgp k
  have hkm_sem : seminorm 𝕜 L a k ≤ (1 : ℝ≥0) • seminorm 𝕜 L a m := by
    rw [one_smul]; exact monotone_seminorm 𝕜 L ha hkm
  refine ⟨m, 1, hkm_sem, ?_⟩
  let eL : ℕ → L := fun n ↦ IsSolidBanachSequenceSpace.single 𝕜 L n
  have heL_pos : ∀ n, 0 < ‖eL n‖ := fun n ↦
    IsSolidBanachSequenceSpace.norm_single_pos (𝕜 := 𝕜) (L := L) n
  let ψ : ℕ → KoetheSpace 𝕜 L a →ₗ[𝕜] 𝕜 := fun n ↦
    if 0 < a n m then
      { toFun := fun x ↦ (a n m : 𝕜) * x n * (‖eL n‖ : 𝕜)
        map_add' := fun x y ↦ by simp only [coe_add]; ring
        map_smul' := fun c x ↦ by simp only [coe_smul, smul_eq_mul, RingHom.id_apply]; ring }
    else 0
  have hψ_bound : ∀ n (x : KoetheSpace 𝕜 L a),
      ‖ψ n x‖ ≤ 1 * seminorm 𝕜 L a m x := fun n x ↦ by
    rw [one_mul]; dsimp only [ψ]; split_ifs with hpos
    · change ‖(a n m : 𝕜) * x n * (‖eL n‖ : 𝕜)‖ ≤ ‖weightMap 𝕜 L a m x‖
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        ← weightMap_apply_coord 𝕜 L a m x n]
      exact IsSolidBanachSequenceSpace.norm_apply_mul_norm_single_le (weightMap 𝕜 L a m x) n
    · simp
  let f : ℕ → StrongDual 𝕜 (seminorm 𝕜 L a m).LocalCompletion := fun n ↦
    (seminorm 𝕜 L a m).localCompletionLift (ψ n) 1 (hψ_bound n)
  have hf_norm : ∀ n, ‖f n‖ ≤ 1 := fun n ↦
    (seminorm 𝕜 L a m).norm_localCompletionLift_le (ψ n) 1 zero_le_one (hψ_bound n)
  let c : ℕ → 𝕜 := fun n ↦
    if 0 < a n m then ((a n m * ‖eL n‖ : ℝ) : 𝕜)⁻¹ else 0
  let y : ℕ → (seminorm 𝕜 L a k).LocalCompletion := fun n ↦
    (seminorm 𝕜 L a k).toLocalCompletion (c n • single 𝕜 L a n)
  have hy_norm : ∀ n, ‖y n‖ ≤ d n := fun n ↦ by
    rw [Seminorm.norm_toLocalCompletion, map_smul_eq_mul, seminorm_single,
      abs_of_nonneg (ha.nonneg n k)]
    dsimp only [c]; split_ifs with hpos
    · have hprod_pos : 0 < a n m * ‖eL n‖ := mul_pos hpos (heL_pos n)
      rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hprod_pos, inv_mul_eq_div,
        div_le_iff₀ hprod_pos]
      have hmul : a n k * ‖eL n‖ ≤ d n * (a n m * ‖eL n‖) := by
        calc a n k * ‖eL n‖ ≤ (d n * a n m) * ‖eL n‖ :=
              mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)
          _ = d n * (a n m * ‖eL n‖) := by ring
      simpa only [eL] using hmul
    · rw [norm_zero, zero_mul]; exact hd_nonneg n
  have hfy_sum : Summable (fun n ↦ ‖f n‖ * ‖y n‖) :=
    hd_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      calc ‖f n‖ * ‖y n‖ ≤ 1 * d n :=
            mul_le_mul (hf_norm n) (hy_norm n) (norm_nonneg _) zero_le_one
        _ = d n := one_mul _
  rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
  refine ⟨f, y, hfy_sum, fun u ↦ ?_⟩
  let op : ℕ → (seminorm 𝕜 L a m).LocalCompletion →L[𝕜]
      (seminorm 𝕜 L a k).LocalCompletion := fun n ↦ (f n).smulRight (y n)
  have hop_sum : Summable (fun n ↦ ‖op n‖) :=
    hfy_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      dsimp only [op]
      rw [ContinuousLinearMap.norm_smulRight_apply]
  have hS_eq : ∑' n, op n = Seminorm.localLinking hkm_sem := by
    ext v
    induction v using (seminorm 𝕜 L a m).localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (∑' n, op n).continuous (Seminorm.localLinking hkm_sem).continuous
    | ih x =>
      have hhas_S : HasSum (fun n ↦ f n ((seminorm 𝕜 L a m).toLocalCompletion x) • y n)
          ((∑' n, op n) ((seminorm 𝕜 L a m).toLocalCompletion x)) := by
        have h1 := (ContinuousLinearMap.apply 𝕜 (seminorm 𝕜 L a k).LocalCompletion
          ((seminorm 𝕜 L a m).toLocalCompletion x)).hasSum hop_sum.of_norm.hasSum
        simpa only [ContinuousLinearMap.apply_apply, op,
          ContinuousLinearMap.smulRight_apply] using h1
      have hhas_link : Tendsto
          (fun N ↦ ∑ n ∈ Finset.range N,
            f n ((seminorm 𝕜 L a m).toLocalCompletion x) • y n)
          atTop (𝓝 ((seminorm 𝕜 L a k).toLocalCompletion x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have htail : Tendsto
            (fun N ↦ (∑' j, d (j + N)) * seminorm 𝕜 L a m x) atTop (𝓝 0) := by
          simpa only [zero_mul] using
            (tendsto_sum_nat_add d).mul_const (seminorm 𝕜 L a m x)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail
        let sN : KoetheSpace 𝕜 L a :=
          ∑ n ∈ Finset.range N, (ψ n x * c n) • single 𝕜 L a n
        have hsN_map : (seminorm 𝕜 L a k).toLocalCompletion sN =
            ∑ n ∈ Finset.range N, f n ((seminorm 𝕜 L a m).toLocalCompletion x) • y n := by
          simp only [sN, map_sum, LinearMap.map_smul, y, f,
            Seminorm.localCompletionLift_apply_toLocalCompletion, smul_smul]
        rw [← hsN_map, norm_sub_rev, ← map_sub, Seminorm.norm_toLocalCompletion]
        set tN : ℝ := ∑' j, d (j + N)
        have htN_nonneg : 0 ≤ tN := tsum_nonneg fun _ ↦ hd_nonneg _
        have hcoord : ∀ n, ‖weightMap 𝕜 L a k (x - sN) n‖ ≤
            ‖(tN : 𝕜) • weightMap 𝕜 L a m x n‖ := fun n ↦ by
          rw [smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg htN_nonneg,
            weightMap_apply_coord, weightMap_apply_coord, coe_sub]
          by_cases hn : n < N
          · have hterm_n : sN n = if 0 < a n m then x n else 0 := by
              simp only [sN, coe_sum, coe_smul, smul_eq_mul, single_apply, mul_ite, mul_one,
                mul_zero, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hn]
              dsimp only [ψ, c]; split_ifs with hpos
              · have hne : ((a n m * ‖eL n‖ : ℝ) : 𝕜) ≠ 0 :=
                  RCLike.ofReal_ne_zero.mpr (mul_pos hpos (heL_pos n)).ne'
                have hcast : ((a n m * ‖eL n‖ : ℝ) : 𝕜) =
                    (a n m : 𝕜) * (‖eL n‖ : 𝕜) := by push_cast; rfl
                rw [hcast] at hne ⊢
                calc (a n m : 𝕜) * x n * (‖eL n‖ : 𝕜) *
                        ((a n m : 𝕜) * (‖eL n‖ : 𝕜))⁻¹
                    = x n * (((a n m : 𝕜) * (‖eL n‖ : 𝕜)) *
                        ((a n m : 𝕜) * (‖eL n‖ : 𝕜))⁻¹) := by ring
                  _ = x n := by rw [mul_inv_cancel₀ hne, mul_one]
              · simp
            rw [hterm_n]
            split_ifs with hpos
            · rw [sub_self, mul_zero, norm_zero]
              exact mul_nonneg htN_nonneg (norm_nonneg _)
            · have ham0 : a n m = 0 := le_antisymm (not_lt.mp hpos) (ha.nonneg n m)
              have hak0 : a n k = 0 := by
                have h1 := hle n; rw [ham0, mul_zero] at h1
                exact le_antisymm h1 (ha.nonneg n k)
              rw [hak0, RCLike.ofReal_zero, zero_mul, norm_zero]
              exact mul_nonneg htN_nonneg (norm_nonneg _)
          · have hsN0 : sN n = 0 := by
              simp only [sN, coe_sum, coe_smul, smul_eq_mul, single_apply, mul_ite, mul_one,
                mul_zero, Finset.sum_ite_eq, Finset.mem_range, ite_eq_right hn]
            rw [hsN0, sub_zero, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg (ha.nonneg n k), abs_of_nonneg (ha.nonneg n m), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hd_le_tN : d n ≤ tN := by
              have hsumN : Summable (fun j ↦ d (j + N)) := (summable_nat_add_iff N).mpr hd_sum
              have hsub : n - N + N = n := Nat.sub_add_cancel (not_lt.mp hn)
              have hle' := hsumN.le_tsum (n - N) (fun j _ ↦ hd_nonneg (j + N))
              rwa [hsub] at hle'
            exact (hle n).trans (mul_le_mul_of_nonneg_right hd_le_tN (ha.nonneg n m))
        obtain ⟨z, hz, hz_norm⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := 𝕜)
          ((tN : 𝕜) • weightMap 𝕜 L a m x)
          (fun n ↦ weightMap 𝕜 L a k (x - sN) n) fun n ↦ by
            simpa only [IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜), smul_eq_mul]
              using hcoord n
        rw [← norm_weightMap_apply, ← IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) z _ hz]
        refine hz_norm.trans_eq ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg htN_nonneg, norm_weightMap_apply]
      rw [Seminorm.localLinking_apply_toLocalCompletion]
      exact tendsto_nhds_unique hhas_S.tendsto_sum_nat hhas_link
  have hhas_u : HasSum (fun n ↦ f n u • y n) ((∑' n, op n) u) := by
    have h1 := (ContinuousLinearMap.apply 𝕜 (seminorm 𝕜 L a k).LocalCompletion u).hasSum
      hop_sum.of_norm.hasSum
    simpa only [ContinuousLinearMap.apply_apply, op,
      ContinuousLinearMap.smulRight_apply] using h1
  rwa [hS_eq] at hhas_u

end Sufficiency

section L1Equivalence

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem norm_single_lp_one (n : ℕ) :
    ‖IsSolidBanachSequenceSpace.single 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) n‖ = 1 := by
  have hsq : IsSolidBanachSequenceSpace.single 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) n =
      lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜) :=
    IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun j ↦ by
      by_cases hj : j = n
      · subst hj
        rw [IsSolidBanachSequenceSpace.single_apply_self]
        exact (lp.single_apply_self (E := fun _ : ℕ ↦ 𝕜) 1 j (1 : 𝕜)).symm
      · rw [IsSolidBanachSequenceSpace.single_apply_ne hj]
        exact (lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜) hj).symm
  rw [hsq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one]

/-- **Grothendieck–Pietsch equivalence for positive $\ell^1$-Köthe spaces**: for a positive
Köthe matrix `a`, `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a` is nuclear if and only if `a`
satisfies `IsGrothendieckPietsch a`. -/
theorem isNuclearSpace_lp_one_iff {a : ℕ → ℕ → ℝ} (ha : IsPositiveKoetheMatrix a) :
    IsNuclearSpace 𝕜 (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a) ↔
      IsGrothendieckPietsch a := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  refine ⟨fun hnuc ↦ ?_, isNuclearSpace_of_isGrothendieckPietsch ha.isKoetheMatrix⟩
  rw [isGrothendieckPietsch_iff_summable_div ha.pos]
  intro k
  have hp_cont : Continuous (seminorm 𝕜 L a k) :=
    (withSeminorms 𝕜 L a).continuous_seminorm k
  obtain ⟨q, hq_cont, hpk_q, hlink_nuc⟩ :=
    hnuc.exists_le_mem_nuclearOperators (seminorm 𝕜 L a k) hp_cont
  obtain ⟨s, C, -, hq_le⟩ := Seminorm.bound_of_continuous (withSeminorms 𝕜 L a) q hq_cont
  let m : ℕ := max k (s.sup id)
  have hkm : k ≤ m := le_max_left _ _
  have hqm : q ≤ C • seminorm 𝕜 L a m := fun x ↦ by
    refine (hq_le x).trans ?_
    change (C : ℝ) * (s.sup (seminorm 𝕜 L a)) x ≤ (C : ℝ) * seminorm 𝕜 L a m x
    refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
    exact Finset.sup_le (fun j hj ↦ monotone_seminorm 𝕜 L ha.isKoetheMatrix
      ((Finset.le_sup (f := id) hj).trans (le_max_right k _))) x
  have hpkm : seminorm 𝕜 L a k ≤ C • seminorm 𝕜 L a m := fun x ↦ (hpk_q x).trans (hqm x)
  have hfac : Seminorm.localLinking hpkm =
      (Seminorm.localLinkingOfLe hpk_q).comp (Seminorm.localLinking hqm) :=
    (Seminorm.localLinking_comp (C₁ := 1) (C₂ := C) (C₃ := C)
      (by simpa only [one_smul] using hpk_q) hqm hpkm).symm
  have hlink_km_nuc : Seminorm.localLinking hpkm ∈
      TauCeti.nuclearOperators 𝕜 (seminorm 𝕜 L a m).LocalCompletion
        (seminorm 𝕜 L a k).LocalCompletion := by
    rw [hfac]; exact TauCeti.comp_right_mem_nuclearOperators hlink_nuc _
  obtain ⟨f, y, hfy_sum, hT⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hlink_km_nuc
  let Ik : (seminorm 𝕜 L a k).LocalCompletion →L[𝕜] L :=
    (seminorm 𝕜 L a k).localCompletionLift (weightMapLM 𝕜 L a k) 1 fun x ↦ by simp
  have hIk_norm : ∀ u, ‖Ik u‖ = ‖u‖ := fun u ↦ by
    induction u using (seminorm 𝕜 L a k).localCompletionInduction with
    | hclosed => exact isClosed_eq (continuous_norm.comp Ik.continuous) continuous_norm
    | ih x => simp [Ik]
  have hr_sum : ∀ n : ℕ, Summable (fun r ↦ ‖f r‖ * ‖Ik (y r) n‖) := fun n ↦
    hfy_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hle1 := IsSolidBanachSequenceSpace.norm_apply_mul_norm_single_le (Ik (y r)) n
      rwa [norm_single_lp_one (𝕜 := 𝕜) n, mul_one, hIk_norm] at hle1
  have hterm_le : ∀ n : ℕ,
      a n k / a n m ≤ ∑' r, ‖f r‖ * ‖Ik (y r) n‖ := fun n ↦ by
    let en : KoetheSpace 𝕜 L a := single 𝕜 L a n
    have hnorm_en_m : ‖(seminorm 𝕜 L a m).toLocalCompletion en‖ = a n m := by
      rw [Seminorm.norm_toLocalCompletion, seminorm_single, abs_of_pos (ha.pos n m),
        norm_single_lp_one (𝕜 := 𝕜) n, mul_one]
    have hIk_link : Ik (Seminorm.localLinking hpkm ((seminorm 𝕜 L a m).toLocalCompletion en)) =
        weightMap 𝕜 L a k en := by
      rw [Seminorm.localLinking_apply_toLocalCompletion]
      exact (seminorm 𝕜 L a k).localCompletionLift_apply_toLocalCompletion _ 1 _ en
    have hcoord_eval : HasSum
        (fun r ↦ f r ((seminorm 𝕜 L a m).toLocalCompletion en) * Ik (y r) n)
        (a n k : 𝕜) := by
      have h1 := ((IsSolidBanachSequenceSpace.evalCLM 𝕜 L n).comp Ik).hasSum
        (hT ((seminorm 𝕜 L a m).toLocalCompletion en))
      have hval : ((IsSolidBanachSequenceSpace.evalCLM 𝕜 L n).comp Ik)
          (Seminorm.localLinking hpkm ((seminorm 𝕜 L a m).toLocalCompletion en)) =
          (a n k : 𝕜) := by
        simp only [ContinuousLinearMap.comp_apply, hIk_link,
          IsSolidBanachSequenceSpace.evalCLM_apply, weightMap_apply_coord, en,
          single_apply_self, mul_one]
      rw [hval] at h1
      refine h1.congr_fun fun r ↦ ?_
      rw [map_smul, ContinuousLinearMap.comp_apply, IsSolidBanachSequenceSpace.evalCLM_apply,
        smul_eq_mul]
      rfl
    have hnorm_sum : Summable (fun r ↦
        ‖f r ((seminorm 𝕜 L a m).toLocalCompletion en) * Ik (y r) n‖) :=
      ((hr_sum n).mul_right (a n m)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ by
        rw [norm_mul]
        calc ‖f r ((seminorm 𝕜 L a m).toLocalCompletion en)‖ * ‖Ik (y r) n‖
            ≤ (‖f r‖ * a n m) * ‖Ik (y r) n‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              simpa only [hnorm_en_m] using
                (f r).le_opNorm ((seminorm 𝕜 L a m).toLocalCompletion en)
          _ = ‖f r‖ * ‖Ik (y r) n‖ * a n m := by ring
    have hbound : a n k ≤ a n m * ∑' r, ‖f r‖ * ‖Ik (y r) n‖ := by
      calc a n k = ‖(a n k : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos (ha.pos n k)]
        _ = ‖∑' r, f r ((seminorm 𝕜 L a m).toLocalCompletion en) * Ik (y r) n‖ := by
            rw [hcoord_eval.tsum_eq]
        _ ≤ ∑' r, ‖f r ((seminorm 𝕜 L a m).toLocalCompletion en) * Ik (y r) n‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' r, a n m * (‖f r‖ * ‖Ik (y r) n‖) := by
            refine hnorm_sum.tsum_le_tsum (fun r ↦ ?_) ((hr_sum n).mul_left (a n m))
            rw [norm_mul]
            calc ‖f r ((seminorm 𝕜 L a m).toLocalCompletion en)‖ * ‖Ik (y r) n‖
                ≤ (‖f r‖ * a n m) * ‖Ik (y r) n‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  simpa only [hnorm_en_m] using
                    (f r).le_opNorm ((seminorm 𝕜 L a m).toLocalCompletion en)
              _ = a n m * (‖f r‖ * ‖Ik (y r) n‖) := by ring
        _ = a n m * ∑' r, ‖f r‖ * ‖Ik (y r) n‖ := tsum_mul_left
    exact (div_le_iff₀ (ha.pos n m)).mpr (by simpa only [mul_comm] using hbound)
  refine ⟨m, hkm, summable_of_sum_range_le (c := ∑' r, ‖f r‖ * ‖y r‖)
    (fun n ↦ div_nonneg (ha.pos n k).le (ha.pos n m).le) fun N ↦ ?_⟩
  calc ∑ n ∈ Finset.range N, a n k / a n m
      ≤ ∑ n ∈ Finset.range N, ∑' r, ‖f r‖ * ‖Ik (y r) n‖ :=
        Finset.sum_le_sum fun n _ ↦ hterm_le n
    _ = ∑' r, ∑ n ∈ Finset.range N, ‖f r‖ * ‖Ik (y r) n‖ :=
        (Summable.tsum_finsetSum fun n _ ↦ hr_sum n).symm
    _ ≤ ∑' r, ‖f r‖ * ‖y r‖ := by
        refine (summable_sum fun n _ ↦ hr_sum n).tsum_le_tsum (fun r ↦ ?_) hfy_sum
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← hIk_norm (y r)]
        exact ((lp.hasSum_norm_one (Ik (y r))).summable.sum_le_tsum (Finset.range N)
          (fun _ _ ↦ norm_nonneg _)).trans_eq (lp.hasSum_norm_one (Ik (y r))).tsum_eq

end L1Equivalence

section Witnesses

variable (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]

/-- Positive nontrivial witness: for every solid Banach sequence space `L`, the rapidly
decreasing Köthe space `KoetheSpace 𝕜 L rapidlyDecreasingMatrix` is a nontrivial nuclear
Fréchet space with the SCBS property. -/
theorem isNuclearSpace_rapidlyDecreasing :
    Nontrivial (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) ∧
      IsNuclearSpace 𝕜 (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) ∧
      IsFrechetSpace 𝕜 (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) ∧
      HasSCBS 𝕜 (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) :=
  let ⟨hnt, hfr, hscbs⟩ := isFrechetSpace_and_hasSCBS_rapidlyDecreasing 𝕜 L
  ⟨hnt,
    isNuclearSpace_of_isGrothendieckPietsch isKoetheMatrix_rapidlyDecreasingMatrix
      isGrothendieckPietsch_rapidlyDecreasingMatrix,
    hfr, hscbs⟩

/-- Negative nontrivial witness: `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) constOneMatrix` is
nontrivial and not nuclear. -/
theorem not_isNuclearSpace_lp_one_constOne :
    Nontrivial (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) constOneMatrix) ∧
      ¬ IsNuclearSpace 𝕜 (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) constOneMatrix) := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  refine ⟨⟨⟨single 𝕜 L constOneMatrix 0, 0, fun h ↦ ?_⟩⟩, ?_⟩
  · have h0 := congrArg (fun z : KoetheSpace 𝕜 L constOneMatrix ↦ z 0) h
    simp at h0
  · rw [isNuclearSpace_lp_one_iff isPositiveKoetheMatrix_constOneMatrix]
    exact not_isGrothendieckPietsch_constOneMatrix

end Witnesses

end KoetheSpace

/-! ### Grothendieck's $\pi = \varepsilon$ theorem -/

section GrothendieckPiEpsilon

/-- **Grothendieck's $\pi = \varepsilon$ theorem**: if `E` is a nuclear topological vector space
over `[RCLike 𝕜]`, then for every continuous seminorm `p` on `E` and every seminorm `r` on a
`𝕜`-vector space `F`, there exist a continuous seminorm `q ≥ p` on `E` and a constant `C ≥ 0`
such that `p.projectiveTensor r ≤ C * (q.injectiveTensor r)` on `E ⊗[𝕜] F`. -/
theorem IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor
    {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [hE : IsNuclearSpace 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {p : Seminorm 𝕜 E} (hp : Continuous p) (r : Seminorm 𝕜 F) :
    ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (_ : p ≤ q) (C : ℝ) (_ : 0 ≤ C),
      ∀ z : E ⊗[𝕜] F, (p.projectiveTensor r) z ≤ C * (q.injectiveTensor r) z := by
  obtain ⟨q, hq_cont, hpq, hnuc⟩ := hE.exists_le_mem_nuclearOperators p hp
  obtain ⟨f, y, hfy_sum, hT⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnuc
  let Λ : ℝ := ∑' n, ‖f n‖ * ‖y n‖
  have hΛ_nonneg : 0 ≤ Λ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨q, hq_cont, hpq, Λ, hΛ_nonneg, fun z ↦ ?_⟩
  obtain ⟨m, x, w, hz_eq⟩ : ∃ (m : ℕ) (x : Fin m → E) (w : Fin m → F),
      ∑ j : Fin m, x j ⊗ₜ[𝕜] w j = z := by
    obtain ⟨m, x, w, hxw, -⟩ :=
      Seminorm.exists_sum_tmul_eq_of_projectiveTensor_lt (p := p) (q := r)
        (lt_add_one ((p.projectiveTensor r) z))
    exact ⟨m, x, w, hxw⟩
  let φ : ℕ → StrongDual 𝕜 q.Pre := fun n ↦
    ((f n).toLinearMap.comp (q.toLocalCompletion.comp q.ofPre.toLinearMap)).mkContinuous ‖f n‖
      fun a ↦ by
        change ‖f n (q.toLocalCompletion a.toCarrier)‖ ≤ ‖f n‖ * ‖a‖
        simpa only [Seminorm.norm_toLocalCompletion, Seminorm.Pre.norm_def] using
          (f n).le_opNorm (q.toLocalCompletion a.toCarrier)
  have hφ_apply : ∀ n (a : E), φ n (q.toPre a) = f n (q.toLocalCompletion a) := fun _ _ ↦ rfl
  have hφ_norm : ∀ n, ‖φ n‖ ≤ ‖f n‖ := fun n ↦
    LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  let v : ℕ → F := fun n ↦ ∑ j : Fin m, f n (q.toLocalCompletion (x j)) • w j
  have hv_le : ∀ n, r (v n) ≤ ‖f n‖ * (q.injectiveTensor r) z := fun n ↦ by
    have hcontract : TensorProduct.contractStrongDual 𝕜 q.Pre r.Pre
        (TensorProduct.congr q.toPre r.toPre z) (φ n) = r.toPre (v n) := by
      rw [← hz_eq]
      simp only [map_sum, TensorProduct.congr_tmul, FunLike.coe_sum,
        Finset.sum_apply, TensorProduct.contractStrongDual_tmul, hφ_apply, v,
        LinearEquiv.map_smul]
    calc r (v n) = ‖r.toPre (v n)‖ := (Seminorm.norm_toPre r (v n)).symm
      _ = ‖TensorProduct.contractStrongDual 𝕜 q.Pre r.Pre
            (TensorProduct.congr q.toPre r.toPre z) (φ n)‖ := by rw [hcontract]
      _ ≤ (q.injectiveTensor r) z * ‖φ n‖ :=
            TensorProduct.norm_contractStrongDual_apply_le _ (φ n)
      _ ≤ (q.injectiveTensor r) z * ‖f n‖ :=
            mul_le_mul_of_nonneg_left (hφ_norm n) (apply_nonneg _ _)
      _ = ‖f n‖ * (q.injectiveTensor r) z := mul_comm _ _
  let M : ℝ := ∑ j : Fin m, q (x j) * r (w j)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * ((q.injectiveTensor r) z + M + 1))
  have hdenom_pos : 0 < 2 * ((q.injectiveTensor r) z + M + 1) := by
    have h0 : 0 ≤ (q.injectiveTensor r) z := apply_nonneg _ _
    linarith
  have hδ_pos : 0 < δ := div_pos hε hdenom_pos
  have happrox : ∀ n : ℕ, ∃ u : E,
      ‖p.toLocalCompletion u - y n‖ <
        δ * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1) := fun n ↦ by
    have hr_pos : 0 < δ * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1) := by positivity
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp p.denseRange_toLocalCompletion (y n) _ hr_pos
    exact ⟨u, by simpa only [dist_eq_norm, norm_sub_rev] using hu⟩
  choose u hu using happrox
  have hpu_le : ∀ n,
      p (u n) ≤ ‖y n‖ + δ * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1) := fun n ↦ by
    have htri := norm_le_norm_sub_add (p.toLocalCompletion (u n)) (y n)
    rw [Seminorm.norm_toLocalCompletion] at htri
    linarith [hu n]
  have hgeom_sum : Summable (fun n : ℕ ↦ δ * (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_nat_add_iff 1).mpr ((summable_geometric_two).mul_left δ)
  have hgeom_tsum : ∑' n : ℕ, δ * (1 / 2 : ℝ) ^ (n + 1) = δ := by
    calc ∑' n : ℕ, δ * (1 / 2 : ℝ) ^ (n + 1)
        = δ * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := by
            simp only [pow_succ, tsum_mul_left]
      _ = δ := by rw [tsum_mul_right, tsum_geometric_two]; ring
  have hgeom_partial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, δ * (1 / 2 : ℝ) ^ (n + 1) ≤ δ := fun N ↦
    (hgeom_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq hgeom_tsum
  have hrem_tendsto :
      Tendsto (fun N : ℕ ↦ ∑' k, ‖f (k + N)‖ * ‖y (k + N)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n ↦ ‖f n‖ * ‖y n‖)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' k, ‖f (k + N)‖ * ‖y (k + N)‖ < δ := by
    have hev := hrem_tendsto.eventually (Iio_mem_nhds hδ_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, hN N le_rfl⟩
  let zN : E ⊗[𝕜] F := ∑ n ∈ Finset.range N, u n ⊗ₜ[𝕜] v n
  have hzN_le : (p.projectiveTensor r) zN ≤ (Λ + δ) * (q.injectiveTensor r) z := by
    calc (p.projectiveTensor r) zN
        ≤ ∑ n ∈ Finset.range N, p (u n) * r (v n) :=
          Seminorm.projectiveTensor_le_sum p r (Finset.range N) u v rfl
      _ ≤ ∑ n ∈ Finset.range N,
            (‖y n‖ + δ * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1)) *
              (‖f n‖ * (q.injectiveTensor r) z) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact mul_le_mul (hpu_le n) (hv_le n) (apply_nonneg r _) (by positivity)
      _ = (∑ n ∈ Finset.range N, (‖f n‖ * ‖y n‖ +
              (‖f n‖ / (‖f n‖ + 1)) * (δ * (1 / 2 : ℝ) ^ (n + 1)))) *
            (q.injectiveTensor r) z := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ (∑ n ∈ Finset.range N, (‖f n‖ * ‖y n‖ + δ * (1 / 2 : ℝ) ^ (n + 1))) *
            (q.injectiveTensor r) z := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_) (apply_nonneg _ _)
          have hfrac : ‖f n‖ / (‖f n‖ + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith [norm_nonneg (f n)])
          have hterm : (‖f n‖ / (‖f n‖ + 1)) * (δ * (1 / 2 : ℝ) ^ (n + 1)) ≤
              δ * (1 / 2 : ℝ) ^ (n + 1) := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ δ * (1 / 2 : ℝ) ^ (n + 1))
          linarith
      _ = (∑ n ∈ Finset.range N, ‖f n‖ * ‖y n‖ +
            ∑ n ∈ Finset.range N, δ * (1 / 2 : ℝ) ^ (n + 1)) * (q.injectiveTensor r) z := by
          rw [Finset.sum_add_distrib]
      _ ≤ (Λ + δ) * (q.injectiveTensor r) z := by
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ (hgeom_partial N)) (apply_nonneg _ _)
          exact hfy_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  let s_u : Fin m → E := fun j ↦
    ∑ n ∈ Finset.range N, f n (q.toLocalCompletion (x j)) • u n
  have hdiff_eq : z - zN = ∑ j : Fin m, (x j - s_u j) ⊗ₜ[𝕜] w j := by
    have hzN_swap : zN = ∑ j : Fin m, s_u j ⊗ₜ[𝕜] w j := by
      calc zN = ∑ n ∈ Finset.range N, ∑ j : Fin m,
              u n ⊗ₜ[𝕜] (f n (q.toLocalCompletion (x j)) • w j) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp only [v, TensorProduct.tmul_sum]
        _ = ∑ j : Fin m, ∑ n ∈ Finset.range N,
              (f n (q.toLocalCompletion (x j)) • u n) ⊗ₜ[𝕜] w j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
            rw [TensorProduct.smul_tmul]
        _ = ∑ j : Fin m, s_u j ⊗ₜ[𝕜] w j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [TensorProduct.sum_tmul]
    rw [← hz_eq, hzN_swap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.sub_tmul]
  have hpx_tail : ∀ j : Fin m, p (x j - s_u j) ≤ 2 * δ * q (x j) := fun j ↦ by
    let qx := q.toLocalCompletion (x j)
    have hhas := hT qx
    rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion] at hhas
    have htail_has : HasSum (fun k ↦ f (k + N) qx • y (k + N))
        (p.toLocalCompletion (x j) - ∑ n ∈ Finset.range N, f n qx • y n) :=
      (hasSum_nat_add_iff' N).mpr hhas
    have htail_norm_sum : Summable (fun k ↦ ‖f (k + N) qx • y (k + N)‖) :=
      (((summable_nat_add_iff N).mpr hfy_sum).mul_right (q (x j))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [norm_smul]
          calc ‖f (k + N) qx‖ * ‖y (k + N)‖
              ≤ (‖f (k + N)‖ * ‖qx‖) * ‖y (k + N)‖ :=
                mul_le_mul_of_nonneg_right ((f (k + N)).le_opNorm qx) (norm_nonneg _)
            _ = ‖f (k + N)‖ * ‖y (k + N)‖ * q (x j) := by
                rw [Seminorm.norm_toLocalCompletion]; ring
    have h1 : ‖p.toLocalCompletion (x j) - ∑ n ∈ Finset.range N, f n qx • y n‖ ≤
        δ * q (x j) := by
      calc ‖p.toLocalCompletion (x j) - ∑ n ∈ Finset.range N, f n qx • y n‖
          = ‖∑' k, f (k + N) qx • y (k + N)‖ := by rw [htail_has.tsum_eq]
        _ ≤ ∑' k, ‖f (k + N) qx • y (k + N)‖ := norm_tsum_le_tsum_norm htail_norm_sum
        _ ≤ ∑' k, (‖f (k + N)‖ * ‖y (k + N)‖) * q (x j) := by
            refine htail_norm_sum.tsum_le_tsum (fun k ↦ ?_)
              (((summable_nat_add_iff N).mpr hfy_sum).mul_right (q (x j)))
            rw [norm_smul]
            calc ‖f (k + N) qx‖ * ‖y (k + N)‖
                ≤ (‖f (k + N)‖ * ‖qx‖) * ‖y (k + N)‖ :=
                  mul_le_mul_of_nonneg_right ((f (k + N)).le_opNorm qx) (norm_nonneg _)
              _ = (‖f (k + N)‖ * ‖y (k + N)‖) * q (x j) := by
                  rw [Seminorm.norm_toLocalCompletion]; ring
        _ = (∑' k, ‖f (k + N)‖ * ‖y (k + N)‖) * q (x j) := tsum_mul_right
        _ ≤ δ * q (x j) := mul_le_mul_of_nonneg_right hN.le (apply_nonneg q _)
    have h2 : ‖∑ n ∈ Finset.range N, f n qx • y n -
          ∑ n ∈ Finset.range N, f n qx • p.toLocalCompletion (u n)‖ ≤ δ * q (x j) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ Finset.range N, (f n qx • y n - f n qx • p.toLocalCompletion (u n))‖
          ≤ ∑ n ∈ Finset.range N,
              ‖f n qx • y n - f n qx • p.toLocalCompletion (u n)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, (δ * (1 / 2 : ℝ) ^ (n + 1)) * q (x j) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [← smul_sub, norm_smul, norm_sub_rev]
            have hf_le : ‖f n qx‖ ≤ ‖f n‖ * q (x j) := by
              simpa only [qx, Seminorm.norm_toLocalCompletion] using (f n).le_opNorm qx
            have hfrac : ‖f n‖ / (‖f n‖ + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith [norm_nonneg (f n)])
            calc ‖f n qx‖ * ‖p.toLocalCompletion (u n) - y n‖
                ≤ (‖f n‖ * q (x j)) * (δ * (1 / 2 : ℝ) ^ (n + 1) / (‖f n‖ + 1)) :=
                  mul_le_mul hf_le (hu n).le (norm_nonneg _) (by positivity)
              _ = (‖f n‖ / (‖f n‖ + 1)) *
                    ((δ * (1 / 2 : ℝ) ^ (n + 1)) * q (x j)) := by ring
              _ ≤ 1 * ((δ * (1 / 2 : ℝ) ^ (n + 1)) * q (x j)) :=
                  mul_le_mul_of_nonneg_right hfrac (by positivity)
              _ = (δ * (1 / 2 : ℝ) ^ (n + 1)) * q (x j) := one_mul _
        _ = (∑ n ∈ Finset.range N, δ * (1 / 2 : ℝ) ^ (n + 1)) * q (x j) := by
            rw [Finset.sum_mul]
        _ ≤ δ * q (x j) := mul_le_mul_of_nonneg_right (hgeom_partial N) (apply_nonneg q _)
    rw [← Seminorm.norm_toLocalCompletion p, map_sub]
    have hsu_map : p.toLocalCompletion (s_u j) =
        ∑ n ∈ Finset.range N, f n qx • p.toLocalCompletion (u n) := by
      simp only [s_u, map_sum, LinearMap.map_smul, qx]
    rw [hsu_map]
    calc ‖p.toLocalCompletion (x j) -
            ∑ n ∈ Finset.range N, f n qx • p.toLocalCompletion (u n)‖
        ≤ ‖p.toLocalCompletion (x j) - ∑ n ∈ Finset.range N, f n qx • y n‖ +
            ‖∑ n ∈ Finset.range N, f n qx • y n -
              ∑ n ∈ Finset.range N, f n qx • p.toLocalCompletion (u n)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ * q (x j) + δ * q (x j) := add_le_add h1 h2
      _ = 2 * δ * q (x j) := by ring
  have hdiff_le : (p.projectiveTensor r) (z - zN) ≤ 2 * δ * M := by
    calc (p.projectiveTensor r) (z - zN)
        ≤ ∑ j : Fin m, p (x j - s_u j) * r (w j) :=
          Seminorm.projectiveTensor_le_sum p r Finset.univ _ w hdiff_eq
      _ ≤ ∑ j : Fin m, (2 * δ * q (x j)) * r (w j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hpx_tail j) (apply_nonneg r _)
      _ = 2 * δ * M := by
          dsimp only [M]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hz_tri : (p.projectiveTensor r) z ≤
      (p.projectiveTensor r) zN + (p.projectiveTensor r) (z - zN) := by
    have hsplit : z = zN + (z - zN) := by abel
    conv_lhs => rw [hsplit]
    exact map_add_le_add (p.projectiveTensor r) zN (z - zN)
  have hε_bound : δ * (q.injectiveTensor r) z + 2 * δ * M ≤ ε := by
    have h0 : 0 ≤ (q.injectiveTensor r) z := apply_nonneg _ _
    have h1 : δ * (q.injectiveTensor r) z + 2 * δ * M ≤
        δ * (2 * ((q.injectiveTensor r) z + M + 1)) := by nlinarith
    have h2 : δ * (2 * ((q.injectiveTensor r) z + M + 1)) = ε :=
      div_mul_cancel₀ ε hdenom_pos.ne'
    linarith
  linarith

end GrothendieckPiEpsilon
