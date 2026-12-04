module

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Frame Synthesis, Christensen Characterization, and RKHS Atomic Decomposition

Synthesis-operator characterizations of Bessel families and Hilbert frames over an arbitrary
`RCLike` field `𝕜`, covering both unconditional `HasSum` synthesis on an arbitrary index type `ι`
and ordered `ℕ`-series synthesis (Christensen's theorem), together with canonical dual frame
expansions, minimal-norm synthesis corollaries, and scalar RKHS atomic decomposition equivalences.

## Main declarations

- Bessel synthesis (`InnerProductSpace`): `isBesselFamily_iff_summable_lp_smul`,
  `isBesselFamily_nat_iff_tendsto_sum_range`.
- Frame synthesis & Christensen characterization (`InnerProductSpace`):
  `IsBesselFamily.isHilbertFrame_of_exists_synthesis_bound`,
  `IsBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM`,
  `isHilbertFrame_iff_synthesis_surjective`,
  `isHilbertFrame_iff_summable_and_exists_bound_synthesis`,
  `isHilbertFrame_nat_iff_tendsto_sum_range`.
- Dual frame expansions & minimality (`InnerProductSpace`):
  `IsHilbertFrame.hasSum_inner_dualFamily_smul`, `IsHilbertFrame.hasSum_inner_smul_dualFamily`,
  `IsHilbertFrame.hasSum_inner_frameEquiv_symm_smul`,
  `IsHilbertFrame.norm_dualFamily_analysisCLM_apply_le`,
  `IsHilbertFrame.norm_dualFamily_analysisCLM_le_of_hasSum`,
  `IsHilbertFrame.norm_eq_norm_dualFamily_analysisCLM_iff_of_hasSum`.
- RKHS atomic decomposition (`RKHS`): `isSamplingSet_iff_atomicDecomposition`,
  `isSamplingSet_iff_atomicDecomposition_norm_le`, `isSamplingSet_range_iff_atomicDecomposition`,
  `isSamplingSet_range_iff_atomicDecomposition_nat`, `hasSum_apply_of_hasSum_smul_normKerFun`.
- Non-vacuity and sharpness witnesses (`InnerProductSpace`, `RKHS`):
  `exists_frame_synthesis_witness_and_sharpness`, `exists_rkhs_atomicDecomposition_witness`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Partial synthesis operators and uniform boundedness helpers -/

section SynthesisHelpers

private lemma exists_norm_sum_le_of_hasSum {E ι : Type*} [SeminormedAddCommGroup E]
    {g : ι → E} {x : E} (hg : HasSum g x) :
    ∃ M : ℝ, ∀ F : Finset ι, ‖∑ i ∈ F, g i‖ ≤ M := by
  classical
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hg 1 zero_lt_one
  refine ⟨2 + ∑ i ∈ F₀, ‖g i‖, fun F ↦ ?_⟩
  have h1 : ‖(∑ i ∈ F₀ ∪ F, g i) - x‖ ≤ 1 := by
    simpa [dist_eq_norm] using (hF₀ (F₀ ∪ F) Finset.subset_union_left).le
  have h2 : ‖(∑ i ∈ F₀, g i) - x‖ ≤ 1 := by
    simpa [dist_eq_norm] using (hF₀ F₀ Finset.Subset.rfl).le
  have hdiff : ∑ i ∈ F \ F₀, g i = ((∑ i ∈ F₀ ∪ F, g i) - x) - ((∑ i ∈ F₀, g i) - x) := by
    have hunion : ∑ i ∈ F₀ ∪ F, g i = (∑ i ∈ F₀, g i) + ∑ i ∈ F \ F₀, g i := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
    rw [hunion]; abel
  have hnorm_sdiff : ‖∑ i ∈ F \ F₀, g i‖ ≤ 2 := by
    rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
  have hsplit : ∑ i ∈ F, g i = (∑ i ∈ F \ F₀, g i) + ∑ i ∈ F ∩ F₀, g i := by
    rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have hnorm_inter : ‖∑ i ∈ F ∩ F₀, g i‖ ≤ ∑ i ∈ F₀, ‖g i‖ :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hnorm_sdiff hnorm_inter)

private lemma exists_norm_le_of_tendsto_nat {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ M : ℝ, ∀ N : ℕ, ‖u N‖ ≤ M := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine ⟨‖x‖ + 1 + ∑ k ∈ Finset.range N₀, ‖u k‖, fun N ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · have hdist : ‖u N - x‖ ≤ 1 := by simpa [dist_eq_norm] using (hN₀ N hN).le
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖u k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have htri : ‖u N‖ ≤ ‖u N - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u N - x) x
    linarith
  · have hle : ‖u N‖ ≤ ∑ k ∈ Finset.range N₀, ‖u k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hN))
    linarith [norm_nonneg x]

private def finsetSynthesisCLM {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (v : ι → H) (F : Finset ι) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  ∑ i ∈ F, (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) (2 : ℝ≥0∞) i).smulRight (v i)

private theorem finsetSynthesisCLM_apply {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (v : ι → H) (F : Finset ι) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    finsetSynthesisCLM (𝕜 := 𝕜) v F c = ∑ i ∈ F, c i • v i := by
  simp [finsetSynthesisCLM]; rfl

private lemma sum_norm_inner_sq_le_of_finsetSynthesisCLM_le {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} {F : Finset ι} {C : ℝ}
    (hop : ‖finsetSynthesisCLM (𝕜 := 𝕜) v F‖ ≤ C) (x : H) :
    ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
  classical
  set S : ℝ := ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2
  by_cases hS : S = 0
  · rw [hS]; positivity
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
  let c : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ F, lp.single 2 i ⟪v i, x⟫_𝕜
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc_norm : ‖c‖ ^ 2 = S := by
    have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity)
      (fun i ↦ ⟪v i, x⟫_𝕜) F
    rw [h2] at hn; simpa [c, S, Real.rpow_two] using hn
  have hsyn : finsetSynthesisCLM (𝕜 := 𝕜) v F c = ∑ i ∈ F, ⟪v i, x⟫_𝕜 • v i := by
    rw [finsetSynthesisCLM_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hci : c i = ⟪v i, x⟫_𝕜 := by
      have heval : (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) (2 : ℝ≥0∞) i) c =
          ∑ j ∈ F, (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) (2 : ℝ≥0∞) i) (lp.single 2 j ⟪v j, x⟫_𝕜) :=
        map_sum _ _ _
      change (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) (2 : ℝ≥0∞) i) c = _
      rw [heval]; change ∑ j ∈ F, lp.single 2 j ⟪v j, x⟫_𝕜 i = _
      simp [lp.single_apply, Pi.single_apply, hi]
    rw [hci]
  have hre : RCLike.re ⟪finsetSynthesisCLM (𝕜 := 𝕜) v F c, x⟫_𝕜 = S := by
    rw [hsyn]; simp only [S, sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow,
      map_sum, RCLike.ofReal_re]
  have h1 : S ≤ C * ‖c‖ * ‖x‖ := by
    calc S = RCLike.re ⟪finsetSynthesisCLM (𝕜 := 𝕜) v F c, x⟫_𝕜 := hre.symm
      _ ≤ ‖finsetSynthesisCLM (𝕜 := 𝕜) v F c‖ * ‖x‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (C * ‖c‖) * ‖x‖ := by
        gcongr; exact (ContinuousLinearMap.le_opNorm _ c).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg c))
  have h2_ineq : S * S ≤ S * (C ^ 2 * ‖x‖ ^ 2) := by
    calc S * S = S ^ 2 := (sq S).symm
      _ ≤ (C * ‖c‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS_pos.le h1 2
      _ = C ^ 2 * ‖c‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ = S * (C ^ 2 * ‖x‖ ^ 2) := by rw [hc_norm]; ring
  exact le_of_mul_le_mul_left h2_ineq hS_pos

end SynthesisHelpers

/-! ### Bessel and Hilbert frame synthesis characterizations -/

section FrameSynthesisChar

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Bessel synthesis characterization**: a family `v : ι → H` in a Hilbert space is a Bessel
family (for some bound `B ≥ 0`) iff the series `∑' i, c i • v i` converges unconditionally in `H`
for every `c : ℓ²(ι, 𝕜)`. -/
theorem isBesselFamily_iff_summable_lp_smul {v : ι → H} :
    (∃ B : ℝ, IsBesselFamily 𝕜 v B) ↔
      ∀ c : lp (fun _ : ι ↦ 𝕜) 2, Summable (fun i ↦ c i • v i) := by
  refine ⟨fun ⟨_, hv⟩ c ↦ ⟨hv.synthesisCLM c, hv.hasSum_synthesisCLM c⟩, fun hsum ↦ ?_⟩
  have hbdd : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ M : ℝ, ∀ F : Finset ι,
      ‖finsetSynthesisCLM (𝕜 := 𝕜) v F c‖ ≤ M := fun c ↦ by
    obtain ⟨x, hx⟩ := hsum c; obtain ⟨M, hM⟩ := exists_norm_sum_le_of_hasSum hx
    exact ⟨M, fun F ↦ by rw [finsetSynthesisCLM_apply]; exact hM F⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  refine ⟨C ^ 2, isBesselFamily_iff.mpr ⟨sq_nonneg C, fun x ↦ ?_⟩⟩
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := fun F ↦
    sum_norm_inner_sq_le_of_finsetSynthesisCLM_le (hC F) x
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- **Ordered `ℕ`-series Bessel characterization**: a sequence `v : ℕ → H` in a Hilbert space is a
Bessel family iff the ordered partial sums `∑ n ∈ Finset.range N, c n • v n` converge in `H` for
every `c : ℓ²(ℕ, 𝕜)`. -/
theorem isBesselFamily_nat_iff_tendsto_sum_range {v : ℕ → H} :
    (∃ B : ℝ, IsBesselFamily 𝕜 v B) ↔
      ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
        ∃ x : H, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • v n) atTop (𝓝 x) := by
  refine ⟨fun ⟨_, hv⟩ c ↦ ⟨hv.synthesisCLM c, (hv.hasSum_synthesisCLM c).tendsto_sum_nat⟩,
    fun hconv ↦ ?_⟩
  have hbdd : ∀ c : lp (fun _ : ℕ ↦ 𝕜) 2, ∃ M : ℝ, ∀ N : ℕ,
      ‖finsetSynthesisCLM (𝕜 := 𝕜) v (Finset.range N) c‖ ≤ M := fun c ↦ by
    obtain ⟨x, hx⟩ := hconv c; obtain ⟨M, hM⟩ := exists_norm_le_of_tendsto_nat hx
    exact ⟨M, fun N ↦ by rw [finsetSynthesisCLM_apply]; exact hM N⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  refine ⟨C ^ 2, isBesselFamily_iff.mpr ⟨sq_nonneg C, fun x ↦ ?_⟩⟩
  have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, ‖⟪v n, x⟫_𝕜‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := fun F ↦ by
    obtain ⟨N, hFN⟩ := Finset.exists_nat_subset_range F
    exact (Finset.sum_le_sum_of_subset_of_nonneg hFN fun _ _ _ ↦ sq_nonneg _).trans
      (sum_norm_inner_sq_le_of_finsetSynthesisCLM_le (hC N) x)
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Quantitative lower frame bound from bounded right-invertibility of the synthesis operator: if
`v` is `B`-Bessel and every `x : H` admits `c : ℓ²(ι, 𝕜)` with `T_v^* c = x` and `‖c‖ ≤ K * ‖x‖`
(`0 < K`), then `v` is a `(K⁻¹ ^ 2, max (K⁻¹ ^ 2) B)`-Hilbert frame. -/
theorem IsBesselFamily.isHilbertFrame_of_exists_synthesis_bound {v : ι → H} {B K : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (hK : 0 < K)
    (hsurj : ∀ x : H, ∃ c : lp (fun _ : ι ↦ 𝕜) 2, hv.synthesisCLM c = x ∧ ‖c‖ ≤ K * ‖x‖) :
    IsHilbertFrame 𝕜 v (K⁻¹ ^ 2) (max (K⁻¹ ^ 2) B) := by
  have hv' := hv.mono (le_max_right (K⁻¹ ^ 2) B)
  refine isHilbertFrame_iff.mpr ⟨by positivity, le_max_left _ _,
    fun x ↦ ⟨hv'.summable x, ?_, hv'.tsum_le x⟩⟩
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨c, hcx, hcnorm⟩ := hsurj x
  have hinner : ‖x‖ * ‖x‖ ≤ ‖x‖ * (K * ‖hv.analysisCLM x‖) := by
    calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
      _ = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) x).symm
      _ = RCLike.re ⟪hv.synthesisCLM c, x⟫_𝕜 := by rw [hcx]
      _ = RCLike.re ⟪c, hv.analysisCLM x⟫_𝕜 := by rw [hv.inner_synthesisCLM_left]
      _ ≤ ‖c‖ * ‖hv.analysisCLM x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (K * ‖x‖) * ‖hv.analysisCLM x‖ := mul_le_mul_of_nonneg_right hcnorm (norm_nonneg _)
      _ = ‖x‖ * (K * ‖hv.analysisCLM x‖) := by ring
  have hnorm_le : K⁻¹ * ‖x‖ ≤ ‖hv.analysisCLM x‖ :=
    (inv_mul_le_iff₀ hK).mpr (le_of_mul_le_mul_left hinner hx_pos)
  rw [← hv.norm_analysisCLM_apply_sq]
  calc K⁻¹ ^ 2 * ‖x‖ ^ 2 = (K⁻¹ * ‖x‖) ^ 2 := by ring
    _ ≤ ‖hv.analysisCLM x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_le 2

/-- For a `B`-Bessel family `v`, `v` is a Hilbert frame (for some bounds `A, B'`) iff its
synthesis operator `hv.synthesisCLM : ℓ²(ι, 𝕜) →L[𝕜] H` is surjective. -/
theorem IsBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    (∃ A B' : ℝ, IsHilbertFrame 𝕜 v A B') ↔ Function.Surjective hv.synthesisCLM := by
  refine ⟨fun ⟨_, _, hf⟩ x ↦ ⟨hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x, ?_⟩,
    fun hsurj ↦ ?_⟩
  · have h2 := hf.isBesselFamily.hasSum_synthesisCLM
      (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x)
    rw [hf.synthesisCLM_dualFamily_analysisCLM x] at h2
    exact (hv.hasSum_synthesisCLM _).unique h2
  · obtain ⟨K, hK, hpre⟩ := hv.synthesisCLM.exists_preimage_norm_le hsurj
    exact ⟨K⁻¹ ^ 2, max (K⁻¹ ^ 2) B, hv.isHilbertFrame_of_exists_synthesis_bound hK hpre⟩

/-- Explicit unconditional frame synthesis expansion `x = ∑' i, ⟪\tilde{v}_i, x⟫_𝕜 • v_i` using
the canonical dual family `hf.dualFamily`. -/
theorem IsHilbertFrame.hasSum_inner_dualFamily_smul {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜 • v i) x := by
  simpa [IsBesselFamily.analysisCLM_apply, hf.synthesisCLM_dualFamily_analysisCLM x] using
    hf.isBesselFamily.hasSum_synthesisCLM
      (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x)

/-- Explicit unconditional dual frame expansion `x = ∑' i, ⟪v_i, x⟫_𝕜 • \tilde{v}_i`. -/
theorem IsHilbertFrame.hasSum_inner_smul_dualFamily {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hf.dualFamily i) x := by
  simpa [IsBesselFamily.analysisCLM_apply, hf.dualFamily_synthesisCLM_analysisCLM x] using
    hf.isHilbertFrame_dualFamily.isBesselFamily.hasSum_synthesisCLM
      (hf.isBesselFamily.analysisCLM x)

/-- Explicit unconditional frame synthesis expansion `x = ∑' i, ⟪v_i, S_v⁻¹ x⟫_𝕜 • v_i` via
`hf.frameEquiv.symm`. -/
theorem IsHilbertFrame.hasSum_inner_frameEquiv_symm_smul {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪v i, hf.frameEquiv.symm x⟫_𝕜 • v i) x := by
  have h := hf.hasSum_inner_dualFamily_smul x; simp_rw [hf.inner_dualFamily_left] at h; exact h

/-- Quantitative `ℓ²` norm bound `‖T_{\tilde{v}} x‖ ≤ √(A⁻¹) * ‖x‖` for the canonical dual frame
coefficients. -/
theorem IsHilbertFrame.norm_dualFamily_analysisCLM_apply_le {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ≤ √(A⁻¹) * ‖x‖ :=
  (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hf.isHilbertFrame_dualFamily.isBesselFamily.norm_analysisCLM_le
      (norm_nonneg x))

/-- Minimality of canonical dual frame coefficients among all unconditional `ℓ²` synthesis
representations `HasSum (fun i ↦ c i • v i) x`. -/
theorem IsHilbertFrame.norm_dualFamily_analysisCLM_le_of_hasSum {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {x : H} {c : lp (fun _ : ι ↦ 𝕜) 2}
    (hc : HasSum (fun i ↦ c i • v i) x) :
    ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ≤ ‖c‖ :=
  hf.norm_dualFamily_analysisCLM_le ((hf.isBesselFamily.hasSum_synthesisCLM c).unique hc)

/-- Uniqueness of minimal-norm `ℓ²` synthesis coefficients: for any `HasSum (fun i ↦ c i • v i) x`,
`‖c‖ = ‖T_{\tilde{v}} x‖` iff `c = T_{\tilde{v}} x`. -/
theorem IsHilbertFrame.norm_eq_norm_dualFamily_analysisCLM_iff_of_hasSum {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {x : H} {c : lp (fun _ : ι ↦ 𝕜) 2}
    (hc : HasSum (fun i ↦ c i • v i) x) :
    ‖c‖ = ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ↔
      c = hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x :=
  hf.norm_eq_norm_dualFamily_analysisCLM_iff ((hf.isBesselFamily.hasSum_synthesisCLM c).unique hc)

/-- **Unconditional Christensen frame synthesis theorem**: a family `v : ι → H` in a Hilbert space
is a Hilbert frame iff `∑' i, c i • v i` converges unconditionally for every `c : ℓ²(ι, 𝕜)` and
every `x : H` admits a representation `HasSum (fun i ↦ c i • v i) x` with `c : ℓ²(ι, 𝕜)`. -/
theorem isHilbertFrame_iff_synthesis_surjective {v : ι → H} :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 v A B) ↔
      (∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ x : H, HasSum (fun i ↦ c i • v i) x) ∧
        (∀ x : H, ∃ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) x) := by
  refine ⟨fun ⟨_, _, hf⟩ ↦ ⟨fun c ↦ ⟨hf.isBesselFamily.synthesisCLM c,
      hf.isBesselFamily.hasSum_synthesisCLM c⟩,
      fun x ↦ ⟨hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x,
        by simpa [IsBesselFamily.analysisCLM_apply] using hf.hasSum_inner_dualFamily_smul x⟩⟩,
    fun ⟨hsum, hsurj⟩ ↦ ?_⟩
  obtain ⟨B, hv⟩ := isBesselFamily_iff_summable_lp_smul.mpr hsum
  refine hv.exists_isHilbertFrame_iff_surjective_synthesisCLM.mpr fun x ↦ ?_
  obtain ⟨c, hc⟩ := hsurj x; exact ⟨c, (hv.hasSum_synthesisCLM c).unique hc⟩

/-- **Quantitative synthesis characterization**: a family `v : ι → H` in a Hilbert space is a
Hilbert frame iff `i ↦ c i • v i` is summable for all `c : ℓ²(ι, 𝕜)` and there exists `C > 0` such
that every `x : H` has a synthesis representation `HasSum (fun i ↦ c i • v i) x` with
`‖c‖ ≤ C * ‖x‖`. -/
theorem isHilbertFrame_iff_summable_and_exists_bound_synthesis {v : ι → H} :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 v A B) ↔
      (∀ c : lp (fun _ : ι ↦ 𝕜) 2, Summable (fun i ↦ c i • v i)) ∧
        ∃ C > 0, ∀ x : H, ∃ c : lp (fun _ : ι ↦ 𝕜) 2,
          HasSum (fun i ↦ c i • v i) x ∧ ‖c‖ ≤ C * ‖x‖ :=
  ⟨fun ⟨A, B, hf⟩ ↦ ⟨isBesselFamily_iff_summable_lp_smul.mp ⟨B, hf.isBesselFamily⟩,
      √(A⁻¹), Real.sqrt_pos.mpr (inv_pos.mpr (isHilbertFrame_iff.mp hf).1),
      fun x ↦ ⟨hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x,
        by simpa [IsBesselFamily.analysisCLM_apply] using hf.hasSum_inner_dualFamily_smul x,
        hf.norm_dualFamily_analysisCLM_apply_le x⟩⟩,
    fun ⟨hsum, _, _, hrep⟩ ↦ isHilbertFrame_iff_synthesis_surjective.mpr
      ⟨hsum, fun x ↦ let ⟨c, hc, _⟩ := hrep x; ⟨c, hc⟩⟩⟩

/-- **Christensen's theorem for ordered `ℕ`-series**: a sequence `v : ℕ → H` in a Hilbert space is
a Hilbert frame iff the ordered partial sums `∑ n ∈ Finset.range N, c n • v n` converge in `H` for
every `c : ℓ²(ℕ, 𝕜)` and realize every `x : H`. -/
theorem isHilbertFrame_nat_iff_tendsto_sum_range {v : ℕ → H} :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 v A B) ↔
      (∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
          ∃ x : H, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • v n) atTop (𝓝 x)) ∧
        (∀ x : H, ∃ c : lp (fun _ : ℕ ↦ 𝕜) 2,
          Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • v n) atTop (𝓝 x)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hconv, hsurj⟩ ↦ ?_⟩
  · obtain ⟨hsum, hrep⟩ := isHilbertFrame_iff_synthesis_surjective.mp hf
    exact ⟨fun c ↦ let ⟨x, hx⟩ := hsum c; ⟨x, hx.tendsto_sum_nat⟩,
      fun x ↦ let ⟨c, hc⟩ := hrep x; ⟨c, hc.tendsto_sum_nat⟩⟩
  · obtain ⟨B, hv⟩ := isBesselFamily_nat_iff_tendsto_sum_range.mpr hconv
    refine hv.exists_isHilbertFrame_iff_surjective_synthesisCLM.mpr fun x ↦ ?_
    obtain ⟨c, hc⟩ := hsurj x
    exact ⟨c, tendsto_nhds_unique (hv.hasSum_synthesisCLM c).tendsto_sum_nat hc⟩

end FrameSynthesisChar

/-! ### Non-vacuity and sharpness witnesses for frame synthesis -/

section SynthesisWitnesses

private def natPadBasisFinTwo : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | _ + 2 => 0

private lemma isParsevalFrame_natPadBasisFinTwo : IsParsevalFrame ℂ natPadBasisFinTwo := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → ‖⟪natPadBasisFinTwo n, x⟫_ℂ‖ ^ 2 = 0 := by
    intro n hn; match n with
    | 0 => simp at hn
    | 1 => simp at hn
    | _ + 2 => simp [natPadBasisFinTwo]
  have htsum : (∑' n : ℕ, ‖⟪natPadBasisFinTwo n, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [natPadBasisFinTwo, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨summable_of_ne_finset_zero hsupp, by simp [htsum], by simp [htsum]⟩

private def harmonicDiagL2 (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((n + 1 : ℂ)⁻¹) • lp.single 2 n 1

private lemma isBesselFamily_harmonicDiagL2 : IsBesselFamily ℂ harmonicDiagL2 1 := by
  refine isBesselFamily_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hxsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hxtsum : (∑' n : ℕ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  have hle : ∀ n : ℕ, ‖⟪harmonicDiagL2 n, x⟫_ℂ‖ ^ 2 ≤ ‖x n‖ ^ 2 := fun n ↦ by
    have hcoeff : ‖((n + 1 : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, inv_le_one_iff₀]; right
      exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
    have hval : ⟪harmonicDiagL2 n, x⟫_ℂ = conj ((n + 1 : ℂ)⁻¹) * x n := by
      simp [harmonicDiagL2, inner_smul_left, lp.inner_single_left]
    rw [hval, norm_mul, RCLike.norm_conj, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hcoeff)
  have hsum := hxsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
  exact ⟨hsum, by simpa [hxtsum] using hsum.tsum_le_tsum hle hxsum⟩

private lemma not_isHilbertFrame_harmonicDiagL2 (A B : ℝ) :
    ¬ IsHilbertFrame ℂ harmonicDiagL2 A B := by
  intro hf
  obtain ⟨hA, _, hbound⟩ := isHilbertFrame_iff.mp hf
  obtain ⟨N, hN⟩ := exists_nat_gt A⁻¹
  let eN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N 1
  have heN : ‖eN‖ = 1 := by simp [eN, lp.norm_single]
  have hlow := (hbound eN).2.1
  have hsupp : ∀ n : ℕ, n ∉ ({N} : Finset ℕ) → ‖⟪harmonicDiagL2 n, eN⟫_ℂ‖ ^ 2 = 0 := fun n hn ↦ by
    simp [harmonicDiagL2, eN, inner_smul_left, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne (show n ≠ N by simpa using hn)]
  have htsum : (∑' n : ℕ, ‖⟪harmonicDiagL2 n, eN⟫_ℂ‖ ^ 2) = ((N : ℝ) + 1)⁻¹ ^ 2 := by
    rw [tsum_eq_sum hsupp, Finset.sum_singleton,
      show ⟪harmonicDiagL2 N, eN⟫_ℂ = conj ((N + 1 : ℂ)⁻¹) by
        simp [harmonicDiagL2, eN, inner_smul_left], RCLike.norm_conj, norm_inv]
    have hnorm : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
      rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
  rw [htsum, heN, one_pow, mul_one] at hlow
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv_lt : ((N : ℝ) + 1)⁻¹ < A := (inv_lt_comm₀ hN1_pos hA).mpr (by linarith)
  have hle1 : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  nlinarith [inv_nonneg.mpr hN1_pos.le]

private def redundantNonBesselFinTwo : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 1]
  | _ + 1 => WithLp.toLp 2 ![1, 0]

private lemma not_isBesselFamily_redundantNonBesselFinTwo (B : ℝ) :
    ¬ IsBesselFamily ℂ redundantNonBesselFinTwo B := by
  intro hv
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [Function.comp_def, redundantNonBesselFinTwo, e₀, he₀] using
      (hv.summable e₀).comp_injective Nat.succ_injective
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Non-vacuity and sharpness witnesses for Christensen's frame synthesis theorem:
1. `natPadBasisFinTwo` on `EuclideanSpace ℂ (Fin 2)` satisfies ordered `ℕ`-series frame synthesis;
2. `harmonicDiagL2` on `ℓ²(ℕ, ℂ)` is a total `1`-Bessel sequence (every `ℓ²` synthesis series
   converges unconditionally) that is not a frame (synthesis is not surjective);
3. `redundantNonBesselFinTwo` on `EuclideanSpace ℂ (Fin 2)` synthesizes every vector via an `ℓ²`
   sequence, yet fails `ℓ²` synthesis convergence (not Bessel, hence not a frame). -/
theorem exists_frame_synthesis_witness_and_sharpness :
    (∃ v : ℕ → EuclideanSpace ℂ (Fin 2),
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          ∃ x, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • v n) atTop (𝓝 x)) ∧
        (∀ x, ∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
          Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • v n) atTop (𝓝 x))) ∧
    (∃ v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2, Summable (fun n ↦ c n • v n)) ∧
        (∀ x : lp (fun _ : ℕ ↦ ℂ) 2, (∀ n, ⟪v n, x⟫_ℂ = 0) → x = 0) ∧
        (∀ A B : ℝ, ¬ IsHilbertFrame ℂ v A B)) ∧
    (∃ w : ℕ → EuclideanSpace ℂ (Fin 2),
        (∀ x, ∃ c : lp (fun _ : ℕ ↦ ℂ) 2, HasSum (fun n ↦ c n • w n) x) ∧
        (∃ c : lp (fun _ : ℕ ↦ ℂ) 2,
          ¬ ∃ x, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • w n) atTop (𝓝 x))) := by
  refine ⟨⟨natPadBasisFinTwo, isHilbertFrame_nat_iff_tendsto_sum_range.mp
      ⟨1, 1, isParsevalFrame_iff.mp isParsevalFrame_natPadBasisFinTwo⟩⟩, ?_,
    ⟨redundantNonBesselFinTwo, ?_, ?_⟩⟩
  · refine ⟨harmonicDiagL2,
      isBesselFamily_iff_summable_lp_smul.mp ⟨1, isBesselFamily_harmonicDiagL2⟩,
      fun x hbot ↦ ?_, not_isHilbertFrame_harmonicDiagL2⟩
    ext n; have hn := hbot n
    rw [show ⟪harmonicDiagL2 n, x⟫_ℂ = conj ((n + 1 : ℂ)⁻¹) * x n by
      simp [harmonicDiagL2, inner_smul_left, lp.inner_single_left]] at hn
    exact (mul_eq_zero.mp hn).resolve_left
      (star_ne_zero.mpr (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)))
  · intro x
    let c : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (x 1) + lp.single 2 1 (x 0)
    refine ⟨c, ?_⟩
    have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → c n • redundantNonBesselFinTwo n = 0 :=
      fun n hn ↦ by
        simp [c, lp.single_apply, Pi.single_eq_of_ne (show n ≠ 0 from fun h ↦ hn (by simp [h])),
          Pi.single_eq_of_ne (show n ≠ 1 from fun h ↦ hn (by simp [h]))]
    have hsum : ∑ n ∈ ({0, 1} : Finset ℕ), c n • redundantNonBesselFinTwo n = x := by
      rw [Finset.sum_pair (by decide)]
      ext i; fin_cases i <;> simp [c, redundantNonBesselFinTwo, lp.single_apply]
    simpa [hsum] using hasSum_sum_of_ne_finset_zero hsupp
  · by_contra hall; push Not at hall
    obtain ⟨B, hB⟩ := isBesselFamily_nat_iff_tendsto_sum_range.mpr hall
    exact not_isBesselFamily_redundantNonBesselFinTwo B hB

end SynthesisWitnesses

end InnerProductSpace

namespace RKHS

/-! ### Scalar RKHS atomic decomposition equivalences -/

section AtomicDecomposition

variable {𝕜 X : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X 𝕜]

private lemma isSamplingSet_range_iff_isHilbertFrame {ι : Type*} {z : ι → X} {A B : ℝ}
    (hz : Function.Injective z) (hker : ∀ i : ι, scalarKer H (z i) ≠ 0) :
    IsSamplingSet H (Set.range z) A B ↔
      InnerProductSpace.IsHilbertFrame 𝕜 (fun i : ι ↦ normKerFun H (z i)) A B := by
  rw [isSamplingSet_iff_isHilbertFrame (by rintro _ ⟨i, rfl⟩; exact hker i),
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff (Equiv.ofInjective z hz)]; rfl

/-- **Scalar RKHS atomic decomposition equivalence**: assuming `scalarKer H x ≠ 0` on `Λ`, the
subset `Λ` is a sampling set (for some bounds `0 < A ≤ B`) iff the normalized reproducing kernels
`(normKerFun H x)_{x ∈ Λ}` satisfy unconditional `ℓ²` atomic decomposition. -/
theorem isSamplingSet_iff_atomicDecomposition {Λ : Set X} (hΛ : ∀ x ∈ Λ, scalarKer H x ≠ 0) :
    (∃ A B : ℝ, IsSamplingSet H Λ A B) ↔
      (∀ c : lp (fun _ : Λ ↦ 𝕜) 2, ∃ f : H, HasSum (fun x : Λ ↦ c x • normKerFun H (x : X)) f) ∧
        (∀ f : H, ∃ c : lp (fun _ : Λ ↦ 𝕜) 2,
          HasSum (fun x : Λ ↦ c x • normKerFun H (x : X)) f) := by
  simp_rw [isSamplingSet_iff_isHilbertFrame hΛ]
  exact InnerProductSpace.isHilbertFrame_iff_synthesis_surjective

/-- **Quantitative RKHS atomic decomposition equivalence**: assuming `scalarKer H x ≠ 0` on `Λ`,
`Λ` is sampling iff every `c : ℓ²(Λ, 𝕜)` synthesizes a function unconditionally and there exists
`C > 0` such that every `f : H` admits an atomic decomposition with `‖c‖ ≤ C * ‖f‖`. -/
theorem isSamplingSet_iff_atomicDecomposition_norm_le {Λ : Set X}
    (hΛ : ∀ x ∈ Λ, scalarKer H x ≠ 0) :
    (∃ A B : ℝ, IsSamplingSet H Λ A B) ↔
      (∀ c : lp (fun _ : Λ ↦ 𝕜) 2, Summable (fun x : Λ ↦ c x • normKerFun H (x : X))) ∧
        ∃ C > 0, ∀ f : H, ∃ c : lp (fun _ : Λ ↦ 𝕜) 2,
          HasSum (fun x : Λ ↦ c x • normKerFun H (x : X)) f ∧ ‖c‖ ≤ C * ‖f‖ := by
  simp_rw [isSamplingSet_iff_isHilbertFrame hΛ]
  exact InnerProductSpace.isHilbertFrame_iff_summable_and_exists_bound_synthesis

/-- **Indexed RKHS atomic decomposition equivalence**: for an injective family `z : ι → X` with
nonvanishing kernels `scalarKer H (z i) ≠ 0`, `Set.range z` is a sampling set iff
`i ↦ normKerFun H (z i)` satisfies unconditional `ℓ²` atomic decomposition. -/
theorem isSamplingSet_range_iff_atomicDecomposition {ι : Type*} {z : ι → X}
    (hz : Function.Injective z) (hker : ∀ i : ι, scalarKer H (z i) ≠ 0) :
    (∃ A B : ℝ, IsSamplingSet H (Set.range z) A B) ↔
      (∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ f : H, HasSum (fun i ↦ c i • normKerFun H (z i)) f) ∧
        (∀ f : H, ∃ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • normKerFun H (z i)) f) := by
  simp_rw [isSamplingSet_range_iff_isHilbertFrame hz hker]
  exact InnerProductSpace.isHilbertFrame_iff_synthesis_surjective

/-- **Ordered `ℕ`-sequence RKHS atomic decomposition equivalence**: for an injective sequence
`z : ℕ → X` with nonvanishing kernels `scalarKer H (z n) ≠ 0`, `Set.range z` is a sampling set iff
ordered partial sums `∑ n ∈ Finset.range N, c n • normKerFun H (z n)` converge in `H` for every
`c : ℓ²(ℕ, 𝕜)` and realize every `f : H`. -/
theorem isSamplingSet_range_iff_atomicDecomposition_nat {z : ℕ → X}
    (hz : Function.Injective z) (hker : ∀ n : ℕ, scalarKer H (z n) ≠ 0) :
    (∃ A B : ℝ, IsSamplingSet H (Set.range z) A B) ↔
      (∀ c : lp (fun _ : ℕ ↦ 𝕜) 2,
          ∃ f : H, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • normKerFun H (z n)) atTop (𝓝 f)) ∧
        (∀ f : H, ∃ c : lp (fun _ : ℕ ↦ 𝕜) 2,
          Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • normKerFun H (z n)) atTop (𝓝 f)) := by
  simp_rw [isSamplingSet_range_iff_isHilbertFrame hz hker]
  exact InnerProductSpace.isHilbertFrame_nat_iff_tendsto_sum_range

/-- Pointwise evaluation of an atomic decomposition in a scalar RKHS: norm convergence
`HasSum (fun i ↦ c i • normKerFun H (z i)) f` implies pointwise convergence
`HasSum (fun i ↦ c i * normKerFun H (z i) y) (f y)` at every `y : X`. -/
theorem hasSum_apply_of_hasSum_smul_normKerFun {ι : Type*} {z : ι → X} {c : ι → 𝕜} {f : H}
    (hf : HasSum (fun i ↦ c i • normKerFun H (z i)) f) (y : X) :
    HasSum (fun i ↦ c i * normKerFun H (z i) y) (f y) := by
  simpa [inner_smul_right, inner_scalarKer_left] using (innerSL 𝕜 (scalarKer H y)).hasSum hf

end AtomicDecomposition

/-! ### Non-vacuity witness for RKHS atomic decomposition -/

section AtomicWitness

/-- Non-vacuity witness on the nontrivial scalar RKHS
`RKHS.OfKernel (RKHS.outerKernel ℂ (fun _ : Fin 2 ↦ (1 : ℂ)))`: `{0}` admits `ℓ²` atomic
decomposition while `∅` does not. -/
theorem exists_rkhs_atomicDecomposition_witness :
    let H1 := RKHS.OfKernel (RKHS.outerKernel ℂ (fun _ : Fin 2 ↦ (1 : ℂ)))
    Nontrivial H1 ∧
      ((∀ c : lp (fun _ : ({0} : Set (Fin 2)) ↦ ℂ) 2,
          ∃ f : H1, HasSum (fun x : ({0} : Set (Fin 2)) ↦ c x • normKerFun H1 (x : Fin 2)) f) ∧
        (∀ f : H1, ∃ c : lp (fun _ : ({0} : Set (Fin 2)) ↦ ℂ) 2,
          HasSum (fun x : ({0} : Set (Fin 2)) ↦ c x • normKerFun H1 (x : Fin 2)) f)) ∧
      ¬ (∀ f : H1, ∃ c : lp (fun _ : (∅ : Set (Fin 2)) ↦ ℂ) 2,
          HasSum (fun x : (∅ : Set (Fin 2)) ↦ c x • normKerFun H1 (x : Fin 2)) f) := by
  intro H1
  obtain ⟨hnontriv, hsamp, _, _, hnosamp⟩ := exists_sampling_and_interpolating_witness_finTwo
  refine ⟨hnontriv, (isSamplingSet_iff_atomicDecomposition
      (isSamplingSet_iff.mp hsamp).2.2.1).mp ⟨1, 1, hsamp⟩, fun hrep ↦ ?_⟩
  obtain ⟨A, B, hAB⟩ := (isSamplingSet_iff_atomicDecomposition
      (Λ := (∅ : Set (Fin 2))) (fun _ hx ↦ hx.elim)).mpr ⟨fun _ ↦ ⟨0, hasSum_empty⟩, hrep⟩
  exact hnosamp A B hAB

end AtomicWitness

end RKHS
