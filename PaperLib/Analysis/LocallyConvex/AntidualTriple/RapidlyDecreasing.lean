/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.AntidualTriple.Basic
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Shift

/-!
# Canonical Rigged Hilbert Triple on Rapidly Decreasing Sequences

This module constructs and analyzes the canonical nuclear Fréchet rigged Hilbert triple
$s(\mathbb{Z}) \hookrightarrow \ell^2(\mathbb{Z}, \mathbb{K}) \hookrightarrow s(\mathbb{Z})^\times$
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, proved under standard Lean axioms, providing
infinite-dimensional sharpness and shift-intertwining witnesses for
`PaperLib.Analysis.LocallyConvex.AntidualTriple.Basic`:

1. **Embedding and density**: `LocallyConvex.rapidlyDecreasingToLp2` continuously and injectively
   embeds $s(\mathbb{Z})$ with dense range into $\ell^2(\mathbb{Z}, \mathbb{K})$, yielding an
   injective strong antidual Gelfand map and a weak-$*$ dense weak antidual Gelfand map.
2. **Failure of strong-topology inducing**: for this proper Fréchet--Hilbert triple, the
   orthonormal basis sequence $e_n$ has norm $1$ in $\ell^2(\mathbb{Z}, \mathbb{K})$ yet converges
   to $0$ even in the **strong** antidual topology on $s(\mathbb{Z})^\times$
   (`LocallyConvex.tendsto_antidualGelfand_rapidlyDecreasing_single_zero`), proving that neither
   `antidualGelfand` nor `antidualGelfandWeak` is `Topology.IsInducing`.
3. **Shift intertwining and tempered distributions outside $\ell^2(\mathbb{Z})$**: the bilateral
   forward shift on $s(\mathbb{Z})$ extends continuously to $s(\mathbb{Z})^\times$, intertwines
   with the backward shift on $\ell^2(\mathbb{Z})$, fixes the non-$\ell^2$ constant-sum tempered
   functional $\delta_{\mathrm{all}}$, and maps the non-$\ell^2$ linear-weight functional
   $F_{\mathrm{lin}}$ so $(T^\times - \mathrm{id}) F_{\mathrm{lin}} = \delta_{\mathrm{all}} \ne 0$.

## Main declarations

- `LocallyConvex.rapidlyDecreasingToLp2`, `LocallyConvex.rapidlyDecreasingToLp2_apply`,
  `LocallyConvex.norm_rapidlyDecreasingToLp2_le`,
  `LocallyConvex.rapidlyDecreasingToLp2_injective`,
  `LocallyConvex.denseRange_rapidlyDecreasingToLp2`,
  `LocallyConvex.antidualGelfand_rapidlyDecreasing_injective`,
  `LocallyConvex.denseRange_antidualGelfandWeak_rapidlyDecreasing`
- `LocallyConvex.tendsto_antidualGelfand_rapidlyDecreasing_single_zero`,
  `LocallyConvex.not_isInducing_antidualGelfand_rapidlyDecreasing`,
  `LocallyConvex.not_isInducing_antidualGelfandWeak_rapidlyDecreasing`
- `LocallyConvex.lpZForwardShift`, `LocallyConvex.lpZBackwardShift`,
  `LocallyConvex.adjoint_lpZForwardShift`,
  `LocallyConvex.rapidlyDecreasingForwardShift`,
  `LocallyConvex.antidualExtensionStrong_rapidlyDecreasingForwardShift_comp`
- `LocallyConvex.rapidlyDecreasingWeightAntidual`,
  `LocallyConvex.rapidlyDecreasingConstAntidual`,
  `LocallyConvex.rapidlyDecreasingLinearAntidual`,
  `LocallyConvex.antidualExtensionStrong_rapidlyDecreasingForwardShift_const`,
  `LocallyConvex.rapidlyDecreasingConstAntidual_not_mem_range`,
  `LocallyConvex.antidualExtensionStrong_rapidlyDecreasingForwardShift_linear_sub_id`,
  `LocallyConvex.rapidlyDecreasingLinearAntidual_not_mem_range`,
  `LocallyConvex.exists_antidualExtensionStrong_sub_id_ne_zero_rapidlyDecreasing`
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace LocallyConvex

/-! ### Canonical rigged Hilbert triple `s(ℤ) ↪ ℓ²(ℤ, 𝕜) ↪ s(ℤ)^×` and shift witnesses -/

section RapidlyDecreasingTriple

section Embedding

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For every `x : KotheSeqSpace 𝕜 rapidlyDecreasingMatrix 1`, the coordinate sequence `(⇑x)`
lies in `ℓ²(ℤ, 𝕜)` and satisfies `‖toLp x‖ ≤ seminorm 𝕜 rapidlyDecreasingMatrix 1 0 x`. -/
theorem memℓp_two_rapidlyDecreasing
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    Memℓp (⇑x) 2 ∧
      ∃ S : ℝ, 0 ≤ S ∧
        S = KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0 x ∧
        ∑' j : ℤ, ‖x j‖ ^ (2 : ℝ≥0∞).toReal ≤ S ^ (2 : ℝ≥0∞).toReal := by
  have hsum1 : Summable (fun j : ℤ ↦ ‖x j‖ * ((|j| : ℝ) + 1)) := by
    have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl).mp x.mem 0
    simpa [KotheSeqSpace.rapidlyDecreasingMatrix_apply] using hx
  let S := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0 x
  have hS_nonneg : 0 ≤ S := apply_nonneg _ _
  have hS_eq : S = ∑' j : ℤ, ‖x j‖ * ((|j| : ℝ) + 1) := by
    simpa [S, KotheSeqSpace.rapidlyDecreasingMatrix_apply] using
      KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix)
        (p := 1) le_rfl 0 x
  have hle_j : ∀ j : ℤ, ‖x j‖ ≤ S := fun j ↦ by
    have h1 : (1 : ℝ) ≤ (|j| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      linarith
    have h2 : ‖x j‖ * ((|j| : ℝ) + 1) ≤ S := by
      simpa [S, KotheSeqSpace.rapidlyDecreasingMatrix_apply] using
        KotheSeqSpace.norm_coord_mul_le_seminorm (𝕜 := 𝕜)
          (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) 0 x j
    exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans h2
  have hmaj : ∀ j : ℤ, ‖x j‖ ^ (2 : ℝ≥0∞).toReal ≤ S * (‖x j‖ * ((|j| : ℝ) + 1)) := fun j ↦ by
    have h1 : (1 : ℝ) ≤ (|j| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      linarith
    have h2 : ‖x j‖ ≤ ‖x j‖ * ((|j| : ℝ) + 1) := le_mul_of_one_le_right (norm_nonneg _) h1
    have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hto, Real.rpow_two, sq]
    exact (mul_le_mul_of_nonneg_right (hle_j j) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 hS_nonneg)
  have hsum2 : Summable (fun j : ℤ ↦ ‖x j‖ ^ (2 : ℝ≥0∞).toReal) :=
    (hsum1.mul_left S).of_nonneg_of_le (fun _ ↦ by positivity) hmaj
  have hmem : Memℓp (⇑x) 2 := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr hsum2
  refine ⟨hmem, S, hS_nonneg, rfl, ?_⟩
  have htsum : ∑' j : ℤ, ‖x j‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∑' j : ℤ, S * (‖x j‖ * ((|j| : ℝ) + 1)) :=
    hsum2.tsum_le_tsum hmaj (hsum1.mul_left S)
  rw [tsum_mul_left, ← hS_eq] at htsum
  simpa [sq] using htsum

/-- Canonical continuous linear embedding of the nuclear Fréchet sequence space
`s(ℤ) = KotheSeqSpace 𝕜 rapidlyDecreasingMatrix 1` into `ℓ²(ℤ, 𝕜)`. -/
noncomputable def rapidlyDecreasingToLp2 :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜] ℓ²(ℤ, 𝕜) :=
  let f : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →ₗ[𝕜] ℓ²(ℤ, 𝕜) :=
    { toFun := fun x ↦ ⟨⇑x, (memℓp_two_rapidlyDecreasing x).1⟩
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  { __ := f
    cont :=
      (KotheSeqSpace.withSeminorms 𝕜
        KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_normedSpace_rng (ℓ²(ℤ, 𝕜)) f
        ⟨{0}, 1, fun x ↦ by
          obtain ⟨_, S, hS_nonneg, hSeq, htsum⟩ := memℓp_two_rapidlyDecreasing x
          have hnorm : ‖f x‖ ≤ S :=
            lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) hS_nonneg htsum
          simpa [f, ← hSeq] using hnorm⟩ }

/-- Coordinate evaluation of `LocallyConvex.rapidlyDecreasingToLp2`. -/
@[simp, grind =]
theorem rapidlyDecreasingToLp2_apply
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    rapidlyDecreasingToLp2 (𝕜 := 𝕜) x j = x j := rfl

/-- Norm bound `‖rapidlyDecreasingToLp2 x‖ ≤ seminorm 0 x`. -/
theorem norm_rapidlyDecreasingToLp2_le
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    ‖rapidlyDecreasingToLp2 (𝕜 := 𝕜) x‖ ≤
      KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0 x := by
  obtain ⟨_, S, hS_nonneg, hSeq, htsum⟩ := memℓp_two_rapidlyDecreasing x
  rw [← hSeq]
  exact lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) hS_nonneg htsum

/-- `LocallyConvex.rapidlyDecreasingToLp2` is injective. -/
theorem rapidlyDecreasingToLp2_injective :
    Function.Injective (rapidlyDecreasingToLp2 (𝕜 := 𝕜)) := by
  intro x y hxy
  exact KotheSeqSpace.ext_of_forall fun j ↦ by
    have hj : rapidlyDecreasingToLp2 (𝕜 := 𝕜) x j = rapidlyDecreasingToLp2 (𝕜 := 𝕜) y j :=
      congrFun (congrArg (fun z : ℓ²(ℤ, 𝕜) ↦ (z : ℤ → 𝕜)) hxy) j
    simpa only [rapidlyDecreasingToLp2_apply] using hj

/-- `LocallyConvex.rapidlyDecreasingToLp2` has dense range in `ℓ²(ℤ, 𝕜)`. -/
theorem denseRange_rapidlyDecreasingToLp2 :
    DenseRange (rapidlyDecreasingToLp2 (𝕜 := 𝕜)) := by
  classical
  change Dense (Set.range (rapidlyDecreasingToLp2 (𝕜 := 𝕜)))
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro f
  have hhas : HasSum (fun j : ℤ ↦ lp.single 2 j (f j)) f :=
    lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) f
  refine mem_closure_of_tendsto hhas (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ j ∈ s, KotheSeqSpace.single j (f j), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext i
  simp [KotheSeqSpace.single_apply, lp.single_apply, Pi.single_apply]

/-- Injectivity of the strong antidual Gelfand embedding on `s(ℤ) ↪ ℓ²(ℤ, 𝕜)`. -/
theorem antidualGelfand_rapidlyDecreasing_injective :
    Function.Injective (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) :=
  antidualGelfand_injective _ denseRange_rapidlyDecreasingToLp2

/-- Weak-$*$ density of the antidual Gelfand embedding on `s(ℤ) ↪ ℓ²(ℤ, 𝕜)`. -/
theorem denseRange_antidualGelfandWeak_rapidlyDecreasing :
    DenseRange (antidualGelfandWeak (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) :=
  denseRange_antidualGelfandWeak _ rapidlyDecreasingToLp2_injective

/-- For the rigged Hilbert triple `s(ℤ) ↪ ℓ²(ℤ, 𝕜) ↪ s(ℤ)^×`, the orthonormal sequence
`lp.single 2 (n : ℤ) (1 : 𝕜)` converges to `0` even in the **strong** antidual topology on
`s(ℤ) →SL[starRingEnd 𝕜] 𝕜`. -/
theorem tendsto_antidualGelfand_rapidlyDecreasing_single_zero :
    Tendsto
      (fun n : ℕ ↦
        antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))
          (lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜)))
      atTop (𝓝 0) := by
  let ι := rapidlyDecreasingToLp2 (𝕜 := 𝕜)
  let sZ := KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1
  have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    (𝕜₁ := 𝕜) (E := sZ) (F := 𝕜) (σ := starRingEnd 𝕜) Metric.nhds_basis_ball
  rw [hbasis.tendsto_right_iff]
  rintro ⟨S, ε⟩ ⟨hS, hε⟩
  dsimp only at hS hε
  have hV : (KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0).ball 0 1 ∈
      𝓝 (0 : sZ) :=
    Seminorm.ball_mem_nhds
      ((KotheSeqSpace.withSeminorms 𝕜
        KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_seminorm 0)
      one_pos
  obtain ⟨r, hr_pos, hr_abs⟩ := (hS hV).exists_pos
  let c : 𝕜 := ((r + 1 : ℝ) : 𝕜)
  have hc_norm : r ≤ ‖c‖ := by
    rw [RCLike.norm_ofReal, abs_of_pos (by linarith)]
    linarith
  have hS_sub := hr_abs c hc_norm
  have hM : ∀ φ ∈ S,
      KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0 φ ≤ r + 1 := by
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := hS_sub hφ
    rw [Seminorm.mem_ball_zero] at hψ
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hψ.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((r + 1) / ε)
  rw [eventually_atTop]
  refine ⟨N, fun n hn φ hφ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hval :
      ‖antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))
        (lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜)) φ‖ = ‖φ (n : ℤ)‖ := by
    rw [antidualGelfand_apply, lp.inner_single_right, rapidlyDecreasingToLp2_apply,
      RCLike.inner_apply, one_mul, RCLike.norm_conj]
  have hcoord : ‖φ (n : ℤ)‖ * ((n : ℝ) + 1) ≤ r + 1 := by
    have h1 := KotheSeqSpace.norm_coord_mul_le_seminorm (𝕜 := 𝕜)
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) 0 φ (n : ℤ)
    have h2 : KotheSeqSpace.rapidlyDecreasingMatrix (n : ℤ) 0 = (n : ℝ) + 1 := by
      rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
      norm_cast
      simp
    rw [h2] at h1
    exact h1.trans (hM φ hφ)
  have hlt : ‖φ (n : ℤ)‖ < ε := by
    have hdiv : ‖φ (n : ℤ)‖ ≤ (r + 1) / ((n : ℝ) + 1) := (le_div_iff₀ hn_pos).mpr hcoord
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv_lt : (r + 1) / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn_pos, mul_comm]
      have h1 : (r + 1) / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      exact (div_lt_iff₀ hε).mp h1
    exact hdiv.trans_lt hdiv_lt
  dsimp only [ι]
  rw [Metric.mem_ball, dist_zero_right, hval]
  exact hlt

/-- **Strong-topology non-inducing witness**: on the proper Fréchet--Hilbert triple
`s(ℤ) ↪ ℓ²(ℤ, 𝕜) ↪ s(ℤ)^×`, `antidualGelfand` is continuous and injective, yet NOT
`Topology.IsInducing` for the strong dual topology on `s(ℤ) →SL[starRingEnd 𝕜] 𝕜`. -/
theorem not_isInducing_antidualGelfand_rapidlyDecreasing :
    ¬ Topology.IsInducing (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) := by
  intro hind
  have he : Tendsto (fun n : ℕ ↦ (lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))) atTop (𝓝 0) := by
    rw [hind.tendsto_nhds_iff]
    simpa only [Function.comp_def, map_zero] using
      tendsto_antidualGelfand_rapidlyDecreasing_single_zero (𝕜 := 𝕜)
  have hnorm : Tendsto (fun n : ℕ ↦ ‖(lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, norm_zero] using
      continuous_norm.continuousAt.tendsto.comp he
  have hconst : (fun n : ℕ ↦ ‖(lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))‖) = fun _ ↦ (1 : ℝ) := by
    ext n; simp [lp.norm_single]
  rw [hconst] at hnorm
  exact one_ne_zero (tendsto_const_nhds_iff.mp hnorm)

/-- The weak-$*$ embedding `antidualGelfandWeak` on `s(ℤ) ↪ ℓ²(ℤ, 𝕜)` is also NOT
`Topology.IsInducing`. -/
theorem not_isInducing_antidualGelfandWeak_rapidlyDecreasing :
    ¬ Topology.IsInducing (antidualGelfandWeak (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) := by
  intro hind
  have he_weak : Tendsto
      (fun n : ℕ ↦
        antidualGelfandWeak (rapidlyDecreasingToLp2 (𝕜 := 𝕜))
          (lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜)))
      atTop (𝓝 0) := by
    have hcont :=
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (starRingEnd 𝕜)
        (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) 𝕜).continuous
    simpa only [Function.comp_def, map_zero, toPointwiseConvergenceCLM_antidualGelfand] using
      hcont.continuousAt.tendsto.comp
        (tendsto_antidualGelfand_rapidlyDecreasing_single_zero (𝕜 := 𝕜))
  have he : Tendsto (fun n : ℕ ↦ (lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))) atTop (𝓝 0) := by
    rw [hind.tendsto_nhds_iff]
    simpa only [Function.comp_def, map_zero] using he_weak
  have hnorm : Tendsto (fun n : ℕ ↦ ‖(lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, norm_zero] using
      continuous_norm.continuousAt.tendsto.comp he
  have hconst : (fun n : ℕ ↦ ‖(lp.single 2 (n : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))‖) = fun _ ↦ (1 : ℝ) := by
    ext n; simp [lp.norm_single]
  rw [hconst] at hnorm
  exact one_ne_zero (tendsto_const_nhds_iff.mp hnorm)

end Embedding

/-! #### Shift operator extension and tempered distribution witnesses on `s(ℤ)` -/

/-- Bilateral forward shift `(F h) j = h (j - 1)` on `ℓ²(ℤ, 𝕜)`. -/
noncomputable def lpZForwardShift (𝕜 : Type*) [RCLike 𝕜] : ℓ²(ℤ, 𝕜) →L[𝕜] ℓ²(ℤ, 𝕜) :=
  let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
  let f : ℓ²(ℤ, 𝕜) →ₗ[𝕜] ℓ²(ℤ, 𝕜) :=
    { toFun := fun h ↦
        ⟨fun j ↦ h (j - 1),
          (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
            (((lp.memℓp h).summable (by norm_num)).comp_injective e.injective)⟩
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  f.mkContinuous 1 fun h ↦ by
    have hsum :
        ∑' j : ℤ, ‖f h j‖ ^ (2 : ℝ≥0∞).toReal = ∑' j : ℤ, ‖h j‖ ^ (2 : ℝ≥0∞).toReal :=
      e.tsum_eq (fun j ↦ ‖h j‖ ^ (2 : ℝ≥0∞).toReal)
    rw [one_mul]
    exact lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg _)
      (hsum ▸ (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) h).symm.le)

/-- Coordinate formula for `LocallyConvex.lpZForwardShift`. -/
@[simp, grind =]
theorem lpZForwardShift_apply {𝕜 : Type*} [RCLike 𝕜] (h : ℓ²(ℤ, 𝕜)) (j : ℤ) :
    lpZForwardShift 𝕜 h j = h (j - 1) := rfl

/-- Bilateral backward shift `(B h) j = h (j + 1)` on `ℓ²(ℤ, 𝕜)`. -/
noncomputable def lpZBackwardShift (𝕜 : Type*) [RCLike 𝕜] : ℓ²(ℤ, 𝕜) →L[𝕜] ℓ²(ℤ, 𝕜) :=
  let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
  let f : ℓ²(ℤ, 𝕜) →ₗ[𝕜] ℓ²(ℤ, 𝕜) :=
    { toFun := fun h ↦
        ⟨fun j ↦ h (j + 1),
          (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
            (((lp.memℓp h).summable (by norm_num)).comp_injective e.injective)⟩
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  f.mkContinuous 1 fun h ↦ by
    have hsum :
        ∑' j : ℤ, ‖f h j‖ ^ (2 : ℝ≥0∞).toReal = ∑' j : ℤ, ‖h j‖ ^ (2 : ℝ≥0∞).toReal :=
      e.tsum_eq (fun j ↦ ‖h j‖ ^ (2 : ℝ≥0∞).toReal)
    rw [one_mul]
    exact lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg _)
      (hsum ▸ (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) h).symm.le)

/-- Coordinate formula for `LocallyConvex.lpZBackwardShift`. -/
@[simp, grind =]
theorem lpZBackwardShift_apply {𝕜 : Type*} [RCLike 𝕜] (h : ℓ²(ℤ, 𝕜)) (j : ℤ) :
    lpZBackwardShift 𝕜 h j = h (j + 1) := rfl

/-- The Hilbert-space adjoint of `lpZForwardShift 𝕜` is `lpZBackwardShift 𝕜`. -/
theorem adjoint_lpZForwardShift {𝕜 : Type*} [RCLike 𝕜] :
    ContinuousLinearMap.adjoint (lpZForwardShift 𝕜) = lpZBackwardShift 𝕜 := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro h₁ h₂
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hshift := (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ ⟪h₁ j, h₂ (j - 1)⟫_𝕜)
  have hadd : ∀ c : ℤ, (Equiv.addRight (1 : ℤ)) c = c + 1 := fun _ ↦ rfl
  simp only [hadd] at hshift
  simpa only [lpZBackwardShift_apply, lpZForwardShift_apply, RCLike.inner_apply,
    add_sub_cancel_right] using hshift

/-- The unweighted bilateral forward shift `T x j = x (j - 1)` on
`s(ℤ) = KotheSeqSpace 𝕜 rapidlyDecreasingMatrix 1`. -/
noncomputable def rapidlyDecreasingForwardShift (𝕜 : Type*) [RCLike 𝕜] :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 :=
  KotheSeqSpace.biWeightedForwardShiftCLM (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix)
    (p := 1) (fun _ : ℤ ↦ (1 : 𝕜)) KotheSeqSpace.fwDefined_rapidlyDecreasing_one

section ShiftLemmas

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coordinate formula for `LocallyConvex.rapidlyDecreasingForwardShift`. -/
@[simp, grind =]
theorem rapidlyDecreasingForwardShift_apply
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    rapidlyDecreasingForwardShift 𝕜 x j = x (j - 1) := by
  simpa only [rapidlyDecreasingForwardShift, one_mul] using
    KotheSeqSpace.biWeightedForwardShiftCLM_apply
      (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) (fun _ : ℤ ↦ (1 : 𝕜))
      KotheSeqSpace.fwDefined_rapidlyDecreasing_one x j

/-- `rapidlyDecreasingToLp2` intertwines `rapidlyDecreasingForwardShift 𝕜` on `s(ℤ)` with
`lpZForwardShift 𝕜` on `ℓ²(ℤ, 𝕜)`. -/
theorem lpZForwardShift_comp_rapidlyDecreasingToLp2 :
    (lpZForwardShift 𝕜).comp (rapidlyDecreasingToLp2 (𝕜 := 𝕜)) =
      (rapidlyDecreasingToLp2 (𝕜 := 𝕜)).comp (rapidlyDecreasingForwardShift 𝕜) := by
  ext x j
  simp only [ContinuousLinearMap.comp_apply, lpZForwardShift_apply, rapidlyDecreasingToLp2_apply,
    rapidlyDecreasingForwardShift_apply]

/-- The antidual extension `antidualExtensionStrong (rapidlyDecreasingForwardShift 𝕜)` restricts
on `ℓ²(ℤ, 𝕜)` (via `antidualGelfand`) to `lpZBackwardShift 𝕜`. -/
theorem antidualExtensionStrong_rapidlyDecreasingForwardShift_comp :
    (antidualExtensionStrong (rapidlyDecreasingForwardShift 𝕜)).comp
        (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) =
      (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))).comp (lpZBackwardShift 𝕜) := by
  rw [← adjoint_lpZForwardShift]
  exact antidualExtensionStrong_comp_adjoint_of_intertwine _ _ (lpZForwardShift 𝕜)
    lpZForwardShift_comp_rapidlyDecreasingToLp2

/-- Continuous conjugate-linear functional `φ ↦ ∑' j, c j * starRingEnd 𝕜 (φ j)` on `s(ℤ)` for
any weight `c : ℤ → 𝕜` bounded by `rapidlyDecreasingMatrix j 0 = |j| + 1`. -/
noncomputable def rapidlyDecreasingWeightAntidual (c : ℤ → 𝕜)
    (hc : ∀ j : ℤ, ‖c j‖ ≤ KotheSeqSpace.rapidlyDecreasingMatrix j 0) :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜 :=
  let hsum (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
      Summable (fun j : ℤ ↦ c j * starRingEnd 𝕜 (x j)) := by
    have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl).mp x.mem 0
    have h1 : Summable (fun j : ℤ ↦ ‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j 0) := by
      simpa using hx
    refine h1.of_norm_bounded (fun j ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)
  let f : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →ₛₗ[starRingEnd 𝕜] 𝕜 :=
    { toFun := fun x ↦ ∑' j : ℤ, c j * starRingEnd 𝕜 (x j)
      map_add' := fun x y ↦ by
        simp only [KotheSeqSpace.coe_add, map_add, mul_add]
        exact (hsum x).tsum_add (hsum y)
      map_smul' := fun r x ↦ by
        simp only [KotheSeqSpace.coe_smul, smul_eq_mul, map_mul, mul_left_comm (c _)]
        exact tsum_mul_left }
  { __ := f
    cont :=
      (KotheSeqSpace.withSeminorms 𝕜
        KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_normedSpace_rng
        𝕜 f ⟨{0}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton,
            one_smul, f, LinearMap.coe_mk, AddHom.coe_mk]
          have hS : KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0 x =
              ∑' j : ℤ, ‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j 0 := by
            simpa using KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜)
              (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl 0 x
          rw [hS]
          have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff
            (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl).mp x.mem 0
          have h1 : Summable (fun j : ℤ ↦ ‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j 0) := by
            simpa using hx
          refine (norm_tsum_le_tsum_norm (hsum x).norm).trans ?_
          exact Summable.tsum_le_tsum (fun j ↦ by
            rw [norm_mul, RCLike.norm_conj, mul_comm]
            exact mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)) (hsum x).norm h1⟩ }

@[simp, grind =]
theorem rapidlyDecreasingWeightAntidual_apply (c : ℤ → 𝕜)
    (hc : ∀ j : ℤ, ‖c j‖ ≤ KotheSeqSpace.rapidlyDecreasingMatrix j 0)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    rapidlyDecreasingWeightAntidual c hc x = ∑' j : ℤ, c j * starRingEnd 𝕜 (x j) := rfl

/-- Evaluation of `LocallyConvex.rapidlyDecreasingWeightAntidual` at a basis vector `single i a`. -/
theorem rapidlyDecreasingWeightAntidual_single (c : ℤ → 𝕜)
    (hc : ∀ j : ℤ, ‖c j‖ ≤ KotheSeqSpace.rapidlyDecreasingMatrix j 0) (i : ℤ) (a : 𝕜) :
    rapidlyDecreasingWeightAntidual c hc (KotheSeqSpace.single i a) =
      c i * starRingEnd 𝕜 a := by
  classical
  rw [rapidlyDecreasingWeightAntidual_apply, tsum_eq_single i]
  · simp [KotheSeqSpace.single_apply_self]
  · intro j hji
    simp [hji]

end ShiftLemmas

/-- The constant-sum tempered antidual functional `δ_all : φ ↦ ∑' j : ℤ, starRingEnd 𝕜 (φ j)`
on `s(ℤ)`. -/
noncomputable def rapidlyDecreasingConstAntidual (𝕜 : Type*) [RCLike 𝕜] :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜 :=
  rapidlyDecreasingWeightAntidual (fun _ : ℤ ↦ (1 : 𝕜)) fun j ↦ by
    rw [norm_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
    have hj : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
    simp [hj]

@[simp]
theorem rapidlyDecreasingConstAntidual_apply {𝕜 : Type*} [RCLike 𝕜]
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    rapidlyDecreasingConstAntidual 𝕜 x = ∑' j : ℤ, starRingEnd 𝕜 (x j) := by
  simp [rapidlyDecreasingConstAntidual]

/-- The linearly growing tempered antidual functional
`F_lin : φ ↦ ∑' j : ℤ, (j : 𝕜) * starRingEnd 𝕜 (φ j)` on `s(ℤ)`. -/
noncomputable def rapidlyDecreasingLinearAntidual (𝕜 : Type*) [RCLike 𝕜] :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜 :=
  rapidlyDecreasingWeightAntidual (fun j : ℤ ↦ (j : 𝕜)) fun j ↦ by
    rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply, pow_one, ← RCLike.ofReal_intCast,
      RCLike.norm_ofReal, ← Int.cast_abs]
    have hj : (0 : ℝ) ≤ ((|j| : ℤ) : ℝ) := by positivity
    linarith

section TemperedWitnesses

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp]
theorem rapidlyDecreasingLinearAntidual_apply
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    rapidlyDecreasingLinearAntidual 𝕜 x = ∑' j : ℤ, (j : 𝕜) * starRingEnd 𝕜 (x j) := rfl

/-- `rapidlyDecreasingConstAntidual 𝕜` is nonzero and invariant (a generalized eigenvector with
eigenvalue `1`) under `antidualExtensionStrong (rapidlyDecreasingForwardShift 𝕜)`. -/
theorem antidualExtensionStrong_rapidlyDecreasingForwardShift_const :
    rapidlyDecreasingConstAntidual 𝕜 ≠ 0 ∧
      antidualExtensionStrong (rapidlyDecreasingForwardShift 𝕜)
          (rapidlyDecreasingConstAntidual 𝕜) =
        rapidlyDecreasingConstAntidual 𝕜 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 := congr($h0 (KotheSeqSpace.single (0 : ℤ) (1 : 𝕜)))
    have hsingle :
        rapidlyDecreasingConstAntidual 𝕜 (KotheSeqSpace.single (0 : ℤ) (1 : 𝕜)) = 1 := by
      simp [rapidlyDecreasingConstAntidual]
    rw [hsingle, zero_apply] at h1
    exact one_ne_zero h1
  · ext φ
    simp only [antidualExtensionStrong_apply, rapidlyDecreasingConstAntidual_apply,
      rapidlyDecreasingForwardShift_apply]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ starRingEnd 𝕜 (φ j))

/-- `rapidlyDecreasingConstAntidual 𝕜` does NOT belong to the range of `antidualGelfand` on
`s(ℤ) ↪ ℓ²(ℤ, 𝕜)`: it is a genuine tempered functional outside `ℓ²(ℤ, 𝕜)`. -/
theorem rapidlyDecreasingConstAntidual_not_mem_range :
    rapidlyDecreasingConstAntidual 𝕜 ∉
      Set.range (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) := by
  rintro ⟨h, hh⟩
  have hcoord : ∀ j : ℤ, h j = 1 := fun j ↦ by
    have h1 := congr($hh (KotheSeqSpace.single j (1 : 𝕜)))
    have hlhs : antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜)) h
        (KotheSeqSpace.single j (1 : 𝕜)) = h j := by
      rw [antidualGelfand_apply, lp.inner_eq_tsum, tsum_eq_single j]
      · simp [KotheSeqSpace.single_apply_self]
      · intro i hij
        simp [hij]
    have hrhs : rapidlyDecreasingConstAntidual 𝕜 (KotheSeqSpace.single j (1 : 𝕜)) = 1 := by
      simp [rapidlyDecreasingConstAntidual]
    rw [hlhs, hrhs] at h1
    exact h1
  have hsum : Summable (fun j : ℤ ↦ ‖h j‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp h).summable (by norm_num)
  have hzero : Tendsto (fun n : ℕ ↦ ‖h (n : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hsum.tendsto_cofinite_zero.comp Nat.cast_injective.tendsto_cofinite
  have hconst : (fun n : ℕ ↦ ‖h (n : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ (1 : ℝ) := by
    ext n; simp [hcoord (n : ℤ)]
  rw [hconst] at hzero
  exact one_ne_zero (tendsto_const_nhds_iff.mp hzero)

/-- Under the shift extension on `s(ℤ)^×`, the linearly growing tempered functional
`rapidlyDecreasingLinearAntidual 𝕜` satisfies
`(antidualExtensionStrong T - id) F_lin = δ_all ≠ 0`. -/
theorem antidualExtensionStrong_rapidlyDecreasingForwardShift_linear_sub_id :
    (antidualExtensionStrong (rapidlyDecreasingForwardShift 𝕜) -
        ContinuousLinearMap.id 𝕜
          (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜))
        (rapidlyDecreasingLinearAntidual 𝕜) =
      rapidlyDecreasingConstAntidual 𝕜 := by
  ext φ
  simp only [sub_apply, antidualExtensionStrong_apply, ContinuousLinearMap.id_apply,
    rapidlyDecreasingLinearAntidual_apply, rapidlyDecreasingForwardShift_apply,
    rapidlyDecreasingConstAntidual_apply]
  have h1 : (∑' j : ℤ, (j : 𝕜) * starRingEnd 𝕜 (φ (j - 1))) =
      ∑' j : ℤ, ((j + 1 : ℤ) : 𝕜) * starRingEnd 𝕜 (φ j) := by
    have hshift :=
      ((Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ (j : 𝕜) * starRingEnd 𝕜 (φ (j - 1)))).symm
    have hadd : ∀ c : ℤ, (Equiv.addRight (1 : ℤ)) c = c + 1 := fun _ ↦ rfl
    simp only [hadd, add_sub_cancel_right] at hshift
    exact hshift
  have hsum1 : Summable (fun j : ℤ ↦ ((j + 1 : ℤ) : 𝕜) * starRingEnd 𝕜 (φ j)) := by
    have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl).mp φ.mem 0
    have h0 : Summable (fun j : ℤ ↦ ‖φ j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j 0) := by
      simpa using hx
    refine (h0.mul_left (2 : ℝ)).of_norm_bounded (fun j ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, KotheSeqSpace.rapidlyDecreasingMatrix_apply, pow_one]
    have hnorm : ‖((j + 1 : ℤ) : 𝕜)‖ ≤ 2 * ((|j| : ℝ) + 1) := by
      rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]
      have htri : |(j + 1 : ℤ)| ≤ |j| + 1 := by
        simpa using abs_add_le j 1
      have htri' : ((|(j + 1 : ℤ)| : ℤ) : ℝ) ≤ (|j| : ℝ) + 1 := by exact_mod_cast htri
      have habs : |((j + 1 : ℤ) : ℝ)| = ((|(j + 1 : ℤ)| : ℤ) : ℝ) :=
        (Int.cast_abs (R := ℝ) (a := j + 1)).symm
      have hj : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      linarith
    calc ‖((j + 1 : ℤ) : 𝕜)‖ * ‖φ j‖ ≤ (2 * ((|j| : ℝ) + 1)) * ‖φ j‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = 2 * (‖φ j‖ * ((|j| : ℝ) + 1)) := by ring
  have hsum2 : Summable (fun j : ℤ ↦ (j : 𝕜) * starRingEnd 𝕜 (φ j)) := by
    have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl).mp φ.mem 0
    have h0 : Summable (fun j : ℤ ↦ ‖φ j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j 0) := by
      simpa using hx
    refine h0.of_norm_bounded (fun j ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, KotheSeqSpace.rapidlyDecreasingMatrix_apply, pow_one,
      ← RCLike.ofReal_intCast, RCLike.norm_ofReal, ← Int.cast_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  rw [h1, ← hsum1.tsum_sub hsum2]
  refine tsum_congr fun j ↦ ?_
  push_cast
  ring

/-- `rapidlyDecreasingLinearAntidual 𝕜` also lies outside the range of `antidualGelfand` on
`s(ℤ) ↪ ℓ²(ℤ, 𝕜)`. -/
theorem rapidlyDecreasingLinearAntidual_not_mem_range :
    rapidlyDecreasingLinearAntidual 𝕜 ∉
      Set.range (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) := by
  rintro ⟨h, hh⟩
  have hcoord : ∀ j : ℤ, h j = (j : 𝕜) := fun j ↦ by
    have hj := congr($hh (KotheSeqSpace.single j (1 : 𝕜)))
    have hlhs : antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜)) h
        (KotheSeqSpace.single j (1 : 𝕜)) = h j := by
      rw [antidualGelfand_apply, lp.inner_eq_tsum, tsum_eq_single j]
      · simp [KotheSeqSpace.single_apply_self]
      · intro i hij
        simp [hij]
    have hrhs : rapidlyDecreasingLinearAntidual 𝕜 (KotheSeqSpace.single j (1 : 𝕜)) = (j : 𝕜) := by
      simp [rapidlyDecreasingLinearAntidual]
    rw [hlhs, hrhs] at hj
    exact hj
  have hsum : Summable (fun j : ℤ ↦ ‖h j‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp h).summable (by norm_num)
  have hzero : Tendsto (fun n : ℕ ↦ ‖h (n : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hsum.tendsto_cofinite_zero.comp Nat.cast_injective.tendsto_cofinite
  have hle : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ ‖h (n : ℤ)‖ ^ (2 : ℝ≥0∞).toReal := fun n hn ↦ by
    rw [hcoord (n : ℤ)]
    simp only [Int.cast_natCast, RCLike.norm_natCast]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hto, Real.rpow_two]
    nlinarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) (1 / 2) (by norm_num)
  have hN1 := hN (max N 1) (le_max_left _ _)
  have hN2 := hle (max N 1) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN1
  linarith

/-- Concrete non-triviality witness for `antidualExtensionStrong` on `s(ℤ) ↪ ℓ²(ℤ, 𝕜) ↪ s(ℤ)^×`:
for `T = rapidlyDecreasingForwardShift 𝕜`, there exist BOTH an element `F₀` in the range of
`antidualGelfand` (coming from `ℓ²(ℤ, 𝕜)`) and a tempered functional `F₁` outside `ℓ²(ℤ, 𝕜)`
such that `(antidualExtensionStrong T - id) F ≠ 0`. -/
theorem exists_antidualExtensionStrong_sub_id_ne_zero_rapidlyDecreasing :
    ∃ (T : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1)
      (F₀ F₁ : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜),
      F₀ ∈ Set.range (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) ∧
        F₁ ∉ Set.range (antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜))) ∧
        F₀ ≠ 0 ∧ F₁ ≠ 0 ∧
        (antidualExtensionStrong T - ContinuousLinearMap.id 𝕜
          (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜))
          F₀ ≠ 0 ∧
        (antidualExtensionStrong T - ContinuousLinearMap.id 𝕜
          (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →SL[starRingEnd 𝕜] 𝕜))
          F₁ ≠ 0 := by
  let T := rapidlyDecreasingForwardShift 𝕜
  let F₀ :=
    antidualGelfand (rapidlyDecreasingToLp2 (𝕜 := 𝕜)) (lp.single 2 (0 : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜))
  let F₁ := rapidlyDecreasingLinearAntidual 𝕜
  refine ⟨T, F₀, F₁, ⟨(lp.single 2 (0 : ℤ) (1 : 𝕜) : ℓ²(ℤ, 𝕜)), rfl⟩,
    rapidlyDecreasingLinearAntidual_not_mem_range, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congr($h0 (KotheSeqSpace.single (0 : ℤ) (1 : 𝕜)))
    simp only [F₀, antidualGelfand_apply, lp.inner_single_right, rapidlyDecreasingToLp2_apply,
      KotheSeqSpace.single_apply_self, RCLike.inner_apply, map_one, one_mul, zero_apply] at h1
    exact one_ne_zero h1
  · intro h0
    have h1 := congr($h0 (KotheSeqSpace.single (1 : ℤ) (1 : 𝕜)))
    have hrhs : F₁ (KotheSeqSpace.single (1 : ℤ) (1 : 𝕜)) = 1 := by
      simp [F₁, rapidlyDecreasingLinearAntidual]
    rw [hrhs, zero_apply] at h1
    exact one_ne_zero h1
  · intro h0
    have h1 := congr($h0 (KotheSeqSpace.single (0 : ℤ) (1 : 𝕜)))
    have hne : KotheSeqSpace.single (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1)
        (0 : ℤ) (1 : 𝕜) (-1 : ℤ) = 0 :=
      KotheSeqSpace.single_apply_ne (by decide : (-1 : ℤ) ≠ 0) 1
    simp only [F₀, T, sub_apply, antidualExtensionStrong_apply, ContinuousLinearMap.id_apply,
      antidualGelfand_apply, lp.inner_single_right, rapidlyDecreasingToLp2_apply,
      rapidlyDecreasingForwardShift_apply, KotheSeqSpace.single_apply_self, RCLike.inner_apply,
      map_one, one_mul, zero_apply] at h1
    rw [show (0 - 1 : ℤ) = -1 from rfl, hne, map_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  · rw [antidualExtensionStrong_rapidlyDecreasingForwardShift_linear_sub_id]
    exact antidualExtensionStrong_rapidlyDecreasingForwardShift_const.1

end TemperedWitnesses

end RapidlyDecreasingTriple

end LocallyConvex
