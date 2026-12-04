/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.PaleyWiener
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.SupportQuotient

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Compactly Supported Difference Solutions, Quotient Isomorphisms, and Schauder Lifts

For `γ > 1` and compact subsets `K ⊆ (0, ∞)`, this module establishes:

1. **Difference equation with sharp compact support**:
   `ExpSchwartzPosReal.diffOpCLM γ hγ` is injective (`injective_diffOpCLM`), compactly supported
   solutions to `ψ(t) - ψ(γ t) = φ(t)` are unique (`eq_of_diff_eq_supportedIn`), and every
   `φ ∈ ker (periodizeSupportedInCLM K hK γ hγ)` with `K ⊆ [c, d]` (`0 < c`) admits a unique
   solution `ψ` supported in `[γ c, d] ⊆ [c, d]` (`exists_unique_diff_eq_of_mem_ker_Icc`, with
   specializations to `K = b • [a⁻¹, a]` and `K ⊆ [A₀⁻¹, A₀]`). Sharpness of the interval
   support `[γ A₀⁻¹, A₀]` against the smaller symmetric radius `A = |-log γ + log A₀|` is
   witnessed at `γ = 2`, `K = [1/2, 2]` (`not_exists_diff_eq_supportedIn_symmetricRadius`). Also
   bridges `ExpSchwartzPosReal.mellin` with the multiplicative smooth Paley–Wiener theorem.
2. **Quotient isomorphism, lifted Schauder basis, and strong-dual basis**:
   Constructs `periodizeExpSchwartzQuotCLE`, the canonical topological linear isomorphism
   `supportedInQuotEquivExpSchwartzQuotCLE` (`𝓓_K / (ker Φ_γ ∩ 𝓓_K) ≃L[ℂ] 𝒮_E / ker Φ_γ`), the
   uniformly `K`-supported lifted exponential basis `liftedExpBasis`, absolute Schauder bases on
   both quotients (`isAbsoluteSchauderBasis_supportedInQuot`,
   `isAbsoluteSchauderBasis_expSchwartzQuot`), and absolute/unconditional Schauder bases on the
   strong duals (`isAbsoluteSchauderBasis_strongDual_smoothPosRealQuot`,
   `isAbsoluteSchauderBasis_strongDual_supportedInQuot`,
   `isAbsoluteSchauderBasis_strongDual_expSchwartzQuot`).
3. **Split topological extensions**:
   Constructs `periodizeSchwartzQuotCLE`, `diffOpEquivKerPeriodize`, `expSchwartzSplitKerEquiv`,
   and `expSchwartzSplitEquiv` splitting `ExpSchwartzPosReal`.

## Main declarations

- `PeriodicSchauder.Sec4_2_2.injective_diffOpCLM`,
  `PeriodicSchauder.Sec4_2_2.eq_of_diff_eq_supportedIn`,
  `PeriodicSchauder.Sec4_2_2.invScaleCompacts`,
  `PeriodicSchauder.Sec4_2_2.invScaleDilateSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.seminorm_invScaleDilateSupportedInCLM_le`,
  `PeriodicSchauder.Sec4_2_2.exists_unique_diff_eq_of_mem_ker_Icc`,
  `PeriodicSchauder.Sec4_2_2.exists_unique_diff_eq_of_mem_ker_smul_Icc_inv`,
  `PeriodicSchauder.Sec4_2_2.exists_unique_diff_eq_of_mem_ker_Icc_inv`,
  `PeriodicSchauder.Sec4_2_2.ker_periodizeSupportedInCLM_eq_Icc`,
  `PeriodicSchauder.Sec4_2_2.not_exists_diff_eq_supportedIn_symmetricRadius`,
  `PeriodicSchauder.Sec4_2_2.mellin_ofSupportedIn_Icc_inv_iff`
- `PeriodicSchauder.Sec4_2_2.periodizeExpSchwartzQuotCLE`,
  `PeriodicSchauder.Sec4_2_2.isFrechetSpace_expSchwartz_quot`,
  `PeriodicSchauder.Sec4_2_2.isNuclearSpace_expSchwartz_quot`,
  `PeriodicSchauder.Sec4_2_2.supportedInQuotToExpSchwartzQuotCLM`,
  `PeriodicSchauder.Sec4_2_2.supportedInQuotEquivExpSchwartzQuotCLE`
- `PeriodicSchauder.Sec4_2_2.liftedExpBasis`,
  `PeriodicSchauder.Sec4_2_2.supportedInQuotFourierCoeffCLM`,
  `PeriodicSchauder.Sec4_2_2.isAbsoluteSchauderBasis_supportedInQuot`,
  `PeriodicSchauder.Sec4_2_2.expSchwartzQuotFourierCoeffCLM`,
  `PeriodicSchauder.Sec4_2_2.isAbsoluteSchauderBasis_expSchwartzQuot`,
  `PeriodicSchauder.Sec4_2_2.IsAbsoluteSchauderBasis.map_strongDualEquiv`,
  `PeriodicSchauder.Sec4_2_2.isAbsoluteSchauderBasis_strongDual_smoothPosRealQuot`,
  `PeriodicSchauder.Sec4_2_2.isAbsoluteSchauderBasis_strongDual_supportedInQuot`,
  `PeriodicSchauder.Sec4_2_2.isAbsoluteSchauderBasis_strongDual_expSchwartzQuot`
- `PeriodicSchauder.Sec4_2_2.periodizeSchwartzQuotCLE`,
  `PeriodicSchauder.Sec4_2_2.splitEquivOfRightInverse`,
  `PeriodicSchauder.Sec4_2_2.diffOpEquivKerPeriodize`,
  `PeriodicSchauder.Sec4_2_2.expSchwartzSplitKerEquiv`,
  `PeriodicSchauder.Sec4_2_2.expSchwartzSplitEquiv`
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology UniformSpace
open scoped BigOperators ContDiff Distributions NNReal SchwartzMap

namespace PeriodicSchauder.Sec4_2_2

/-! ### 1. Compactly supported difference equation, support bounds, and Paley–Wiener bridge -/

section DifferenceEquation

/-- `ExpSchwartzPosReal.diffOpCLM γ hγ` is injective for every `γ > 1`. -/
theorem injective_diffOpCLM (γ : ℝ) (hγ : 1 < γ) :
    Function.Injective (ExpSchwartzPosReal.diffOpCLM γ hγ) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hstep : ∀ u : ℝ, g.logFun u = g.logFun (u + Real.log γ) := fun u ↦ by
    have h0 := congrArg (fun f : ExpSchwartzPosReal ↦ f.logFun u) hg
    rw [ExpSchwartzPosReal.logFun_diffOpCLM, ExpSchwartzPosReal.logFun_zero, Pi.zero_apply] at h0
    exact sub_eq_zero.1 h0
  have hiter : ∀ (u : ℝ) (n : ℕ), g.logFun u = g.logFun (u + (n : ℝ) * Real.log γ) := by
    intro u n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hstep _
  obtain ⟨C, hC⟩ := g.decay' 0 1
  ext u
  rw [ExpSchwartzPosReal.logFun_zero, Pi.zero_apply]
  have hbound : ∀ n : ℕ, ‖g.logFun u‖ ≤ max C 0 * Real.exp (-(u + (n : ℝ) * Real.log γ)) := by
    intro n
    rw [hiter u n]
    have hle := hC (u + (n : ℝ) * Real.log γ)
    simp only [Nat.cast_one, one_mul, iteratedDeriv_zero] at hle
    have hexp_le : Real.exp (u + (n : ℝ) * Real.log γ) *
        ‖g.logFun (u + (n : ℝ) * Real.log γ)‖ ≤ max C 0 :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_abs_self _)) (norm_nonneg _)).trans
        (hle.trans (le_max_left C 0))
    calc ‖g.logFun (u + (n : ℝ) * Real.log γ)‖
        = (Real.exp (u + (n : ℝ) * Real.log γ) *
            ‖g.logFun (u + (n : ℝ) * Real.log γ)‖) *
            Real.exp (-(u + (n : ℝ) * Real.log γ)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ max C 0 * Real.exp (-(u + (n : ℝ) * Real.log γ)) := by gcongr
  have htend : Tendsto (fun n : ℕ ↦ max C 0 * Real.exp (-(u + (n : ℝ) * Real.log γ)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -(u + (n : ℝ) * Real.log γ)) atTop atBot := by
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log γ) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hT
      exact tendsto_neg_atTop_atBot.comp (tendsto_const_nhds.add_atTop hmul)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  exact norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)
    (norm_nonneg _))

/-- Uniqueness of compactly supported solutions on `(0, ∞)` to `ψ(t) - ψ(γ t) = φ(t)`. -/
theorem eq_of_diff_eq_supportedIn {K₁ K₂ : Compacts ℝ}
    (hK₁ : (K₁ : Set ℝ) ⊆ Set.Ioi 0) (hK₂ : (K₂ : Set ℝ) ⊆ Set.Ioi 0)
    {γ : ℝ} (hγ : 1 < γ) {ψ₁ : 𝓓_{K₁}(ℝ, ℂ)} {ψ₂ : 𝓓_{K₂}(ℝ, ℂ)}
    (h : ∀ t : ℝ, ψ₁ t - ψ₁ (γ * t) = ψ₂ t - ψ₂ (γ * t)) :
    ∀ t : ℝ, ψ₁ t = ψ₂ t := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hdiff : ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM K₁ hK₁ ψ₁) =
      ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM K₂ hK₂ ψ₂) := by
    ext u
    simp only [ExpSchwartzPosReal.logFun_diffOpCLM, logFun_ofSupportedInExpSchwartzCLM]
    have hexp : Real.exp (u + Real.log γ) = γ * Real.exp u := by
      rw [Real.exp_add, Real.exp_log hγpos, mul_comm]
    rw [hexp]
    exact h (Real.exp u)
  have heq := injective_diffOpCLM γ hγ hdiff
  intro t
  have hev := congrArg (fun f : ExpSchwartzPosReal ↦ f.evalPos t) heq
  simpa only [evalPos_ofSupportedInExpSchwartzCLM] using hev

/-- Inverse multiplicative scaling `γ⁻¹ • K = { γ⁻¹ * t | t ∈ K }` of a compact set `K ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def invScaleCompacts (γ : ℝ) (K : Compacts ℝ) : Compacts ℝ :=
  ⟨(fun t : ℝ ↦ γ⁻¹ * t) '' (K : Set ℝ),
    K.isCompact.image (continuous_const.mul continuous_id)⟩

@[simp]
theorem coe_invScaleCompacts (γ : ℝ) (K : Compacts ℝ) :
    (invScaleCompacts γ K : Set ℝ) = (fun t : ℝ ↦ γ⁻¹ * t) '' (K : Set ℝ) := rfl

/-- Membership in `invScaleCompacts γ K` for `γ ≠ 0` is equivalent to `γ * t ∈ K`. -/
theorem mem_invScaleCompacts_iff {γ : ℝ} (hγ : γ ≠ 0) (K : Compacts ℝ) {t : ℝ} :
    t ∈ invScaleCompacts γ K ↔ γ * t ∈ K :=
  ⟨fun ⟨s, hs, ht⟩ ↦ by simpa [← ht, ← mul_assoc, hγ] using hs,
    fun ht ↦ ⟨γ * t, ht, by simp [hγ]⟩⟩

private lemma invScaleDilate_pointwise_le (γ : ℝ) (K : Compacts ℝ) (i : ℕ)
    (ψ : 𝓓_{K}(ℝ, ℂ)) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ ↦ ψ (γ * x)) t‖ ≤ |γ| ^ i * N[ℂ]_{K, i} ψ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ),
    congrFun (iteratedDeriv_comp_const_smul (ψ.contDiff.of_le (mod_cast le_top)) γ) t,
    norm_smul, norm_pow, Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul_of_nonneg_left
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)

/-- Continuous `ℂ`-linear dilation `ψ ↦ (t ↦ ψ (γ * t))` from `𝓓_{K}(ℝ, ℂ)` to
`𝓓_{invScaleCompacts γ K}(ℝ, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def invScaleDilateSupportedInCLM {γ : ℝ} (hγ : γ ≠ 0) (K : Compacts ℝ) :
    𝓓_{K}(ℝ, ℂ) →L[ℂ] 𝓓_{invScaleCompacts γ K}(ℝ, ℂ) :=
  let toLM : 𝓓_{K}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{invScaleCompacts γ K}(ℝ, ℂ) :=
    { toFun ψ := ⟨fun t ↦ ψ (γ * t), ψ.contDiff.comp (contDiff_const.mul contDiff_id),
        fun t ht ↦ ψ.zero_on_compl fun hmem ↦ ht ((mem_invScaleCompacts_iff hγ K).2 hmem)⟩
      map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
      map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded
      (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K)
      (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ (invScaleCompacts γ K)) toLM
      (Seminorm.IsBounded.of_real fun i ↦ ⟨{i}, |γ| ^ i, fun ψ ↦ by
        simp only [Finset.sup_singleton]
        exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) i (toLM ψ)).2
          fun t _ ↦ invScaleDilate_pointwise_le γ K i ψ t⟩) }

@[simp]
theorem invScaleDilateSupportedInCLM_apply {γ : ℝ} (hγ : γ ≠ 0) (K : Compacts ℝ)
    (ψ : 𝓓_{K}(ℝ, ℂ)) (t : ℝ) :
    invScaleDilateSupportedInCLM hγ K ψ t = ψ (γ * t) := rfl

/-- Quantitative seminorm bound `N_{γ⁻¹ K, i}(ψ(γ ·)) ≤ |γ|^i N_{K, i}(ψ)` for `i : ℕ`. -/
theorem seminorm_invScaleDilateSupportedInCLM_le {γ : ℝ} (hγ : γ ≠ 0) (K : Compacts ℝ) (i : ℕ)
    (ψ : 𝓓_{K}(ℝ, ℂ)) :
    N[ℂ]_{invScaleCompacts γ K, i} (invScaleDilateSupportedInCLM hγ K ψ) ≤
      |γ| ^ i * N[ℂ]_{K, i} ψ :=
  (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) i _).2 fun t _ ↦
    invScaleDilate_pointwise_le γ K i ψ t

/-- **Sharp difference-equation theorem**: if `K ⊆ Icc c d` (`0 < c`) lies in `(0, ∞)` and
`φ ∈ ker (periodizeSupportedInCLM K hK γ hγ)`, then there is a unique `ψ ∈ 𝓓_{[γ c, d]}(ℝ, ℂ)`
solving `ψ t - ψ (γ * t) = φ t` (and
`diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM _ _ ψ) = ofSupportedInExpSchwartzCLM K hK φ`). -/
theorem exists_unique_diff_eq_of_mem_ker_Icc (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    {c d γ : ℝ} (hc : 0 < c) (hγ : 1 < γ) (hsub : (K : Set ℝ) ⊆ Icc c d)
    {φ : 𝓓_{K}(ℝ, ℂ)} (hker : periodizeSupportedInCLM K hK γ hγ φ = 0) :
    let M : Compacts ℝ := ⟨Icc (γ * c) d, isCompact_Icc⟩
    let hM : (M : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ (mul_pos (zero_lt_one.trans hγ) hc).trans_le hx.1
    ∃! ψ : 𝓓_{M}(ℝ, ℂ),
      (∀ t : ℝ, ψ t - ψ (γ * t) = φ t) ∧
      ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM M hM ψ) =
        ofSupportedInExpSchwartzCLM K hK φ := by
  intro M hM
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hmem_ker : ofSupportedInExpSchwartzCLM K hK φ ∈
      LinearMap.ker (periodizeCLM γ hγ).toLinearMap := hker
  rw [ker_periodizeCLM_eq_range_diffOpCLM γ hγ] at hmem_ker
  obtain ⟨g, hg⟩ := hmem_ker
  have hg_diff : ∀ u : ℝ, g.logFun u - g.logFun (u + Real.log γ) = φ (Real.exp u) := fun u ↦ by
    have h0 := congrArg (fun f : ExpSchwartzPosReal ↦ f.logFun u) hg
    simpa [ExpSchwartzPosReal.logFun_diffOpCLM, logFun_ofSupportedInExpSchwartzCLM] using h0
  obtain ⟨C, hC⟩ := g.decay' 0 1
  have hvanish_right : ∀ u : ℝ, d < Real.exp u → g.logFun u = 0 := fun u hu ↦ by
    have hstep : ∀ n : ℕ, g.logFun u = g.logFun (u + (n : ℝ) * Real.log γ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        have hgt : d < Real.exp (u + (n : ℝ) * Real.log γ) := by
          rw [Real.exp_add]
          have h1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * Real.log γ) :=
            Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hT.le)
          nlinarith [Real.exp_pos u]
        have hnotK : Real.exp (u + (n : ℝ) * Real.log γ) ∉ (K : Set ℝ) := fun hm ↦
          not_le.2 hgt (hsub hm).2
        have h0 := hg_diff (u + (n : ℝ) * Real.log γ)
        rw [φ.zero_on_compl hnotK, Pi.zero_apply] at h0
        exact sub_eq_zero.1 h0
    have hbd : ∀ n : ℕ, ‖g.logFun u‖ ≤ max C 0 * Real.exp (-(u + (n : ℝ) * Real.log γ)) := by
      intro n
      rw [hstep n]
      have hle := hC (u + (n : ℝ) * Real.log γ)
      simp only [Nat.cast_one, one_mul, iteratedDeriv_zero] at hle
      have hexp_le : Real.exp (u + (n : ℝ) * Real.log γ) *
          ‖g.logFun (u + (n : ℝ) * Real.log γ)‖ ≤ max C 0 :=
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_abs_self _)) (norm_nonneg _)).trans
          (hle.trans (le_max_left C 0))
      calc ‖g.logFun (u + (n : ℝ) * Real.log γ)‖
          = (Real.exp (u + (n : ℝ) * Real.log γ) *
              ‖g.logFun (u + (n : ℝ) * Real.log γ)‖) *
              Real.exp (-(u + (n : ℝ) * Real.log γ)) := by
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ max C 0 * Real.exp (-(u + (n : ℝ) * Real.log γ)) := by gcongr
    have htend : Tendsto (fun n : ℕ ↦ max C 0 * Real.exp (-(u + (n : ℝ) * Real.log γ)))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ -(u + (n : ℝ) * Real.log γ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    exact norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbd)
      (norm_nonneg _))
  have hvanish_left : ∀ u : ℝ, Real.exp u < γ * c → g.logFun u = 0 := fun u hu ↦ by
    have hstep : ∀ m : ℕ, g.logFun u = g.logFun (u - (m : ℝ) * Real.log γ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ih]
        have harg : u - (m : ℝ) * Real.log γ =
            (u - ((m + 1 : ℕ) : ℝ) * Real.log γ) + Real.log γ := by
          push_cast; ring
        have hlt : Real.exp (u - ((m + 1 : ℕ) : ℝ) * Real.log γ) < c := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hγpos,
            pow_succ']
          have hpow1 : (1 : ℝ) ≤ γ ^ m := one_le_pow₀ hγ.le
          have h1 : Real.exp u * γ⁻¹ < c := by
            calc Real.exp u * γ⁻¹ < (γ * c) * γ⁻¹ := by gcongr
              _ = c := by field_simp [hγpos.ne']
          calc Real.exp u * (γ * γ ^ m)⁻¹
              = (Real.exp u * γ⁻¹) * (γ ^ m)⁻¹ := by ring
            _ ≤ (Real.exp u * γ⁻¹) * 1 := by
                gcongr
                exact inv_le_one_of_one_le₀ hpow1
            _ < c := by simpa using h1
        have hnotK : Real.exp (u - ((m + 1 : ℕ) : ℝ) * Real.log γ) ∉ (K : Set ℝ) := fun hm ↦
          not_le.2 hlt (hsub hm).1
        have h0 := hg_diff (u - ((m + 1 : ℕ) : ℝ) * Real.log γ)
        rw [φ.zero_on_compl hnotK, Pi.zero_apply, ← harg] at h0
        exact (sub_eq_zero.1 h0).symm
    have hbd : ∀ m : ℕ, ‖g.logFun u‖ ≤ max C 0 * Real.exp (u - (m : ℝ) * Real.log γ) := by
      intro m
      rw [hstep m]
      have hle := hC (u - (m : ℝ) * Real.log γ)
      simp only [Nat.cast_one, one_mul, iteratedDeriv_zero] at hle
      have hexp_le : Real.exp (-(u - (m : ℝ) * Real.log γ)) *
          ‖g.logFun (u - (m : ℝ) * Real.log γ)‖ ≤ max C 0 :=
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_abs _)) (norm_nonneg _)).trans
          (hle.trans (le_max_left C 0))
      calc ‖g.logFun (u - (m : ℝ) * Real.log γ)‖
          = (Real.exp (-(u - (m : ℝ) * Real.log γ)) *
              ‖g.logFun (u - (m : ℝ) * Real.log γ)‖) *
              Real.exp (u - (m : ℝ) * Real.log γ) := by
            rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ max C 0 * Real.exp (u - (m : ℝ) * Real.log γ) := by gcongr
    have htend : Tendsto (fun m : ℕ ↦ max C 0 * Real.exp (u - (m : ℝ) * Real.log γ))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun m : ℕ ↦ u + -((m : ℝ) * Real.log γ)) atTop atBot :=
        tendsto_const_nhds.add_atBot
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
      simpa [sub_eq_add_neg] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    exact norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbd)
      (norm_nonneg _))
  have hzero : Set.EqOn g.evalPos 0 (M : Set ℝ)ᶜ := fun t ht ↦ by
    change g.evalPos t = 0
    by_cases hpos : 0 < t
    · rw [ExpSchwartzPosReal.evalPos_of_pos g hpos]
      change t ∉ Icc (γ * c) d at ht
      rcases not_and_or.1 ht with hlt | hgt
      · exact hvanish_left (Real.log t) (by simpa [Real.exp_log hpos] using not_le.1 hlt)
      · exact hvanish_right (Real.log t) (by simpa [Real.exp_log hpos] using not_le.1 hgt)
    · exact ite_eq_right_iff.2 fun h ↦ False.elim (hpos h)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) g.evalPos := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases hpos : 0 < t
    · have hev : g.evalPos =ᶠ[𝓝 t] fun s ↦ g.logFun (Real.log s) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
        exact ExpSchwartzPosReal.evalPos_of_pos g hs
      exact (g.smooth'.contDiffAt.comp t (Real.contDiffAt_log.2 hpos.ne')).congr_of_eventuallyEq
        hev
    · have ht_lt : t < γ * c := (not_lt.1 hpos).trans_lt (mul_pos hγpos hc)
      have hev : g.evalPos =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds ht_lt] with s hs
        exact hzero fun hm ↦ not_le.2 hs hm.1
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let ψ : 𝓓_{M}(ℝ, ℂ) := ⟨g.evalPos, hsmooth, hzero⟩
  have hψ_diff : ∀ t : ℝ, ψ t - ψ (γ * t) = φ t := fun t ↦ by
    by_cases hpos : 0 < t
    · have hγt : 0 < γ * t := mul_pos hγpos hpos
      change g.evalPos t - g.evalPos (γ * t) = φ t
      rw [ExpSchwartzPosReal.evalPos_of_pos g hpos, ExpSchwartzPosReal.evalPos_of_pos g hγt,
        Real.log_mul hγpos.ne' hpos.ne', add_comm (Real.log γ) (Real.log t)]
      simpa [Real.exp_log hpos] using hg_diff (Real.log t)
    · have hnotK : t ∉ (K : Set ℝ) := fun hm ↦ hpos (hK hm)
      have hψt : ψ t = 0 := ite_eq_right_iff.2 fun h ↦ False.elim (hpos h)
      have hnot_γt : ¬ 0 < γ * t := fun h ↦ hpos (pos_of_mul_pos_right h hγpos.le)
      have hψγt : ψ (γ * t) = 0 := ite_eq_right_iff.2 fun h ↦ False.elim (hnot_γt h)
      rw [hψt, hψγt, sub_zero, φ.zero_on_compl hnotK, Pi.zero_apply]
  have hψ_exp : ofSupportedInExpSchwartzCLM M hM ψ = g := by
    ext u
    rw [logFun_ofSupportedInExpSchwartzCLM]
    change g.evalPos (Real.exp u) = g.logFun u
    rw [ExpSchwartzPosReal.evalPos_of_pos g (Real.exp_pos u), Real.log_exp]
  refine ⟨ψ, ⟨hψ_diff, ?_⟩, fun ψ' hψ' ↦ ContDiffMapSupportedIn.ext ?_⟩
  · rw [hψ_exp]; exact hg
  · exact eq_of_diff_eq_supportedIn hM hM hγ fun t ↦ (hψ'.1 t).trans (hψ_diff t).symm

/-- Specialization of `exists_unique_diff_eq_of_mem_ker_Icc` to scaled symmetric intervals
`K = b • [a⁻¹, a]` (`a > 1`, `b > 0`), including the exact vector identity in both `𝓓_{K}(ℝ, ℂ)`
and `𝓓_{K ∪ γ⁻¹ K}(ℝ, ℂ)`. -/
theorem exists_unique_diff_eq_of_mem_ker_smul_Icc_inv {a b γ : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hγ : 1 < γ) (K : Compacts ℝ) (hK : (K : Set ℝ) = (fun t : ℝ ↦ b * t) '' Icc a⁻¹ a)
    (hKIoi : (K : Set ℝ) ⊆ Set.Ioi 0)
    {φ : 𝓓_{K}(ℝ, ℂ)} (hker : periodizeSupportedInCLM K hKIoi γ hγ φ = 0) :
    let hγpos : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
    let K' : Compacts ℝ := K ⊔ invScaleCompacts γ K
    ∃! ψ : 𝓓_{K}(ℝ, ℂ),
      (∀ t : ℝ, ψ t - ψ (γ * t) = φ t) ∧
      (ContDiffMapSupportedIn.monoCLM ℂ ψ : 𝓓_{K'}(ℝ, ℂ)) -
        ContDiffMapSupportedIn.monoCLM ℂ (invScaleDilateSupportedInCLM hγpos K ψ) =
          ContDiffMapSupportedIn.monoCLM ℂ φ ∧
      ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM K hKIoi ψ) =
        ofSupportedInExpSchwartzCLM K hKIoi φ := by
  intro hγpos K'
  have hapos : 0 < a := zero_lt_one.trans ha
  have hc : 0 < b * a⁻¹ := mul_pos hb (inv_pos.2 hapos)
  have hsub : (K : Set ℝ) ⊆ Icc (b * a⁻¹) (b * a) := by
    rw [hK]; rintro _ ⟨s, hs, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hs.1 hb.le, mul_le_mul_of_nonneg_left hs.2 hb.le⟩
  obtain ⟨ψ₀, ⟨hdiff₀, hexp₀⟩, _⟩ :=
    exists_unique_diff_eq_of_mem_ker_Icc K hKIoi hc hγ hsub hker
  let M : Compacts ℝ := ⟨Icc (γ * (b * a⁻¹)) (b * a), isCompact_Icc⟩
  have hM_le : M ≤ K := fun t ht ↦ by
    change t ∈ Icc (γ * (b * a⁻¹)) (b * a) at ht
    change t ∈ (K : Set ℝ)
    rw [hK]
    refine ⟨b⁻¹ * t, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hb.ne' t⟩
    · have h1 : b * a⁻¹ ≤ t := by nlinarith [ht.1]
      simpa [← mul_assoc, hb.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb.le)
    · simpa [← mul_assoc, hb.ne'] using mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.2 hb.le)
  let ψ : 𝓓_{K}(ℝ, ℂ) := ContDiffMapSupportedIn.monoCLM ℂ ψ₀
  have hψ_eq : ∀ t : ℝ, ψ t = ψ₀ t := fun t ↦ by
    change (ContDiffMapSupportedIn.monoCLM ℂ ψ₀ : 𝓓_{K}(ℝ, ℂ)) t = ψ₀ t
    rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_top, hM_le⟩]
  have hdiff : ∀ t : ℝ, ψ t - ψ (γ * t) = φ t := fun t ↦ by
    rw [hψ_eq t, hψ_eq (γ * t)]; exact hdiff₀ t
  have hmono : (ContDiffMapSupportedIn.monoCLM ℂ ψ : 𝓓_{K'}(ℝ, ℂ)) -
      ContDiffMapSupportedIn.monoCLM ℂ (invScaleDilateSupportedInCLM hγpos K ψ) =
        ContDiffMapSupportedIn.monoCLM ℂ φ := by
    ext t
    have hK_le : K ≤ K' := le_sup_left
    have hinv_le : invScaleCompacts γ K ≤ K' := le_sup_right
    change (ContDiffMapSupportedIn.monoCLM ℂ ψ : 𝓓_{K'}(ℝ, ℂ)) t -
        (ContDiffMapSupportedIn.monoCLM ℂ
          (invScaleDilateSupportedInCLM hγpos K ψ) : 𝓓_{K'}(ℝ, ℂ)) t =
      (ContDiffMapSupportedIn.monoCLM ℂ φ : 𝓓_{K'}(ℝ, ℂ)) t
    simp only [ContDiffMapSupportedIn.monoCLM_apply, le_top, hK_le, hinv_le, and_self, ↓reduceIte,
      invScaleDilateSupportedInCLM_apply]
    exact hdiff t
  have hexp : ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM K hKIoi ψ) =
      ofSupportedInExpSchwartzCLM K hKIoi φ := by
    rw [← hexp₀]
    refine congrArg (ExpSchwartzPosReal.diffOpCLM γ hγ) ?_
    ext u
    change ψ (Real.exp u) = ψ₀ (Real.exp u)
    exact hψ_eq (Real.exp u)
  refine ⟨ψ, ⟨hdiff, hmono, hexp⟩, fun ψ' hψ' ↦ ContDiffMapSupportedIn.ext ?_⟩
  exact eq_of_diff_eq_supportedIn hKIoi hKIoi hγ fun t ↦ (hψ'.1 t).trans (hdiff t).symm

/-- Specialization of `exists_unique_diff_eq_of_mem_ker_Icc` to `K ⊆ [A₀⁻¹, A₀]` (`0 < A₀`),
yielding the sharp support `[γ A₀⁻¹, A₀] ⊆ [A₀⁻¹, A₀]`. -/
theorem exists_unique_diff_eq_of_mem_ker_Icc_inv (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    {A₀ γ : ℝ} (hA₀ : 0 < A₀) (hγ : 1 < γ) (hsub : (K : Set ℝ) ⊆ Icc A₀⁻¹ A₀)
    {φ : 𝓓_{K}(ℝ, ℂ)} (hker : periodizeSupportedInCLM K hK γ hγ φ = 0) :
    let M : Compacts ℝ := ⟨Icc (γ * A₀⁻¹) A₀, isCompact_Icc⟩
    let hM : (M : Set ℝ) ⊆ Set.Ioi 0 :=
      fun _ hx ↦ (mul_pos (zero_lt_one.trans hγ) (inv_pos.2 hA₀)).trans_le hx.1
    let hγpos : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
    let K' : Compacts ℝ := K ⊔ (M ⊔ invScaleCompacts γ M)
    ∃! ψ : 𝓓_{M}(ℝ, ℂ),
      (∀ t : ℝ, ψ t - ψ (γ * t) = φ t) ∧
      (ContDiffMapSupportedIn.monoCLM ℂ ψ : 𝓓_{K'}(ℝ, ℂ)) -
        ContDiffMapSupportedIn.monoCLM ℂ (invScaleDilateSupportedInCLM hγpos M ψ) =
          (ContDiffMapSupportedIn.monoCLM ℂ φ : 𝓓_{K'}(ℝ, ℂ)) ∧
      ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM M hM ψ) =
        ofSupportedInExpSchwartzCLM K hK φ := by
  intro M hM hγpos K'
  obtain ⟨ψ, ⟨hdiff, hexp⟩, huniq⟩ :=
    exists_unique_diff_eq_of_mem_ker_Icc K hK (inv_pos.2 hA₀) hγ hsub hker
  have hmono : (ContDiffMapSupportedIn.monoCLM ℂ ψ : 𝓓_{K'}(ℝ, ℂ)) -
      ContDiffMapSupportedIn.monoCLM ℂ (invScaleDilateSupportedInCLM hγpos M ψ) =
        (ContDiffMapSupportedIn.monoCLM ℂ φ : 𝓓_{K'}(ℝ, ℂ)) := by
    ext t
    have hK_le : K ≤ K' := le_sup_left
    have hM_le : M ≤ K' := le_sup_left.trans le_sup_right
    have hinv_le : invScaleCompacts γ M ≤ K' := le_sup_right.trans le_sup_right
    change (ContDiffMapSupportedIn.monoCLM ℂ ψ : 𝓓_{K'}(ℝ, ℂ)) t -
        (ContDiffMapSupportedIn.monoCLM ℂ
          (invScaleDilateSupportedInCLM hγpos M ψ) : 𝓓_{K'}(ℝ, ℂ)) t =
      (ContDiffMapSupportedIn.monoCLM ℂ φ : 𝓓_{K'}(ℝ, ℂ)) t
    rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_top, hM_le⟩,
      ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_top, hinv_le⟩,
      ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_top, hK_le⟩,
      invScaleDilateSupportedInCLM_apply]
    exact hdiff t
  exact ⟨ψ, ⟨hdiff, hmono, hexp⟩, fun ψ' hψ' ↦ huniq ψ' ⟨hψ'.1, hψ'.2.2⟩⟩

/-- Exact kernel characterization on a compact interval `K = [c, d] ⊆ (0, ∞)`. -/
theorem ker_periodizeSupportedInCLM_eq_Icc {c d γ : ℝ} (hc : 0 < c) (hγ : 1 < γ)
    (K : Compacts ℝ) (hK_eq : (K : Set ℝ) = Icc c d)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (φ : 𝓓_{K}(ℝ, ℂ)) :
    periodizeSupportedInCLM K hK γ hγ φ = 0 ↔
      ∃ ψ : 𝓓_{K}(ℝ, ℂ),
        ofSupportedInExpSchwartzCLM K hK φ =
          ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM K hK ψ) := by
  constructor
  · intro hker
    obtain ⟨ψ₀, ⟨hdiff₀, -⟩, -⟩ :=
      exists_unique_diff_eq_of_mem_ker_Icc K hK hc hγ (by rw [hK_eq]) hker
    let M : Compacts ℝ := ⟨Icc (γ * c) d, isCompact_Icc⟩
    have hM_le : M ≤ K := fun t ht ↦ by
      change t ∈ (K : Set ℝ)
      rw [hK_eq]
      exact ⟨(le_mul_of_one_le_left hc.le hγ.le).trans ht.1, ht.2⟩
    refine ⟨ContDiffMapSupportedIn.monoCLM ℂ ψ₀, ?_⟩
    ext u
    have hψ_eq : (ContDiffMapSupportedIn.monoCLM ℂ ψ₀ : 𝓓_{K}(ℝ, ℂ)) (Real.exp u) =
        ψ₀ (Real.exp u) := by
      rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_top, hM_le⟩]
    have hψ_eq' : (ContDiffMapSupportedIn.monoCLM ℂ ψ₀ : 𝓓_{K}(ℝ, ℂ))
        (Real.exp (u + Real.log γ)) = ψ₀ (Real.exp (u + Real.log γ)) := by
      rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_top, hM_le⟩]
    simp only [ExpSchwartzPosReal.logFun_diffOpCLM, logFun_ofSupportedInExpSchwartzCLM,
      hψ_eq, hψ_eq']
    have hexp : Real.exp (u + Real.log γ) = γ * Real.exp u := by
      rw [Real.exp_add, Real.exp_log (zero_lt_one.trans hγ), mul_comm]
    rw [hexp]
    exact (hdiff₀ (Real.exp u)).symm
  · rintro ⟨ψ, hψ⟩
    change periodizeCLM γ hγ (ofSupportedInExpSchwartzCLM K hK φ) = 0
    rw [hψ, periodizeCLM_diffOpCLM]

/-- **Sharpness of the support radius for difference-equation solutions**: for `γ = 2` and
`K = 1 • [2⁻¹, 2] = [1/2, 2]`, `K` satisfies `IsQuotientInteriorCover K 2`, yet there exists
nonzero `φ ∈ ker (periodizeSupportedInCLM K hK 2 hγ)` such that the smaller symmetric interval
`K_A = [e^{-A}, e^A]` with `A = |-log γ + log A₀|` contains no solution `ψ` to
`ψ(t) - ψ(2 t) = φ(t)`, both for `A₀ = 2` (`K ⊆ [2⁻¹, 2]`, `K_A = {1}`) and for `A₀ = 3`
(`K ⊆ interior [3⁻¹, 3]`, `K_A = [2/3, 3/2]`). -/
theorem not_exists_diff_eq_supportedIn_symmetricRadius :
    let γ : ℝ := 2
    let hγ : 1 < γ := by norm_num
    let K : Compacts ℝ := ⟨Icc (1 / 2) 2, isCompact_Icc⟩
    let hK : (K : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
    IsQuotientInteriorCover (K : Set ℝ) γ ∧
      (K : Set ℝ) = (fun t : ℝ ↦ 1 * t) '' Icc (2 : ℝ)⁻¹ 2 ∧
      ∃ φ : 𝓓_{K}(ℝ, ℂ),
        periodizeSupportedInCLM K hK γ hγ φ = 0 ∧ φ ≠ 0 ∧
        (∀ A₀ : ℝ, A₀ = 2 ∨ A₀ = 3 →
          (K : Set ℝ) ⊆ Icc A₀⁻¹ A₀ ∧
          let A : ℝ := |-Real.log γ + Real.log A₀|
          let K_A : Compacts ℝ := ⟨Icc (Real.exp (-A)) (Real.exp A), isCompact_Icc⟩
          ¬ ∃ ψ : 𝓓_{K_A}(ℝ, ℂ), ∀ t : ℝ, ψ t - ψ (γ * t) = φ t) := by
  intro γ hγ K hK
  have hcov : IsQuotientInteriorCover (K : Set ℝ) γ :=
    isQuotientInteriorCover_of_Icc_subset (c := 1 / 2) (d := 2) (by norm_num) hγ
      (by norm_num) Subset.rfl
  have hK_eq : (K : Set ℝ) = (fun t : ℝ ↦ 1 * t) '' Icc (2 : ℝ)⁻¹ 2 := by
    ext t; simp [K, one_div]
  let g₀ : ContDiffBump (7 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let Kg : Compacts ℝ := ⟨Icc (3 / 2 : ℝ) 2, isCompact_Icc⟩
  have hKg : (Kg : Set ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hg₀_zero : Set.EqOn (fun t : ℝ ↦ Complex.ofRealCLM (g₀ t)) 0 (Kg : Set ℝ)ᶜ := fun t ht ↦ by
    have hnot : t ∉ Metric.ball (7 / 4 : ℝ) (1 / 8) := fun hb ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact ht ⟨by linarith, by linarith⟩
    have hb0 : g₀ t = 0 := by rwa [← Function.notMem_support, g₀.support_eq]
    simp [hb0]
  let g : 𝓓_{Kg}(ℝ, ℂ) :=
    ⟨fun t ↦ Complex.ofRealCLM (g₀ t), Complex.ofRealCLM.contDiff.comp g₀.contDiff, hg₀_zero⟩
  have hφ_zero : Set.EqOn (fun t : ℝ ↦ g t - g (2 * t)) 0 (K : Set ℝ)ᶜ := fun t ht ↦ by
    have h1 : t ∉ (Kg : Set ℝ) := fun hm ↦ ht ⟨by linarith [hm.1], hm.2⟩
    have h2 : 2 * t ∉ (Kg : Set ℝ) := fun hm ↦ ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hg1 : g t = 0 := g.zero_on_compl h1
    have hg2 : g (2 * t) = 0 := g.zero_on_compl h2
    simp only [Pi.zero_apply]
    rw [hg1, hg2, sub_zero]
  let φ : 𝓓_{K}(ℝ, ℂ) :=
    ⟨fun t ↦ g t - g (2 * t), g.contDiff.sub (g.contDiff.comp (contDiff_const.mul contDiff_id)),
      hφ_zero⟩
  have hexp_eq : ofSupportedInExpSchwartzCLM K hK φ =
      ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM Kg hKg g) := by
    ext u
    rw [logFun_ofSupportedInExpSchwartzCLM, ExpSchwartzPosReal.logFun_diffOpCLM,
      logFun_ofSupportedInExpSchwartzCLM, logFun_ofSupportedInExpSchwartzCLM]
    have hexp : Real.exp (u + Real.log γ) = 2 * Real.exp u := by
      rw [Real.exp_add, Real.exp_log (zero_lt_one.trans hγ), mul_comm]
    rw [hexp]
    rfl
  have hker : periodizeSupportedInCLM K hK γ hγ φ = 0 := by
    change periodizeCLM γ hγ (ofSupportedInExpSchwartzCLM K hK φ) = 0
    rw [hexp_eq, periodizeCLM_diffOpCLM]
  have hg_at : g (7 / 4) = 1 := by
    have hb1 : g₀ (7 / 4) = 1 :=
      g₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    change Complex.ofRealCLM (g₀ (7 / 4)) = 1
    simp [hb1]
  have hg_double : g (2 * (7 / 4)) = 0 := by
    refine g.zero_on_compl fun hm ↦ ?_
    change 2 * (7 / 4 : ℝ) ∈ Icc (3 / 2 : ℝ) 2 at hm
    linarith [hm.2]
  have hφ_at : φ (7 / 4) = 1 := by
    change g (7 / 4) - g (2 * (7 / 4)) = 1
    rw [hg_at, hg_double, sub_zero]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℂ) = 0 := by simpa [hφ_at] using congrArg (fun f : 𝓓_{K}(ℝ, ℂ) ↦ f (7 / 4)) h0
    exact one_ne_zero h1
  refine ⟨hcov, hK_eq, φ, hker, hφ_ne, fun A₀ hA₀ ↦ ?_⟩
  rcases hA₀ with rfl | rfl
  · refine ⟨fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩, ?_⟩
    intro A K_A ⟨ψ, hψ⟩
    have hA0 : A = 0 := by
      dsimp only [A]
      rw [neg_add_cancel, abs_zero]
    have hKA_eq : (K_A : Set ℝ) = {1} := by
      ext t; simp [K_A, hA0, le_antisymm_iff]
    have h1 : (7 / 4 : ℝ) ∉ (K_A : Set ℝ) := by rw [hKA_eq]; norm_num
    have h2 : γ * (7 / 4 : ℝ) ∉ (K_A : Set ℝ) := by rw [hKA_eq]; norm_num [γ]
    have hψ1 : ψ (7 / 4) = 0 := ψ.zero_on_compl h1
    have hψ2 : ψ (γ * (7 / 4)) = 0 := ψ.zero_on_compl h2
    have h0 := hψ (7 / 4)
    rw [hψ1, hψ2, sub_self, hφ_at] at h0
    exact zero_ne_one h0
  · refine ⟨fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    intro A K_A ⟨ψ, hψ⟩
    have hA_eq : Real.exp A = 3 / 2 := by
      have hnonneg : 0 ≤ -Real.log (2 : ℝ) + Real.log 3 := by
        linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
      dsimp only [A, γ]
      rw [abs_of_nonneg hnonneg, neg_add_eq_sub, Real.exp_sub, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)]
    have h1 : (7 / 4 : ℝ) ∉ (K_A : Set ℝ) := fun hm ↦ by
      have hle : (7 / 4 : ℝ) ≤ Real.exp A := hm.2
      linarith [hA_eq]
    have h2 : γ * (7 / 4 : ℝ) ∉ (K_A : Set ℝ) := fun hm ↦ by
      have hle : (2 : ℝ) * (7 / 4) ≤ Real.exp A := hm.2
      linarith [hA_eq]
    have hψ1 : ψ (7 / 4) = 0 := ψ.zero_on_compl h1
    have hψ2 : ψ (γ * (7 / 4)) = 0 := ψ.zero_on_compl h2
    have h0 := hψ (7 / 4)
    rw [hψ1, hψ2, sub_self, hφ_at] at h0
    exact zero_ne_one h0

/-- Forward direction of the smooth Mellin Paley–Wiener theorem for
`φ ∈ 𝓓_{[R⁻¹, R]}(ℝ, ℂ)` (`R > 1`). -/
theorem mellin_ofSupportedIn_Icc_inv_forward {R : ℝ} (hR : 1 < R)
    (K : Compacts ℝ) (hK_eq : (K : Set ℝ) = Icc R⁻¹ R)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (φ : 𝓓_{K}(ℝ, ℂ)) :
    let f : ℂ → ℂ := (ofSupportedInExpSchwartzCLM K hK φ).mellin
    Differentiable ℂ f ∧
      (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * R ^ |s.re|) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ y : ℝ, |y| ^ k * ‖f (Complex.I * (y : ℂ))‖ ≤ C) := by
  intro f
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  let C : ℝ := 2 * Real.log R * N[ℂ]_{K, 0} φ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ExpSchwartzPosReal.differentiable_mellin _, ⟨C, hC_pos, fun s ↦ ?_⟩,
    ExpSchwartzPosReal.mellin_imagAxis_rapid_decay _⟩
  have hsupp : ∀ u : ℝ, u ∉ Icc (-Real.log R) (Real.log R) →
      (ofSupportedInExpSchwartzCLM K hK φ).logFun u * Complex.exp (s * (u : ℂ)) = 0 := by
    intro u hu
    rw [logFun_ofSupportedInExpSchwartzCLM]
    have hnotK : Real.exp u ∉ (K : Set ℝ) := fun hm ↦ by
      rw [hK_eq] at hm
      have h1 : -Real.log R ≤ u := by
        rw [← Real.log_inv R, ← Real.log_exp u]
        exact Real.log_le_log (inv_pos.2 hRpos) hm.1
      have h2 : u ≤ Real.log R := by
        rw [← Real.log_exp u]
        exact Real.log_le_log (Real.exp_pos u) hm.2
      exact hu ⟨h1, h2⟩
    rw [φ.zero_on_compl hnotK, Pi.zero_apply, zero_mul]
  have hint_eq : f s = ∫ u in Icc (-Real.log R) (Real.log R),
      (ofSupportedInExpSchwartzCLM K hK φ).logFun u * Complex.exp (s * (u : ℂ)) := by
    dsimp only [f]
    rw [ExpSchwartzPosReal.mellin_def]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  rw [hint_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hbd : ∀ u ∈ uIoc (-Real.log R) (Real.log R),
      ‖(ofSupportedInExpSchwartzCLM K hK φ).logFun u * Complex.exp (s * (u : ℂ))‖ ≤
        N[ℂ]_{K, 0} φ * R ^ |s.re| := fun u hu ↦ by
    rw [uIoc_of_le (by linarith)] at hu
    have hu_abs : |u| ≤ Real.log R := abs_le.2 ⟨hu.1.le, hu.2⟩
    have h1 : ‖(ofSupportedInExpSchwartzCLM K hK φ).logFun u‖ ≤ N[ℂ]_{K, 0} φ := by
      rw [logFun_ofSupportedInExpSchwartzCLM]
      exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
    have h2 : ‖Complex.exp (s * (u : ℂ))‖ ≤ R ^ |s.re| := by
      rw [Complex.norm_exp, show (s * (u : ℂ)).re = s.re * u by simp,
        Real.rpow_def_of_pos hRpos]
      refine Real.exp_le_exp.2 ?_
      calc s.re * u ≤ |s.re * u| := le_abs_self _
        _ = |s.re| * |u| := abs_mul _ _
        _ ≤ |s.re| * Real.log R := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg _)
        _ = Real.log R * |s.re| := mul_comm _ _
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (apply_nonneg _ _)
  have hlen : |Real.log R - (-Real.log R)| = 2 * Real.log R := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  calc ‖∫ u in (-Real.log R)..Real.log R,
          (ofSupportedInExpSchwartzCLM K hK φ).logFun u * Complex.exp (s * (u : ℂ))‖
      ≤ (N[ℂ]_{K, 0} φ * R ^ |s.re|) * |Real.log R - (-Real.log R)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (2 * Real.log R * N[ℂ]_{K, 0} φ) * R ^ |s.re| := by rw [hlen]; ring
    _ ≤ C * R ^ |s.re| := by
        gcongr; dsimp only [C]; linarith

/-- **Smooth Mellin Paley–Wiener characterization** for `𝓓_{[R⁻¹, R]}(ℝ, ℂ)` (`R > 1`): an
entire function `f : ℂ → ℂ` is the Mellin transform of some `φ ∈ 𝓓_{[R⁻¹, R]}(ℝ, ℂ)` if and only
if `‖f s‖ ≤ C * R ^ |Re s|` on `ℂ` and `y ↦ f (i y)` is rapidly decreasing. -/
theorem mellin_ofSupportedIn_Icc_inv_iff {R : ℝ} (hR : 1 < R)
    (K : Compacts ℝ) (hK_eq : (K : Set ℝ) = Icc R⁻¹ R)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∃ φ : 𝓓_{K}(ℝ, ℂ), ∀ s : ℂ, (ofSupportedInExpSchwartzCLM K hK φ).mellin s = f s) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * R ^ |s.re|) ∧
        (∀ k : ℕ, ∃ C : ℝ, ∀ y : ℝ, |y| ^ k * ‖f (Complex.I * (y : ℂ))‖ ≤ C) := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨_, hgrow, hdec⟩ := mellin_ofSupportedIn_Icc_inv_forward hR K hK_eq hK φ
    have hfun : (ofSupportedInExpSchwartzCLM K hK φ).mellin = f := funext hφ
    rw [hfun] at hgrow hdec
    exact ⟨hgrow, hdec⟩
  · rintro ⟨hgrow, hdec⟩
    obtain ⟨ψ₀, hψ_smooth, hψ_zero, _, hψ_exp⟩ := paleyWiener_mellin_smooth hR hf hgrow hdec
    let ψ : 𝓓_{K}(ℝ, ℂ) := ⟨ψ₀, hψ_smooth, by simpa [hK_eq] using hψ_zero⟩
    refine ⟨ψ, fun s ↦ ?_⟩
    rw [ExpSchwartzPosReal.mellin_def]
    simp only [logFun_ofSupportedInExpSchwartzCLM]
    exact (hψ_exp s).symm

/-- Mellin intertwining for compactly supported solutions to the `γ`-difference equation. -/
theorem mellin_diffOp_supportedIn {K M : Compacts ℝ} (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (hM : (M : Set ℝ) ⊆ Set.Ioi 0) {γ : ℝ} (hγ : 1 < γ) {φ : 𝓓_{K}(ℝ, ℂ)} {ψ : 𝓓_{M}(ℝ, ℂ)}
    (h : ExpSchwartzPosReal.diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM M hM ψ) =
      ofSupportedInExpSchwartzCLM K hK φ) (s : ℂ) :
    (1 - (γ : ℂ) ^ (-s)) * (ofSupportedInExpSchwartzCLM M hM ψ).mellin s =
      (ofSupportedInExpSchwartzCLM K hK φ).mellin s := by
  rw [← ExpSchwartzPosReal.mellin_diffOpCLM γ hγ (ofSupportedInExpSchwartzCLM M hM ψ) s, h]

end DifferenceEquation

/-! ### 2. Quotient isomorphism, lifted Schauder basis, and strong-dual basis -/

section QuotientAndBasis

/-- Continuous `ℂ`-linear topological isomorphism
`(ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)) ≃L[ℂ] SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def periodizeExpSchwartzQuotCLE (γ : ℝ) (hγ : 1 < γ) :
    (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) ≃L[ℂ]
      SmoothPosRealQuot γ hγ :=
  quotientEquivOfRightInverse (periodizeCLM γ hγ) (sectionExpSchwartzCLM γ hγ)
    (periodizeCLM_comp_sectionExpSchwartzCLM γ hγ)

@[simp]
theorem periodizeExpSchwartzQuotCLE_mk (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) :
    periodizeExpSchwartzQuotCLE γ hγ
        (Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap) f) =
      periodizeCLM γ hγ f :=
  rfl

@[simp]
theorem periodizeExpSchwartzQuotCLE_symm_apply (γ : ℝ) (hγ : 1 < γ)
    (ψ : SmoothPosRealQuot γ hγ) :
    (periodizeExpSchwartzQuotCLE γ hγ).symm ψ =
      Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
        (sectionExpSchwartzCLM γ hγ ψ) :=
  rfl

/-- `ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)` is a `ℂ`-Fréchet space. -/
theorem isFrechetSpace_expSchwartz_quot (γ : ℝ) (hγ : 1 < γ) :
    @IsFrechetSpace ℂ
      (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) _ _ _
      (IsTopologicalAddGroup.rightUniformSpace _) := by
  have hclosed : IsClosed
      (LinearMap.ker (periodizeCLM γ hγ).toLinearMap : Set ExpSchwartzPosReal) :=
    isClosed_singleton.preimage (periodizeCLM γ hγ).continuous
  exact IsFrechetSpace.quotient _ hclosed

/-- `ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)` is a nuclear space over `ℂ`. -/
theorem isNuclearSpace_expSchwartz_quot (γ : ℝ) (hγ : 1 < γ) :
    IsNuclearSpace ℂ (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) := by
  have _ : IsNuclearSpace ℂ (SmoothPosRealQuot γ hγ) := isNuclearSpace_smoothPosRealQuot γ hγ
  exact IsNuclearSpace.of_continuousLinearEquiv (periodizeExpSchwartzQuotCLE γ hγ)

/-- Canonical continuous `ℂ`-linear quotient inclusion
`𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ) →L[ℂ]`
`ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)`. -/
@[nolint defsWithUnderscore]
noncomputable def supportedInQuotToExpSchwartzQuotCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ) :
    (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) →L[ℂ]
      (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) :=
  let N₁ := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap
  let N₂ := LinearMap.ker (periodizeCLM γ hγ).toLinearMap
  let f : 𝓓_{K}(ℝ, ℂ) →L[ℂ] (ExpSchwartzPosReal ⧸ N₂) :=
    ⟨N₂.mkQ.comp (ofSupportedInExpSchwartzCLM K hK).toLinearMap,
      N₂.continuous_mkQ.comp (ofSupportedInExpSchwartzCLM K hK).continuous⟩
  have hle : N₁ ≤ LinearMap.ker f.toLinearMap := fun φ hφ ↦ by
    rw [LinearMap.mem_ker]
    change N₂.mkQ (ofSupportedInExpSchwartzCLM K hK φ) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hφ
  { toLinearMap := N₁.liftQ f.toLinearMap hle
    cont := N₁.isQuotientMap_mkQ.continuous_iff.mpr f.continuous }

@[simp]
theorem supportedInQuotToExpSchwartzQuotCLM_mk (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (φ : 𝓓_{K}(ℝ, ℂ)) :
    supportedInQuotToExpSchwartzQuotCLM K hK γ hγ
        (Submodule.Quotient.mk
          (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) φ) =
      Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
        (ofSupportedInExpSchwartzCLM K hK φ) :=
  rfl

/-- **Quotient isomorphism**: under `IsQuotientInteriorCover (K : Set ℝ) γ`, the canonical quotient
inclusion `supportedInQuotToExpSchwartzQuotCLM K hK γ hγ` is a topological `ℂ`-linear isomorphism
`𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ) ≃L[ℂ]`
`ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)`. -/
@[nolint defsWithUnderscore]
noncomputable def supportedInQuotEquivExpSchwartzQuotCLE (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) ≃L[ℂ]
      (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) :=
  let N₁ := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap
  let N₂ := LinearMap.ker (periodizeCLM γ hγ).toLinearMap
  let fwd := supportedInQuotToExpSchwartzQuotCLM K hK γ hγ
  let bwd : (ExpSchwartzPosReal ⧸ N₂) →L[ℂ] (𝓓_{K}(ℝ, ℂ) ⧸ N₁) :=
    (periodizeSupportedInQuotCLE K hK γ hγ hcov).symm.toContinuousLinearMap.comp
      (periodizeExpSchwartzQuotCLE γ hγ).toContinuousLinearMap
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
      (LinearMap.ext fun q ↦ by
        obtain ⟨f, rfl⟩ := N₂.mkQ_surjective q
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
          LinearMap.id_apply, Submodule.mkQ_apply]
        change fwd (bwd (Submodule.Quotient.mk f)) = Submodule.Quotient.mk f
        change fwd ((periodizeSupportedInQuotCLE K hK γ hγ hcov).symm
            (periodizeExpSchwartzQuotCLE γ hγ (Submodule.Quotient.mk f))) =
          Submodule.Quotient.mk f
        rw [periodizeExpSchwartzQuotCLE_mk, periodizeSupportedInQuotCLE_symm_apply,
          show fwd (Submodule.Quotient.mk (sectionSupportedInCLM K hK γ hγ hcov
              (periodizeCLM γ hγ f))) =
            Submodule.Quotient.mk (ofSupportedInExpSchwartzCLM K hK
              (sectionSupportedInCLM K hK γ hγ hcov (periodizeCLM γ hγ f))) from rfl]
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        change periodizeCLM γ hγ (ofSupportedInExpSchwartzCLM K hK
            (sectionSupportedInCLM K hK γ hγ hcov (periodizeCLM γ hγ f)) - f) = 0
        rw [map_sub]
        have hcomp := DFunLike.congr_fun
          (periodizeSupportedInCLM_comp_sectionSupportedInCLM K hK γ hγ hcov)
          (periodizeCLM γ hγ f)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
        change periodizeSupportedInCLM K hK γ hγ
            (sectionSupportedInCLM K hK γ hγ hcov (periodizeCLM γ hγ f)) -
          periodizeCLM γ hγ f = 0
        rw [hcomp, sub_self])
      (LinearMap.ext fun q ↦ by
        obtain ⟨φ, rfl⟩ := N₁.mkQ_surjective q
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
          LinearMap.id_apply, Submodule.mkQ_apply]
        change bwd (fwd (Submodule.Quotient.mk φ)) = Submodule.Quotient.mk φ
        rw [supportedInQuotToExpSchwartzQuotCLM_mk]
        change (periodizeSupportedInQuotCLE K hK γ hγ hcov).symm
            (periodizeExpSchwartzQuotCLE γ hγ
              (Submodule.Quotient.mk (ofSupportedInExpSchwartzCLM K hK φ))) =
          Submodule.Quotient.mk φ
        rw [periodizeExpSchwartzQuotCLE_mk,
          show periodizeCLM γ hγ (ofSupportedInExpSchwartzCLM K hK φ) =
            periodizeSupportedInCLM K hK γ hγ φ from rfl,
          ← periodizeSupportedInQuotCLE_mk K hK γ hγ hcov φ,
          ContinuousLinearEquiv.symm_apply_apply])
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem supportedInQuotEquivExpSchwartzQuotCLE_mk (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (φ : 𝓓_{K}(ℝ, ℂ)) :
    supportedInQuotEquivExpSchwartzQuotCLE K hK γ hγ hcov
        (Submodule.Quotient.mk
          (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) φ) =
      Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
        (ofSupportedInExpSchwartzCLM K hK φ) :=
  rfl

/-- Compatibility of `supportedInQuotEquivExpSchwartzQuotCLE` with the periodization
isomorphisms onto `SmoothPosRealQuot γ hγ`. -/
theorem periodizeExpSchwartzQuotCLE_supportedInQuotEquiv (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ)
    (q : 𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) :
    periodizeExpSchwartzQuotCLE γ hγ (supportedInQuotEquivExpSchwartzQuotCLE K hK γ hγ hcov q) =
      periodizeSupportedInQuotCLE K hK γ hγ hcov q := by
  obtain ⟨φ, rfl⟩ :=
    (LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap).mkQ_surjective q
  rw [Submodule.mkQ_apply, supportedInQuotEquivExpSchwartzQuotCLE_mk,
    periodizeExpSchwartzQuotCLE_mk, periodizeSupportedInQuotCLE_mk]
  rfl

/-- Concrete `K`-supported lift of the `m`-th exponential basis function `expBasis γ hγ m` into
`𝓓_{K}(ℝ, ℂ)` under `IsQuotientInteriorCover (K : Set ℝ) γ`. -/
@[nolint defsWithUnderscore]
noncomputable def liftedExpBasis (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ)
    (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ) : 𝓓_{K}(ℝ, ℂ) :=
  sectionSupportedInCLM K hK γ hγ hcov (SmoothPosRealQuot.expBasis γ hγ m)

@[simp]
theorem periodizeSupportedInCLM_liftedExpBasis (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ) :
    periodizeSupportedInCLM K hK γ hγ (liftedExpBasis K hK γ hγ hcov m) =
      SmoothPosRealQuot.expBasis γ hγ m := by
  have hcomp := DFunLike.congr_fun
    (periodizeSupportedInCLM_comp_sectionSupportedInCLM K hK γ hγ hcov)
    (SmoothPosRealQuot.expBasis γ hγ m)
  simpa [liftedExpBasis] using hcomp

/-- Every `liftedExpBasis` representative vanishes outside the single compact set `K ⊆ (0, ∞)`. -/
theorem zero_on_compl_liftedExpBasis (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ)
    (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ) :
    Set.EqOn (ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m)).evalPos 0
      (K : Set ℝ)ᶜ := fun t ht ↦ by
  rw [evalPos_ofSupportedInExpSchwartzCLM]
  exact (liftedExpBasis K hK γ hγ hcov m).zero_on_compl ht

/-- Pulled-back `m`-th Fourier coordinate functional on
`𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ)`. -/
@[nolint defsWithUnderscore]
noncomputable def supportedInQuotFourierCoeffCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ) :
    StrongDual ℂ
      (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) :=
  (SmoothPosRealQuot.fourierCoeffCLM γ hγ m).comp
    (periodizeSupportedInQuotCLE K hK γ hγ hcov).toContinuousLinearMap

@[simp]
theorem supportedInQuotFourierCoeffCLM_mk (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ)
    (φ : 𝓓_{K}(ℝ, ℂ)) :
    supportedInQuotFourierCoeffCLM K hK γ hγ hcov m
        (Submodule.Quotient.mk
          (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap) φ) =
      SmoothPosRealQuot.fourierCoeffCLM γ hγ m (periodizeSupportedInCLM K hK γ hγ φ) :=
  rfl

/-- **Fixed-support quotient Schauder basis**: the quotient classes of
`liftedExpBasis K hK γ hγ hcov` paired with `supportedInQuotFourierCoeffCLM K hK γ hγ hcov` form
an absolute Schauder basis of `𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ)`. -/
theorem isAbsoluteSchauderBasis_supportedInQuot (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    IsAbsoluteSchauderBasis
      (fun m : ℤ ↦ Submodule.Quotient.mk
        (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap)
        (liftedExpBasis K hK γ hγ hcov m))
      (supportedInQuotFourierCoeffCLM K hK γ hγ hcov) := by
  have h := (SmoothPosRealQuot.isAbsoluteSchauderBasis_expBasis γ hγ).map_equiv
    (periodizeSupportedInQuotCLE K hK γ hγ hcov).symm
  refine ⟨⟨fun m n ↦ ?_, fun q ↦ ?_⟩, fun p hp q ↦ ?_⟩
  · simpa [supportedInQuotFourierCoeffCLM, liftedExpBasis] using h.1.1 m n
  · simpa [supportedInQuotFourierCoeffCLM, liftedExpBasis] using h.1.2 q
  · simpa [supportedInQuotFourierCoeffCLM, liftedExpBasis] using h.2 p hp q

/-- Pulled-back `m`-th Fourier coordinate functional on
`ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)`. -/
@[nolint defsWithUnderscore]
noncomputable def expSchwartzQuotFourierCoeffCLM (γ : ℝ) (hγ : 1 < γ) (m : ℤ) :
    StrongDual ℂ (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap) :=
  (SmoothPosRealQuot.fourierCoeffCLM γ hγ m).comp
    (periodizeExpSchwartzQuotCLE γ hγ).toContinuousLinearMap

@[simp]
theorem expSchwartzQuotFourierCoeffCLM_mk (γ : ℝ) (hγ : 1 < γ) (m : ℤ)
    (f : ExpSchwartzPosReal) :
    expSchwartzQuotFourierCoeffCLM γ hγ m
        (Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap) f) =
      SmoothPosRealQuot.fourierCoeffCLM γ hγ m (periodizeCLM γ hγ f) :=
  rfl

/-- Mellin characterization of `expSchwartzQuotFourierCoeffCLM`: evaluation on `[f]` equals
`(log γ)⁻¹ * f.mellin (-2π i m / log γ)`. -/
theorem expSchwartzQuotFourierCoeffCLM_mk_mellin (γ : ℝ) (hγ : 1 < γ) (m : ℤ)
    (f : ExpSchwartzPosReal) :
    expSchwartzQuotFourierCoeffCLM γ hγ m
        (Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap) f) =
      ((Real.log γ : ℂ)⁻¹) *
        f.mellin (-2 * Real.pi * Complex.I * (m : ℂ) / (Real.log γ : ℂ)) := by
  rw [expSchwartzQuotFourierCoeffCLM_mk, fourierCoeffCLM_periodizeCLM]

/-- **`ExpSchwartzPosReal` quotient lifted Schauder basis**: the quotient classes of the
uniformly `K`-supported lifts `ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m)`
paired with `expSchwartzQuotFourierCoeffCLM γ hγ` form an absolute Schauder basis of
`ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ)`. -/
theorem isAbsoluteSchauderBasis_expSchwartzQuot (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    IsAbsoluteSchauderBasis
      (fun m : ℤ ↦ Submodule.Quotient.mk
        (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
        (ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m)))
      (expSchwartzQuotFourierCoeffCLM γ hγ) := by
  have h := (isAbsoluteSchauderBasis_supportedInQuot K hK γ hγ hcov).map_equiv
    (supportedInQuotEquivExpSchwartzQuotCLE K hK γ hγ hcov)
  have hdual : ∀ m : ℤ,
      (supportedInQuotFourierCoeffCLM K hK γ hγ hcov m).comp
        (supportedInQuotEquivExpSchwartzQuotCLE K hK γ hγ hcov).symm.toContinuousLinearMap =
        expSchwartzQuotFourierCoeffCLM γ hγ m := fun m ↦ by
    ext q
    change SmoothPosRealQuot.fourierCoeffCLM γ hγ m
        (periodizeSupportedInQuotCLE K hK γ hγ hcov
          ((supportedInQuotEquivExpSchwartzQuotCLE K hK γ hγ hcov).symm q)) =
      SmoothPosRealQuot.fourierCoeffCLM γ hγ m (periodizeExpSchwartzQuotCLE γ hγ q)
    rw [← periodizeExpSchwartzQuotCLE_supportedInQuotEquiv K hK γ hγ hcov,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨⟨fun m n ↦ ?_, fun q ↦ ?_⟩, fun p hp q ↦ ?_⟩
  · simpa only [supportedInQuotEquivExpSchwartzQuotCLE_mk, hdual] using h.1.1 m n
  · simpa only [supportedInQuotEquivExpSchwartzQuotCLE_mk, hdual] using h.1.2 q
  · simpa only [supportedInQuotEquivExpSchwartzQuotCLE_mk, hdual] using h.2 p hp q

/-- Specialization of the lifted Schauder basis theorem to scaled symmetric intervals
`K = b • [a⁻¹, a]` with `a > 1`, `b > 0`, and `2 * log a > log γ`. -/
theorem exists_lifted_schauderBasis_smul_Icc_inv {a b γ : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hγ : 1 < γ) (hlog : Real.log γ < 2 * Real.log a)
    (K : Compacts ℝ) (hK_eq : (K : Set ℝ) = (fun t : ℝ ↦ b * t) '' Icc a⁻¹ a)
    (hKIoi : (K : Set ℝ) ⊆ Set.Ioi 0) :
    ∃ lift : ℤ → 𝓓_{K}(ℝ, ℂ),
      (∀ m : ℤ, periodizeSupportedInCLM K hKIoi γ hγ (lift m) =
        SmoothPosRealQuot.expBasis γ hγ m) ∧
      IsAbsoluteSchauderBasis
        (fun m : ℤ ↦ Submodule.Quotient.mk
          (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
          (ofSupportedInExpSchwartzCLM K hKIoi (lift m)))
        (expSchwartzQuotFourierCoeffCLM γ hγ) := by
  have hcov : IsQuotientInteriorCover (K : Set ℝ) γ := by
    rw [hK_eq]; exact isQuotientInteriorCover_smul_Icc_inv ha hb hγ hlog
  exact ⟨liftedExpBasis K hKIoi γ hγ hcov,
    periodizeSupportedInCLM_liftedExpBasis K hKIoi γ hγ hcov,
    isAbsoluteSchauderBasis_expSchwartzQuot K hKIoi γ hγ hcov⟩

/-- Transport of an absolute Schauder basis on `StrongDual 𝕜 F` along the strong-dual
transpose equivalence `StrongDual.precompCLE e`. -/
theorem IsAbsoluteSchauderBasis.map_strongDualEquiv {𝕜 E F ι : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {b : ι → StrongDual 𝕜 F} {c : ι → StrongDual 𝕜 (StrongDual 𝕜 F)}
    (h : IsAbsoluteSchauderBasis b c) (e : E ≃L[𝕜] F) :
    IsAbsoluteSchauderBasis
      (fun i ↦ (b i).comp e.toContinuousLinearMap)
      (fun i ↦ (c i).comp (StrongDual.precompCLE e).symm.toContinuousLinearMap) :=
  h.map_equiv (StrongDual.precompCLE e)

/-- The biorthogonal system `(fourierCoeffCLM γ hγ, evalExpBasisDualCLM γ hγ)` is an **absolute**
Schauder basis of `StrongDual ℂ (SmoothPosRealQuot γ hγ)`. -/
theorem isAbsoluteSchauderBasis_strongDual_smoothPosRealQuot (γ : ℝ) (hγ : 1 < γ) :
    IsAbsoluteSchauderBasis
      (SmoothPosRealQuot.fourierCoeffCLM γ hγ)
      (SmoothPosRealQuot.evalExpBasisDualCLM γ hγ) := by
  refine ⟨isUnconditionalSchauderBasis_strongDual_smoothPosRealQuot γ hγ, fun p hp u ↦ ?_⟩
  have hnhds : {v : StrongDual ℂ (SmoothPosRealQuot γ hγ) | p v < 1} ∈
      𝓝 (0 : StrongDual ℂ (SmoothPosRealQuot γ hγ)) := by
    change p ⁻¹' Set.Iio (1 : ℝ) ∈ 𝓝 0
    refine hp.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Iio_mem_nhds one_pos
  obtain ⟨⟨B, ε⟩, ⟨hB_bdd, hε_pos⟩, hB_sub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothPosRealQuot γ hγ)
      (σ := RingHom.id ℂ) (F := ℂ) Metric.nhds_basis_ball).mem_iff.1 hnhds
  have hp_le : ∀ (v : StrongDual ℂ (SmoothPosRealQuot γ hγ)) (M : ℝ), 0 ≤ M →
      (∀ φ ∈ B, ‖v φ‖ ≤ M) → p v ≤ (2 / ε) * M := fun v M hM hvM ↦ by
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hp0 : p v = 0 := by
        refine le_antisymm ?_ (apply_nonneg p v)
        by_contra hlt
        push Not at hlt
        set t : ℝ := 2 / p v
        have ht : 0 < t := div_pos two_pos hlt
        have hball : (t : ℂ) • v ∈ {w : StrongDual ℂ (SmoothPosRealQuot γ hγ) |
            ∀ φ ∈ B, w φ ∈ Metric.ball 0 ε} := fun φ hφ ↦ by
          rw [Metric.mem_ball, dist_zero_right, smul_apply, smul_eq_mul,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
          have hv0 : ‖v φ‖ = 0 := le_antisymm (hvM φ hφ) (norm_nonneg _)
          simpa [hv0] using hε_pos
        have hlt1 : p ((t : ℂ) • v) < 1 := hB_sub hball
        rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hlt1
        dsimp only [t] at hlt1
        rw [div_mul_cancel₀ _ hlt.ne'] at hlt1
        linarith
      rw [hp0, mul_zero]
    · set t : ℝ := ε / (2 * M)
      have ht : 0 < t := by positivity
      have hball : (t : ℂ) • v ∈ {w : StrongDual ℂ (SmoothPosRealQuot γ hγ) |
          ∀ φ ∈ B, w φ ∈ Metric.ball 0 ε} := fun φ hφ ↦ by
        rw [Metric.mem_ball, dist_zero_right, smul_apply, smul_eq_mul,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        calc t * ‖v φ‖ ≤ t * M := mul_le_mul_of_nonneg_left (hvM φ hφ) ht.le
          _ = ε / 2 := by dsimp only [t]; field_simp [hM_pos.ne']
          _ < ε := half_lt_self hε_pos
      have hlt1 : p ((t : ℂ) • v) < 1 := hB_sub hball
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hlt1
      have hinv : p v ≤ 1 / t := (le_div_iff₀ ht).2 (by simpa [mul_comm] using hlt1.le)
      simpa [t, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv
  obtain ⟨s_u, C_u, -, hC_u⟩ := Seminorm.bound_of_continuous SmoothPosRealQuot.withSeminorms
    ((normSeminorm ℂ ℂ).comp u.toLinearMap) (continuous_norm.comp u.continuous)
  let N₀ : ℕ := s_u.sup id
  have hN₀ : ∀ j ∈ s_u, j ≤ N₀ := fun j hj ↦ Finset.le_sup (f := id) hj
  obtain ⟨M₀, -, hM₀⟩ :=
    (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) N₀
  obtain ⟨M₂, -, hM₂⟩ :=
    (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) (N₀ + 2)
  obtain ⟨M00, -, hM00⟩ :=
    (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) 0
  obtain ⟨M02, -, hM02⟩ :=
    (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) 2
  let L : ℝ := max 0
    ((M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) +
      (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂))
  have hL : 0 ≤ L := le_max_left _ _
  let Kconst : ℝ := (C_u : ℝ) * ((2 / ε) * L)
  refine (summable_inv_one_add_sq_int.mul_left Kconst).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun m ↦ ?_
  let W : ℝ := 1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hW_ge : 1 ≤ W := by
    have : 0 ≤ (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ := by positivity
    linarith
  have hW_pos : 0 < W := zero_lt_one.trans_le hW_ge
  have hu_m : ‖SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m u‖ ≤ (C_u : ℝ) * W := by
    have hsem : (s_u.sup SmoothPosRealQuot.seminorm) (SmoothPosRealQuot.expBasis γ hγ m) ≤ W :=
      Seminorm.finset_sup_apply_le hW_pos.le fun j hj ↦ by
        rw [SmoothPosRealQuot.seminorm_expBasis]
        set r : ℝ := 2 * Real.pi * |(m : ℝ)| / Real.log γ
        rcases le_total r 1 with hr1 | h1r
        · linarith [pow_le_one₀ (n := j) (by positivity : 0 ≤ r) hr1,
            pow_nonneg (by positivity : 0 ≤ r) N₀]
        · have hpow : r ^ j ≤ r ^ N₀ := pow_le_pow_right₀ h1r (hN₀ j hj)
          linarith
    exact (hC_u _).trans (mul_le_mul_of_nonneg_left hsem C_u.coe_nonneg)
  let Mm : ℝ := L * W⁻¹ * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹
  have hMm_nn : 0 ≤ Mm := by positivity
  have hfc_B : ∀ φ ∈ B, ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ ≤ Mm := fun φ hφ ↦ by
    have hfc0 : ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * 1 ≤
        (M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
      have h0 := SmoothPosRealQuot.norm_fourierCoeff_mul_seminorm_expBasis_le γ hγ 0 m φ
      rw [SmoothPosRealQuot.seminorm_expBasis, pow_zero] at h0
      exact h0.trans (by have := (hM00 φ hφ).le; have := (hM02 φ hφ).le; gcongr)
    have hfcN : ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ *
        (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ ≤
        (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
      have hN := SmoothPosRealQuot.norm_fourierCoeff_mul_seminorm_expBasis_le γ hγ N₀ m φ
      rw [SmoothPosRealQuot.seminorm_expBasis] at hN
      exact hN.trans (by have := (hM₀ φ hφ).le; have := (hM₂ φ hφ).le; gcongr)
    have hsum_le : ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * W ≤
        L * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
      calc ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * W
          = ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * 1 +
              ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ *
                (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ := by dsimp only [W]; ring
        _ ≤ ((M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) +
              (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂)) *
              ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by linarith
        _ ≤ L * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
    calc ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖
        = (‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * W) * W⁻¹ := by
          field_simp [hW_pos.ne']
      _ ≤ (L * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) * W⁻¹ := by gcongr
      _ = Mm := by dsimp only [Mm]; ring
  have hp_m : p (SmoothPosRealQuot.fourierCoeffCLM γ hγ m) ≤ (2 / ε) * Mm :=
    hp_le _ Mm hMm_nn hfc_B
  calc ‖SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m u‖ *
        p (SmoothPosRealQuot.fourierCoeffCLM γ hγ m)
      ≤ ((C_u : ℝ) * W) * ((2 / ε) * Mm) :=
        mul_le_mul hu_m hp_m (apply_nonneg _ _) (by positivity)
    _ = Kconst * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
        dsimp only [Kconst, Mm]; field_simp [hW_pos.ne']

/-- Continuous dual evaluation at the `K`-supported lifted basis element
`Submodule.Quotient.mk (liftedExpBasis K hK γ hγ hcov m)`. -/
@[nolint defsWithUnderscore]
noncomputable def evalSupportedInQuotLiftedDualCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ) :
    StrongDual ℂ (StrongDual ℂ
      (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap)) where
  toFun T := T (Submodule.Quotient.mk
    (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap)
    (liftedExpBasis K hK γ hγ hcov m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const _

@[simp]
theorem evalSupportedInQuotLiftedDualCLM_apply (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ)
    (T : StrongDual ℂ
      (𝓓_{K}(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap)) :
    evalSupportedInQuotLiftedDualCLM K hK γ hγ hcov m T =
      T (Submodule.Quotient.mk
        (p := LinearMap.ker (periodizeSupportedInCLM K hK γ hγ).toLinearMap)
        (liftedExpBasis K hK γ hγ hcov m)) :=
  rfl

/-- **Strong-dual fixed-support quotient Schauder basis**:
`(supportedInQuotFourierCoeffCLM, evalSupportedInQuotLiftedDualCLM)` is an absolute Schauder
basis of `StrongDual ℂ (𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ))`. -/
theorem isAbsoluteSchauderBasis_strongDual_supportedInQuot (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    IsAbsoluteSchauderBasis
      (supportedInQuotFourierCoeffCLM K hK γ hγ hcov)
      (evalSupportedInQuotLiftedDualCLM K hK γ hγ hcov) := by
  have h := (isAbsoluteSchauderBasis_strongDual_smoothPosRealQuot γ hγ).map_strongDualEquiv
    (periodizeSupportedInQuotCLE K hK γ hγ hcov)
  have heval : ∀ m : ℤ,
      (SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m).comp
        ((StrongDual.precompCLE
          (periodizeSupportedInQuotCLE K hK γ hγ hcov)).symm.toContinuousLinearMap) =
        evalSupportedInQuotLiftedDualCLM K hK γ hγ hcov m := fun m ↦ by
    ext T
    simp [liftedExpBasis]
  have hfc : ∀ m : ℤ,
      (SmoothPosRealQuot.fourierCoeffCLM γ hγ m).comp
        (periodizeSupportedInQuotCLE K hK γ hγ hcov).toContinuousLinearMap =
        supportedInQuotFourierCoeffCLM K hK γ hγ hcov m := fun _ ↦ rfl
  refine ⟨⟨fun m n ↦ ?_, fun T ↦ ?_⟩, fun p hp T ↦ ?_⟩
  · simpa only [heval, hfc] using h.1.1 m n
  · simpa only [heval, hfc] using h.1.2 T
  · simpa only [heval, hfc] using h.2 p hp T

/-- Unconditional Schauder basis corollary on
`StrongDual ℂ (𝓓_{K}(ℝ, ℂ) ⧸ ker (periodizeSupportedInCLM K hK γ hγ))`. -/
theorem isUnconditionalSchauderBasis_strongDual_supportedInQuot (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    IsUnconditionalSchauderBasis
      (supportedInQuotFourierCoeffCLM K hK γ hγ hcov)
      (evalSupportedInQuotLiftedDualCLM K hK γ hγ hcov) :=
  (isAbsoluteSchauderBasis_strongDual_supportedInQuot K hK γ hγ hcov).1

/-- Continuous dual evaluation at the uniformly `K`-supported lifted basis element
`Submodule.Quotient.mk (ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m))`. -/
@[nolint defsWithUnderscore]
noncomputable def evalExpSchwartzQuotLiftedDualCLM (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ) :
    StrongDual ℂ (StrongDual ℂ
      (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap)) where
  toFun T := T (Submodule.Quotient.mk
    (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
    (ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const _

@[simp]
theorem evalExpSchwartzQuotLiftedDualCLM_apply (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (γ : ℝ) (hγ : 1 < γ) (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) (m : ℤ)
    (T : StrongDual ℂ (ExpSchwartzPosReal ⧸ LinearMap.ker (periodizeCLM γ hγ).toLinearMap)) :
    evalExpSchwartzQuotLiftedDualCLM K hK γ hγ hcov m T =
      T (Submodule.Quotient.mk
        (p := LinearMap.ker (periodizeCLM γ hγ).toLinearMap)
        (ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m))) :=
  rfl

/-- **Strong-dual `ExpSchwartzPosReal` quotient Schauder basis**:
`(expSchwartzQuotFourierCoeffCLM γ hγ, evalExpSchwartzQuotLiftedDualCLM K hK γ hγ hcov)` is an
absolute Schauder basis of `StrongDual ℂ (ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ))`. -/
theorem isAbsoluteSchauderBasis_strongDual_expSchwartzQuot (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    IsAbsoluteSchauderBasis
      (expSchwartzQuotFourierCoeffCLM γ hγ)
      (evalExpSchwartzQuotLiftedDualCLM K hK γ hγ hcov) := by
  have h := (isAbsoluteSchauderBasis_strongDual_smoothPosRealQuot γ hγ).map_strongDualEquiv
    (periodizeExpSchwartzQuotCLE γ hγ)
  have heval : ∀ m : ℤ,
      (SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m).comp
        (StrongDual.precompCLE (periodizeExpSchwartzQuotCLE γ hγ)).symm.toContinuousLinearMap =
        evalExpSchwartzQuotLiftedDualCLM K hK γ hγ hcov m := fun m ↦ by
    ext T
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      StrongDual.precompCLE_symm_apply, SmoothPosRealQuot.evalExpBasisDualCLM_apply,
      periodizeExpSchwartzQuotCLE_symm_apply, evalExpSchwartzQuotLiftedDualCLM_apply]
    congr 1
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    change periodizeCLM γ hγ (sectionExpSchwartzCLM γ hγ (SmoothPosRealQuot.expBasis γ hγ m) -
      ofSupportedInExpSchwartzCLM K hK (liftedExpBasis K hK γ hγ hcov m)) = 0
    rw [map_sub]
    have h1 := DFunLike.congr_fun (periodizeCLM_comp_sectionExpSchwartzCLM γ hγ)
      (SmoothPosRealQuot.expBasis γ hγ m)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    change periodizeCLM γ hγ (sectionExpSchwartzCLM γ hγ (SmoothPosRealQuot.expBasis γ hγ m)) -
      periodizeSupportedInCLM K hK γ hγ (liftedExpBasis K hK γ hγ hcov m) = 0
    rw [h1, periodizeSupportedInCLM_liftedExpBasis, sub_self]
  have hfc : ∀ m : ℤ,
      (SmoothPosRealQuot.fourierCoeffCLM γ hγ m).comp
        (periodizeExpSchwartzQuotCLE γ hγ).toContinuousLinearMap =
        expSchwartzQuotFourierCoeffCLM γ hγ m := fun _ ↦ rfl
  refine ⟨⟨fun m n ↦ ?_, fun T ↦ ?_⟩, fun p hp T ↦ ?_⟩
  · simpa only [heval, hfc] using h.1.1 m n
  · simpa only [heval, hfc] using h.1.2 T
  · simpa only [heval, hfc] using h.2 p hp T

/-- Unconditional Schauder basis corollary on
`StrongDual ℂ (ExpSchwartzPosReal ⧸ ker (periodizeCLM γ hγ))`. -/
theorem isUnconditionalSchauderBasis_strongDual_expSchwartzQuot (K : Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ Set.Ioi 0) (γ : ℝ) (hγ : 1 < γ)
    (hcov : IsQuotientInteriorCover (K : Set ℝ) γ) :
    IsUnconditionalSchauderBasis
      (expSchwartzQuotFourierCoeffCLM γ hγ)
      (evalExpSchwartzQuotLiftedDualCLM K hK γ hγ hcov) :=
  (isAbsoluteSchauderBasis_strongDual_expSchwartzQuot K hK γ hγ hcov).1

end QuotientAndBasis

/-! ### 3. Split topological extensions -/

section SplitExtensions

/-- Continuous `ℂ`-linear topological isomorphism
`(𝓢(ℝ, ℂ) ⧸ ker (periodizeSchwartzCLM γ hγ)) ≃L[ℂ] SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def periodizeSchwartzQuotCLE (γ : ℝ) (hγ : 1 < γ) :
    (𝓢(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap) ≃L[ℂ]
      SmoothPosRealQuot γ hγ :=
  quotientEquivOfRightInverse (periodizeSchwartzCLM γ hγ) (sectionSchwartzCLM γ hγ)
    (periodizeSchwartzCLM_comp_sectionSchwartzCLM γ hγ)

@[simp]
theorem periodizeSchwartzQuotCLE_mk (γ : ℝ) (hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) :
    periodizeSchwartzQuotCLE γ hγ
        (Submodule.Quotient.mk (p := LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap) f) =
      periodizeSchwartzCLM γ hγ f :=
  rfl

@[simp]
theorem periodizeSchwartzQuotCLE_symm_apply (γ : ℝ) (hγ : 1 < γ) (ψ : SmoothPosRealQuot γ hγ) :
    (periodizeSchwartzQuotCLE γ hγ).symm ψ =
      Submodule.Quotient.mk (p := LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap)
        (sectionSchwartzCLM γ hγ ψ) :=
  rfl

/-- `𝓢(ℝ, ℂ) ⧸ ker (periodizeSchwartzCLM γ hγ)` is a `ℂ`-Fréchet space. -/
theorem isFrechetSpace_schwartz_quot (γ : ℝ) (hγ : 1 < γ) :
    @IsFrechetSpace ℂ
      (𝓢(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap) _ _ _
      (IsTopologicalAddGroup.rightUniformSpace _) := by
  have _ : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  have hclosed : IsClosed
      (LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap : Set 𝓢(ℝ, ℂ)) :=
    isClosed_singleton.preimage (periodizeSchwartzCLM γ hγ).continuous
  exact IsFrechetSpace.quotient _ hclosed

/-- `𝓢(ℝ, ℂ) ⧸ ker (periodizeSchwartzCLM γ hγ)` is a nuclear space over `ℂ`. -/
theorem isNuclearSpace_schwartz_quot (γ : ℝ) (hγ : 1 < γ) :
    IsNuclearSpace ℂ (𝓢(ℝ, ℂ) ⧸ LinearMap.ker (periodizeSchwartzCLM γ hγ).toLinearMap) := by
  have _ : IsNuclearSpace ℂ (SmoothPosRealQuot γ hγ) := isNuclearSpace_smoothPosRealQuot γ hγ
  exact IsNuclearSpace.of_continuousLinearEquiv (periodizeSchwartzQuotCLE γ hγ)

/-- Any continuous linear map `Φ : E →L[𝕜] F` admitting a continuous linear right inverse
`η : F →L[𝕜] E` induces a topological linear splitting `E ≃L[𝕜] LinearMap.ker Φ.toLinearMap × F`. -/
@[nolint defsWithUnderscore]
def splitEquivOfRightInverse {𝕜 E F : Type*} [Ring 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (Φ : E →L[𝕜] F) (η : F →L[𝕜] E) (hΦη : Φ.comp η = ContinuousLinearMap.id 𝕜 F) :
    E ≃L[𝕜] LinearMap.ker Φ.toLinearMap × F :=
  let N : Submodule 𝕜 E := LinearMap.ker Φ.toLinearMap
  let proj : E →L[𝕜] N :=
    (ContinuousLinearMap.id 𝕜 E - η.comp Φ).codRestrict N fun x ↦ by
      rw [LinearMap.mem_ker]
      change Φ (x - η (Φ x)) = 0
      have hcomp := DFunLike.congr_fun hΦη (Φ x)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      rw [map_sub, hcomp, sub_self]
  let toCLM : E →L[𝕜] N × F := proj.prod Φ
  let invCLM : N × F →L[𝕜] E :=
    N.subtypeL.comp (ContinuousLinearMap.fst 𝕜 N F) + η.comp (ContinuousLinearMap.snd 𝕜 N F)
  { toLinearEquiv := LinearEquiv.ofLinearMap toCLM.toLinearMap invCLM.toLinearMap
      (LinearMap.ext fun ⟨k, y⟩ ↦ by
        ext
        · change ((k : E) + η y) - η (Φ ((k : E) + η y)) = (k : E)
          have hcomp := DFunLike.congr_fun hΦη y
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
          have hk : Φ k = 0 := k.2
          rw [map_add, hk, zero_add, hcomp, add_sub_cancel_right]
        · change Φ ((k : E) + η y) = y
          have hcomp := DFunLike.congr_fun hΦη y
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
          have hk : Φ k = 0 := k.2
          rw [map_add, hk, zero_add, hcomp])
      (LinearMap.ext fun x ↦ by
        change (x - η (Φ x)) + η (Φ x) = x
        exact sub_add_cancel x _)
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

@[simp]
theorem splitEquivOfRightInverse_apply {𝕜 E F : Type*} [Ring 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (Φ : E →L[𝕜] F) (η : F →L[𝕜] E) (hΦη : Φ.comp η = ContinuousLinearMap.id 𝕜 F) (x : E) :
    splitEquivOfRightInverse Φ η hΦη x =
      (⟨x - η (Φ x), by
        rw [LinearMap.mem_ker]
        change Φ (x - η (Φ x)) = 0
        have hcomp := DFunLike.congr_fun hΦη (Φ x)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
        rw [map_sub, hcomp, sub_self]⟩, Φ x) :=
  rfl

@[simp]
theorem splitEquivOfRightInverse_symm_apply {𝕜 E F : Type*} [Ring 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (Φ : E →L[𝕜] F) (η : F →L[𝕜] E) (hΦη : Φ.comp η = ContinuousLinearMap.id 𝕜 F)
    (p : LinearMap.ker Φ.toLinearMap × F) :
    (splitEquivOfRightInverse Φ η hΦη).symm p = (p.1 : E) + η p.2 :=
  rfl

/-- **Kernel isomorphism for the multiplicative difference operator**:
`ExpSchwartzPosReal.diffOpCLM γ hγ` induces a topological `ℂ`-linear isomorphism
`ExpSchwartzPosReal ≃L[ℂ] LinearMap.ker (periodizeCLM γ hγ)`. -/
@[nolint defsWithUnderscore]
noncomputable def diffOpEquivKerPeriodize (γ : ℝ) (hγ : 1 < γ) :
    ExpSchwartzPosReal ≃L[ℂ] LinearMap.ker (periodizeCLM γ hγ).toLinearMap :=
  let N := LinearMap.ker (periodizeCLM γ hγ).toLinearMap
  let ι : ExpSchwartzPosReal →L[ℂ] N :=
    (ExpSchwartzPosReal.diffOpCLM γ hγ).codRestrict N fun f ↦ periodizeCLM_diffOpCLM γ hγ f
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    injective_diffOpCLM γ hγ (congrArg Subtype.val h)
  have hι_surj : Function.Surjective ι := fun ⟨f, hf⟩ ↦ by
    have hmem : f ∈ LinearMap.range (ExpSchwartzPosReal.diffOpCLM γ hγ).toLinearMap := by
      rw [← ker_periodizeCLM_eq_range_diffOpCLM γ hγ]; exact hf
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext hg⟩
  have hclosed : IsClosed (Set.range (ExpSchwartzPosReal.diffOpCLM γ hγ)) := by
    have hr : Set.range (ExpSchwartzPosReal.diffOpCLM γ hγ) = (N : Set ExpSchwartzPosReal) := by
      ext f
      change f ∈ LinearMap.range (ExpSchwartzPosReal.diffOpCLM γ hγ).toLinearMap ↔ f ∈ N
      rw [← ker_periodizeCLM_eq_range_diffOpCLM γ hγ]
    rw [hr]
    exact isClosed_singleton.preimage (periodizeCLM γ hγ).continuous
  have hhom :=
    (ExpSchwartzPosReal.diffOpCLM γ hγ).isInjectiveTopologicalHomomorphism_of_isClosed_range
      (injective_diffOpCLM γ hγ) hclosed
  have hι_emb : Topology.IsEmbedding ι := by
    have hcomp :
        (ExpSchwartzPosReal.diffOpCLM γ hγ : ExpSchwartzPosReal → ExpSchwartzPosReal) =
          Subtype.val ∘ ι := rfl
    exact Topology.IsEmbedding.of_comp ι.continuous continuous_subtype_val
      (hcomp ▸ hhom.isEmbedding)
  let hhomeo := hι_emb.toHomeomorphOfSurjective hι_surj
  let leq : ExpSchwartzPosReal ≃ₗ[ℂ] N := LinearEquiv.ofBijective ι.toLinearMap ⟨hι_inj, hι_surj⟩
  { toLinearEquiv := leq
    continuous_toFun := ι.continuous
    continuous_invFun := by
      have hsymm : leq.invFun = hhomeo.symm := funext fun y ↦
        hι_inj (by
          have h1 : ι (leq.invFun y) = y := leq.right_inv y
          have h2 : ι (hhomeo.symm y) = y := hhomeo.apply_symm_apply y
          exact h1.trans h2.symm)
      change Continuous leq.invFun
      rw [hsymm]
      exact hhomeo.symm.continuous }

@[simp]
theorem diffOpEquivKerPeriodize_apply (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) :
    ((diffOpEquivKerPeriodize γ hγ f : LinearMap.ker (periodizeCLM γ hγ).toLinearMap) :
      ExpSchwartzPosReal) = ExpSchwartzPosReal.diffOpCLM γ hγ f :=
  rfl

/-- Split topological extension of `ExpSchwartzPosReal` by `ker (periodizeCLM γ hγ)` and
`SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def expSchwartzSplitKerEquiv (γ : ℝ) (hγ : 1 < γ) :
    ExpSchwartzPosReal ≃L[ℂ]
      LinearMap.ker (periodizeCLM γ hγ).toLinearMap × SmoothPosRealQuot γ hγ :=
  splitEquivOfRightInverse (periodizeCLM γ hγ) (sectionExpSchwartzCLM γ hγ)
    (periodizeCLM_comp_sectionExpSchwartzCLM γ hγ)

/-- **Split topological extension for `ExpSchwartzPosReal`**: `ExpSchwartzPosReal` is linearly
and topologically isomorphic to `ExpSchwartzPosReal × SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def expSchwartzSplitEquiv (γ : ℝ) (hγ : 1 < γ) :
    ExpSchwartzPosReal ≃L[ℂ] ExpSchwartzPosReal × SmoothPosRealQuot γ hγ :=
  (expSchwartzSplitKerEquiv γ hγ).trans
    ((diffOpEquivKerPeriodize γ hγ).symm.prodCongr
      (ContinuousLinearEquiv.refl ℂ (SmoothPosRealQuot γ hγ)))

end SplitExtensions

end PeriodicSchauder.Sec4_2_2
