/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier

import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Characterization of Multipliers on Schwartz Space and Tempered Distributions

This module formalizes the Schwartz multiplier characterization theorem on finite-dimensional real
normed spaces, together with its tempered-distribution and Fourier-multiplier equivalents. Via a
direct sliding-hump sum of translated bumps (avoiding the closed graph theorem), preserving
`𝓢(E, 𝕜)` under multiplication already forces `Function.HasTemperateGrowth`; combining this with
the weak-⋆ dual representation (`PaperLib.PointwiseConvergenceCLM.exists_eq_evalCLM`) yields full
characterizations on `𝓢'(E, ℂ)`. All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Function.hasTemperateGrowth_iff_exists_pow_bound`,
  `PaperLib.Function.hasTemperateGrowth_iff_exists_rpow_bound`: single-constant polynomial bounds
  for `Function.HasTemperateGrowth`.
* `PaperLib.PointwiseConvergenceCLM.exists_eq_evalCLM`,
  `PaperLib.TemperedDistribution.existsUnique_eq_evalCLM`: weak-⋆ continuous linear functionals on
  `X →Lₚₜ[𝕜] 𝕜` and `𝓢'(E, ℂ)` are evaluations.
* `PaperLib.SchwartzMap.exists_schwartz_mul_iff_hasTemperateGrowth`,
  `PaperLib.SchwartzMap.exists_clm_mul_iff_hasTemperateGrowth`,
  `PaperLib.SchwartzMap.eq_smulLeftCLM_of_apply_eq_mul`,
  `PaperLib.SchwartzMap.exists_clm_fourierMultiplier_iff_hasTemperateGrowth`: Schwartz multiplier
  and Fourier multiplier characterizations.
* `PaperLib.TemperedDistribution.eq_smulLeftCLM_of_apply_toTemperedDistributionCLM`,
  `PaperLib.TemperedDistribution.exists_clm_mul_iff_hasTemperateGrowth`,
  `PaperLib.TemperedDistribution.fourierMultiplierCLM_eq_of_eq_on_schwartz`,
  `PaperLib.TemperedDistribution.exists_clm_fourierMultiplier_iff_hasTemperateGrowth`:
  tempered-distribution multiplier and Fourier multiplier characterizations and uniqueness.
* `PaperLib.Function.hasTemperateGrowth_exp_I_mul`,
  `PaperLib.Function.hasTemperateGrowth_exp_I_mul_inner`,
  `PaperLib.Function.not_hasTemperateGrowth_exp_ofReal`,
  `PaperLib.Function.not_hasTemperateGrowth_exp_I_mul_exp`,
  `PaperLib.SchwartzMap.not_exists_clm_mul_exp_I_mul_exp`,
  `PaperLib.TemperedDistribution.not_exists_clm_fourierMultiplier_exp_I_mul_exp`: oscillatory
  multiplier and bounded smooth non-multiplier witnesses.

## References

* L. Schwartz, *Théorie des distributions*, Hermann, Paris, 1966.
* J. Horváth, *Topological Vector Spaces and Distributions*, Vol. I, Addison-Wesley, 1966,
  Proposition 4.11.5.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, Springer, 2014,
  doi:10.1007/978-1-4939-1194-3.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972, doi:10.1515/9781400883899.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  doi:10.1007/978-3-642-61497-2.
* K. Yosida, *Functional Analysis*, Springer, 1965, doi:10.1007/978-3-642-52814-9.

## Tags

Schwartz space, temperate growth, multiplier, tempered distribution, Fourier multiplier
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform SchwartzMap

namespace PaperLib

/-! ### Single-constant polynomial bounds for temperate growth -/

namespace Function

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function has temperate growth iff it is smooth and each iterated derivative satisfies
`‖iteratedFDeriv ℝ k m ξ‖ ≤ M * (1 + ‖ξ‖) ^ M` for some `M : ℕ` with `1 < M`. -/
theorem hasTemperateGrowth_iff_exists_pow_bound {m : E → F} :
    m.HasTemperateGrowth ↔
      ContDiff ℝ ∞ m ∧
        ∀ k : ℕ, ∃ M : ℕ, 1 < M ∧
          ∀ ξ : E, ‖iteratedFDeriv ℝ k m ξ‖ ≤ (M : ℝ) * (1 + ‖ξ‖) ^ M := by
  constructor
  · rintro ⟨hm, hbd⟩
    refine ⟨hm, fun k ↦ ?_⟩
    obtain ⟨n, C, hC⟩ := hbd k
    let M : ℕ := max (max ⌈C⌉₊ n) 2
    refine ⟨M, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun ξ ↦ (hC ξ).trans ?_⟩
    exact mul_le_mul
      ((Nat.le_ceil C).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _))))
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg ξ))
        ((le_max_right _ _).trans (le_max_left _ _)))
      (by positivity) (by positivity)
  · rintro ⟨hm, hbd⟩
    exact ⟨hm, fun k ↦ let ⟨M, _, hM⟩ := hbd k; ⟨M, (M : ℝ), hM⟩⟩

/-- A function has temperate growth iff it is smooth and each iterated derivative satisfies
`‖iteratedFDeriv ℝ k m ξ‖ ≤ M * (1 + ‖ξ‖) ^ M` for some `M : ℝ` with `1 < M`. -/
theorem hasTemperateGrowth_iff_exists_rpow_bound {m : E → F} :
    m.HasTemperateGrowth ↔
      ContDiff ℝ ∞ m ∧
        ∀ k : ℕ, ∃ M : ℝ, 1 < M ∧ ∀ ξ : E, ‖iteratedFDeriv ℝ k m ξ‖ ≤ M * (1 + ‖ξ‖) ^ M := by
  constructor
  · intro hm
    rw [hasTemperateGrowth_iff_exists_pow_bound] at hm
    refine ⟨hm.1, fun k ↦ let ⟨M, hM, hMbd⟩ := hm.2 k; ?_⟩
    exact ⟨(M : ℝ), Nat.one_lt_cast.mpr hM, fun ξ ↦ by simpa [Real.rpow_natCast] using hMbd ξ⟩
  · rintro ⟨hm, hbd⟩
    refine ⟨hm, fun k ↦ ?_⟩
    obtain ⟨M, hM, hMbd⟩ := hbd k
    refine ⟨⌈M⌉₊, M, fun ξ ↦ (hMbd ξ).trans ?_⟩
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg ξ)) (Nat.le_ceil M))
      (by linarith)

end Function

/-! ### Weak-⋆ dual representation for pointwise convergence -/

namespace PointwiseConvergenceCLM

/-- Every continuous linear functional on `X →Lₚₜ[𝕜] 𝕜` (the continuous dual with the topology of
pointwise convergence) is evaluation at an element of `X`. -/
theorem exists_eq_evalCLM {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] (Λ : (X →Lₚₜ[𝕜] 𝕜) →L[𝕜] 𝕜) :
    ∃ x : X, ∀ u : X →Lₚₜ[𝕜] 𝕜, Λ u = u x := by
  classical
  have hball : ball (0 : 𝕜) 1 ∈ 𝓝 (Λ 0) := by rw [map_zero]; exact ball_mem_nhds 0 one_pos
  obtain ⟨⟨S, ε⟩, ⟨hS, hε⟩, hsub⟩ :=
    (PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis
      (Metric.nhds_basis_ball (x := (0 : 𝕜)))).mem_iff.mp
      (Λ.continuous.continuousAt.preimage_mem_nhds hball)
  have hker_pt : ∀ u : X →Lₚₜ[𝕜] 𝕜, (∀ x ∈ S, u x = 0) → Λ u = 0 := by
    intro u hu
    by_contra hne
    have hpos : 0 < ‖Λ u‖ := norm_pos_iff.mpr hne
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (‖Λ u‖⁻¹)
    have hv : c • u ∈ {f : X →Lₚₜ[𝕜] 𝕜 | ∀ x ∈ S, f x ∈ ball (0 : 𝕜) ε} :=
      fun x hx ↦ by simp [hu x hx, hε]
    have hlt : ‖Λ (c • u)‖ < 1 := by simpa [mem_ball_zero_iff] using hsub hv
    rw [map_smul, norm_smul] at hlt
    have hone_lt : (1 : ℝ) < ‖c‖ * ‖Λ u‖ := by
      simpa [inv_mul_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_right hc hpos
    linarith
  have : Finite S := hS
  have hSfin : S.Finite := Set.toFinite S
  let F : Finset X := hSfin.toFinset
  let Φ : (X →Lₚₜ[𝕜] 𝕜) →ₗ[𝕜] (F → 𝕜) :=
    { toFun := fun u x ↦ u x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Λ.toLinearMap := fun u hu ↦
    LinearMap.mem_ker.mpr <| hker_pt u fun x hx ↦
      congr_fun (LinearMap.mem_ker.mp hu) ⟨x, hSfin.mem_toFinset.mpr hx⟩
  let Ψ : LinearMap.range Φ →ₗ[𝕜] 𝕜 :=
    (Submodule.liftQ (LinearMap.ker Φ) Λ.toLinearMap hker).comp
      (LinearMap.quotKerEquivRange Φ).symm.toLinearMap
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
  let Ψ' : (F → 𝕜) →ₗ[𝕜] 𝕜 := LinearMap.ofIsCompl hW Ψ 0
  refine ⟨∑ x : F, Ψ' (Pi.single x (1 : 𝕜)) • x.1, fun u ↦ ?_⟩
  have hΨ' : Ψ' (Φ u) = Λ u := by
    change Ψ' (⟨Φ u, ⟨u, rfl⟩⟩ : LinearMap.range Φ) = Λ u
    rw [LinearMap.ofIsCompl_apply_left]
    have hq : (LinearMap.quotKerEquivRange Φ).symm ⟨Φ u, ⟨u, rfl⟩⟩ = Submodule.Quotient.mk u :=
      (LinearMap.quotKerEquivRange Φ).injective <| Subtype.ext <| funext fun y ↦ by
        simp [LinearMap.quotKerEquivRange_apply_mk]
    simp [Ψ, hq]
  have hdecomp : Φ u = ∑ x : F, (Φ u x) • Pi.single x (1 : 𝕜) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  calc Λ u = Ψ' (Φ u) := hΨ'.symm
    _ = Ψ' (∑ x : F, (Φ u x) • Pi.single x (1 : 𝕜)) := by conv_lhs => rw [hdecomp]
    _ = ∑ x : F, Ψ' (Pi.single x (1 : 𝕜)) * u x.1 := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by
          change (Φ u x) * Ψ' (Pi.single x (1 : 𝕜)) = _; rw [mul_comm]; rfl
    _ = u (∑ x : F, Ψ' (Pi.single x (1 : 𝕜)) • x.1) := by simp [map_sum, map_smul, smul_eq_mul]

end PointwiseConvergenceCLM

namespace TemperedDistribution

/-- Every continuous linear functional on `𝓢'(E, ℂ)` is evaluation at a unique Schwartz function. -/
theorem existsUnique_eq_evalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : 𝓢'(E, ℂ) →L[ℂ] ℂ) :
    ∃! h : 𝓢(E, ℂ), ∀ u : 𝓢'(E, ℂ), Λ u = u h := by
  obtain ⟨h, hh⟩ := PointwiseConvergenceCLM.exists_eq_evalCLM Λ
  exact ⟨h, hh, fun h' hh' ↦ SchwartzMap.ext fun x ↦ by
    simpa using (hh' (_root_.TemperedDistribution.delta x)).symm.trans
      (hh (_root_.TemperedDistribution.delta x))⟩

end TemperedDistribution

/-! ### Schwartz multiplier characterization via sliding-hump construction -/

namespace SchwartzMap

section MultiplierChar

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If multiplying every Schwartz function by `m` yields a Schwartz function, then `m` is smooth. -/
private lemma contDiff_of_forall_exists_mul {m : E → 𝕜}
    (hm : ∀ g : 𝓢(E, 𝕜), ∃ h : 𝓢(E, 𝕜), ∀ ξ : E, h ξ = m ξ * g ξ) :
    ContDiff ℝ ∞ m := by
  rw [contDiff_iff_contDiffAt]
  intro ξ₀
  let b : ContDiffBump ξ₀ := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨h, hh⟩ := hm <|
    (b.hasCompactSupport.comp_left (RCLike.ofReal_zero (K := 𝕜))).toSchwartzMap
      ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp b.contDiff)
  refine (h.contDiffAt ⊤).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (ball_mem_nhds ξ₀ one_pos) fun ξ hξ ↦ ?_)
  have hb1 : b ξ = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hξ)
  have hval : h ξ = m ξ * RCLike.ofReal (b ξ) := hh ξ
  rw [hb1, RCLike.ofReal_one, mul_one] at hval
  exact hval.symm

/-- If a smooth function `m` fails polynomial bounds on its `k`-th derivative, arbitrarily large
points achieve superpolynomial derivative growth. -/
private lemma exists_large_norm_iteratedFDeriv {m : E → 𝕜} (hm : ContDiff ℝ ∞ m) {k : ℕ}
    (hfail : ∀ (N : ℕ) (C : ℝ), ∃ ξ : E, C * (1 + ‖ξ‖) ^ N < ‖iteratedFDeriv ℝ k m ξ‖)
    (R : ℝ) (j : ℕ) :
    ∃ ξ : E, R ≤ ‖ξ‖ ∧ (1 + ‖ξ‖) ^ (j + 1) ≤ ‖iteratedFDeriv ℝ k m ξ‖ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_bound_of_continuousOn
    ((hm.continuous_iteratedFDeriv (mod_cast le_top)).norm).continuousOn
  obtain ⟨ξ, hξ⟩ := hfail (j + 1) (max B 1)
  have hone_le : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (j + 1) :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ξ))
  have hR : R ≤ ‖ξ‖ := by
    by_contra hlt
    push Not at hlt
    have hleB : ‖iteratedFDeriv ℝ k m ξ‖ ≤ B := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using
        hB ξ (mem_closedBall_zero_iff.mpr (hlt.le.trans (le_max_left R 0)))
    have hleC : ‖iteratedFDeriv ℝ k m ξ‖ ≤ max B 1 * (1 + ‖ξ‖) ^ (j + 1) :=
      (hleB.trans (le_max_left B 1)).trans (le_mul_of_one_le_right (by positivity) hone_le)
    linarith
  exact ⟨ξ, hR, (le_mul_of_one_le_left (by positivity) (le_max_right B 1)).trans hξ.le⟩

/-- Given a `5`-separated sequence `ξ : ℕ → E` with `2 ≤ ‖ξ j‖`, the weighted sum of translated
bumps `∑' j, (1 + ‖ξ j‖) ^ (-j) * b (x - ξ j)` defines a Schwartz function equal to
`(1 + ‖ξ j‖) ^ (-j)` near each `ξ j`. -/
private lemma exists_sliding_hump_schwartz (ξ : ℕ → E)
    (hge : ∀ j, 2 ≤ ‖ξ j‖) (hsep : ∀ j l, j ≠ l → 5 ≤ ‖ξ j - ξ l‖) :
    ∃ g : 𝓢(E, 𝕜), ∀ j : ℕ,
      (g : E → 𝕜) =ᶠ[𝓝 (ξ j)] fun _ ↦ (RCLike.ofReal (K := 𝕜) (((1 + ‖ξ j‖) ^ j)⁻¹)) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let bK : E → 𝕜 := fun z ↦ RCLike.ofReal (b z)
  have hbK_supp : HasCompactSupport bK := b.hasCompactSupport.comp_left RCLike.ofReal_zero
  have hbK_sm : ContDiff ℝ ∞ bK := (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp b.contDiff
  let c : ℕ → ℝ := fun j ↦ ((1 + ‖ξ j‖) ^ j)⁻¹
  let term : ℕ → E → 𝕜 := fun j x ↦ (RCLike.ofReal (K := 𝕜) (c j)) • bK (x - ξ j)
  let gFun : E → 𝕜 := fun x ↦ ∑' j : ℕ, term j x
  have hzero_of_ge : ∀ (j : ℕ) (z : E), 2 ≤ ‖z - ξ j‖ → term j z = 0 := fun j z hz ↦ by
    simp [term, bK, b.zero_of_le_dist (by simpa [dist_eq_norm] using hz)]
  -- Step 1: Show `gFun` agrees locally with at most one bump term near each `x : E`.
  have hlocal : ∀ x : E,
      (∃ j : ℕ, ‖x - ξ j‖ < 5 / 2 ∧ gFun =ᶠ[𝓝 x] term j) ∨ gFun =ᶠ[𝓝 x] 0 := by
    intro x
    by_cases hex : ∃ j : ℕ, ∃ y ∈ ball x (1 / 2), ‖y - ξ j‖ < 2
    · rcases hex with ⟨j, y, hy, hyj⟩
      left
      have hxy : ‖x - y‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
      have hdist_xj : ‖x - ξ j‖ < 5 / 2 := by
        have := norm_add_le (x - y) (y - ξ j); rw [sub_add_sub_cancel] at this; linarith
      refine ⟨j, hdist_xj, Filter.eventuallyEq_of_mem
        (ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) fun z hz ↦ ?_⟩
      change ∑' l : ℕ, term l z = term j z
      refine tsum_eq_single j fun l hlj ↦ hzero_of_ge l z ?_
      have hxz : ‖x - z‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz
      have hdist_xj_z : ‖ξ j - z‖ ≤ ‖x - ξ j‖ + ‖x - z‖ := by
        simpa [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (ξ j - x) (x - z)
      have hdist_jl : ‖ξ j - ξ l‖ ≤ ‖ξ j - z‖ + ‖z - ξ l‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ξ j - z) (z - ξ l)
      linarith [hsep j l hlj.symm]
    · right
      push Not at hex
      refine Filter.eventuallyEq_of_mem (ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2))
        fun z hz ↦ ?_
      have hz0 : ∀ l, term l z = 0 := fun l ↦ hzero_of_ge l z (hex l z hz)
      change ∑' l : ℕ, term l z = 0; simp [hz0]
  -- Step 2: Deduce `C^∞` regularity and Schwartz decay bounds from the local representation.
  have hterm_sm : ∀ j : ℕ, ContDiff ℝ ∞ (term j) := fun j ↦
    (hbK_sm.comp (contDiff_id.sub contDiff_const)).const_smul (RCLike.ofReal (K := 𝕜) (c j))
  have hsmooth : ContDiff ℝ ∞ gFun := contDiff_iff_contDiffAt.mpr fun x ↦ by
    rcases hlocal x with ⟨j, _, hloc⟩ | hloc
    · exact (hterm_sm j).contDiffAt.congr_of_eventuallyEq hloc
    · exact contDiffAt_const.congr_of_eventuallyEq hloc
  have hdecay : ∀ a n : ℕ, ∃ C : ℝ, ∀ x : E, ‖x‖ ^ a * ‖iteratedFDeriv ℝ n gFun x‖ ≤ C := by
    intro a n
    obtain ⟨B, hB0, hB⟩ := hbK_supp.exists_bound_iteratedFDeriv hbK_sm n
    refine ⟨3 ^ a * B + ∑ i ∈ Finset.range a, (3 * (1 + ‖ξ i‖)) ^ a * c i * B, fun x ↦ ?_⟩
    rcases hlocal x with ⟨j, hdist_xj, hloc⟩ | hloc
    · have hnorm_x : ‖x‖ ≤ 3 * (1 + ‖ξ j‖) := by
        have htri : ‖x‖ ≤ ‖x - ξ j‖ + ‖ξ j‖ := by simpa using norm_add_le (x - ξ j) (ξ j)
        linarith [hge j]
      have hderiv : ‖iteratedFDeriv ℝ n gFun x‖ ≤ c j * B := by
        rw [(hloc.iteratedFDeriv ℝ n).eq_of_nhds]
        have hsm : ContDiffAt ℝ n (fun z ↦ bK (z - ξ j)) x :=
          (hbK_sm.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (mod_cast le_top)
        change ‖iteratedFDeriv ℝ n ((RCLike.ofReal (K := 𝕜) (c j)) • fun z ↦ bK (z - ξ j)) x‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply hsm, iteratedFDeriv_comp_sub, norm_smul,
          RCLike.norm_ofReal, abs_of_nonneg (by positivity : 0 ≤ c j)]
        exact mul_le_mul_of_nonneg_left (hB n le_rfl (x - ξ j)) (by positivity)
      have hmain : ‖x‖ ^ a * ‖iteratedFDeriv ℝ n gFun x‖ ≤ (3 * (1 + ‖ξ j‖)) ^ a * c j * B :=
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hnorm_x a) hderiv (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      refine hmain.trans ?_
      by_cases hja : a ≤ j
      · have hprod : (1 + ‖ξ j‖) ^ a * c j ≤ 1 := by
          dsimp only [c]; rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hja
        have hle1 : (3 * (1 + ‖ξ j‖)) ^ a * c j * B ≤ 3 ^ a * B := by
          calc (3 * (1 + ‖ξ j‖)) ^ a * c j * B
              = 3 ^ a * (((1 + ‖ξ j‖) ^ a * c j) * B) := by rw [mul_pow]; ring
            _ ≤ 3 ^ a * (1 * B) := by gcongr
            _ = 3 ^ a * B := by rw [one_mul]
        exact hle1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by positivity))
      · exact (Finset.single_le_sum (f := fun i ↦ (3 * (1 + ‖ξ i‖)) ^ a * c i * B)
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (lt_of_not_ge hja))).trans
          (le_add_of_nonneg_left (by positivity))
    · rw [(hloc.iteratedFDeriv ℝ n).eq_of_nhds]
      simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  -- Step 3: Evaluate `gFun` near each `ξ j` where only the `j`-th bump is nonzero.
  refine ⟨⟨gFun, hsmooth, hdecay⟩, fun j ↦ Filter.eventuallyEq_of_mem (ball_mem_nhds (ξ j) one_pos)
    fun z hz ↦ ?_⟩
  change ∑' l : ℕ, term l z = RCLike.ofReal (K := 𝕜) (c j)
  rw [tsum_eq_single j]
  · simp [term, bK, b.one_of_mem_closedBall (by simpa [b, dist_eq_norm] using (mem_ball.mp hz).le)]
  · intro l hlj
    refine hzero_of_ge l z ?_
    have hz1 : ‖z - ξ j‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
    have htri : ‖ξ j - ξ l‖ ≤ ‖z - ξ j‖ + ‖z - ξ l‖ := by
      simpa [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (ξ j - z) (z - ξ l)
    linarith [hsep j l hlj.symm]

/-- **Schwartz multiplier characterization (set-theoretic form).** A scalar function `m : E → 𝕜`
maps every Schwartz function into `𝓢(E, 𝕜)` by pointwise multiplication if and only if `m` has
temperate growth. -/
theorem exists_schwartz_mul_iff_hasTemperateGrowth {m : E → 𝕜} :
    (∀ g : 𝓢(E, 𝕜), ∃ h : 𝓢(E, 𝕜), ∀ ξ : E, h ξ = m ξ * g ξ) ↔ m.HasTemperateGrowth := by
  constructor
  · intro hm
    -- Step 1: Establish smoothness of `m` via local bump cutoffs, then assume temperate growth
    -- fails.
    have hsmooth : ContDiff ℝ ∞ m := contDiff_of_forall_exists_mul hm
    by_contra hnot_temp
    have hfail : ∃ k : ℕ, ∀ (N : ℕ) (C : ℝ),
        ∃ ξ : E, C * (1 + ‖ξ‖) ^ N < ‖iteratedFDeriv ℝ k m ξ‖ := by
      by_contra hall; push Not at hall; exact hnot_temp ⟨hsmooth, hall⟩
    obtain ⟨k, hk⟩ := hfail
    -- Step 2: Construct a `5`-separated sequence `(ξ j)` with superpolynomial `k`-th derivative.
    let step : ℝ → ℕ → E := fun R j ↦ (exists_large_norm_iteratedFDeriv hsmooth hk R j).choose
    have hstep_norm : ∀ R j, R ≤ ‖step R j‖ := fun R j ↦
      (exists_large_norm_iteratedFDeriv hsmooth hk R j).choose_spec.1
    have hstep_deriv : ∀ R j, (1 + ‖step R j‖) ^ (j + 1) ≤ ‖iteratedFDeriv ℝ k m (step R j)‖ :=
      fun R j ↦ (exists_large_norm_iteratedFDeriv hsmooth hk R j).choose_spec.2
    let ξ : ℕ → E := Nat.rec (step 2 0) (fun j prev ↦ step (‖prev‖ + 5) (j + 1))
    have hξ_step : ∀ j, ‖ξ j‖ + 5 ≤ ‖ξ (j + 1)‖ := fun j ↦ hstep_norm (‖ξ j‖ + 5) (j + 1)
    have hξ_add : ∀ j d : ℕ, ‖ξ j‖ + 5 * (d : ℝ) ≤ ‖ξ (j + d)‖ := fun j d ↦ by
      induction d with
      | zero => simp
      | succ d ih => rw [← add_assoc]; push_cast; linarith [hξ_step (j + d)]
    have hξ_ge : ∀ j, 2 ≤ ‖ξ j‖ := fun j ↦ by
      have h0 : 2 ≤ ‖ξ 0‖ := hstep_norm 2 0
      have h := hξ_add 0 j; simp only [zero_add] at h; linarith
    have hsep : ∀ j l, j ≠ l → 5 ≤ ‖ξ j - ξ l‖ := by
      intro j l hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hle := hξ_add j (d + 1); rw [← add_assoc] at hle; push_cast at hle
        rw [norm_sub_rev]; linarith [norm_sub_norm_le (ξ (j + d + 1)) (ξ j)]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have hle := hξ_add l (d + 1); rw [← add_assoc] at hle; push_cast at hle
        linarith [norm_sub_norm_le (ξ (l + d + 1)) (ξ l)]
    have hξ_deriv : ∀ j, (1 + ‖ξ j‖) ^ (j + 1) ≤ ‖iteratedFDeriv ℝ k m (ξ j)‖ := fun j ↦ by
      cases j with
      | zero => exact hstep_deriv 2 0
      | succ j => exact hstep_deriv (‖ξ j‖ + 5) (j + 1)
    -- Step 3: Multiply `m` by the sliding-hump Schwartz function `g` to contradict `C^k`
    -- boundedness.
    obtain ⟨g, hg⟩ := exists_sliding_hump_schwartz (𝕜 := 𝕜) ξ hξ_ge hsep
    obtain ⟨h, hh⟩ := hm g
    let j₀ : ℕ := ⌈SchwartzMap.seminorm ℝ 0 k h⌉₊
    let c₀ : 𝕜 := RCLike.ofReal (((1 + ‖ξ j₀‖) ^ j₀)⁻¹)
    have hloc : (h : E → 𝕜) =ᶠ[𝓝 (ξ j₀)] c₀ • m := by
      filter_upwards [hg j₀] with z hz
      change h z = c₀ • m z; rw [hh z, hz, smul_eq_mul, mul_comm]
    have hderiv_eq : iteratedFDeriv ℝ k (h : E → 𝕜) (ξ j₀) = c₀ • iteratedFDeriv ℝ k m (ξ j₀) := by
      rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds,
        iteratedFDeriv_const_smul_apply (hsmooth.contDiffAt.of_le (mod_cast le_top))]
    have hlower : 1 + ‖ξ j₀‖ ≤ ‖iteratedFDeriv ℝ k (h : E → 𝕜) (ξ j₀)‖ := by
      rw [hderiv_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      have hpos : 0 < (1 + ‖ξ j₀‖) ^ j₀ := by positivity
      calc 1 + ‖ξ j₀‖ = ((1 + ‖ξ j₀‖) ^ j₀)⁻¹ * (1 + ‖ξ j₀‖) ^ (j₀ + 1) := by
            rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ ((1 + ‖ξ j₀‖) ^ j₀)⁻¹ * ‖iteratedFDeriv ℝ k m (ξ j₀)‖ :=
            mul_le_mul_of_nonneg_left (hξ_deriv j₀) (by positivity)
    have hupper : ‖iteratedFDeriv ℝ k (h : E → 𝕜) (ξ j₀)‖ ≤ SchwartzMap.seminorm ℝ 0 k h := by
      simpa using SchwartzMap.le_seminorm ℝ 0 k h (ξ j₀)
    have h5j : 5 * (j₀ : ℝ) ≤ ‖ξ j₀‖ := by
      have h := hξ_add 0 j₀; simp only [zero_add] at h; linarith [norm_nonneg (ξ 0)]
    linarith [Nat.le_ceil (SchwartzMap.seminorm ℝ 0 k h)]
  · intro hm g
    exact ⟨SchwartzMap.smulLeftCLM 𝕜 m g, fun ξ ↦ by simp [SchwartzMap.smulLeftCLM_apply_apply hm]⟩

/-- **Schwartz multiplier characterization (continuous linear operator form).** There exists a
continuous linear map `M : 𝓢(E, 𝕜) →L[𝕜] 𝓢(E, 𝕜)` acting by pointwise multiplication by `m` if and
only if `m` has temperate growth. -/
theorem exists_clm_mul_iff_hasTemperateGrowth {m : E → 𝕜} :
    (∃ M : 𝓢(E, 𝕜) →L[𝕜] 𝓢(E, 𝕜), ∀ (g : 𝓢(E, 𝕜)) (ξ : E), M g ξ = m ξ * g ξ) ↔
      m.HasTemperateGrowth :=
  ⟨fun ⟨M, hM⟩ ↦ exists_schwartz_mul_iff_hasTemperateGrowth.mp fun g ↦ ⟨M g, hM g⟩,
    fun hm ↦ ⟨SchwartzMap.smulLeftCLM 𝕜 m, fun g ξ ↦ by
      simp [SchwartzMap.smulLeftCLM_apply_apply hm]⟩⟩

/-- Any continuous linear operator on `𝓢(E, 𝕜)` acting as pointwise multiplication by `m` forces
`m` to have temperate growth and coincides with `SchwartzMap.smulLeftCLM 𝕜 m`. -/
theorem eq_smulLeftCLM_of_apply_eq_mul {m : E → 𝕜} {M : 𝓢(E, 𝕜) →L[𝕜] 𝓢(E, 𝕜)}
    (hM : ∀ (g : 𝓢(E, 𝕜)) (ξ : E), M g ξ = m ξ * g ξ) :
    m.HasTemperateGrowth ∧ M = SchwartzMap.smulLeftCLM 𝕜 m := by
  have hm : m.HasTemperateGrowth := exists_clm_mul_iff_hasTemperateGrowth.mp ⟨M, hM⟩
  exact ⟨hm, ContinuousLinearMap.ext fun g ↦ SchwartzMap.ext fun ξ ↦ by
    rw [hM g ξ, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]⟩

end MultiplierChar

section FourierMultiplierChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Schwartz Fourier multiplier characterization.** There exists a continuous linear operator
`T : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)` satisfying `𝓕 (T f) ξ = m ξ * 𝓕 f ξ` for all `f ∈ 𝓢(E, ℂ)` and `ξ ∈ E`
if and only if `m` has temperate growth. -/
theorem exists_clm_fourierMultiplier_iff_hasTemperateGrowth {m : E → ℂ} :
    (∃ T : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ), ∀ (f : 𝓢(E, ℂ)) (ξ : E), 𝓕 (T f) ξ = m ξ * 𝓕 f ξ) ↔
      m.HasTemperateGrowth := by
  constructor
  · rintro ⟨T, hT⟩
    refine exists_clm_mul_iff_hasTemperateGrowth.mp
      ⟨FourierTransform.fourierCLM ℂ 𝓢(E, ℂ) ∘L T ∘L FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ),
        fun g ξ ↦ ?_⟩
    change 𝓕 (T (𝓕⁻ g)) ξ = m ξ * g ξ
    rw [hT (𝓕⁻ g) ξ, FourierTransform.fourier_fourierInv_eq]
  · intro hm
    refine ⟨SchwartzMap.fourierMultiplierCLM ℂ m, fun f ξ ↦ ?_⟩
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]

end FourierMultiplierChar

end SchwartzMap

/-! ### Multiplier and Fourier multiplier characterizations on tempered distributions -/

namespace TemperedDistribution

section MulChar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any continuous linear map `S : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)` acting as multiplication by a
continuous function `m` on compactly supported Schwartz functions forces `m.HasTemperateGrowth`
and coincides with `TemperedDistribution.smulLeftCLM ℂ m` on all of `𝓢'(E, ℂ)`. -/
theorem eq_smulLeftCLM_of_apply_toTemperedDistributionCLM {μ : Measure E}
    [μ.HasTemperateGrowth] [μ.IsOpenPosMeasure] {m : E → ℂ} (hm : Continuous m)
    {S : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)}
    (hS : ∀ f : 𝓢(E, ℂ), HasCompactSupport (f : E → ℂ) → ∀ g : 𝓢(E, ℂ),
      S (SchwartzMap.toTemperedDistributionCLM E ℂ μ f) g = ∫ x, g x * (m x * f x) ∂μ) :
    m.HasTemperateGrowth ∧ S = TemperedDistribution.smulLeftCLM ℂ m := by
  have : IsFiniteMeasureOnCompacts μ := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  have hpre : ∀ g : 𝓢(E, ℂ), ∃ h : 𝓢(E, ℂ),
      (∀ u : 𝓢'(E, ℂ), S u g = u h) ∧ (∀ x : E, h x = m x * g x) := by
    intro g
    obtain ⟨h, hh, _⟩ := existsUnique_eq_evalCLM
      ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ g).comp S)
    have hae : (h : E → ℂ) =ᵐ[μ] fun x ↦ m x * g x := by
      refine ae_eq_of_integral_contDiff_smul_eq h.continuous.locallyIntegrable
        (hm.mul g.continuous).locallyIntegrable fun ψ hψ_sm hψ_supp ↦ ?_
      let f_supp : HasCompactSupport (fun x ↦ (ψ x : ℂ)) := hψ_supp.comp_left Complex.ofReal_zero
      let f : 𝓢(E, ℂ) := f_supp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ_sm)
      have hf_apply (x : E) : f x = (ψ x : ℂ) := rfl
      have hf_eq := hh (SchwartzMap.toTemperedDistributionCLM E ℂ μ f)
      change S (SchwartzMap.toTemperedDistributionCLM E ℂ μ f) g =
        (SchwartzMap.toTemperedDistributionCLM E ℂ μ f) h at hf_eq
      rw [hS f f_supp g, SchwartzMap.toTemperedDistributionCLM_apply_apply μ] at hf_eq
      calc (∫ x, ψ x • h x ∂μ) = ∫ x, h x • f x ∂μ :=
            integral_congr_ae <| .of_forall fun x ↦ by
              simp only [hf_apply, Complex.real_smul, smul_eq_mul]; ring
        _ = ∫ x, g x * (m x * f x) ∂μ := hf_eq.symm
        _ = ∫ x, ψ x • (m x * g x) ∂μ :=
            integral_congr_ae <| .of_forall fun x ↦ by
              simp only [hf_apply, Complex.real_smul]; ring
    exact ⟨h, fun u ↦ hh u, congr_fun ((h.continuous.ae_eq_iff_eq μ (hm.mul g.continuous)).mp hae)⟩
  have htemp : m.HasTemperateGrowth :=
    SchwartzMap.exists_schwartz_mul_iff_hasTemperateGrowth.mp fun g ↦
      let ⟨h, _, hpt⟩ := hpre g; ⟨h, hpt⟩
  refine ⟨htemp, ?_⟩
  ext u g
  obtain ⟨h, hu, hpt⟩ := hpre g
  have h_eq : h = SchwartzMap.smulLeftCLM ℂ m g :=
    SchwartzMap.ext fun x ↦ by rw [hpt x, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul]
  rw [hu u, h_eq, TemperedDistribution.smulLeftCLM_apply_apply]

/-- **Tempered distribution multiplier characterization.** For continuous `m : E → ℂ`, there exists
a continuous linear operator `S : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)` agreeing with multiplication by `m` on
Schwartz functions if and only if `m` has temperate growth. -/
theorem exists_clm_mul_iff_hasTemperateGrowth {μ : Measure E}
    [μ.HasTemperateGrowth] [μ.IsOpenPosMeasure] {m : E → ℂ} (hm : Continuous m) :
    (∃ S : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ), ∀ f g : 𝓢(E, ℂ),
      S (SchwartzMap.toTemperedDistributionCLM E ℂ μ f) g = ∫ x, g x * (m x * f x) ∂μ) ↔
      m.HasTemperateGrowth := by
  refine ⟨fun ⟨S, hS⟩ ↦ (eq_smulLeftCLM_of_apply_toTemperedDistributionCLM hm fun f _ g ↦ hS f g).1,
    fun htemp ↦ ⟨TemperedDistribution.smulLeftCLM ℂ m, fun f g ↦ ?_⟩⟩
  rw [TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply μ]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, smul_eq_mul]; ring)

end MulChar

section FourierMultiplierChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any continuous linear map `T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)` acting as Fourier multiplication by a
continuous symbol `m` on band-limited Schwartz functions forces `m.HasTemperateGrowth` and
coincides with `TemperedDistribution.fourierMultiplierCLM ℂ m` on all of `𝓢'(E, ℂ)`. -/
theorem fourierMultiplierCLM_eq_of_eq_on_schwartz {m : E → ℂ} (hm : Continuous m)
    {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)}
    (hT : ∀ f : 𝓢(E, ℂ), HasCompactSupport ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) → ∀ g : 𝓢(E, ℂ),
      (𝓕 (T (f : 𝓢'(E, ℂ)))) g = ∫ ξ, g ξ * (m ξ * 𝓕 f ξ)) :
    m.HasTemperateGrowth ∧ T = TemperedDistribution.fourierMultiplierCLM ℂ m := by
  let S : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
    FourierTransform.fourierCLM ℂ 𝓢'(E, ℂ) ∘L T ∘L FourierTransform.fourierInvCLM ℂ 𝓢'(E, ℂ)
  have hS : ∀ ψ : 𝓢(E, ℂ), HasCompactSupport (ψ : E → ℂ) → ∀ g : 𝓢(E, ℂ),
      S (SchwartzMap.toTemperedDistributionCLM E ℂ volume ψ) g = ∫ ξ, g ξ * (m ξ * ψ ξ) := by
    intro ψ hψ g
    have hband : HasCompactSupport ((𝓕 (𝓕⁻ ψ) : 𝓢(E, ℂ)) : E → ℂ) := by
      rwa [FourierTransform.fourier_fourierInv_eq]
    change (𝓕 (T (𝓕⁻ (SchwartzMap.toTemperedDistributionCLM E ℂ volume ψ)))) g = _
    rw [TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq ψ, hT (𝓕⁻ ψ) hband g,
      FourierTransform.fourier_fourierInv_eq]
  obtain ⟨htemp, hSeq⟩ := eq_smulLeftCLM_of_apply_toTemperedDistributionCLM (μ := volume) hm hS
  refine ⟨htemp, ContinuousLinearMap.ext fun u ↦ ?_⟩
  have hTu : 𝓕 (T u) = TemperedDistribution.smulLeftCLM ℂ m (𝓕 u) := by
    have hSu : S (𝓕 u) = TemperedDistribution.smulLeftCLM ℂ m (𝓕 u) := by rw [hSeq]
    simpa [S, FourierTransform.fourierInv_fourier_eq] using hSu
  rw [TemperedDistribution.fourierMultiplierCLM_apply, ← hTu,
    FourierTransform.fourierInv_fourier_eq]

/-- **Tempered distribution Fourier multiplier characterization.** For a continuous symbol
`m : E → ℂ`, there exists a continuous linear operator `T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)` satisfying
`(𝓕 (T f)) g = ∫ ξ, g ξ * (m ξ * 𝓕 f ξ)` for all `f, g : 𝓢(E, ℂ)` if and only if `m` has
temperate growth. -/
theorem exists_clm_fourierMultiplier_iff_hasTemperateGrowth {m : E → ℂ} (hm : Continuous m) :
    (∃ T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ), ∀ f g : 𝓢(E, ℂ),
      (𝓕 (T (f : 𝓢'(E, ℂ)))) g = ∫ ξ, g ξ * (m ξ * 𝓕 f ξ)) ↔
      m.HasTemperateGrowth := by
  refine ⟨fun ⟨T, hT⟩ ↦ (fourierMultiplierCLM_eq_of_eq_on_schwartz hm fun f _ g ↦ hT f g).1,
    fun htemp ↦ ⟨TemperedDistribution.fourierMultiplierCLM ℂ m, fun f g ↦ ?_⟩⟩
  rw [TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.fourier_toTemperedDistributionCLM_eq, SchwartzMap.coe_apply]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, smul_eq_mul]; ring)

end FourierMultiplierChar

end TemperedDistribution

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The complex exponential `t ↦ exp (i * t)` on `ℝ` has temperate growth. -/
theorem Function.hasTemperateGrowth_exp_I_mul :
    Function.HasTemperateGrowth (fun t : ℝ ↦ Complex.exp (Complex.I * t)) := by
  simpa [mul_comm] using Complex.hasTemperateGrowth_exp_mul_I

/-- Any planar oscillatory character `ξ ↦ exp (i * ⟨y, ξ⟩)` on a real inner product space has
temperate growth. -/
theorem Function.hasTemperateGrowth_exp_I_mul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : E) :
    Function.HasTemperateGrowth (fun ξ : E ↦ Complex.exp (Complex.I * (inner ℝ y ξ : ℂ))) :=
  Function.hasTemperateGrowth_exp_I_mul.comp (innerSL ℝ y).hasTemperateGrowth

/-- The real exponential `x ↦ exp x` is not bounded by any polynomial `C * (1 + |x|) ^ k`. -/
private lemma not_exists_poly_bound_real_exp :
    ¬ ∃ (k : ℕ) (C : ℝ), ∀ x : ℝ, Real.exp x ≤ C * (1 + |x|) ^ k := by
  rintro ⟨k, C, hC⟩
  let M : ℝ := max C 0 * 2 ^ k * (Nat.factorial (k + 1) : ℝ)
  let x : ℝ := max 1 (M + 1)
  have hx1 : (1 : ℝ) ≤ x := le_max_left _ _
  have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx1
  have hterm : x ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans
      (Real.sum_le_exp_of_nonneg hx0 (k + 2))
  have h1x : 1 + |x| ≤ 2 * x := by rw [abs_of_nonneg hx0]; linarith
  have hpoly : Real.exp x ≤ max C 0 * (2 * x) ^ k :=
    (hC x).trans <| (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (by gcongr)
  have hcomb : x ^ (k + 1) ≤ M * x ^ k := by
    have hpow_le := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial (k + 1))).mp
      (hterm.trans hpoly)
    calc x ^ (k + 1) ≤ max C 0 * (2 * x) ^ k * (Nat.factorial (k + 1) : ℝ) := hpow_le
      _ = M * x ^ k := by dsimp only [M]; rw [mul_pow]; ring
  have hle : x ≤ M := le_of_mul_le_mul_right (by rwa [pow_succ'] at hcomb) (by positivity)
  linarith [le_max_right (1 : ℝ) (M + 1)]

/-- The exponential function `x ↦ (Real.exp x : ℂ)` on `ℝ` does not have temperate growth. -/
theorem Function.not_hasTemperateGrowth_exp_ofReal :
    ¬ Function.HasTemperateGrowth (fun x : ℝ ↦ (Real.exp x : ℂ)) := by
  intro h
  obtain ⟨k, C, hC⟩ := h.2 0
  refine not_exists_poly_bound_real_exp ⟨k, C, fun x ↦ ?_⟩
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using hC x

/-- Sharpness counterexample: the smooth, bounded, constant-modulus function
`x ↦ exp (i * exp x)` on `ℝ` does not have temperate growth. -/
theorem Function.not_hasTemperateGrowth_exp_I_mul_exp :
    ¬ Function.HasTemperateGrowth (fun x : ℝ ↦ Complex.exp (Complex.I * (Real.exp x : ℂ))) := by
  intro h
  obtain ⟨k, C, hC⟩ := h.2 1
  refine not_exists_poly_bound_real_exp ⟨k, C, fun x ↦ ?_⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (Real.exp t : ℂ)))
      (Complex.exp (Complex.I * (Real.exp x : ℂ)) * (Complex.I * (Real.exp x : ℂ))) x :=
    (((Real.hasDerivAt_exp x).ofReal_comp).const_mul Complex.I).cexp
  have hnorm : ‖iteratedFDeriv ℝ 1
      (fun t : ℝ ↦ Complex.exp (Complex.I * (Real.exp t : ℂ))) x‖ = Real.exp x := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, hderiv.deriv,
      norm_mul, norm_mul, Complex.norm_exp, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos x).le]
    simp
  have hx := hC x
  rwa [hnorm, Real.norm_eq_abs] at hx

/-- The smooth bounded symbol `x ↦ exp (i * exp x)` does not define a continuous multiplication
operator on `𝓢(ℝ, ℂ)`. -/
theorem SchwartzMap.not_exists_clm_mul_exp_I_mul_exp :
    ¬ ∃ M : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ),
      ∀ (g : 𝓢(ℝ, ℂ)) (x : ℝ), M g x = Complex.exp (Complex.I * (Real.exp x : ℂ)) * g x := by
  rw [SchwartzMap.exists_clm_mul_iff_hasTemperateGrowth]
  exact Function.not_hasTemperateGrowth_exp_I_mul_exp

/-- The smooth bounded symbol `x ↦ exp (i * exp x)` does not define a continuous Fourier
multiplier on `𝓢'(ℝ, ℂ)`. -/
theorem TemperedDistribution.not_exists_clm_fourierMultiplier_exp_I_mul_exp :
    ¬ ∃ T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ), ∀ f g : 𝓢(ℝ, ℂ),
      (𝓕 (T (f : 𝓢'(ℝ, ℂ)))) g =
        ∫ ξ : ℝ, g ξ * (Complex.exp (Complex.I * (Real.exp ξ : ℂ)) * 𝓕 f ξ) := by
  have hcont : Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * (Real.exp ξ : ℂ))) := by fun_prop
  rw [TemperedDistribution.exists_clm_fourierMultiplier_iff_hasTemperateGrowth hcont]
  exact Function.not_hasTemperateGrowth_exp_I_mul_exp

end Witnesses

end PaperLib

end
