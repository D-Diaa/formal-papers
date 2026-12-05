/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization
public import PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector

import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Homogeneous Dyadic Leray Projection on Realized Besov Spaces

In `d` dimensions (`Euc d := EuclideanSpace ℝ (Fin d)`, `CVec d := EuclideanSpace ℂ (Fin d)`),
this module develops the homogeneous dyadic Leray projection `\mathbb{P}_h` on tempered
distributions and homogeneous Besov spaces `\dot{B}^s_{p,q}(\mathbb{R}^d)`:
distributional divergence `distDiv`, dyadic Leray pieces `homLerayProjPiece`, partial sums
`homLerayProjPartialSum`, weak-* convergence to `homLerayProj` for `s < d / p` (or
`s = d / p ∧ q = 1`), realization in `\mathcal{S}'_h`, block compatibility, `\dot{B}^s_{p,q}`
boundedness, divergence-freeness, idempotence, `L²`/`Lᵖ` compatibility, and non-vacuity.

## Main declarations

* `TauCeti.PDE.distDiv`, `TauCeti.PDE.distDiv_apply`, `TauCeti.PDE.homLerayProjPiece`,
  `TauCeti.PDE.homLerayProjPiece_apply`, `TauCeti.PDE.homLerayProjPartialSum`,
  `TauCeti.PDE.homLerayProj`, `TauCeti.PDE.homLerayProjPartialSum_def`,
  `TauCeti.PDE.tendsto_homLerayProj_partialSum`, `TauCeti.PDE.isHomRealized_homLerayProj`,
  `TauCeti.PDE.homLittlewoodPaleyBlock_homLerayProj`,
  `TauCeti.PDE.exists_homBesovSeminorm_homLerayProj_le`, `TauCeti.PDE.memHomBesov_homLerayProj`,
  `TauCeti.PDE.homLerayProj_div_eq_zero`, `TauCeti.PDE.homLerayProj_idem`,
  `TauCeti.PDE.homLerayProj_eq_self_of_div_eq_zero`, `TauCeti.PDE.lerayProjL2_eq_homLerayProj`,
  `TauCeti.PDE.lerayProjLp_eq_homLerayProj`, `TauCeti.PDE.lerayProjLp_compL_lerayProjLp`,
  `TauCeti.PDE.lerayProjLp_idem`, `TauCeti.PDE.exists_homLerayProj_pos`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set Topology
open TemperedDistribution hiding fourier_apply
open scoped ComplexInnerProductSpace Convolution ENNReal Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap

private abbrev toE (d : ℕ) (k : Fin d) : ℂ →L[ℂ] CVec d :=
  toSpanSingleton ℂ (EuclideanSpace.single k (1 : ℂ))

private abbrev projE (d : ℕ) (k : Fin d) : CVec d →L[ℂ] ℂ := EuclideanSpace.proj k

private abbrev post {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L : F →L[ℂ] G) :
    𝓢'(Euc d, F) →L[ℂ] 𝓢'(Euc d, G) :=
  PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ) L

private abbrev fmult {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : Euc d → ℂ) : 𝓢'(Euc d, F) →L[ℂ] 𝓢'(Euc d, F) :=
  fourierMultiplierCLM F g

private lemma norm_toE_le_one {d : ℕ} (j : Fin d) : ‖toE d j‖ ≤ 1 := by
  rw [norm_toSpanSingleton, PiLp.norm_single, norm_one]

private lemma norm_projE_le_one {d : ℕ} (k : Fin d) : ‖projE d k‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦ by simpa using PiLp.norm_apply_le v k

private lemma memHomBesov_zero_top_of_lp {d : ℕ} (hd : 0 < d) (φ : ContDiffBump (0 : Euc d))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Lp (CVec d) p (volume : Measure (Euc d))) :
    (u : 𝓢'(Euc d, CVec d)).MemHomBesov φ 0 p ∞ := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact ((exists_memHomBesov_zero_top_of_lp (E := Euc d) (F := CVec d) φ).choose_spec.2 u).1

/-- Distributional divergence `div u = ∑ j, ∂_{e_j} u_j` on `𝓢'(Euc d, CVec d)`. -/
def distDiv (d : ℕ) : 𝓢'(Euc d, CVec d) →L[ℂ] 𝓢'(Euc d, ℂ) :=
  ∑ j : Fin d,
    LineDeriv.lineDerivOpCLM ℂ 𝓢'(Euc d, ℂ) (EuclideanSpace.single j (1 : ℝ)) ∘L
      PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ)
        (EuclideanSpace.proj j : CVec d →L[ℂ] ℂ)

theorem distDiv_apply (d : ℕ) (u : 𝓢'(Euc d, CVec d)) :
    distDiv d u = ∑ j : Fin d,
      ∂_{EuclideanSpace.single j (1 : ℝ)}
        (PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ)
          (EuclideanSpace.proj j : CVec d →L[ℂ] ℂ) u) := by
  simp [distDiv]; rfl

private def lerayBlockSymbol (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ)
    (k l : Fin d) : 𝓢(Euc d, ℂ) :=
  φ.littlewoodPaleyPiece (contDiffOn_lerayMatrixSymbol d k l) j

private lemma lerayBlockSymbol_apply (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ)
    (k l : Fin d) (ξ : Euc d) :
    lerayBlockSymbol d φ j k l ξ =
      (φ.littlewoodPaley j ξ : ℂ) * lerayMatrixSymbol d k l ξ := by
  rw [lerayBlockSymbol, ContDiffBump.littlewoodPaleyPiece_apply]; rfl

private lemma integral_norm_fourierInv_lerayBlockSymbol (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j : ℤ) (k l : Fin d) :
    ∫ x, ‖𝓕⁻ (lerayBlockSymbol d φ j k l : Euc d → ℂ) x‖ =
      ∫ x, ‖𝓕⁻ (lerayBlockSymbol d φ 0 k l : Euc d → ℂ) x‖ := by
  have hfun : (lerayBlockSymbol d φ j k l : Euc d → ℂ) =
      fun ξ ↦ lerayBlockSymbol d φ 0 k l (((2 : ℝ) ^ j)⁻¹ • ξ) := funext fun ξ ↦ by
    rw [lerayBlockSymbol_apply, lerayBlockSymbol_apply, φ.littlewoodPaley_apply_eq_zero_apply j ξ,
      lerayMatrixSymbol_smul d k l (inv_pos.2 (zpow_pos two_pos j))]
  rw [hfun]
  exact TauCeti.integral_norm_fourierInv_comp_smul _ (inv_ne_zero (zpow_ne_zero j two_ne_zero))

private lemma post_fmult {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L : F →L[ℂ] G) (g : Euc d → ℂ)
    (u : 𝓢'(Euc d, F)) : post L (fmult g u) = fmult g (post L u) := by
  ext ψ
  by_cases hg : g.HasTemperateGrowth
  · simp only [PointwiseConvergenceCLM.postcomp_apply]
    change L (u (𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ ψ)))) =
      L (u (𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ ψ)))); rfl
  · simp only [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hg,
      zero_apply, PointwiseConvergenceCLM.postcomp_apply, map_zero]; rfl

private lemma proj_post_toE {d : ℕ} (k l : Fin d) (u : 𝓢'(Euc d, ℂ)) :
    post (projE d k) (post (toE d l) u) = if k = l then u else 0 := by
  ext ψ; simp only [PointwiseConvergenceCLM.postcomp_apply]
  change projE d k (toE d l (u ψ)) = _
  simp only [PiLp.proj_apply, toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases h : k = l <;> simp [h]

private lemma toTemperedDistribution_compLpL_eq {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : F →L[ℂ] G) (u : Lp F p μ) :
    ((L.compLpL p μ u : Lp G p μ) : 𝓢'(E, G)) =
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L (u : 𝓢'(E, F)) :=
  ContinuousLinearMap.ext fun ψ ↦ Lp.toTemperedDistribution_compLp_apply L u ψ

/-- Dyadic Leray projection piece `P_j u` on `𝓢'(Euc d, CVec d)`. -/
def homLerayProjPiece (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ) :
    𝓢'(Euc d, CVec d) →L[ℂ] 𝓢'(Euc d, CVec d) :=
  ∑ k : Fin d, ∑ l : Fin d,
    PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ)
        (toSpanSingleton ℂ (EuclideanSpace.single k (1 : ℂ))) ∘L
      fourierMultiplierCLM ℂ (lerayBlockSymbol d φ j k l) ∘L
      PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ) (EuclideanSpace.proj l)

/-- Symmetric dyadic partial sum `∑_{j ∈ [-N, N]} homLerayProjPiece d φ j`. -/
def homLerayProjPartialSum (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (N : ℕ) :
    𝓢'(Euc d, CVec d) →L[ℂ] 𝓢'(Euc d, CVec d) :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homLerayProjPiece d φ j

/-- **Homogeneous dyadic Leray projection** on tempered distributions, defined as the weak-*
limit of `homLerayProjPartialSum d φ N u` as `N → ∞` when it exists, and `0` otherwise. -/
def homLerayProj (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (u : 𝓢'(Euc d, CVec d)) :
    𝓢'(Euc d, CVec d) :=
  @dite (𝓢'(Euc d, CVec d))
    (∃ L : 𝓢'(Euc d, CVec d),
      Tendsto (fun N : ℕ ↦ homLerayProjPartialSum d φ N u) atTop (𝓝 L))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Expansion of `homLerayProjPiece` as coordinate Fourier multipliers. -/
theorem homLerayProjPiece_apply (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ)
    (u : 𝓢'(Euc d, CVec d)) :
    homLerayProjPiece d φ j u = ∑ k : Fin d, ∑ l : Fin d,
      PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ)
        (toSpanSingleton ℂ (EuclideanSpace.single k (1 : ℂ)))
        (fourierMultiplierCLM ℂ
          (φ.littlewoodPaleyPiece (contDiffOn_lerayMatrixSymbol d k l) j : Euc d → ℂ)
          (PointwiseConvergenceCLM.postcomp 𝓢(Euc d, ℂ) (EuclideanSpace.proj l) u)) := by
  rw [homLerayProjPiece]; simp only [sum_apply, comp_apply]; rfl

theorem homLerayProjPartialSum_def (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (N : ℕ) :
    homLerayProjPartialSum d φ N = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homLerayProjPiece d φ j := by
  rw [homLerayProjPartialSum]

private lemma post_proj_sum_toE {d : ℕ} (k : Fin d) (g : Fin d → 𝓢'(Euc d, ℂ)) :
    post (projE d k) (∑ r : Fin d, post (toE d r) (g r)) = g k := by
  rw [map_sum]; simp_rw [proj_post_toE]; simp

private lemma distDiv_homLerayProjPiece_eq_zero (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j : ℤ) (u : 𝓢'(Euc d, CVec d)) : distDiv d (homLerayProjPiece d φ j u) = 0 := by
  rw [distDiv, homLerayProjPiece]; simp only [sum_apply, comp_apply]
  have hinner (k : Fin d) :
      post (projE d k) (∑ x : Fin d, ∑ y : Fin d,
          post (toE d x) (fmult (lerayBlockSymbol d φ j x y) (post (projE d y) u))) =
        ∑ y : Fin d, fmult (lerayBlockSymbol d φ j k y) (post (projE d y) u) := by
    simp_rw [← map_sum]; exact post_proj_sum_toE k _
  simp_rw [hinner, map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ ↦ ?_; set uy := post (projE d y) u
  have hline (k : Fin d) :
      LineDeriv.lineDerivOpCLM ℂ 𝓢'(Euc d, ℂ) (EuclideanSpace.single k (1 : ℝ))
          (fmult (lerayBlockSymbol d φ j k y) uy) =
        fmult (fun ξ ↦ (2 * Real.pi * Complex.I) *
          (inner ℝ ξ (EuclideanSpace.single k (1 : ℝ)) : ℂ) *
          lerayBlockSymbol d φ j k y ξ) uy := by
    rw [LineDeriv.lineDerivOpCLM_apply, lineDeriv_eq_fourierMultiplierCLM,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (lerayBlockSymbol d φ j k y).hasTemperateGrowth (by fun_prop),
      ← smul_apply, ← fourierMultiplierCLM_smul (by fun_prop)]
    congr 2; funext ξ; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  simp_rw [hline]
  rw [← sum_apply, ← fourierMultiplierCLM_sum ℂ fun k _ ↦ by
    have := (lerayBlockSymbol d φ j k y).hasTemperateGrowth; fun_prop]
  have hzero : (fun ξ : Euc d ↦ ∑ k : Fin d, (2 * Real.pi * Complex.I) *
      (inner ℝ ξ (EuclideanSpace.single k (1 : ℝ)) : ℂ) * lerayBlockSymbol d φ j k y ξ) =
      fun _ ↦ 0 := funext fun ξ ↦ by
    calc ∑ k : Fin d, (2 * Real.pi * Complex.I) *
          (inner ℝ ξ (EuclideanSpace.single k (1 : ℝ)) : ℂ) * lerayBlockSymbol d φ j k y ξ
        = (2 * Real.pi * Complex.I) * (φ.littlewoodPaley j ξ : ℂ) *
            ∑ k : Fin d, (ξ k : ℂ) * lerayMatrixSymbol d k y ξ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [lerayBlockSymbol_apply, EuclideanSpace.inner_single_right]; simp; ring
      _ = 0 := by rw [sum_mul_lerayMatrixSymbol, mul_zero]
  rw [hzero, fourierMultiplierCLM_const, zero_smul, zero_apply]

private lemma exists_homLerayProjPiece_eq_and_norm_le (d : ℕ) (φ : ContDiffBump (0 : Euc d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ)
      (f : Lp (CVec d) p (volume : Measure (Euc d))),
      ∃ g : Lp (CVec d) p (volume : Measure (Euc d)),
        homLerayProjPiece d φ j (f : 𝓢'(Euc d, CVec d)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  set C₀ : ℝ := ∑ k : Fin d, ∑ l : Fin d,
    ∫ x, ‖𝓕⁻ (lerayBlockSymbol d φ 0 k l : Euc d → ℂ) x‖
  refine ⟨C₀, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ norm_nonneg _, fun {p} _ j f ↦ ?_⟩
  have hcomp (k l : Fin d) :
      ∃ g : Lp ℂ p (volume : Measure (Euc d)),
        fmult (lerayBlockSymbol d φ j k l)
          (((projE d l).compLpL p volume f : Lp ℂ p volume) : 𝓢'(Euc d, ℂ)) = g ∧
          ‖g‖ ≤
            (∫ x, ‖𝓕⁻ (lerayBlockSymbol d φ 0 k l : Euc d → ℂ) x‖) * ‖f‖ := by
    obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le
      (lerayBlockSymbol d φ j k l) ((projE d l).compLpL p volume f)
    rw [integral_norm_fourierInv_lerayBlockSymbol] at hgn
    have hproj : ‖(projE d l).compLpL p volume f‖ ≤ ‖f‖ := (le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((norm_compLpL_le _).trans (norm_projE_le_one l)))
    exact ⟨g, hg, hgn.trans (mul_le_mul_of_nonneg_left hproj
      (integral_nonneg fun _ ↦ norm_nonneg _))⟩
  choose g hg hgn using hcomp
  refine ⟨∑ k : Fin d, ∑ l : Fin d, (toE d k).compLpL p volume (g k l), ?_, ?_⟩
  · rw [homLerayProjPiece, sum_apply, Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [sum_apply, Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [comp_apply]
    rw [← toTemperedDistribution_compLpL_eq, hg k l, ← toTemperedDistribution_compLpL_eq]
  · refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ((le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_compLpL_le _).trans (norm_toE_le_one k)))).trans (hgn k l)

private lemma homLittlewoodPaleyBlock_homLerayProjPiece_eq_zero (d : ℕ)
    (φ φ' : ContDiffBump (0 : Euc d)) :
    ∃ L : ℕ, ∀ j m : ℤ, L ≤ |m - j| →
      homLittlewoodPaleyBlock (CVec d) φ' m ∘L homLerayProjPiece d φ j = 0 := by
  obtain ⟨L₁, hL₁⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ'
  obtain ⟨L₂, hL₂⟩ := φ'.exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨max L₁ L₂, fun j m hjm ↦ ?_⟩
  ext1 u; rw [comp_apply, homLittlewoodPaleyBlock_apply, homLerayProjPiece]
  simp only [sum_apply, comp_apply, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← post_fmult, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (lerayBlockSymbol d φ j k l).hasTemperateGrowth
    (φ'.hasTemperateGrowth_ofReal_littlewoodPaley m)]
  have hzero : ((lerayBlockSymbol d φ j k l : Euc d → ℂ) *
      fun ξ ↦ (φ'.littlewoodPaley m ξ : ℂ)) = 0 := by
    funext ξ; simp only [Pi.mul_apply, lerayBlockSymbol_apply, Pi.zero_apply]
    have h1 : (L₁ : ℤ) ≤ max L₁ L₂ := by exact_mod_cast le_max_left L₁ L₂
    have h2 : (L₂ : ℤ) ≤ max L₁ L₂ := by exact_mod_cast le_max_right L₁ L₂
    rcases le_or_gt j m with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hjm
      rw [mul_right_comm, ← Complex.ofReal_mul, hL₁ j m (by omega) ξ, Complex.ofReal_zero,
        zero_mul]
    · rw [abs_of_neg (sub_neg.2 hlt), neg_sub] at hjm
      rw [mul_right_comm, ← Complex.ofReal_mul, mul_comm (φ.littlewoodPaley j ξ),
        hL₂ m j (by omega) ξ, Complex.ofReal_zero, zero_mul]
  rw [hzero, show (0 : Euc d → ℂ) = fun _ ↦ (0 : ℂ) from rfl,
    fourierMultiplierCLM_const, zero_smul, zero_apply, map_zero]

private lemma homLerayProjPiece_eq_sum_Icc (d : ℕ) (φ : ContDiffBump (0 : Euc d)) :
    ∃ L : ℕ, ∀ (j : ℤ) (u : 𝓢'(Euc d, CVec d)),
      homLerayProjPiece d φ j u =
        ∑ m ∈ Finset.Icc (j - L) (j + L),
          homLerayProjPiece d φ j (homLittlewoodPaleyBlock (CVec d) φ m u) := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_eq_sum_Icc φ
  refine ⟨L, fun j u ↦ ?_⟩; rw [homLerayProjPiece]; simp only [sum_apply, comp_apply]
  have hterm (k l : Fin d) :
      fmult (lerayBlockSymbol d φ j k l) (post (projE d l) u) =
      ∑ m ∈ Finset.Icc (j - L) (j + L),
        fmult (lerayBlockSymbol d φ j k l) (post (projE d l)
          (homLittlewoodPaleyBlock (CVec d) φ m u)) := by
    have hsym : (lerayBlockSymbol d φ j k l : Euc d → ℂ) =
        fun ξ ↦ ∑ m ∈ Finset.Icc (j - L) (j + L),
          (φ.littlewoodPaley m ξ : ℂ) * lerayBlockSymbol d φ j k l ξ := by
      funext ξ; rw [← Finset.sum_mul, ← Complex.ofReal_sum, lerayBlockSymbol_apply]
      by_cases h0 : φ.littlewoodPaley j ξ = 0
      · simp only [h0, Complex.ofReal_zero, zero_mul, mul_zero]
      · have hsum : ∑ m ∈ Finset.Icc (j - L) (j + L), φ.littlewoodPaley m ξ = 1 :=
          mul_left_cancel₀ h0 (by rw [mul_one, Finset.mul_sum]; exact (hL j ξ).symm)
        rw [hsum, Complex.ofReal_one, one_mul]
    conv_lhs =>
      dsimp only [fmult]
      rw [hsym, fourierMultiplierCLM_sum ℂ (s := Finset.Icc (j - L) (j + L))
        (g := fun m ξ ↦ (φ.littlewoodPaley m ξ : ℂ) * lerayBlockSymbol d φ j k l ξ)
        fun m _ ↦ (φ.hasTemperateGrowth_ofReal_littlewoodPaley m).mul
          (lerayBlockSymbol d φ j k l).hasTemperateGrowth]
    rw [sum_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [homLittlewoodPaleyBlock_apply, post_fmult, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley m)
      (lerayBlockSymbol d φ j k l).hasTemperateGrowth]; rfl
  simp_rw [hterm, map_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.Icc (j - L) (j + L))]

private lemma homLerayProjPiece_compL_homLerayProjPiece (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j m : ℤ) (u : 𝓢'(Euc d, CVec d)) :
    homLerayProjPiece d φ j (homLerayProjPiece d φ m u) =
      homLittlewoodPaleyBlock (CVec d) φ m (homLerayProjPiece d φ j u) := by
  rw [homLerayProjPiece, homLerayProjPiece]
  simp only [sum_apply, comp_apply, homLittlewoodPaleyBlock_apply]
  have hmid (r : Fin d) :
      post (projE d r) (∑ x : Fin d, ∑ l : Fin d,
          post (toE d x) (fmult (lerayBlockSymbol d φ m x l) (post (projE d l) u))) =
        ∑ l : Fin d, fmult (lerayBlockSymbol d φ m r l) (post (projE d l) u) := by
    simp_rw [← map_sum]; exact post_proj_sum_toE r _
  simp_rw [hmid, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmul (r : Fin d) :
      fmult (lerayBlockSymbol d φ j k r)
          (fmult (lerayBlockSymbol d φ m r l) (post (projE d l) u)) =
        fmult ((lerayBlockSymbol d φ m r l : Euc d → ℂ) *
            (lerayBlockSymbol d φ j k r : Euc d → ℂ)) (post (projE d l) u) :=
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (lerayBlockSymbol d φ m r l).hasTemperateGrowth
      (lerayBlockSymbol d φ j k r).hasTemperateGrowth _
  simp_rw [hmul, ← map_sum, ← sum_apply, ← fourierMultiplierCLM_sum ℂ fun r _ ↦
      (lerayBlockSymbol d φ m r l).hasTemperateGrowth.mul
        (lerayBlockSymbol d φ j k r).hasTemperateGrowth,
    ← post_fmult (toE d k), fourierMultiplierCLM_fourierMultiplierCLM_apply
      (lerayBlockSymbol d φ j k l).hasTemperateGrowth
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley m)]
  have hsym : (fun x : Euc d ↦ ∑ i : Fin d,
        ((lerayBlockSymbol d φ m i l : Euc d → ℂ) *
          (lerayBlockSymbol d φ j k i : Euc d → ℂ)) x) =
      (lerayBlockSymbol d φ j k l : Euc d → ℂ) *
        fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ) := by
    funext ξ; simp only [Pi.mul_apply, lerayBlockSymbol_apply]
    calc ∑ r : Fin d, (φ.littlewoodPaley m ξ : ℂ) * lerayMatrixSymbol d r l ξ *
          ((φ.littlewoodPaley j ξ : ℂ) * lerayMatrixSymbol d k r ξ)
        = (φ.littlewoodPaley j ξ : ℂ) * (φ.littlewoodPaley m ξ : ℂ) *
            ∑ r : Fin d, lerayMatrixSymbol d k r ξ * lerayMatrixSymbol d r l ξ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = _ := by rw [sum_lerayMatrixSymbol_mul]; ring
  rw [hsym]

private noncomputable def annBumpHi {d : ℕ} (φ : ContDiffBump (0 : Euc d)) :
    ContDiffBump (0 : Euc d) := ⟨φ.rOut, φ.rOut + 1, φ.rOut_pos, lt_add_one _⟩

private noncomputable def annBumpLo {d : ℕ} (φ : ContDiffBump (0 : Euc d)) :
    ContDiffBump (0 : Euc d) :=
  ⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩

private noncomputable def annCutoff {d : ℕ} (φ : ContDiffBump (0 : Euc d)) (ξ : Euc d) : ℝ :=
  annBumpHi φ ξ - annBumpLo φ ξ

private lemma annCutoff_eq_one {d : ℕ} (φ : ContDiffBump (0 : Euc d)) {ξ : Euc d}
    (h1 : φ.rIn / 2 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ φ.rOut) : annCutoff φ ξ = 1 := by
  rw [annCutoff, (annBumpHi φ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2),
    (annBumpLo φ).zero_of_le_dist (by simpa [annBumpLo, dist_zero_right] using h1), sub_zero]

private lemma annCutoff_eq_zero_of_norm_le {d : ℕ} (φ : ContDiffBump (0 : Euc d)) {ξ : Euc d}
    (h : ‖ξ‖ ≤ φ.rIn / 4) : annCutoff φ ξ = 0 := by
  rw [annCutoff, (annBumpHi φ).one_of_mem_closedBall (mem_closedBall_zero_iff.2
      (h.trans (by simp [annBumpHi]; linarith [φ.rIn_lt_rOut, φ.rIn_pos]))),
    (annBumpLo φ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), sub_self]

private noncomputable def annInvLapPowSymbol (d M : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j : ℤ) : 𝓢(Euc d, ℂ) :=
  let s : ℝ := (2 : ℝ) ^ j
  let g : Euc d → ℂ := fun ξ ↦ (annCutoff φ (s⁻¹ • ξ) : ℂ) *
    ((((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ))⁻¹
  have hsupp : HasCompactSupport g :=
    (((annBumpHi φ).hasCompactSupport.sub (annBumpLo φ).hasCompactSupport).comp_smul
      (inv_ne_zero (zpow_ne_zero j two_ne_zero))).comp_left Complex.ofReal_zero |>.mul_right
  have hcd : ContDiff ℝ (⊤ : ℕ∞) g := by
    refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
    by_cases h0 : ‖s⁻¹ • ξ‖ ≤ φ.rIn / 8
    · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {η : Euc d | ‖s⁻¹ • η‖ < φ.rIn / 4} :=
        isOpen_lt (continuous_norm.comp (continuous_const_smul _)) continuous_const
      filter_upwards [hopen.mem_nhds (lt_of_le_of_lt h0 (by linarith [φ.rIn_pos]))] with η hη
      simp [g, annCutoff_eq_zero_of_norm_le φ (le_of_lt hη)]
    · have hne : ξ ≠ 0 := by
        rintro rfl; apply h0; rw [smul_zero, norm_zero]; exact (div_pos φ.rIn_pos (by norm_num)).le
      have hsne : ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) ≠ 0 :=
        pow_ne_zero M (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (by positivity)))
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hne)))
      exact (Complex.ofRealCLM.contDiff.comp (((annBumpHi φ).contDiff.sub
        (annBumpLo φ).contDiff).comp (contDiff_const_smul _))).contDiffAt.mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
          ((contDiff_const.mul (contDiff_norm_sq ℝ)).pow M).contDiffAt).inv
          (Complex.ofReal_ne_zero.2 hsne))
  hsupp.toSchwartzMap hcd

private lemma annInvLapPowSymbol_apply (d M : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j : ℤ) (ξ : Euc d) :
    annInvLapPowSymbol d M φ j ξ =
      (annCutoff φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        ((((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ))⁻¹ := rfl

private lemma integral_norm_fourierInv_annInvLapPowSymbol (d M : ℕ)
    (φ : ContDiffBump (0 : Euc d)) (j : ℤ) :
    ∫ x, ‖𝓕⁻ (annInvLapPowSymbol d M φ j : Euc d → ℂ) x‖ =
      (2 : ℝ) ^ (-(2 * (M : ℝ) * j)) *
        ∫ x, ‖𝓕⁻ (annInvLapPowSymbol d M φ 0 : Euc d → ℂ) x‖ := by
  have heq (ξ : Euc d) : annInvLapPowSymbol d M φ j ξ =
      (((2 : ℝ) ^ (-(2 * (M : ℝ) * j)) : ℝ) : ℂ) •
        annInvLapPowSymbol d M φ 0 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    simp only [annInvLapPowSymbol_apply, zpow_zero, inv_one, one_smul, smul_eq_mul]
    have hnorm :
        ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2 = ((2 : ℝ) ^ j)⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hpow_r : ((-(2 * Real.pi) ^ 2 * (((2 : ℝ) ^ j)⁻¹ ^ 2 * ‖ξ‖ ^ 2)) ^ M : ℝ) =
        (2 : ℝ) ^ (-(2 * (M : ℝ) * j)) * (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M := by
      rw [show -(2 * Real.pi) ^ 2 * (((2 : ℝ) ^ j)⁻¹ ^ 2 * ‖ξ‖ ^ 2) =
          ((2 : ℝ) ^ j)⁻¹ ^ 2 * (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) by ring, mul_pow]
      congr 1; rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_neg two_pos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast _ M,
        ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hne : (((2 : ℝ) ^ (-(2 * (M : ℝ) * j)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
    rw [hnorm, hpow_r, Complex.ofReal_mul, mul_inv, ← mul_inv_cancel_left₀ hne
      ((annCutoff φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        ((((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ))⁻¹)]
    ring
  rw [show (annInvLapPowSymbol d M φ j : Euc d → ℂ) =
    (((2 : ℝ) ^ (-(2 * (M : ℝ) * j)) : ℝ) : ℂ) •
      fun ξ ↦ annInvLapPowSymbol d M φ 0 (((2 : ℝ) ^ j)⁻¹ • ξ) from funext heq]
  have hfour (x : Euc d) : ‖𝓕⁻ ((((2 : ℝ) ^ (-(2 * (M : ℝ) * j)) : ℝ) : ℂ) •
      fun ξ ↦ annInvLapPowSymbol d M φ 0 (((2 : ℝ) ^ j)⁻¹ • ξ)) x‖ =
      (2 : ℝ) ^ (-(2 * (M : ℝ) * j)) *
        ‖𝓕⁻ (fun ξ ↦ annInvLapPowSymbol d M φ 0 (((2 : ℝ) ^ j)⁻¹ • ξ)) x‖ := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    have h1 : (fun v : Euc d ↦ 𝐞 (⟪v, x⟫) •
        ((((2 : ℝ) ^ (-(2 * (M : ℝ) * j)) : ℝ) : ℂ) •
          annInvLapPowSymbol d M φ 0 (((2 : ℝ) ^ j)⁻¹ • v))) =
        fun v : Euc d ↦ (((2 : ℝ) ^ (-(2 * (M : ℝ) * j)) : ℝ) : ℂ) •
          (𝐞 (⟪v, x⟫) • annInvLapPowSymbol d M φ 0 (((2 : ℝ) ^ j)⁻¹ • v)) := by
      funext v; simp [Circle.smul_def]; ring
    simp only [Pi.smul_apply]
    rw [h1, integral_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hfour, integral_const_mul]
  exact congrArg _ (TauCeti.integral_norm_fourierInv_comp_smul _
    (inv_ne_zero (zpow_ne_zero j two_ne_zero)))

private lemma laplacian_iterate_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (M : ℕ) (u : 𝓢'(Euc d, F)) (ψ : 𝓢(Euc d, ℂ)) :
    ((Δ : 𝓢'(Euc d, F) → 𝓢'(Euc d, F))^[M] u) ψ =
      u ((Δ : 𝓢(Euc d, ℂ) → 𝓢(Euc d, ℂ))^[M] ψ) := by
  induction M generalizing u ψ with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      laplacian_apply_apply, ih]

private lemma littlewoodPaley_annCutoff_mul_inv {d : ℕ} (M : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j : ℤ) (ξ : Euc d) (h0 : φ.littlewoodPaley j ξ ≠ 0) :
    (annCutoff φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        ((((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ))⁻¹ *
        (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ) = 1 := by
  have hann := φ.tsupport_littlewoodPaley_subset j (subset_tsupport _ h0)
  have hsc_lo : φ.rIn / 2 ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
      le_inv_mul_iff₀ (zpow_pos two_pos _), mul_comm]
    calc φ.rIn / 2 * (2 : ℝ) ^ j = 2 ^ (j - 1) * φ.rIn := by
          rw [zpow_sub_one₀ two_ne_zero]; ring
      _ ≤ ‖ξ‖ := hann.1
  have hsc_hi : ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ≤ φ.rOut := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
      inv_mul_le_iff₀ (zpow_pos two_pos _)]
    linarith [hann.2]
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 ((mul_pos (zpow_pos two_pos _) φ.rIn_pos).trans_le hann.1)
  have hne : ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) ≠ 0 :=
    pow_ne_zero M (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (by positivity)))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ0)))
  rw [annCutoff_eq_one φ hsc_lo hsc_hi, Complex.ofReal_one, one_mul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hne)]

private lemma homLerayProjPiece_eq_laplacian_iterate_annInvLapPowSymbol (d M : ℕ)
    (φ : ContDiffBump (0 : Euc d)) (j : ℤ) (u : 𝓢'(Euc d, CVec d)) :
    (Δ : 𝓢'(Euc d, CVec d) → 𝓢'(Euc d, CVec d))^[M]
        (fmult (annInvLapPowSymbol d M φ j) (homLerayProjPiece d φ j u)) =
      homLerayProjPiece d φ j u := by
  have hlap (g : Euc d → ℂ) (hg : g.HasTemperateGrowth) (w : 𝓢'(Euc d, CVec d)) :
      (Δ : 𝓢'(Euc d, CVec d) → 𝓢'(Euc d, CVec d))^[M] (fmult g w) =
        fmult (fun ξ ↦ (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ) * g ξ) w := by
    induction M generalizing w with
    | zero => simp
    | succ M ih =>
      have htgM : (fun ξ : Euc d ↦
          (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ) * g ξ).HasTemperateGrowth := by
        fun_prop
      rw [Function.iterate_succ_apply', ih, laplacian_eq_fourierMultiplierCLM,
        fourierMultiplierCLM_fourierMultiplierCLM_apply htgM (by fun_prop),
        ← Complex.coe_smul (-(2 * Real.pi) ^ 2), ← smul_apply,
        ← fourierMultiplierCLM_smul (htgM.mul (by fun_prop))]
      congr 2; funext ξ
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, pow_succ, Complex.ofReal_mul]; ring
  rw [hlap _ (annInvLapPowSymbol d M φ j).hasTemperateGrowth, homLerayProjPiece]
  simp only [sum_apply, comp_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← post_fmult, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (lerayBlockSymbol d φ j k l).hasTemperateGrowth (by fun_prop)]
  have hsym : ((lerayBlockSymbol d φ j k l : Euc d → ℂ) * fun ξ : Euc d ↦
      (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ) * annInvLapPowSymbol d M φ j ξ) =
      lerayBlockSymbol d φ j k l := by
    funext ξ; simp only [Pi.mul_apply, lerayBlockSymbol_apply, annInvLapPowSymbol_apply]
    by_cases h0 : φ.littlewoodPaley j ξ = 0
    · rw [h0]; simp
    · rw [mul_comm ((((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M : ℝ) : ℂ)),
        littlewoodPaley_annCutoff_mul_inv M φ j ξ h0, mul_one]
  rw [hsym]

private noncomputable def divFactorSymbol (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (j : ℤ) (k : Fin d) : 𝓢(Euc d, ℂ) :=
  let m : Euc d → ℂ := fun ξ ↦
    -((2 * Real.pi * Complex.I)⁻¹) * (ξ k : ℂ) * (Complex.ofRealCLM (‖ξ‖ ^ 2))⁻¹
  have hm : ContDiffOn ℝ (⊤ : ℕ∞) m {0}ᶜ :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj k : Euc d →L[ℝ] ℝ).contDiff).contDiffOn).mul
      (((Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).contDiffOn).inv fun _ hξ ↦
        Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)))
  φ.littlewoodPaleyPiece hm j

private lemma divFactorSymbol_apply (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ) (k : Fin d)
    (ξ : Euc d) :
    divFactorSymbol d φ j k ξ =
      (φ.littlewoodPaley j ξ : ℂ) *
        (-((2 * Real.pi * Complex.I)⁻¹) * (ξ k : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [divFactorSymbol]; erw [ContDiffBump.littlewoodPaleyPiece_apply]; simp [div_eq_mul_inv]

private lemma two_rpow_mul_le {a : ℝ} {m j : ℤ} {L : ℕ} (h : |m - j| ≤ L) :
    (2 : ℝ) ^ (a * m) ≤ (2 : ℝ) ^ (|a| * L) * (2 : ℝ) ^ (a * j) := by
  rw [← Real.rpow_add two_pos, Real.rpow_le_rpow_left_iff one_lt_two]
  have hmj : |(m - j : ℝ)| ≤ L := by exact_mod_cast h
  linarith [(abs_mul a (m - j : ℝ) ▸ le_abs_self (a * (m - j : ℝ))).trans
    (mul_le_mul_of_nonneg_left hmj (abs_nonneg _)), show a * m - a * j = a * (m - j : ℝ) by ring]

private lemma exists_homLerayProjPiece_top_bound {d : ℕ} (hd : 0 < d)
    (φ : ContDiffBump (0 : Euc d)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    ∃ w : ℤ → Lp (CVec d) ∞ (volume : Measure (Euc d)),
      (∀ j : ℤ, homLerayProjPiece d φ j u = w j) ∧
      Summable (fun n : ℕ ↦ ‖w (-(n : ℤ) - 1)‖) ∧
      ∀ M : ℕ, (d : ℝ) / p.toReal - s < 2 * (M : ℝ) →
        Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖w n‖) := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨L, hL⟩ := homLerayProjPiece_eq_sum_Icc d φ
  obtain ⟨C_B, _, hB⟩ :=
    exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := CVec d) φ (p := p) (r := ∞) le_top
  obtain ⟨C_P, hCP, hP⟩ := exists_homLerayProjPiece_eq_and_norm_le d φ
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  choose g hg hgn using fun m : ℤ ↦ hB m u (f m) (hf m)
  choose h hh hhn using fun j m : ℤ ↦ hP (p := ∞) j (g m)
  set w : ℤ → Lp (CVec d) ∞ (volume : Measure (Euc d)) :=
    fun j ↦ ∑ m ∈ Finset.Icc (j - L) (j + L), h j m
  have hw (j : ℤ) : homLerayProjPiece d φ j u = w j := by
    rw [hL j u, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hg m, hh j m]
  set α : ℝ := (d : ℝ) / p.toReal - s
  set a : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (s * m) * ‖f m‖
  have hgn' (m : ℤ) : ‖g m‖ ≤ C_B * (2 : ℝ) ^ (α * m) * a m := by
    have h1 := hgn m
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_top, inv_zero, sub_zero,
      ← div_eq_mul_inv] at h1
    have hpow :
        (2 : ℝ) ^ ((d : ℝ) / p.toReal * m) = (2 : ℝ) ^ (α * m) * (2 : ℝ) ^ (s * m) := by
      rw [← Real.rpow_add two_pos]; congr 1; simp only [α]; ring
    calc ‖g m‖ ≤ C_B * ((2 : ℝ) ^ (α * m) * (2 : ℝ) ^ (s * m)) * ‖f m‖ := hpow ▸ h1
      _ = C_B * (2 : ℝ) ^ (α * m) * a m := by simp only [a]; ring
  set K : ℝ := C_P * C_B * (2 : ℝ) ^ (|α| * L)
  have hw_le (j : ℤ) :
      ‖w j‖ ≤ K * ∑ m ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (α * j) * a m := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
    have hpow := two_rpow_mul_le (a := α) (abs_le.2 ⟨by omega, by omega⟩ : |m - j| ≤ L)
    calc ‖h j m‖ ≤ C_P * ‖g m‖ := hhn j m
      _ ≤ C_P * (C_B * (2 : ℝ) ^ (α * m) * a m) := mul_le_mul_of_nonneg_left (hgn' m) hCP
      _ ≤ C_P * (C_B * ((2 : ℝ) ^ (|α| * L) * (2 : ℝ) ^ (α * j)) * a m) := by gcongr
      _ = K * ((2 : ℝ) ^ (α * j) * a m) := by simp only [K]; ring
  have hwj_bdd (j : ℤ) :
      ‖w j‖ ≤ K * (2 * L + 1) * homBesovSeminorm φ s p q u * (2 : ℝ) ^ (α * j) := by
    set B := homBesovSeminorm φ s p q u
    have hc : ((Finset.Icc (j - L) (j + L)).card : ℝ) = 2 * L + 1 := by
      rw [Int.card_Icc]; exact_mod_cast (by omega : ((j + L + 1 - (j - L)).toNat : ℤ) = 2 * L + 1)
    have hsum_le : ∑ m ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (α * j) * a m ≤
        (2 * L + 1) * B * (2 : ℝ) ^ (α * j) := by
      calc ∑ m ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (α * j) * a m
          ≤ ∑ _m ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (α * j) * B :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
              (rpow_mul_norm_block_le_homBesovSeminorm hu (hf m)) (by positivity)
        _ = (2 * L + 1 : ℝ) * B * (2 : ℝ) ^ (α * j) := by
            rw [Finset.sum_const, nsmul_eq_mul, hc]; ring
    exact (hw_le j).trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
  have hsum_all_of_eq (heq : s = (d : ℝ) / p.toReal) (hq : q = 1) :
      Summable (fun j : ℤ ↦ ‖w j‖) := by
    subst hq; have hα0 : α = 0 := sub_eq_zero.2 heq.symm
    have ha1 : Summable a := ((memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).1
      (by simpa using hmem)).congr fun m ↦ by
      simp [Real.norm_of_nonneg (show 0 ≤ a m by positivity)]
    refine ((summable_sum (s := Finset.Icc (-(L : ℤ)) L) fun δ _ ↦
      ha1.comp_injective (add_left_injective δ)).mul_left K).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ (hw_le j).trans_eq ?_
    simp only [hα0, zero_mul, Real.rpow_zero, one_mul]; congr 1
    exact Finset.sum_bij (fun m _ ↦ m - j) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun δ hδ ↦ ⟨j + δ, by rw [Finset.mem_Icc] at hδ ⊢; omega, by omega⟩)
      (fun m _ ↦ congrArg a (add_sub_cancel j m).symm)
  refine ⟨w, hw, ?_, fun M hM ↦ ?_⟩
  · rcases hs with hlt | ⟨heq, hq⟩
    · have hr : (2 : ℝ) ^ (-α) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (sub_pos.2 hlt))
      set B := homBesovSeminorm φ s p q u
      refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
        (K * (2 * L + 1) * B * (2 : ℝ) ^ (-α))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ (hwj_bdd _).trans_eq ?_
      have hp : (2 : ℝ) ^ (α * ((-(n : ℤ) - 1 : ℤ) : ℝ)) =
          (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      rw [hp]; ring
    · exact (hsum_all_of_eq heq hq).comp_injective (fun n₁ n₂ h ↦ by omega)
  · rcases hs with hlt | ⟨heq, hq⟩
    · have hr : (2 : ℝ) ^ (α - 2 * (M : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hM)
      set B := homBesovSeminorm φ s p q u
      refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
        (K * (2 * L + 1) * B)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hp : (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) *
            (K * (2 * L + 1) * B * (2 : ℝ) ^ (α * (n : ℤ))) =
          (K * (2 * L + 1) * B) * ((2 : ℝ) ^ (α - 2 * (M : ℝ))) ^ n := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (α - 2 * (M : ℝ))) n,
          ← Real.rpow_mul two_pos.le, mul_left_comm, ← mul_assoc,
          mul_assoc (K * (2 * L + 1) * B), ← Real.rpow_add two_pos]
        congr 2; push_cast; ring
      exact (mul_le_mul_of_nonneg_left (hwj_bdd n) (by positivity)).trans_eq hp
    · have hsum_nat : Summable fun n : ℕ ↦ ‖w (n : ℤ)‖ :=
        (hsum_all_of_eq heq hq).comp_injective fun _ _ h ↦ by exact_mod_cast h
      exact hsum_nat.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity)))

private lemma norm_toLpCLM_one_eq_integral (d : ℕ) (ψ : 𝓢(Euc d, ℂ)) :
    ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Euc d)) ψ‖ =
      ∫ x : Euc d, ‖ψ x‖ := by
  have hm : AEStronglyMeasurable (ψ : Euc d → ℂ) volume := ψ.continuous.aestronglyMeasurable
  rw [SchwartzMap.toLpCLM_apply, Lp.norm_def, eLpNorm_congr_ae (ψ.coeFn_toLp 1 volume),
    eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]

private lemma norm_toTemperedDistribution_top_apply_le {d : ℕ}
    (g : Lp (CVec d) ∞ (volume : Measure (Euc d))) (ψ : 𝓢(Euc d, ℂ)) :
    ‖(g : 𝓢'(Euc d, CVec d)) ψ‖ ≤ (∫ x : Euc d, ‖ψ x‖) * ‖g‖ := by
  rw [Lp.toTemperedDistribution_apply]
  have hnorm_ae : ∀ᵐ x : Euc d ∂volume, ‖ψ x • g x‖ ≤ ‖ψ x‖ * ‖g‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (g : Euc d → CVec d)) (μ := volume)] with x hx
    rw [norm_smul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Lp.norm_def, ← toReal_eNorm]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne (hx.trans eLpNormEssSup_le_eLpNorm_top)
  calc ‖∫ x : Euc d, ψ x • g x‖
      ≤ ∫ x : Euc d, ‖ψ x • g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Euc d, ‖ψ x‖ * ‖g‖ := integral_mono_ae
        ((ψ.integrable.smul_of_top_left (Lp.memLp g)).norm)
        (ψ.integrable.norm.mul_const ‖g‖) hnorm_ae
    _ = (∫ x : Euc d, ‖ψ x‖) * ‖g‖ := integral_mul_const _ _

private lemma sum_Icc_int_eq_nat_add_neg {F : Type*} [AddCommMonoid F] (g : ℤ → F) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g j =
      (∑ n ∈ Finset.range (N + 1), g n) + ∑ n ∈ Finset.range N, g (-((n : ℤ) + 1)) := by
  have h1 : ∑ j ∈ Finset.Icc (0 : ℤ) N, g j = ∑ n ∈ Finset.range (N + 1), g n :=
    Finset.sum_bij (fun j _ ↦ j.toNat)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun n hn ↦ ⟨n, by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega,
        Int.toNat_natCast n⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Int.toNat_of_nonneg hj.1])
  have h2 : ∑ j ∈ Finset.Ico (-(N : ℤ)) 0, g j =
      ∑ n ∈ Finset.range N, g (-((n : ℤ) + 1)) :=
    Finset.sum_bij (fun j _ ↦ (-j - 1).toNat)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun n hn ↦ ⟨-((n : ℤ) + 1), by rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega,
        by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 1; omega)
  rw [show Finset.Icc (-(N : ℤ)) N = Finset.Icc (0 : ℤ) N ∪ Finset.Ico (-(N : ℤ)) 0 from by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_union (Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
      rw [Finset.mem_Icc] at hj1; rw [Finset.mem_Ico] at hj2; omega), h1, h2]

private lemma homLerayProjPiece_nat_norm_apply_le (d M : ℕ) (φ : ContDiffBump (0 : Euc d))
    (n : ℕ) (u : 𝓢'(Euc d, CVec d)) (wn : Lp (CVec d) ∞ (volume : Measure (Euc d)))
    (hwn : homLerayProjPiece d φ n u = wn) (ψ : 𝓢(Euc d, ℂ)) :
    ‖homLerayProjPiece d φ n u ψ‖ ≤
      (∫ x, ‖((Δ : 𝓢(Euc d, ℂ) → 𝓢(Euc d, ℂ))^[M] ψ) x‖) *
        ((∫ x, ‖𝓕⁻ (annInvLapPowSymbol d M φ 0 : Euc d → ℂ) x‖) *
          (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖wn‖) := by
  obtain ⟨v, hv, hvn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le
    (annInvLapPowSymbol d M φ n) wn
  rw [integral_norm_fourierInv_annInvLapPowSymbol] at hvn
  conv_lhs => rw [← homLerayProjPiece_eq_laplacian_iterate_annInvLapPowSymbol d M φ n u]
  rw [laplacian_iterate_apply, hwn, hv]
  exact (norm_toTemperedDistribution_top_apply_le v _).trans
    (mul_le_mul_of_nonneg_left (hvn.trans_eq (by push_cast; ring))
      (integral_nonneg fun _ ↦ norm_nonneg _))

private lemma exists_homLerayProjPiece_summable_bound {d : ℕ} (hd : 0 < d)
    (φ : ContDiffBump (0 : Euc d)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    ∃ (K₁ K₂ : ℝ) (M : ℕ), 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ ψ : 𝓢(Euc d, ℂ),
      (Summable fun n : ℕ ↦ homLerayProjPiece d φ n u ψ) ∧
      (Summable fun n : ℕ ↦ homLerayProjPiece d φ (-((n : ℤ) + 1)) u ψ) ∧
      ‖∑' j : ℤ, homLerayProjPiece d φ j u ψ‖ ≤
        K₁ * (∫ x, ‖ψ x‖) +
          K₂ * (∫ x, ‖((Δ : 𝓢(Euc d, ℂ) → 𝓢(Euc d, ℂ))^[M] ψ) x‖) := by
  obtain ⟨w, hw, hsum_neg, hsum_pos⟩ := exists_homLerayProjPiece_top_bound hd φ hs hu
  obtain ⟨M, hM⟩ := exists_nat_gt (((d : ℝ) / p.toReal - s) / 2)
  have hpos_summ := hsum_pos M (by linarith)
  set C_M : ℝ := ∫ x, ‖𝓕⁻ (annInvLapPowSymbol d M φ 0 : Euc d → ℂ) x‖
  have hterm_pos (n : ℕ) (ψ : 𝓢(Euc d, ℂ)) :=
    homLerayProjPiece_nat_norm_apply_le d M φ n u (w n) (hw n) ψ
  have hterm_neg (n : ℕ) (ψ : 𝓢(Euc d, ℂ)) :
      ‖homLerayProjPiece d φ (-((n : ℤ) + 1)) u ψ‖ ≤
        (∫ x, ‖ψ x‖) * ‖w (-(n : ℤ) - 1)‖ := by
    have hidx : -((n : ℤ) + 1) = -(n : ℤ) - 1 := by omega
    rw [hidx, hw]; exact norm_toTemperedDistribution_top_apply_le (w _) ψ
  refine ⟨∑' n : ℕ, ‖w (-(n : ℤ) - 1)‖,
    C_M * ∑' n : ℕ, (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖w n‖, M,
    tsum_nonneg fun _ ↦ norm_nonneg _, mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (tsum_nonneg fun _ ↦ by positivity), fun ψ ↦ ?_⟩
  set Lψ : ℝ := ∫ x, ‖((Δ : 𝓢(Euc d, ℂ) → 𝓢(Euc d, ℂ))^[M] ψ) x‖
  have hpos_L : Summable fun n : ℕ ↦
      Lψ * (C_M * (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖w n‖) :=
    ((hpos_summ.mul_left C_M).mul_left Lψ).congr fun n ↦ by ring
  have hsn : Summable fun n : ℕ ↦ homLerayProjPiece d φ n u ψ :=
    hpos_L.of_norm_bounded fun n ↦ hterm_pos n ψ
  have hsneg : Summable fun n : ℕ ↦ homLerayProjPiece d φ (-((n : ℤ) + 1)) u ψ :=
    (hsum_neg.mul_left (∫ x, ‖ψ x‖)).of_norm_bounded fun n ↦
      (hterm_neg n ψ).trans_eq (by ring)
  refine ⟨hsn, hsneg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ ↦ homLerayProjPiece d φ j u ψ) hsn hsneg]
  have hb1 : ‖∑' n : ℕ, homLerayProjPiece d φ (-((n : ℤ) + 1)) u ψ‖ ≤
      (∑' n : ℕ, ‖w (-(n : ℤ) - 1)‖) * (∫ x, ‖ψ x‖) := by
    refine (norm_tsum_le_tsum_norm hsneg.norm).trans ?_
    have hmul : (∑' n : ℕ, ‖w (-(n : ℤ) - 1)‖) * ∫ x, ‖ψ x‖ =
        ∑' n : ℕ, ‖w (-(n : ℤ) - 1)‖ * ∫ x, ‖ψ x‖ := tsum_mul_right.symm
    rw [hmul]; exact hsneg.norm.tsum_le_tsum (fun n ↦ (hterm_neg n ψ).trans_eq (mul_comm _ _))
      (hsum_neg.mul_right _)
  have hb2 : ‖∑' n : ℕ, homLerayProjPiece d φ n u ψ‖ ≤
      (C_M * ∑' n : ℕ, (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖w n‖) * Lψ := by
    refine (norm_tsum_le_tsum_norm hsn.norm).trans ?_
    have heq : (C_M * ∑' n : ℕ, (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖w n‖) * Lψ =
        ∑' n : ℕ, Lψ * (C_M * (2 : ℝ) ^ (-(2 * (M : ℝ) * (n : ℕ))) * ‖w n‖) := by
      rw [← tsum_mul_left, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_; ring
    rw [heq]; exact hsn.norm.tsum_le_tsum (fun n ↦ hterm_pos n ψ) hpos_L
  exact (norm_add_le _ _).trans ((add_le_add hb2 hb1).trans_eq (add_comm _ _))

private lemma exists_tendsto_homLerayProjPartialSum (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    ∃ L : 𝓢'(Euc d, CVec d),
      Tendsto (fun N : ℕ ↦ homLerayProjPartialSum d φ N u) atTop (𝓝 L) := by
  by_cases hd : d = 0
  · subst hd; exact ⟨0, tendsto_const_nhds.congr fun N ↦ by
      simp [homLerayProjPartialSum, homLerayProjPiece]⟩
  obtain ⟨K₁, K₂, M, _, _, hdata⟩ :=
    exists_homLerayProjPiece_summable_bound (Nat.pos_of_ne_zero hd) φ hs hu
  have hsn (ψ : 𝓢(Euc d, ℂ)) := (hdata ψ).1
  have hsneg (ψ : 𝓢(Euc d, ℂ)) := (hdata ψ).2.1
  have hsumm (ψ : 𝓢(Euc d, ℂ)) : Summable (fun j : ℤ ↦ homLerayProjPiece d φ j u ψ) :=
    Summable.of_nat_of_neg_add_one (f := fun j : ℤ ↦ homLerayProjPiece d φ j u ψ)
      (hsn ψ) (hsneg ψ)
  let L_lin : 𝓢(Euc d, ℂ) →ₗ[ℂ] CVec d :=
    { toFun := fun ψ ↦ ∑' j : ℤ, homLerayProjPiece d φ j u ψ
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [map_add]; exact ((hsumm ψ₁).hasSum.add (hsumm ψ₂).hasSum).tsum_eq
      map_smul' := fun c ψ ↦ by
        simp only [map_smul, RingHom.id_apply]; exact ((hsumm ψ).hasSum.const_smul c).tsum_eq }
  have hcont : Continuous L_lin := by
    refine continuous_of_continuousAt_zero L_lin.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    let F : 𝓢(Euc d, ℂ) → ℝ := fun ψ ↦
      K₁ * ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Euc d)) ψ‖ +
        K₂ * ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Euc d))
          ((LineDeriv.laplacianCLM ℝ (Euc d) 𝓢(Euc d, ℂ))^[M] ψ)‖
    have hdom : Continuous F :=
      (continuous_const.mul (SchwartzMap.toLpCLM ℂ ℂ 1 volume).continuous.norm).add
        (continuous_const.mul ((SchwartzMap.toLpCLM ℂ ℂ 1 volume).continuous.norm.comp
          ((LineDeriv.laplacianCLM ℝ (Euc d) 𝓢(Euc d, ℂ)).continuous.iterate M)))
    have h0 : Tendsto F (𝓝 0) (𝓝 0) := by
      simpa only [F, Function.iterate_fixed (map_zero _), map_zero, norm_zero, mul_zero,
        add_zero] using (hdom.continuousAt (x := 0)).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ψ ↦ (hdata ψ).2.2.trans_eq ?_) h0
    dsimp only [F]; rw [norm_toLpCLM_one_eq_integral, norm_toLpCLM_one_eq_integral]; rfl
  refine ⟨⟨L_lin, hcont⟩,
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ψ ↦ ?_⟩
  change Tendsto _ _ (𝓝 (∑' j : ℤ, homLerayProjPiece d φ j u ψ))
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ ↦ homLerayProjPiece d φ j u ψ)
    (hsn ψ) (hsneg ψ)]
  refine (((hsn ψ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    (hsneg ψ).hasSum.tendsto_sum_nat).congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [homLerayProjPartialSum_def, sum_apply, sum_apply, sum_Icc_int_eq_nat_add_neg]

/-- **Partial-sum convergence of `homLerayProj`** in `𝓢'(Euc d, CVec d)` for
`u ∈ \dot{B}^s_{p,q}` whenever `s < d / p` or `s = d / p ∧ q = 1` (`1 ≤ p, q ≤ ∞`). -/
theorem tendsto_homLerayProj_partialSum (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    Tendsto (fun N : ℕ ↦ homLerayProjPartialSum d φ N u) atTop
      (𝓝 (homLerayProj d φ u)) := by
  have hex := exists_tendsto_homLerayProjPartialSum d φ hs hu
  rw [homLerayProj, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec

private lemma sum_Icc_homLittlewoodPaleyBlock_homLerayProjPiece (d : ℕ)
    (φ : ContDiffBump (0 : Euc d)) {L₂ : ℕ}
    (hL₂ : ∀ (j m : ℤ), j + (L₂ : ℤ) ≤ m →
      ∀ ξ : Euc d, φ.littlewoodPaley j ξ * φ.littlewoodPaley m ξ = 0)
    {L : ℕ} (hLL₂ : L₂ ≤ L) (m : ℤ) (u : 𝓢'(Euc d, CVec d)) :
    ∑ j ∈ Finset.Icc (m - L) (m + L),
      homLittlewoodPaleyBlock (CVec d) φ j (homLerayProjPiece d φ m u) =
        homLerayProjPiece d φ m u := by
  rw [homLerayProjPiece]; simp only [sum_apply, comp_apply, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm (j : ℤ) :
      homLittlewoodPaleyBlock (CVec d) φ j
          (post (toE d k) (fmult (lerayBlockSymbol d φ m k l) (post (projE d l) u))) =
        post (toE d k) (fmult ((lerayBlockSymbol d φ m k l : Euc d → ℂ) *
          fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (post (projE d l) u)) := by
    rw [homLittlewoodPaleyBlock_apply, ← post_fmult,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (lerayBlockSymbol d φ m k l).hasTemperateGrowth
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
  simp_rw [hterm, ← map_sum, ← sum_apply, ← fourierMultiplierCLM_sum ℂ fun j _ ↦
    (lerayBlockSymbol d φ m k l).hasTemperateGrowth.mul
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
  have hsym : (fun ξ : Euc d ↦ ∑ j ∈ Finset.Icc (m - L) (m + L),
        ((lerayBlockSymbol d φ m k l : Euc d → ℂ) *
          fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ξ) =
      lerayBlockSymbol d φ m k l := by
    funext ξ; simp only [Pi.mul_apply, lerayBlockSymbol_apply]
    have h1 : ∑ j ∈ Finset.Icc (m - L) (m + L),
          (φ.littlewoodPaley m ξ : ℂ) * lerayMatrixSymbol d k l ξ *
            (φ.littlewoodPaley j ξ : ℂ) =
        (∑ j ∈ Finset.Icc (m - L) (m + L),
          (φ.littlewoodPaley m ξ : ℂ) * (φ.littlewoodPaley j ξ : ℂ)) *
          lerayMatrixSymbol d k l ξ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        ∑ j ∈ Finset.Icc (m - L) (m + L), φ.littlewoodPaley m ξ * φ.littlewoodPaley j ξ =
          φ.littlewoodPaley m ξ := by
      by_cases h0 : φ.littlewoodPaley m ξ = 0
      · rw [h0]; simp
      · have hξ0 : ξ ≠ 0 := by
          rintro rfl; exact h0 (φ.littlewoodPaley_eq_zero_of_norm_le
            (by rw [norm_zero]; exact (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le))
        have hsum := ((φ.hasSum_littlewoodPaley hξ0).mul_left (φ.littlewoodPaley m ξ)).tsum_eq
        rw [mul_one] at hsum
        conv_rhs =>
          rw [← hsum, tsum_eq_sum (L := .unconditional ℤ)
            (s := Finset.Icc (m - L) (m + L)) fun j hj ↦ by
              rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
              rcases hj with h | h
              · rw [mul_comm]; exact hL₂ j m (by omega) ξ
              · exact hL₂ m j (by omega) ξ]
    rw [h1]; simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum, h2]
  rw [hsym]

/-- **Block compatibility of `homLerayProj`:** `\dot{Δ}ₘ (ℙ_h u) = Pₘ u`. -/
theorem homLittlewoodPaleyBlock_homLerayProj (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) (m : ℤ) :
    homLittlewoodPaleyBlock (CVec d) φ m (homLerayProj d φ u) = homLerayProjPiece d φ m u := by
  have hlim := ((map_continuous (homLittlewoodPaleyBlock (CVec d) φ m)).tendsto
    (homLerayProj d φ u)).comp (tendsto_homLerayProj_partialSum d φ hs hu)
  obtain ⟨L₁, hL₁⟩ := homLittlewoodPaleyBlock_homLerayProjPiece_eq_zero d φ φ
  obtain ⟨L₂, hL₂⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  set L : ℕ := max L₁ L₂
  have hev : ∀ᶠ N : ℕ in atTop,
      homLittlewoodPaleyBlock (CVec d) φ m (homLerayProjPartialSum d φ N u) =
        homLerayProjPiece d φ m u := by
    refine eventually_atTop.2 ⟨m.natAbs + L, fun N hN ↦ ?_⟩
    rw [homLerayProjPartialSum_def, sum_apply, map_sum]
    have hsub : Finset.Icc (m - L) (m + L) ⊆ Finset.Icc (-(N : ℤ)) N := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj ⊢; omega
    have hzero : ∀ j ∈ Finset.Icc (-(N : ℤ)) N, j ∉ Finset.Icc (m - L) (m + L) →
        homLittlewoodPaleyBlock (CVec d) φ m (homLerayProjPiece d φ j u) = 0 := fun j _ hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      have hL₁L : (L₁ : ℤ) ≤ L := by exact_mod_cast le_max_left L₁ L₂
      have habs : (L₁ : ℤ) ≤ |m - j| := hL₁L.trans (by
        rcases hj with h | h <;> [rw [abs_of_pos (by omega)]; rw [abs_of_neg (by omega)]] <;> omega)
      exact congrFun (congrArg DFunLike.coe (hL₁ j m habs)) u
    rw [← Finset.sum_subset hsub hzero]
    have hswap (j : ℤ) : homLittlewoodPaleyBlock (CVec d) φ m (homLerayProjPiece d φ j u) =
        homLittlewoodPaleyBlock (CVec d) φ j (homLerayProjPiece d φ m u) := by
      rw [homLerayProjPiece, homLerayProjPiece]
      simp only [sum_apply, comp_apply, map_sum, homLittlewoodPaleyBlock_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← post_fmult (toE d k), ← post_fmult (toE d k),
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (lerayBlockSymbol d φ j k l).hasTemperateGrowth
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley m),
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (lerayBlockSymbol d φ m k l).hasTemperateGrowth
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
      rw [show (lerayBlockSymbol d φ j k l : Euc d → ℂ) *
            (fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ)) =
          (lerayBlockSymbol d φ m k l : Euc d → ℂ) *
            fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) from
        funext fun ξ ↦ by simp only [Pi.mul_apply, lerayBlockSymbol_apply]; ring]
    simp_rw [hswap]
    exact sum_Icc_homLittlewoodPaleyBlock_homLerayProjPiece d φ hL₂ (le_max_right L₁ L₂) m u
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- **Boundedness of `homLerayProj` on `\dot{B}^s_{p,q}`:** whenever `s < d / p` or
`s = d / p ∧ q = 1`, `homLerayProj d φ` maps `\dot{B}^s_{p,q}` into `\dot{B}^s_{p,q}` with
`‖ℙ_h u‖_{\dot{B}^s_{p,q}} ≤ C ‖u‖_{\dot{B}^s_{p,q}}`. -/
theorem exists_homBesovSeminorm_homLerayProj_le (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(Euc d, CVec d)}, u.MemHomBesov φ s p q →
      (homLerayProj d φ u).MemHomBesov φ s p q ∧
        homBesovSeminorm φ s p q (homLerayProj d φ u) ≤ C * homBesovSeminorm φ s p q u := by
  obtain ⟨L, hL⟩ := homLerayProjPiece_eq_sum_Icc d φ
  obtain ⟨C₀, _, hP⟩ := exists_homLerayProjPiece_eq_and_norm_le d φ
  set K : ℝ := C₀ * (2 : ℝ) ^ (|s| * L)
  refine ⟨K * (2 * L + 1), by positivity, fun {u} hu ↦ ?_⟩
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  choose g hg hgn using fun j k : ℤ ↦ hP (p := p) j (f k)
  set f' : ℤ → Lp (CVec d) p (volume : Measure (Euc d)) :=
    fun j ↦ ∑ k ∈ Finset.Icc (j - L) (j + L), g j k
  have hf' (j : ℤ) : homLittlewoodPaleyBlock (CVec d) φ j (homLerayProj d φ u) = f' j := by
    rw [homLittlewoodPaleyBlock_homLerayProj d φ hs hu j, hL j u, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k, hg j k]
  have hle (j : ℤ) : (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤
      K * ∑ δ ∈ Finset.Icc (-(L : ℤ)) L,
        (2 : ℝ) ^ (s * ((j + δ : ℤ) : ℝ)) * ‖f (j + δ)‖ := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (s * j) * ‖g j k‖ =
        ∑ δ ∈ Finset.Icc (-(L : ℤ)) L, (2 : ℝ) ^ (s * j) * ‖g j (j + δ)‖ :=
      Finset.sum_bij (fun k _ ↦ k - j) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun δ hδ ↦ ⟨j + δ, by rw [Finset.mem_Icc] at hδ ⊢; omega, by omega⟩)
        (fun k _ ↦ by rw [add_sub_cancel])
    rw [hshift]; refine Finset.sum_le_sum fun δ hδ ↦ ?_; rw [Finset.mem_Icc] at hδ
    have hpow := two_rpow_mul_le (a := s) (m := j) (j := j + δ)
      (by rw [show j - (j + δ) = -δ by ring, abs_neg]; exact abs_le.2 hδ)
    calc (2 : ℝ) ^ (s * j) * ‖g j (j + δ)‖
        ≤ ((2 : ℝ) ^ (|s| * L) * (2 : ℝ) ^ (s * ((j + δ : ℤ) : ℝ))) *
            (C₀ * ‖f (j + δ)‖) := by gcongr; exact hgn j (j + δ)
      _ = K * ((2 : ℝ) ^ (s * ((j + δ : ℤ) : ℝ)) * ‖f (j + δ)‖) := by simp only [K]; ring
  have hmemδ (δ : ℤ) :
      Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * ((j + δ : ℤ) : ℝ)) * ‖f (j + δ)‖) q := by
    simpa only [Set.indicator_univ, Function.comp_def] using
      hmem.indicator_comp (g := fun j : ℤ ↦ j + δ) (s := Set.univ) (add_left_injective δ).injOn
  set T : ℤ → lp (fun _ : ℤ ↦ ℝ) q := fun δ ↦ ⟨_, hmemδ δ⟩
  set b : lp (fun _ : ℤ ↦ ℝ) q := ⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖f j‖, hmem⟩
  have hT_norm (δ : ℤ) : ‖T δ‖ ≤ ‖b‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ) (add_left_injective δ).injOn
      fun _ ↦ by simp [T, b]
  have hmem' : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f' j‖) q :=
    ((Memℓp.finsetSum _ fun δ _ ↦ lp.memℓp (T δ)).const_mul K).mono fun j ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle j
  refine ⟨memHomBesov_iff.2 ⟨f', hf', hmem'⟩, ?_⟩
  set v : lp (fun _ : ℤ ↦ Lp (CVec d) p (volume : Measure (Euc d))) q :=
    ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j,
      hmem.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
  set v' : lp (fun _ : ℤ ↦ Lp (CVec d) p (volume : Measure (Euc d))) q :=
    ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f' j,
      hmem'.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
  rw [homBesovSeminorm_eq_norm_of_forall (v := v') fun j ↦
      (Lp.toTemperedDistribution_smul _ (f' j)).trans (by rw [hf' j]),
    homBesovSeminorm_eq_norm_of_forall (v := v) fun j ↦
      (Lp.toTemperedDistribution_smul _ (f j)).trans (by rw [hf j])]
  set w : lp (fun _ : ℤ ↦ ℝ) q := ∑ δ ∈ Finset.Icc (-(L : ℤ)) L, T δ
  have hbv : ‖b‖ ≤ ‖v‖ := lp.norm_mono hq fun j ↦ by
    change ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖ ≤ ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hcard : ((Finset.Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℤ) = 2 * L + 1)
  calc ‖v'‖ ≤ ‖K • w‖ := lp.norm_mono hq fun j ↦ by
        change ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f' j‖ ≤ ‖(K • w) j‖
        rw [norm_smul, Complex.norm_of_nonneg (by positivity), lp.coeFn_smul, Pi.smul_apply,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hwj : ‖w j‖ = ∑ δ ∈ Finset.Icc (-(L : ℤ)) L, T δ j := by
          simp only [w, lp.coeFn_sum, Finset.sum_apply]
          exact Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        rw [hwj]; exact hle j
    _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ K * ∑ δ ∈ Finset.Icc (-(L : ℤ)) L, ‖T δ‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ K * ∑ _δ ∈ Finset.Icc (-(L : ℤ)) L, ‖b‖ := by gcongr with δ; exact hT_norm δ
    _ = K * (2 * L + 1) * ‖b‖ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ K * (2 * L + 1) * ‖v‖ := by gcongr

/-- Membership of `homLerayProj d φ u` in `\dot{B}^s_{p,q}` whenever `s < d / p` or
`s = d / p ∧ q = 1`. -/
theorem memHomBesov_homLerayProj (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    (homLerayProj d φ u).MemHomBesov φ s p q :=
  ((exists_homBesovSeminorm_homLerayProj_le d φ s hs).choose_spec.2 hu).1

/-- **Realization at infinity of `homLerayProj d φ u`:** whenever `s < d / p` or
`s = d / p ∧ q = 1`, `homLerayProj d φ u` belongs to `\mathcal{S}'_h`. -/
theorem isHomRealized_homLerayProj (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    IsHomRealized φ (homLerayProj d φ u) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : homLerayProj 0 φ u = 0 := tendsto_nhds_unique
      (tendsto_homLerayProj_partialSum 0 φ hs hu)
      (tendsto_const_nhds.congr fun N ↦ by simp [homLerayProjPartialSum, homLerayProjPiece])
    rw [h0]; exact IsHomRealized.zero
  obtain ⟨w, hw, hsum_neg, -⟩ :=
    exists_homLerayProjPiece_top_bound (Nat.pos_of_ne_zero hd) φ hs hu
  obtain ⟨C_S, _, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := CVec d) φ
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (φ.rOut / (φ.rIn / 2)) (one_lt_two (α := ℝ))
  have hL₀' : φ.rOut ≤ 2 ^ L₀ * (φ.rIn / 2) := ((div_lt_iff₀ (half_pos φ.rIn_pos)).1 hL₀).le
  have hvan (J j : ℤ) (hJj : J + (L₀ : ℤ) + 1 ≤ j) :
      homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ j u) = 0 := by
    have htgJ : (fun ξ : Euc d ↦ (φ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
      ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero J two_ne_zero))).comp_left
        Complex.ofReal_zero).hasTemperateGrowth
        (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))
    rw [homLerayProjPiece]; simp only [sum_apply, comp_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [homLowFreqCutoff_apply, ← post_fmult, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (lerayBlockSymbol d φ j k l).hasTemperateGrowth htgJ]
    have hzero : ((lerayBlockSymbol d φ j k l : Euc d → ℂ) *
        fun ξ ↦ (φ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) = 0 := by
      funext ξ; simp only [Pi.mul_apply, lerayBlockSymbol_apply, Pi.zero_apply]
      by_cases hle : ‖ξ‖ ≤ (2 : ℝ) ^ (j - 1) * φ.rIn
      · rw [φ.littlewoodPaley_eq_zero_of_norm_le hle, Complex.ofReal_zero, zero_mul, zero_mul]
      · have hgt : (2 : ℝ) ^ J * φ.rOut ≤ ‖ξ‖ := by
          refine (mul_le_mul_of_nonneg_left hL₀' (zpow_nonneg zero_le_two _)).trans ?_
          rw [← mul_assoc, ← zpow_natCast (2 : ℝ) L₀, ← zpow_add₀ two_ne_zero,
            show (2 : ℝ) ^ (J + (L₀ : ℤ)) * (φ.rIn / 2) =
              (2 : ℝ) ^ (J + (L₀ : ℤ) - 1) * φ.rIn by rw [zpow_sub_one₀ two_ne_zero]; ring]
          exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega))
            φ.rIn_pos.le).trans (not_le.1 hle).le
        have hsc : φ.rOut ≤ ‖((2 : ℝ) ^ J)⁻¹ • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
            le_inv_mul_iff₀ (zpow_pos two_pos _)]
          exact mul_comm ((2 : ℝ) ^ J) φ.rOut ▸ hgt
        rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using hsc),
          Complex.ofReal_zero, mul_zero]
    rw [hzero, show (0 : Euc d → ℂ) = fun _ ↦ (0 : ℂ) from rfl,
      fourierMultiplierCLM_const, zero_smul, zero_apply, map_zero]
  intro ψ; rw [Metric.tendsto_nhds]; intro ε hε
  set C_tot : ℝ := (∫ x : Euc d, ‖ψ x‖) * C_S
  have htail : Tendsto (fun K : ℕ ↦ C_tot * ∑' n : ℕ, ‖w (-((n + K : ℕ) : ℤ) - 1)‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Nat.cast_add] using
      (tendsto_sum_nat_add fun n : ℕ ↦ ‖w (-(n : ℤ) - 1)‖).const_mul C_tot
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htail ε hε)
  refine eventually_atBot.2 ⟨-(K₀ : ℤ) - L₀ - 1, fun J hJ ↦ ?_⟩
  set K : ℕ := (-J - L₀ - 1).toNat
  have hK_eq : (K : ℤ) = -J - L₀ - 1 := Int.toNat_of_nonneg (by omega)
  have hlim_SJ : Tendsto (fun N : ℕ ↦
      homLowFreqCutoff (CVec d) φ J (homLerayProjPartialSum d φ N u) ψ)
      atTop (𝓝 (homLowFreqCutoff (CVec d) φ J (homLerayProj d φ u) ψ)) :=
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((map_continuous (homLowFreqCutoff (CVec d) φ J)).tendsto _).comp
        (tendsto_homLerayProj_partialSum d φ hs hu))) ψ
  have hev_SJ : ∀ᶠ N : ℕ in atTop,
      homLowFreqCutoff (CVec d) φ J (homLerayProjPartialSum d φ N u) ψ =
        ∑ n ∈ Finset.Ico K N,
          homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ (-((n : ℤ) + 1)) u) ψ := by
    refine eventually_atTop.2 ⟨K, fun N hKN ↦ ?_⟩
    rw [homLerayProjPartialSum_def, sum_apply, map_sum,
      sum_Icc_int_eq_nat_add_neg (fun j ↦ homLowFreqCutoff (CVec d) φ J
        (homLerayProjPiece d φ j u)) N, add_apply, sum_apply, sum_apply]
    have hpos0 : ∑ n ∈ Finset.range (N + 1),
        homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ n u) ψ = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hvan J n (by omega), zero_apply]
    have hneg0 : ∑ n ∈ Finset.range N,
        homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ (-((n : ℤ) + 1)) u) ψ =
        ∑ n ∈ Finset.Ico K N,
          homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ (-((n : ℤ) + 1)) u) ψ :=
      (Finset.sum_subset (fun _ hn ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hn).2)
        fun n hn hnI ↦ by
        rw [Finset.mem_range] at hn; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnI
        rcases hnI with hlt | hge
        · rw [hvan J (-((n : ℤ) + 1)) (by omega), zero_apply]
        · exact absurd hn hge.not_gt).symm
    rw [hpos0, zero_add, hneg0]
  have hnorm_term (n : ℕ) :
      ‖homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ (-((n : ℤ) + 1)) u) ψ‖ ≤
        C_tot * ‖w (-((n : ℤ) + 1))‖ := by
    obtain ⟨g, hg, hgn⟩ := hS (p := ∞) J (w (-(n : ℤ) - 1))
    rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega, hw (-(n : ℤ) - 1), hg]
    exact (norm_toTemperedDistribution_top_apply_le g ψ).trans
      ((mul_le_mul_of_nonneg_left hgn (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq
        (by simp only [C_tot]; ring))
  have hsum_Ico : ∀ N ≥ K,
      ‖∑ n ∈ Finset.Ico K N,
        homLowFreqCutoff (CVec d) φ J (homLerayProjPiece d φ (-((n : ℤ) + 1)) u) ψ‖ ≤
        C_tot * ∑' n : ℕ, ‖w (-((n + K : ℕ) : ℤ) - 1)‖ := by
    intro N hKN
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hnorm_term n).trans ?_)
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbij : ∑ n ∈ Finset.Ico K N, ‖w (-((n : ℤ) + 1))‖ =
        ∑ m ∈ Finset.range (N - K), ‖w (-((m + K : ℕ) : ℤ) - 1)‖ :=
      Finset.sum_bij (fun n _ ↦ n - K)
        (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega)
        (fun _ hn₁ _ hn₂ h ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
        (fun m hm ↦
          ⟨m + K, by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega, by omega⟩)
        (fun n hn ↦ by
          rw [Finset.mem_Ico] at hn; congr 2; push_cast [Nat.sub_add_cancel hn.1]; ring)
    rw [hbij]
    exact (by simpa only [Function.comp_def, Nat.cast_add] using
      hsum_neg.comp_injective (fun m₁ m₂ (h : m₁ + K = m₂ + K) ↦ by omega) :
        Summable fun m : ℕ ↦ ‖w (-((m + K : ℕ) : ℤ) - 1)‖).sum_le_tsum _
      fun _ _ ↦ norm_nonneg _
  have hle_tail : ‖homLowFreqCutoff (CVec d) φ J (homLerayProj d φ u) ψ‖ ≤
      C_tot * ∑' n : ℕ, ‖w (-((n + K : ℕ) : ℤ) - 1)‖ :=
    le_of_tendsto hlim_SJ.norm
      ((hev_SJ.and (eventually_atTop.2 ⟨K, hsum_Ico⟩)).mono fun N ⟨h1, _⟩ ↦ by rwa [h1])
  have htail_lt := hK₀ K (by omega)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at htail_lt
  rw [dist_zero_right]; exact hle_tail.trans_lt htail_lt

private lemma eq_of_isHomRealized_of_homBlock_eq {d : ℕ} {φ : ContDiffBump (0 : Euc d)}
    {u v : 𝓢'(Euc d, CVec d)} (hu : IsHomRealized φ u) (hv : IsHomRealized φ v)
    (hblk : ∀ m : ℤ, homLittlewoodPaleyBlock (CVec d) φ m u =
      homLittlewoodPaleyBlock (CVec d) φ m v) : u = v :=
  ContinuousLinearMap.ext fun ψ ↦ tendsto_nhds_unique
    ((tendsto_homBesovPartialSum_of_isHomRealized hu ψ).congr fun N ↦ by
      simp only [homBesovPartialSum_def, sum_apply, hblk])
    (tendsto_homBesovPartialSum_of_isHomRealized hv ψ)

/-- **Divergence-freeness of `homLerayProj`:** `div (ℙ_h u) = 0`. -/
theorem homLerayProj_div_eq_zero (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    distDiv d (homLerayProj d φ u) = 0 := by
  have hlim := ((map_continuous (distDiv d)).tendsto (homLerayProj d φ u)).comp
    (tendsto_homLerayProj_partialSum d φ hs hu)
  have hzero : ∀ N : ℕ, distDiv d (homLerayProjPartialSum d φ N u) = 0 := fun N ↦ by
    rw [homLerayProjPartialSum_def, sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ distDiv_homLerayProjPiece_eq_zero d φ j u
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N ↦ (hzero N).symm)

private lemma homLittlewoodPaleyBlock_homLerayProjPiece_comm (d : ℕ)
    (φ : ContDiffBump (0 : Euc d)) (j m : ℤ) (w : 𝓢'(Euc d, CVec d)) :
    homLittlewoodPaleyBlock (CVec d) φ j (homLerayProjPiece d φ m w) =
      homLerayProjPiece d φ m (homLittlewoodPaleyBlock (CVec d) φ j w) := by
  rw [homLerayProjPiece]
  simp only [sum_apply, comp_apply, map_sum, homLittlewoodPaleyBlock_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← post_fmult (toE d k), post_fmult (projE d l),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (lerayBlockSymbol d φ m k l).hasTemperateGrowth
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (lerayBlockSymbol d φ m k l).hasTemperateGrowth, mul_comm]

private lemma homLerayProjPiece_homLerayProj (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) (m : ℤ) :
    homLerayProjPiece d φ m (homLerayProj d φ u) = homLerayProjPiece d φ m u := by
  obtain ⟨L₂, hL₂⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  rw [← sum_Icc_homLittlewoodPaleyBlock_homLerayProjPiece d φ hL₂ le_rfl m
    (homLerayProj d φ u)]
  calc ∑ j ∈ Finset.Icc (m - L₂) (m + L₂),
        homLittlewoodPaleyBlock (CVec d) φ j (homLerayProjPiece d φ m (homLerayProj d φ u))
      = ∑ j ∈ Finset.Icc (m - L₂) (m + L₂),
          homLittlewoodPaleyBlock (CVec d) φ j (homLerayProjPiece d φ m u) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [homLittlewoodPaleyBlock_homLerayProjPiece_comm,
            homLittlewoodPaleyBlock_homLerayProj d φ hs hu j,
            homLerayProjPiece_compL_homLerayProjPiece]
    _ = homLerayProjPiece d φ m u :=
        sum_Icc_homLittlewoodPaleyBlock_homLerayProjPiece d φ hL₂ le_rfl m u

/-- **Idempotence of `homLerayProj`:** `ℙ_h (ℙ_h u) = ℙ_h u`. -/
theorem homLerayProj_idem (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hu : u.MemHomBesov φ s p q) :
    homLerayProj d φ (homLerayProj d φ u) = homLerayProj d φ u :=
  have hmem₁ := memHomBesov_homLerayProj d φ hs hu
  eq_of_isHomRealized_of_homBlock_eq (isHomRealized_homLerayProj d φ hs hmem₁)
    (isHomRealized_homLerayProj d φ hs hu) fun m ↦ by
      rw [homLittlewoodPaleyBlock_homLerayProj d φ hs hmem₁ m,
        homLittlewoodPaleyBlock_homLerayProj d φ hs hu m,
        homLerayProjPiece_homLerayProj d φ hs hu m]

private lemma homLerayProjPiece_eq_block_of_distDiv_eq_zero (d : ℕ)
    (φ : ContDiffBump (0 : Euc d)) (m : ℤ) {u : 𝓢'(Euc d, CVec d)} (hdiv : distDiv d u = 0) :
    homLerayProjPiece d φ m u = homLittlewoodPaleyBlock (CVec d) φ m u := by
  have hdecomp : u = ∑ k : Fin d, post (toE d k) (post (projE d k) u) := by
    refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ ?_
    change (u ψ).ofLp i =
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (CVec d) ψ
        (∑ k : Fin d, post (toE d k) (post (projE d k) u))).ofLp i
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm (c : Fin d) :
        ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (CVec d) ψ
          (post (toE d c) (post (projE d c) u))).ofLp i) =
          if c = i then (u ψ).ofLp i else 0 := by
      change (toE d c (projE d c (u ψ))).ofLp i = _
      simp [toE, projE, PiLp.single_apply, eq_comm]; split_ifs with h <;> simp [h]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hblk_decomp : homLittlewoodPaleyBlock (CVec d) φ m u =
      ∑ k : Fin d, post (toE d k)
        (fmult (fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ)) (post (projE d k) u)) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [homLittlewoodPaleyBlock_apply, post_fmult]
  rw [← sub_eq_zero, homLerayProjPiece, sum_apply, hblk_decomp, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; simp only [sum_apply, comp_apply]
  have hrem :
      ∑ l : Fin d, post (toE d k) (fmult (lerayBlockSymbol d φ m k l) (post (projE d l) u)) -
          post (toE d k) (fmult (fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ)) (post (projE d k) u)) =
        post (toE d k) (fmult (divFactorSymbol d φ m k) (distDiv d u)) := by
    rw [distDiv, sum_apply, map_sum, ← map_sum, ← map_sub, ← map_sum]; congr 1
    have hk_sum : fmult (fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ)) (post (projE d k) u) =
        ∑ l : Fin d, if k = l then
          fmult (fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ)) (post (projE d l) u) else 0 := by
      simp [Finset.sum_ite_eq]
    simp_rw [comp_apply, hk_sum, ← Finset.sum_sub_distrib]
    rw [map_sum (fmult (divFactorSymbol d φ m k))]
    have hsub_mul (g₁ g₂ : Euc d → ℂ) (hg₁ : g₁.HasTemperateGrowth)
        (hg₂ : g₂.HasTemperateGrowth) (w : 𝓢'(Euc d, ℂ)) :
        fmult g₁ w - fmult g₂ w = fmult (g₁ - g₂) w := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (fmult g₂ w), ← smul_apply,
        ← fourierMultiplierCLM_smul hg₂, neg_one_smul, ← add_apply,
        ← fourierMultiplierCLM_add hg₁ hg₂.neg, ← sub_eq_add_neg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [LineDeriv.lineDerivOpCLM_apply, lineDeriv_eq_fourierMultiplierCLM, map_smul,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
        (divFactorSymbol d φ m k).hasTemperateGrowth, ← smul_apply,
      ← fourierMultiplierCLM_smul (by fun_prop)]
    have hdiv_sym (ξ : Euc d) :
        lerayBlockSymbol d φ m k l ξ - (if k = l then (φ.littlewoodPaley m ξ : ℂ) else 0) =
          ((2 * Real.pi * Complex.I) •
            ((fun ξ' ↦ (inner ℝ ξ' (EuclideanSpace.single l (1 : ℝ)) : ℂ)) *
              divFactorSymbol d φ m k)) ξ := by
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, lerayBlockSymbol_apply,
        lerayMatrixSymbol_eq_ofReal, divFactorSymbol_apply, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow]
      by_cases h0 : φ.littlewoodPaley m ξ = 0
      · rw [h0]; simp
      · have hξ0 : ξ ≠ 0 := fun h ↦ h0 <| h ▸ φ.littlewoodPaley_eq_zero_of_norm_le
          (by rw [norm_zero]; exact (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le)
        have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ0))
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'))
            Complex.I_ne_zero
        split_ifs <;> simp <;> field_simp <;> simp [Complex.I_sq] <;> ring
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      rw [hsub_mul _ _ (lerayBlockSymbol d φ m k k).hasTemperateGrowth
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley m)]
      congr 2; funext ξ; simpa only [Pi.sub_apply, ↓reduceIte] using hdiv_sym ξ
    · simp only [hkl, ↓reduceIte, sub_zero]
      congr 2; funext ξ; simpa only [hkl, ↓reduceIte, sub_zero] using hdiv_sym ξ
  rw [hrem, hdiv, map_zero, map_zero]

/-- **`homLerayProj` fixes divergence-free realized distributions:** if `u ∈ \mathcal{S}'_h`,
`u ∈ \dot{B}^s_{p,q}` with `s < d / p` or `s = d / p ∧ q = 1`, and `div u = 0`, then
`ℙ_h u = u`. -/
theorem homLerayProj_eq_self_of_div_eq_zero (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (d : ℝ) / p.toReal ∨ (s = (d : ℝ) / p.toReal ∧ q = 1))
    {u : 𝓢'(Euc d, CVec d)} (hreal : IsHomRealized φ u)
    (hu : u.MemHomBesov φ s p q) (hdiv : distDiv d u = 0) :
    homLerayProj d φ u = u :=
  eq_of_isHomRealized_of_homBlock_eq (isHomRealized_homLerayProj d φ hs hu) hreal fun m ↦ by
    rw [homLittlewoodPaleyBlock_homLerayProj d φ hs hu m,
      homLerayProjPiece_eq_block_of_distDiv_eq_zero d φ m hdiv]

private lemma fourier_toLp_toTemperedDistribution {d : ℕ}
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    𝓕 (u : 𝓢'(Euc d, CVec d)) = ((𝓕 u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
      𝓢'(Euc d, CVec d)) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := CVec d) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top).induction_on u (isClosed_eq
      (continuous_fourier.comp (Lp.toTemperedDistributionCLM (CVec d) volume 2).continuous)
      ((Lp.toTemperedDistributionCLM (CVec d) volume 2).continuous.comp
        (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).continuous)) fun ψ ↦
    ContinuousLinearMap.ext fun η ↦ by
      rw [SchwartzMap.toLpCLM_apply]
      change (𝓕 ((ψ.toLp 2 volume : Lp (CVec d) 2 volume) : 𝓢'(Euc d, CVec d))) η =
        ((𝓕 (ψ.toLp 2 volume) : Lp (CVec d) 2 volume) : 𝓢'(Euc d, CVec d)) η
      rw [Lp.fourier_toTemperedDistribution_apply (ψ.toLp 2 volume) ψ.integrable
          (ψ.coeFn_toLp 2 volume) η, SchwartzMap.toLp_fourier_eq, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae ((𝓕 ψ).coeFn_toLp 2 volume |>.mono fun x hx ↦ by
        dsimp only; rw [hx]; rfl)

private lemma homLittlewoodPaleyBlock_lerayProjL2 (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (m : ℤ) (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    homLittlewoodPaleyBlock (CVec d) φ m
        ((lerayProjL2 d u : Lp (CVec d) 2 (volume : Measure (Euc d))) : 𝓢'(Euc d, CVec d)) =
      homLerayProjPiece d φ m (u : 𝓢'(Euc d, CVec d)) := by
  have hF : 𝓕 (homLittlewoodPaleyBlock (CVec d) φ m
        ((lerayProjL2 d u : Lp (CVec d) 2 volume) : 𝓢'(Euc d, CVec d))) =
      𝓕 (homLerayProjPiece d φ m (u : 𝓢'(Euc d, CVec d))) := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, fourier_toLp_toTemperedDistribution]
    erw [smulLeftCLM_apply_apply]; rw [Lp.toTemperedDistribution_apply]
    have h1 (k l : Fin d) : Integrable (fun ξ : Euc d ↦
        (SchwartzMap.smulLeftCLM ℂ (lerayBlockSymbol d φ m k l : Euc d → ℂ) η) ξ •
          𝓕 u ξ) :=
      memLp_one_iff_integrable.1
        (((SchwartzMap.smulLeftCLM ℂ (lerayBlockSymbol d φ m k l : Euc d → ℂ) η).memLp 2
          volume).smul (Lp.memLp (𝓕 u)))
    have hint (k l : Fin d) : Integrable (fun ξ : Euc d ↦
        (lerayBlockSymbol d φ m k l ξ * η ξ * (𝓕 u ξ) l) •
          EuclideanSpace.single k (1 : ℂ)) := by
      have heq : (fun ξ : Euc d ↦ (lerayBlockSymbol d φ m k l ξ * η ξ * (𝓕 u ξ) l) •
            EuclideanSpace.single k (1 : ℂ)) =
          fun ξ : Euc d ↦ toE d k (projE d l
            ((SchwartzMap.smulLeftCLM ℂ (lerayBlockSymbol d φ m k l : Euc d → ℂ) η) ξ •
              𝓕 u ξ)) := by
        funext ξ; simp only [SchwartzMap.smulLeftCLM_apply_apply
          (lerayBlockSymbol d φ m k l).hasTemperateGrowth, smul_eq_mul,
          toSpanSingleton_apply, PiLp.proj_apply, PiLp.smul_apply, mul_assoc]
      rw [heq]; exact ((toE d k).comp (projE d l)).integrable_comp (h1 k l)
    have hae : (fun ξ : Euc d ↦
          (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley m ξ : ℂ)) η) ξ •
            𝓕 (lerayProjL2 d u) ξ) =ᵐ[volume]
        fun ξ : Euc d ↦ ∑ k : Fin d, ∑ l : Fin d,
          (lerayBlockSymbol d φ m k l ξ * η ξ * (𝓕 u ξ) l) •
            EuclideanSpace.single k (1 : ℂ) := by
      filter_upwards [fourier_lerayProjL2_apply_ae d u] with ξ hξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley m)]
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.single_apply]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [ite_true, hξ i, lerayBlockSymbol_apply, Finset.mul_sum, mul_one]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint k l]
    simp_rw [integral_finsetSum _ fun l _ ↦ hint _ l]
    change _ = (𝓕 (homLerayProjPiece d φ m (u : 𝓢'(Euc d, CVec d)))) η
    rw [homLerayProjPiece]; simp only [TemperedDistribution.fourier_apply, sum_apply, comp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change _ = toE d k ((𝓕 (fmult (lerayBlockSymbol d φ m k l)
      (post (projE d l) (u : 𝓢'(Euc d, CVec d))))) η)
    rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    erw [smulLeftCLM_apply_apply]
    change _ = toE d k (projE d l ((𝓕 (u : 𝓢'(Euc d, CVec d))) _))
    rw [fourier_toLp_toTemperedDistribution, Lp.toTemperedDistribution_apply,
      ← (projE d l).integral_comp_comm (h1 k l),
      ← (toE d k).integral_comp_comm ((projE d l).integrable_comp (h1 k l))]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply (lerayBlockSymbol d φ m k l).hasTemperateGrowth,
      smul_eq_mul, map_smul, PiLp.proj_apply, toSpanSingleton_apply, mul_assoc]
  exact (FourierTransform.fourierInv_fourier_eq _).symm.trans
    ((congrArg 𝓕⁻ hF).trans (FourierTransform.fourierInv_fourier_eq _))

/-- **Compatibility of `lerayProjL2` with `homLerayProj`** in positive dimension `0 < d`. -/
theorem lerayProjL2_eq_homLerayProj {d : ℕ} (hd : 0 < d) (φ : ContDiffBump (0 : Euc d))
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    ((lerayProjL2 d u : Lp (CVec d) 2 (volume : Measure (Euc d))) : 𝓢'(Euc d, CVec d)) =
      homLerayProj d φ (u : 𝓢'(Euc d, CVec d)) := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hu_mem := memHomBesov_zero_top_of_lp hd φ u
  exact eq_of_isHomRealized_of_homBlock_eq
    (IsHomRealized.of_lp (φ := φ) ENNReal.ofNat_ne_top (lerayProjL2 d u))
    (isHomRealized_homLerayProj d φ (Or.inl (by simp [hd])) hu_mem) fun m ↦ by
      rw [homLittlewoodPaleyBlock_lerayProjL2,
        homLittlewoodPaleyBlock_homLerayProj d φ (Or.inl (by simp [hd])) hu_mem]

private lemma homLittlewoodPaleyBlock_lerayProjLp (d : ℕ) (φ : ContDiffBump (0 : Euc d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) (m : ℤ)
    (v : Lp (CVec d) p (volume : Measure (Euc d))) :
    homLittlewoodPaleyBlock (CVec d) φ m
        ((lerayProjLp d p hp1 hp v : Lp (CVec d) p volume) : 𝓢'(Euc d, CVec d)) =
      homLerayProjPiece d φ m (v : 𝓢'(Euc d, CVec d)) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := CVec d) hp).induction_on v
    (isClosed_eq ((homLittlewoodPaleyBlock (CVec d) φ m).continuous.comp
      ((Lp.toTemperedDistributionCLM (CVec d) volume p).continuous.comp
        (lerayProjLp d p hp1 hp).continuous))
      ((homLerayProjPiece d φ m).continuous.comp
        (Lp.toTemperedDistributionCLM (CVec d) volume p).continuous)) fun ψ ↦ ?_
  have hdist : ((lerayProjLp d p hp1 hp (SchwartzMap.toLpCLM ℝ (CVec d) p volume ψ) :
        Lp (CVec d) p volume) : 𝓢'(Euc d, CVec d)) =
      ((lerayProjL2 d (ψ.toLp 2 volume) : Lp (CVec d) 2 volume) : 𝓢'(Euc d, CVec d)) := by
    refine ContinuousLinearMap.ext fun η ↦ ?_
    erw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ((lerayProjLp_toLp_ae_eq d p hp1 hp ψ).mono fun x hx ↦ ?_)
    dsimp only; rw [SchwartzMap.toLpCLM_apply, hx]
  have hpsi : ((SchwartzMap.toLpCLM ℝ (CVec d) p volume ψ : Lp (CVec d) p volume) :
        𝓢'(Euc d, CVec d)) =
      ((ψ.toLp 2 volume : Lp (CVec d) 2 volume) : 𝓢'(Euc d, CVec d)) := by
    rw [SchwartzMap.toLpCLM_apply, Lp.toTemperedDistribution_toLp_eq,
      Lp.toTemperedDistribution_toLp_eq]
  rw [hdist, hpsi, homLittlewoodPaleyBlock_lerayProjL2]

/-- **Compatibility of `lerayProjLp` (`1 < p < ∞`) with `homLerayProj`** in `0 < d`. -/
theorem lerayProjLp_eq_homLerayProj {d : ℕ} (hd : 0 < d) (φ : ContDiffBump (0 : Euc d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (u : Lp (CVec d) p (volume : Measure (Euc d))) :
    ((lerayProjLp d p hp1 hp u : Lp (CVec d) p (volume : Measure (Euc d))) : 𝓢'(Euc d, CVec d)) =
      homLerayProj d φ (u : 𝓢'(Euc d, CVec d)) := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hu_mem := memHomBesov_zero_top_of_lp hd φ u
  have hs : (0 : ℝ) < (d : ℝ) / p.toReal :=
    div_pos (Nat.cast_pos.2 hd) (ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp)
  refine eq_of_isHomRealized_of_homBlock_eq (IsHomRealized.of_lp (φ := φ) hp _)
    (isHomRealized_homLerayProj d φ (Or.inl hs) hu_mem) fun m ↦ ?_
  rw [homLittlewoodPaleyBlock_lerayProjLp d φ p hp1 hp m u,
    homLittlewoodPaleyBlock_homLerayProj d φ (Or.inl hs) hu_mem]

/-- **Idempotence of `lerayProjLp`:** `ℙ ∘L ℙ = ℙ` for `1 < p < ∞`. -/
@[simp] theorem lerayProjLp_compL_lerayProjLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) :
    lerayProjLp d p hp1 hp ∘L lerayProjLp d p hp1 hp = lerayProjLp d p hp1 hp := by
  ext1 u
  by_cases hd : d = 0
  · subst hd; exact Lp.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let φ : ContDiffBump (0 : Euc d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hs : (0 : ℝ) < (d : ℝ) / p.toReal :=
    div_pos (Nat.cast_pos.2 hd_pos) (ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp)
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  change ((lerayProjLp d p hp1 hp (lerayProjLp d p hp1 hp u) : Lp (CVec d) p volume) :
    𝓢'(Euc d, CVec d)) = ((lerayProjLp d p hp1 hp u : Lp (CVec d) p volume) : 𝓢'(Euc d, CVec d))
  rw [lerayProjLp_eq_homLerayProj hd_pos φ p hp1 hp, lerayProjLp_eq_homLerayProj hd_pos φ p hp1 hp,
    homLerayProj_idem d φ (Or.inl hs) (memHomBesov_zero_top_of_lp hd_pos φ u)]

/-- Applying `lerayProjLp` twice equals applying it once. -/
@[simp] theorem lerayProjLp_idem (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (u : Lp (CVec d) p (volume : Measure (Euc d))) :
    lerayProjLp d p hp1 hp (lerayProjLp d p hp1 hp u) = lerayProjLp d p hp1 hp u :=
  congrArg (fun T ↦ T u) (lerayProjLp_compL_lerayProjLp d p hp1 hp)

/-- Non-vacuity positive witness for `homLerayProj` in dimension `d ≥ 2`: there exist a radial
bump `φ` and a tempered distribution `u` such that `homLerayProj d φ u ≠ 0` and
`distDiv d (homLerayProj d φ u) = 0`. -/
theorem exists_homLerayProj_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ (φ : ContDiffBump (0 : Euc d)) (u : 𝓢'(Euc d, CVec d)),
      homLerayProj d φ u ≠ 0 ∧ distDiv d (homLerayProj d φ u) = 0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨u, hu0, hu_fix⟩ :=
    exists_lerayProjLp_pos hd 2 (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
  let φ : ContDiffBump (0 : Euc d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hu_dist : (u : 𝓢'(Euc d, CVec d)) ≠ 0 := fun h ↦
    hu0 (LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot (h.trans (map_zero _).symm))
  have hproj : homLerayProj d φ (u : 𝓢'(Euc d, CVec d)) = (u : 𝓢'(Euc d, CVec d)) := by
    rw [← lerayProjLp_eq_homLerayProj hd0 φ 2 (by norm_num) ENNReal.ofNat_ne_top u, hu_fix]
  exact ⟨φ, u, hproj.symm ▸ hu_dist,
    homLerayProj_div_eq_zero d φ (Or.inl (by simp [hd0])) (memHomBesov_zero_top_of_lp hd0 φ u)⟩

end TauCeti.PDE
