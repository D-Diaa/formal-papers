/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sRhsBounds
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Localization
import TauCeti.Topology.Instances.Matrix

/-!
# Core Tangential Chart Localization and Uniform `W^{4,s}` Step

Provides general `OrderedFinpartition` and chart-composition bounds of arbitrary order `k`,
chart-oscillation bounds for uniformly elliptic `C^{0,γ}` symmetric matrix fields, direct
application of the half-space Calderón–Zygmund estimate, and the uniform tangential `L^s`
fourth-order step on `halfBallOpen m r`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.MongeAmpere.Sb.ordPartCardMax`: combinatorial envelope bounding
  `Fintype.card (OrderedFinpartition j)` for all `j ≤ n`.
* `PaperLib.Analysis.PDE.MongeAmpere.Sb.chartHessianInvEucCLM`,
  `PaperLib.Analysis.PDE.MongeAmpere.Sb.chartHessianInvBaseCLM`,
  `PaperLib.Analysis.PDE.MongeAmpere.Sb.chartHessianInvEllipticityLower`: transported inverse
  chart matrix operator, frozen base operator, and lower ellipticity constant.
* `PaperLib.Analysis.PDE.MongeAmpere.Sb.halfSpaceCZConst`,
  `PaperLib.Analysis.PDE.MongeAmpere.Sb.halfSpaceCZDelta`: canonical half-space
  Calderón–Zygmund `L^s` constant and oscillation threshold.

## Main results

* `PaperLib.Analysis.PDE.MongeAmpere.Sb.norm_iteratedFDeriv_comp_chart_le_const`:
  arbitrary-order Faà di Bruno chart-composition bound in a `C^N` boundary chart.
* `PaperLib.Analysis.PDE.MongeAmpere.Sb.chartHessian_entry_osc_le`,
  `PaperLib.Analysis.PDE.MongeAmpere.Sb.exists_tangential_halfBall_chartHessian_inv_osc`:
  entrywise oscillation and small-oscillation half-ball radius for general uniformly elliptic
  `C^{0,γ}` symmetric matrix fields.
* `PaperLib.Analysis.PDE.MongeAmpere.Sb.halfSpaceCZ_lpNorm_le`,
  `PaperLib.Analysis.PDE.MongeAmpere.Sb.tangential_step_lpNorm_le`: localized half-space
  Calderón–Zygmund `L^s` estimates in chart coordinates.
* `PaperLib.Analysis.PDE.MongeAmpere.Sb.zpq_contDiffOn_and_bound`,
  `PaperLib.Analysis.PDE.MongeAmpere.Sb.tangential_snd_deriv_lpNorm_unif_aux`: regularity and
  uniform tangential `L^s` fourth-order chart bound.

## References

* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of
  elliptic partial differential equations satisfying general boundary conditions. I*, Comm. Pure
  Appl. Math. **12** (1959), no. 4, 623–727, `doi:10.1002/cpa.3160120405`.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second
  order elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math.
  **155** (1985), 261–301, `doi:10.1007/bf02392544`.
* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic
  Systems, Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012,
  `doi:10.1007/978-88-7642-443-4`.
* V. G. Maz'ya and S. V. Poborchi, *Differentiable Functions on Bad Domains*, World
  Scientific, 1998, `doi:10.1142/3197`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_isSymm)
open TauCeti
  (exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace)
open TauCeti.PDE
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.PDE.MongeAmpere.Sb

section CoreHelpers

/-- Maximum cardinality among `OrderedFinpartition j` for `j ≤ n`. -/
@[expose] def ordPartCardMax (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j ↦ Fintype.card (OrderedFinpartition j)

/-- Monotonicity of `ordPartCardMax` in the cutoff order `n`. -/
@[gcongr]
lemma ordPartCardMax_mono {m n : ℕ} (hmn : m ≤ n) :
    ordPartCardMax m ≤ ordPartCardMax n :=
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))

/-- Base value `ordPartCardMax 0 = 1`. -/
@[simp]
lemma ordPartCardMax_zero : ordPartCardMax 0 = 1 := by
  simp [ordPartCardMax]

/-- Every `k ≤ n` satisfies `Fintype.card (OrderedFinpartition k) ≤ ordPartCardMax n`. -/
lemma ordPartCard_le_max {k n : ℕ} (hk : k ≤ n) :
    Fintype.card (OrderedFinpartition k) ≤ ordPartCardMax n :=
  Finset.le_sup (f := fun j ↦ Fintype.card (OrderedFinpartition j))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- Transported inverse chart matrix operator on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
@[expose] def chartHessianInvEucCLM {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  (eucSplitEquiv m).toContinuousLinearMap ∘L
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (chartHessian H Φ ((eucSplitEquiv m).symm z))⁻¹ :
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
    (eucSplitEquiv m).symm.toContinuousLinearMap

/-- Frozen constant-coefficient inverse chart operator evaluated at the interior reference point
`(r / 2) • EuclideanSpace.single 0 1`. -/
@[expose] def chartHessianInvBaseCLM {m : ℕ}
    (H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (r : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  chartHessianInvEucCLM H Φ
    (eucSplitEquiv m ((r / 2) • EuclideanSpace.single 0 (1 : ℝ)))

/-- Lower ellipticity constant `(Lam_H * c.L ^ 2)⁻¹` for the inverse pulled-back matrix field. -/
@[expose] def chartHessianInvEllipticityLower {m : ℕ} {N : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m N Ω x₀) (Lam_H : ℝ) : ℝ :=
  (Lam_H * c.L ^ 2)⁻¹

/-- Canonical half-space Calderón–Zygmund `L^s` constant `C_CZ` on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
def halfSpaceCZConst (m : ℕ) (s : ℝ≥0∞) (hs : 1 < s) (hs_top : s ≠ ⊤) : ℝ≥0 :=
  have : Fact (1 ≤ s) := ⟨hs.le⟩
  (exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
    (E := EuclideanSpace ℝ (Fin m)) (p := s) hs hs_top).choose

/-- Canonical half-space Calderón–Zygmund oscillation threshold `δ_CZ > 0` on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
def halfSpaceCZDelta (m : ℕ) (s : ℝ≥0∞) (hs : 1 < s) (hs_top : s ≠ ⊤) : ℝ :=
  have : Fact (1 ≤ s) := ⟨hs.le⟩
  (exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
    (E := EuclideanSpace ℝ (Fin m)) (p := s) hs hs_top).choose_spec.choose

/-- Positivity of the canonical half-space Calderón–Zygmund oscillation threshold. -/
lemma halfSpaceCZDelta_pos (m : ℕ) (s : ℝ≥0∞) (hs : 1 < s) (hs_top : s ≠ ⊤) :
    0 < halfSpaceCZDelta m s hs hs_top := by
  have : Fact (1 ≤ s) := ⟨hs.le⟩
  exact
    (exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
      (E := EuclideanSpace ℝ (Fin m)) (p := s) hs hs_top).choose_spec.choose_spec.1

/-- Canonical localized half-space Calderón–Zygmund `L^s` estimate on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
lemma halfSpaceCZ_lpNorm_le (m : ℕ) (s : ℝ≥0∞) [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    (a : ℝ)
    {A₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {lam : ℝ} (hlam : 0 < lam) (hA₀ : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ)
    {Omega U : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hΩU : (Omega : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩ U =
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) a :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩ U)
    {zeta : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ} {M₁ M₂ : ℝ}
    (hζ_cd : ContDiff ℝ ∞ zeta) (hζ_cpt : HasCompactSupport zeta) (hζ_sub : tsupport zeta ⊆ U)
    (hζ_M₁ : ∀ x, ‖∇ zeta x‖ ≤ M₁) (hζ_M₂ : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂)
    {A : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {ε Λ : ℝ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Omega : Set _)))
    (hε : ε ≤ halfSpaceCZDelta m s hs hs_top * lam)
    (hA_osc : ∀ᵐ x ∂volume.restrict (Omega : Set _), x ∈ tsupport zeta → ‖A x - A₀‖ ≤ ε)
    (hΛ : 0 ≤ Λ)
    (hA_bnd : ∀ᵐ x ∂volume.restrict (Omega : Set _), x ∈ tsupport zeta → ‖A x‖ ≤ Λ)
    (u : TauCeti.Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) Omega s 2)
    (f : Lp ℝ s ((volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))).restrict Omega))
    (hv : ∃ v : TauCeti.W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) Omega s,
      TauCeti.W1p.value (v : TauCeti.W1p volume Omega s) =ᵐ[volume.restrict (Omega : Set _)]
        fun x ↦ zeta x * TauCeti.Wkp.value 2 u x)
    (hpde : ∀ᵐ x ∂volume.restrict (Omega : Set _),
      TauCeti.traceCLM ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (A x ∘L TauCeti.Wkp.iteratedGradient 1 u x) = f x) :
    lpNorm (fun x ↦ zeta x • TauCeti.Wkp.iteratedGradient 1 u x) s
        (volume.restrict (Omega : Set _)) ≤
      (halfSpaceCZConst m s hs hs_top : ℝ) / lam *
          lpNorm (fun x ↦ zeta x * f x) s (volume.restrict (Omega : Set _)) +
        ((halfSpaceCZConst m s hs hs_top : ℝ) / lam *
            Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) * Λ + 1) *
          (2 * M₁ * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ +
            M₂ * ‖TauCeti.Wkp.value 2 u‖) := by
  exact
    (exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
      (E := EuclideanSpace ℝ (Fin m)) (p := s) hs hs_top).choose_spec.choose_spec.2
      a hlam hA₀ hΩU hζ_cd hζ_cpt hζ_sub hζ_M₁ hζ_M₂ hA_meas hε hA_osc hΛ hA_bnd u f hv hpde

private lemma eucSplit_measurePreserving_halfBall (m : ℕ) (r : ℝ) :
    MeasurePreserving (eucSplitEquiv m).symm
      (volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))))
      (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  have hpre : (eucSplitEquiv m).symm ⁻¹'
      (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by
    ext z; exact mem_halfBallEuc_iff.symm
  have hmp := (eucSplitEquiv m).symm.measurePreserving.restrict_preimage
    (halfBallOpen m r).isOpen.measurableSet
  rwa [hpre] at hmp

private lemma eLpNorm_comp_eucSplit_symm {F : Type*} [NormedAddCommGroup F] (m : ℕ) (r : ℝ)
    {s : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hf : AEStronglyMeasurable f
      (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))))) :
    eLpNorm (fun z ↦ f ((eucSplitEquiv m).symm z)) s
        (volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) =
      eLpNorm f s (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
  eLpNorm_comp_measurePreserving hf (eucSplit_measurePreserving_halfBall m r)

private lemma chartHessian_inv_bounds_of_matrix {m : ℕ} {N : WithTop ℕ∞}
    (h1N : (1 : WithTop ℕ∞) ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω H lam_H Lam_H)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) :
    let M := chartHessian H c.Φ y
    (∀ i j : Fin (m + 1), |M⁻¹ i j| ≤ c.L' ^ 2 / lam_H) ∧
      chartHessianInvEllipticityLower c Lam_H ≤ M⁻¹ 0 0 ∧
      (M * M⁻¹ = 1 ∧ M⁻¹ * M = 1) := by
  intro M
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hM_ell : UniformlyEllipticOn (halfBall 0 0 c.R)
      (chartHessian H c.Φ) (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic h1N c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps))
  have hM_symm : ∀ w ∈ halfBall 0 0 c.R, (chartHessian H c.Φ w).IsSymm := fun w hw ↦
    chartHessian_isSymm c.Φ (hH_symm _ (hmaps hw))
  have hMinv_ell := uniformlyEllipticOn_inv_of_symm hM_ell hM_symm
  have hy_ell := (uniformlyEllipticOn_iff.1 hM_ell).2.2 hy
  have hy_inv_ell := (uniformlyEllipticOn_iff.1 hMinv_ell).2.2 hy
  have hdet_ne : M.det ≠ 0 := by
    have hpos : 0 < lam_H / c.L' ^ 2 :=
      div_pos hlam (pow_pos (lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.2) 2)
    have hq := hy_ell.1
    by_contra h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let vE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
    have hzero := hq vE
    have hmul : v ⬝ᵥ (M *ᵥ v) = 0 := by simp [hv0]
    rw [Matrix.toQuadraticForm'_apply] at hzero
    change lam_H / c.L' ^ 2 * ‖vE‖ ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) at hzero
    rw [hmul] at hzero
    have hvn : 0 < ‖vE‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hvE_ne)
    linarith [mul_pos hpos hvn]
  refine ⟨fun i j ↦ ?_, ?_,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet_ne),
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet_ne)⟩
  · have hup := hy_inv_ell.2 (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hdot : (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ))) ⬝ᵥ
        (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) = M⁻¹ i j := by
      simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
    rw [hdot, hi, hj, mul_one, mul_one, inv_div] at hup
    exact hup
  · have hlo := hy_inv_ell.1 (EuclideanSpace.single 0 (1 : ℝ))
    have h0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hdot : (WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) ⬝ᵥ
        (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) = M⁻¹ 0 0 := by
      simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
    rw [Matrix.toQuadraticForm'_apply] at hlo
    change chartHessianInvEllipticityLower c Lam_H *
        ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 ≤
      (WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) ⬝ᵥ
        (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) at hlo
    rwa [hdot, h0, one_pow, mul_one] at hlo

private lemma continuousOn_chartHessian_inv_of_matrix {m : ℕ} {N : WithTop ℕ∞}
    (h2N : (2 : WithTop ℕ∞) ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH_cont : ContinuousOn H Ω)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω H lam_H Lam_H)
    (i j : Fin (m + 1)) :
    ContinuousOn (fun y ↦ (chartHessian H c.Φ y)⁻¹ i j)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have h1N : (1 : WithTop ℕ∞) ≤ N := le_trans (by norm_num) h2N
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hDΦ_c : ContinuousOn (fderiv ℝ c.Φ) S :=
    ((c.contDiffOn_Φ.of_le h2N).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      fun w hw ↦ (mem_halfBall.1 hw).1
  have hM_c : ContinuousOn (fun y ↦ chartHessian H c.Φ y) S := by
    refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦ ?_
    have hma : (fun y ↦ chartHessian H c.Φ y a b) =
        fun y ↦ ∑ r : Fin (m + 1), ∑ t : Fin (m + 1),
          fderiv ℝ c.Φ y (EuclideanSpace.single a 1) r *
            H (c.Φ y) r t *
            fderiv ℝ c.Φ y (EuclideanSpace.single b 1) t := by
      ext y
      simp only [chartHessian_apply]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hma]
    refine continuousOn_sum_sb Finset.univ fun r _ ↦ continuousOn_sum_sb Finset.univ fun t _ ↦ ?_
    have hc1 : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single a 1) r) S :=
      ((EuclideanSpace.proj r : _ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single a (1 : ℝ)))).continuous.comp_continuousOn hDΦ_c
    have hc2 : ContinuousOn (fun y ↦ H (c.Φ y) r t) S :=
      ((continuous_apply_apply r t).comp_continuousOn
        (hH_cont.comp ((c.contDiffOn_Φ.of_le h1N).continuousOn.mono
          fun w hw ↦ (mem_halfBall.1 hw).1) hmaps))
    have hc3 : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single b 1) t) S :=
      ((EuclideanSpace.proj t : _ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single b (1 : ℝ)))).continuous.comp_continuousOn hDΦ_c
    exact (hc1.mul hc2).mul hc3
  intro y hy
  have hdet_ne : (chartHessian H c.Φ y).det ≠ 0 := by
    obtain ⟨_, _, hmul, _⟩ := chartHessian_inv_bounds_of_matrix h1N c hH_symm hlam hLam hH_ell hy
    intro h0
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact one_ne_zero this.symm
  exact ((hM_c.continuousAt (hS_open.mem_nhds hy)).matrix_inv_apply hdet_ne i j).continuousWithinAt

private lemma aestronglyMeasurable_chartHessianInvEucCLM {m : ℕ} {N : WithTop ℕ∞}
    (h2N : (2 : WithTop ℕ∞) ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {r : ℝ} (hr_lt : r < c.R)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH_cont : ContinuousOn H Ω)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω H lam_H Lam_H) :
    AEStronglyMeasurable (chartHessianInvEucCLM H c.Φ)
      (volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) := by
  let e := eucSplitEquiv m
  let A : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := chartHessianInvEucCLM H c.Φ
  let H_euc : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
  have hmaps : MapsTo e.symm H_euc (halfBall 0 0 c.R) := fun z hz ↦ by
    have hz' := mem_halfBallOpen.1 (mem_halfBallEuc_iff.1 hz)
    exact mem_halfBall.2 ⟨ball_subset_ball hr_lt.le hz'.1, hz'.2⟩
  have hcont : ContinuousOn A H_euc := by
    rw [Metric.continuousOn_iff]
    intro z₀ hz₀ ε hε
    have hM_cont : ∀ i j : Fin (m + 1),
        ∃ δ > 0, ∀ z ∈ H_euc, dist z z₀ < δ →
          |(chartHessian H c.Φ (e.symm z))⁻¹ i j -
            (chartHessian H c.Φ (e.symm z₀))⁻¹ i j| <
            ε / ((m + 1 : ℕ) + 1 : ℝ) := fun i j ↦ by
      have hc := (continuousOn_chartHessian_inv_of_matrix h2N c hH_cont hH_symm hlam hLam hH_ell
        i j).comp e.symm.continuous.continuousOn hmaps
      exact Metric.continuousOn_iff.1 hc z₀ hz₀ (ε / ((m + 1 : ℕ) + 1 : ℝ)) (by positivity)
    choose δ hδ_pos hδ_spec using hM_cont
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun p : Fin (m + 1) × Fin (m + 1) ↦ δ p.1 p.2
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ hδ_pos p.1 p.2
    refine ⟨δ₀, hδ₀_pos, fun z hz hdz ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : A z - A z₀ = e.toContinuousLinearMap ∘L
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((chartHessian H c.Φ (e.symm z))⁻¹ -
            (chartHessian H c.Φ (e.symm z₀))⁻¹) :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
        e.symm.toContinuousLinearMap := by
      ext v
      change e (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (chartHessian H c.Φ (e.symm z))⁻¹ (e.symm v)) -
          e (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (chartHessian H c.Φ (e.symm z₀))⁻¹ (e.symm v)) =
        e (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((chartHessian H c.Φ (e.symm z))⁻¹ -
            (chartHessian H c.Φ (e.symm z₀))⁻¹) (e.symm v))
      rw [← e.map_sub]
      congr 1
      ext a
      simp [Matrix.toEuclideanCLM_apply]
    rw [hsub]
    have hle : ∀ i j : Fin (m + 1),
        |((chartHessian H c.Φ (e.symm z))⁻¹ -
          (chartHessian H c.Φ (e.symm z₀))⁻¹) i j| ≤
          ε / ((m + 1 : ℕ) + 1 : ℝ) := fun i j ↦ by
      have hdz' : dist z z₀ < δ i j := hdz.trans_le (Finset.inf'_le _ (Finset.mem_univ (i, j)))
      exact (hδ_spec i j z hz hdz').le
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
    refine (norm_eucSplit_clm_le _ (by positivity) hle).trans_lt ?_
    calc ((m + 1 : ℕ) : ℝ) * (ε / ((m + 1 : ℕ) + 1 : ℝ))
        < ((m + 1 : ℕ) + 1 : ℝ) * (ε / ((m + 1 : ℕ) + 1 : ℝ)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := by field_simp [hm1.ne']
  exact hcont.aestronglyMeasurable (halfBallEuc m r).isOpen.measurableSet

/-- Bounds `‖D^k (h ∘ c.Φ) y‖` in terms of uniform bounds on `D^j h` (`j ≤ k`) and
a uniform bound `CΦ` on `D^j c.Φ` (`2 ≤ j ≤ k`) for an arbitrary `C^N` boundary chart. -/
lemma norm_iteratedFDeriv_comp_chart_le_const {m : ℕ} {N : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {r CΦ : ℝ} (hr_lt : r < c.R) (Mh : ℝ)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {k : ℕ} (hkN : (k : WithTop ℕ∞) ≤ N)
    (hΦ_bnd : ∀ j, 2 ≤ j → j ≤ k →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ CΦ)
    (hh : ContDiffOn ℝ k h Ω)
    (hh_bnd : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j h x‖ ≤ Mh)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) :
    let BΦ := max c.L CΦ
    ‖iteratedFDeriv ℝ k (h ∘ c.Φ) y‖ ≤
      BΦ ^ k * (Fintype.card (OrderedFinpartition k) : ℝ) * Mh := by
  intro BΦ
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hh_at : ContDiffAt ℝ k h (c.Φ y) := hh.contDiffAt (hΩ_open.mem_nhds hyΩ)
  have hΦ_at : ContDiffAt ℝ k c.Φ y :=
    (c.contDiffOn_Φ.of_le hkN).contDiffAt (isOpen_ball.mem_nhds hy_ball)
  have h1B : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hB : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ BΦ := fun j hj1 hjk ↦ by
    by_cases hj : j = 1
    · subst hj
      rw [norm_iteratedFDeriv_one]
      exact (c.norm_fderiv_Φ_le y hy_ball).trans (le_max_left _ _)
    · exact (hΦ_bnd j (by omega) hjk y hy_cb).trans (le_max_right _ _)
  have hsum := hh_at.norm_iteratedFDeriv_comp_le_sum hΦ_at hB
  rw [max_eq_right h1B] at hsum
  have h2 : ∑ p : OrderedFinpartition k, ‖iteratedFDeriv ℝ p.length h (c.Φ y)‖ ≤
      (Fintype.card (OrderedFinpartition k) : ℝ) * Mh := by
    calc ∑ p : OrderedFinpartition k, ‖iteratedFDeriv ℝ p.length h (c.Φ y)‖
        ≤ ∑ _p : OrderedFinpartition k, Mh :=
          Finset.sum_le_sum fun p _ ↦ hh_bnd p.length p.length_le (c.Φ y) hyΩ
      _ = (Fintype.card (OrderedFinpartition k) : ℝ) * Mh := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBΦ_nn : 0 ≤ BΦ := le_trans zero_le_one h1B
  exact hsum.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg hBΦ_nn _)).trans_eq (by ring))

/-- Oscillation bound on entries of `chartHessian H c.Φ` for a bounded `C^{0,γ}` matrix field
`H` in a `C^N` boundary chart (`2 ≤ N`). -/
lemma chartHessian_entry_osc_le {m : ℕ} {N : WithTop ℕ∞} (h2N : (2 : WithTop ℕ∞) ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {γ : ℝ≥0} {C2Φ MH K2 r : ℝ} (hC2Φ : 0 ≤ C2Φ) (hMH : 0 ≤ MH) (hK2 : 0 ≤ K2) (hr_pos : 0 < r)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c.R / 2),
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH_bnd : ∀ x ∈ Ω, ∀ i j : Fin (m + 1), |H x i j| ≤ MH)
    (hH_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i j : Fin (m + 1),
      |H x i j - H y i j| ≤ K2 * dist x y ^ (γ : ℝ))
    {y y₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy_R2 : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (c.R / 2))
    (hy₀_R2 : y₀ ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (c.R / 2))
    (hdist_y : dist y y₀ ≤ 3 * r) (k l : Fin (m + 1)) :
    |chartHessian H c.Φ y₀ k l - chartHessian H c.Φ y k l| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 *
        (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
        max (r ^ (γ : ℝ)) r := by
  have h1N : (1 : WithTop ℕ∞) ≤ N := le_trans (by norm_num) h2N
  have hR2_lt : c.R / 2 < c.R := half_lt_self c.R_pos
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hy_R : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
    mem_halfBall.2 ⟨ball_subset_ball hR2_lt.le (mem_halfBall.1 hy_R2).1, (mem_halfBall.1 hy_R2).2⟩
  have hy₀_R : y₀ ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
    mem_halfBall.2
      ⟨ball_subset_ball hR2_lt.le (mem_halfBall.1 hy₀_R2).1, (mem_halfBall.1 hy₀_R2).2⟩
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y (mem_halfBall.1 hy_R).1).2 (mem_halfBall.1 hy_R).2
  have hy₀Ω : c.Φ y₀ ∈ Ω := (c.mem_Ω_iff y₀ (mem_halfBall.1 hy₀_R).1).2 (mem_halfBall.1 hy₀_R).2
  have hΦ_lip : LipschitzOnWith c.L.toNNReal c.Φ (ball 0 c.R) :=
    (convex_ball 0 c.R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun w hw ↦ (((c.contDiffOn_Φ.of_le h1N).differentiableOn one_ne_zero w
        hw).differentiableAt (isOpen_ball.mem_nhds hw)))
      (fun w hw ↦ (c.norm_fderiv_Φ_le w hw).trans (Real.le_coe_toNNReal c.L))
  have hDΦ_lip : LipschitzOnWith C2Φ.toNNReal (fderiv ℝ c.Φ) (ball 0 (c.R / 2)) :=
    (convex_ball 0 (c.R / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun w hw ↦ (((c.contDiffOn_Φ.of_le h2N).fderiv_of_isOpen (m := 1) isOpen_ball
        (by norm_num)).differentiableOn one_ne_zero w
          (ball_subset_ball hR2_lt.le hw)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hR2_lt.le hw)))
      (fun w hw ↦ (hΦ2 w (ball_subset_closedBall hw)).trans (Real.le_coe_toNNReal C2Φ))
  have hdist_Φ : dist (c.Φ y) (c.Φ y₀) ≤ c.L * (3 * r) := by
    have h1 := hΦ_lip.dist_le_mul y (mem_ball.2 (mem_halfBall.1 hy_R).1)
      y₀ (mem_ball.2 (mem_halfBall.1 hy₀_R).1)
    rw [Real.coe_toNNReal c.L hL_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdist_y hL_pos.le)
  have hdist_DΦ : ‖fderiv ℝ c.Φ y - fderiv ℝ c.Φ y₀‖ ≤ C2Φ * (3 * r) := by
    have h1 := hDΦ_lip.dist_le_mul y (mem_ball.2 (mem_halfBall.1 hy_R2).1)
      y₀ (mem_ball.2 (mem_halfBall.1 hy₀_R2).1)
    rw [dist_eq_norm, Real.coe_toNNReal C2Φ hC2Φ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdist_y hC2Φ)
  let ek := EuclideanSpace.single k (1 : ℝ)
  let el := EuclideanSpace.single l (1 : ℝ)
  let vy := fderiv ℝ c.Φ y
  let vy₀ := fderiv ℝ c.Φ y₀
  have hek : ‖ek‖ = 1 := by simp [ek, PiLp.norm_single]
  have hel : ‖el‖ = 1 := by simp [el, PiLp.norm_single]
  have hvy₀k : ‖vy₀ ek‖ ≤ c.L :=
    (vy₀.le_opNorm ek).trans
      (by rw [hek, mul_one]; exact c.norm_fderiv_Φ_le y₀ (mem_halfBall.1 hy₀_R).1)
  have hvy₀l : ‖vy₀ el‖ ≤ c.L :=
    (vy₀.le_opNorm el).trans
      (by rw [hel, mul_one]; exact c.norm_fderiv_Φ_le y₀ (mem_halfBall.1 hy₀_R).1)
  have hvyk : ‖vy ek‖ ≤ c.L :=
    (vy.le_opNorm ek).trans
      (by rw [hek, mul_one]; exact c.norm_fderiv_Φ_le y (mem_halfBall.1 hy_R).1)
  have hdk : ‖vy₀ ek - vy ek‖ ≤ C2Φ * (3 * r) := by
    change ‖(vy₀ - vy) ek‖ ≤ C2Φ * (3 * r)
    calc ‖(vy₀ - vy) ek‖ ≤ ‖vy₀ - vy‖ * ‖ek‖ := (vy₀ - vy).le_opNorm ek
      _ = ‖vy - vy₀‖ := by rw [hek, mul_one, norm_sub_rev]
      _ ≤ C2Φ * (3 * r) := hdist_DΦ
  have hdl : ‖vy₀ el - vy el‖ ≤ C2Φ * (3 * r) := by
    change ‖(vy₀ - vy) el‖ ≤ C2Φ * (3 * r)
    calc ‖(vy₀ - vy) el‖ ≤ ‖vy₀ - vy‖ * ‖el‖ := (vy₀ - vy).le_opNorm el
      _ = ‖vy - vy₀‖ := by rw [hel, mul_one, norm_sub_rev]
      _ ≤ C2Φ * (3 * r) := hdist_DΦ
  rw [chartHessian_apply, chartHessian_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow : ∀ i : Fin (m + 1),
      |∑ j : Fin (m + 1),
          (H (c.Φ y₀) i j * (vy₀ ek i) * (vy₀ el j) -
            H (c.Φ y) i j * (vy ek i) * (vy el j))| ≤
        ((m + 1 : ℕ) : ℝ) *
          (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
          max (r ^ (γ : ℝ)) r := fun i ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin (m + 1),
        |H (c.Φ y₀) i j * (vy₀ ek i) * (vy₀ el j) -
          H (c.Φ y) i j * (vy ek i) * (vy el j)| ≤
          (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
            max (r ^ (γ : ℝ)) r := fun j ↦ by
      have hsplit :
          H (c.Φ y₀) i j * (vy₀ ek i) * (vy₀ el j) -
            H (c.Φ y) i j * (vy ek i) * (vy el j) =
          (H (c.Φ y₀) i j - H (c.Φ y) i j) * (vy₀ ek i) * (vy₀ el j) +
            H (c.Φ y) i j * (vy₀ ek i - vy ek i) * (vy₀ el j) +
            H (c.Φ y) i j * (vy ek i) * (vy₀ el j - vy el j) := by ring
      rw [hsplit]
      have h1i : |vy₀ ek i| ≤ c.L := (PiLp.norm_apply_le _ i).trans hvy₀k
      have h1j : |vy₀ el j| ≤ c.L := (PiLp.norm_apply_le _ j).trans hvy₀l
      have h2i : |vy ek i| ≤ c.L := (PiLp.norm_apply_le _ i).trans hvyk
      have hdi : |vy₀ ek i - vy ek i| ≤ C2Φ * (3 * r) :=
        ((PiLp.norm_apply_le (vy₀ ek - vy ek) i)).trans hdk
      have hdj : |vy₀ el j - vy el j| ≤ C2Φ * (3 * r) :=
        ((PiLp.norm_apply_le (vy₀ el - vy el) j)).trans hdl
      have ht1 : |(H (c.Φ y₀) i j - H (c.Φ y) i j) * (vy₀ ek i) * (vy₀ el j)| ≤
          K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 * r ^ (γ : ℝ) := by
        rw [abs_mul, abs_mul]
        calc |H (c.Φ y₀) i j - H (c.Φ y) i j| * |vy₀ ek i| * |vy₀ el j|
            ≤ (K2 * dist (c.Φ y₀) (c.Φ y) ^ (γ : ℝ)) * c.L * c.L :=
              mul_le_mul (mul_le_mul (hH_hol _ hy₀Ω _ hyΩ i j) h1i (abs_nonneg _)
                (by positivity)) h1j (abs_nonneg _) (by positivity)
          _ ≤ (K2 * (c.L * (3 * r)) ^ (γ : ℝ)) * c.L * c.L := by
              have hd := Real.rpow_le_rpow dist_nonneg
                (dist_comm (c.Φ y₀) (c.Φ y) ▸ hdist_Φ) (NNReal.coe_nonneg γ)
              gcongr
          _ = K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 * r ^ (γ : ℝ) := by
              rw [show c.L * (3 * r) = c.L * 3 * r by ring,
                Real.mul_rpow (by positivity) hr_pos.le]
              ring
      have ht2 : |H (c.Φ y) i j * (vy₀ ek i - vy ek i) * (vy₀ el j)| ≤
          MH * C2Φ * c.L * 3 * r := by
        rw [abs_mul, abs_mul]
        calc |H (c.Φ y) i j| * |vy₀ ek i - vy ek i| * |vy₀ el j|
            ≤ MH * (C2Φ * (3 * r)) * c.L :=
              mul_le_mul (mul_le_mul (hH_bnd _ hyΩ i j) hdi (abs_nonneg _) hMH)
                h1j (abs_nonneg _) (by positivity)
          _ = MH * C2Φ * c.L * 3 * r := by ring
      have ht3 : |H (c.Φ y) i j * (vy ek i) * (vy₀ el j - vy el j)| ≤
          MH * C2Φ * c.L * 3 * r := by
        rw [abs_mul, abs_mul]
        calc |H (c.Φ y) i j| * |vy ek i| * |vy₀ el j - vy el j|
            ≤ MH * c.L * (C2Φ * (3 * r)) :=
              mul_le_mul (mul_le_mul (hH_bnd _ hyΩ i j) h2i (abs_nonneg _) hMH)
                hdj (abs_nonneg _) (by positivity)
          _ = MH * C2Φ * c.L * 3 * r := by ring
      have hm1 : r ^ (γ : ℝ) ≤ max (r ^ (γ : ℝ)) r := le_max_left _ _
      have hm2 : r ≤ max (r ^ (γ : ℝ)) r := le_max_right _ _
      have htri := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      refine htri.trans ?_
      have hc1 : 0 ≤ K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 := by positivity
      have hlin1 := mul_le_mul_of_nonneg_left hm1 hc1
      have hlin2 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * MH * C2Φ * c.L * 3 by positivity)
      linarith
    calc ∑ j : Fin (m + 1),
            |H (c.Φ y₀) i j * (vy₀ ek i) * (vy₀ el j) -
              H (c.Φ y) i j * (vy ek i) * (vy el j)|
        ≤ ∑ _j : Fin (m + 1),
            (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
              max (r ^ (γ : ℝ)) r := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((m + 1 : ℕ) : ℝ) *
            (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
            max (r ^ (γ : ℝ)) r := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  simp_rw [← Finset.sum_sub_distrib]
  calc ∑ i : Fin (m + 1),
          |∑ j : Fin (m + 1),
              (H (c.Φ y₀) i j * (vy₀ ek i) * (vy₀ el j) -
                H (c.Φ y) i j * (vy ek i) * (vy el j))|
      ≤ ∑ _i : Fin (m + 1),
          ((m + 1 : ℕ) : ℝ) *
            (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
            max (r ^ (γ : ℝ)) r := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 *
          (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
          max (r ^ (γ : ℝ)) r := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Small-oscillation chart radius and uniform ellipticity for the inverse chart matrix field
of any uniformly elliptic `C^{0,γ}` symmetric matrix field `H` in a `C^N` boundary chart. -/
lemma exists_tangential_halfBall_chartHessian_inv_osc {m : ℕ} {N : WithTop ℕ∞}
    (h2N : (2 : WithTop ℕ∞) ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {γ : ℝ≥0} (hγ : 0 < γ)
    {lam_H Lam_H MH K2 δ_CZ : ℝ}
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H) (hMH : 0 ≤ MH) (hK2 : 0 ≤ K2) (hδ : 0 < δ_CZ) :
    ∃ r > 0, 2 * r ≤ c.R / 2 ∧
      ∀ {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ},
        (∀ x ∈ Ω, (H x).IsSymm) →
        UniformlyEllipticOn Ω H lam_H Lam_H →
        (∀ x ∈ Ω, ∀ i j : Fin (m + 1), |H x i j| ≤ MH) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i j : Fin (m + 1),
          |H x i j - H y i j| ≤ K2 * dist x y ^ (γ : ℝ)) →
        let lam_M := chartHessianInvEllipticityLower c Lam_H
        let A₀ := chartHessianInvBaseCLM H c.Φ r
        let A := chartHessianInvEucCLM H c.Φ
        0 < lam_M ∧ (∀ ξ, lam_M * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ) ∧
          (∀ z ∈ (halfBallEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
            ‖A z - A₀‖ ≤ δ_CZ * lam_M) ∧
          (∀ z ∈ (halfBallEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
            ‖A z‖ ≤ ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H)) := by
  have h1N : (1 : WithTop ℕ∞) ≤ N := le_trans (by norm_num) h2N
  have hR2_lt : c.R / 2 < c.R := half_lt_self c.R_pos
  have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 c.Φ) (ball 0 c.R) :=
    ContinuousOn.continuousOn_iteratedFDeriv (c.contDiffOn_Φ.of_le h2N) isOpen_ball (by simp)
  obtain ⟨C2_raw, hC2_raw⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      (c.R / 2)).exists_bound_of_continuousOn (hc2.mono (closedBall_subset_ball hR2_lt))
  let C2Φ : ℝ := max C2_raw 0
  have hC2Φ : 0 ≤ C2Φ := le_max_right _ _
  have hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c.R / 2),
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ := fun y hy ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ c.Φ), norm_iteratedFDeriv_fderiv]
    exact (hC2_raw y hy).trans (le_max_left _ _)
  let lam_M : ℝ := chartHessianInvEllipticityLower c Lam_H
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.2
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  have hlam_M : 0 < lam_M := inv_pos.2 (mul_pos hLam_pos (sq_pos_of_pos hL_pos))
  let B : ℝ := c.L' ^ 2 / lam_H
  have hB_pos : 0 < B := div_pos (sq_pos_of_pos hL'_pos) hlam
  let C_lip : ℝ := ((m + 1 : ℕ) : ℝ) ^ 5 * B ^ 2 *
    (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3 + 1)
  have hC_lip : 0 < C_lip :=
    mul_pos (mul_pos (by positivity) (sq_pos_of_pos hB_pos)) (by positivity)
  let ε₀ : ℝ := min 1 (δ_CZ * lam_M / C_lip)
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (div_pos (mul_pos hδ hlam_M) hC_lip)
  let r : ℝ := min (c.R / 4) (min ε₀ (ε₀ ^ ((γ : ℝ)⁻¹)))
  have hr_pos : 0 < r := lt_min (by linarith [c.R_pos])
    (lt_min hε₀_pos (Real.rpow_pos_of_pos hε₀_pos _))
  have hr_le_R : 2 * r ≤ c.R / 2 := by
    have : r ≤ c.R / 4 := min_le_left _ _
    linarith
  have hr_le_ε₀ : r ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_le_ε₀ : r ^ (γ : ℝ) ≤ ε₀ := by
    have hr_pow : r ≤ ε₀ ^ ((γ : ℝ)⁻¹) := (min_le_right _ _).trans (min_le_right _ _)
    calc r ^ (γ : ℝ)
        ≤ (ε₀ ^ ((γ : ℝ)⁻¹)) ^ (γ : ℝ) :=
          Real.rpow_le_rpow hr_pos.le hr_pow (NNReal.coe_nonneg γ)
      _ = ε₀ := by
          rw [← Real.rpow_mul hε₀_pos.le, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hγ.ne'),
            Real.rpow_one]
  refine ⟨r, hr_pos, hr_le_R, fun {H} hH_symm hH_ell hH_bnd hH_hol ↦ ?_⟩
  intro lam_M' A₀ A
  let e := eucSplitEquiv m
  let y₀ : EuclideanSpace ℝ (Fin (m + 1)) := (r / 2) • EuclideanSpace.single 0 1
  have hy₀_norm : ‖y₀‖ = r / 2 := by
    simp only [y₀, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
      PiLp.norm_single, norm_one, mul_one]
  have hy₀_mem : y₀ ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (c.R / 2) := by
    refine mem_halfBall.2 ⟨?_, ?_⟩
    · rw [dist_zero_right, hy₀_norm]; linarith [hr_le_R]
    · simp only [y₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
      exact half_pos hr_pos
  have hy₀_R : y₀ ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
    mem_halfBall.2
      ⟨ball_subset_ball hR2_lt.le (mem_halfBall.1 hy₀_mem).1, (mem_halfBall.1 hy₀_mem).2⟩
  have hmaps_R : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hM_ell : UniformlyEllipticOn (halfBall 0 0 c.R)
      (chartHessian H c.Φ) (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic h1N c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps_R))
  have hM_symm : ∀ w ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R,
      (chartHessian H c.Φ w).IsSymm := fun w hw ↦
    chartHessian_isSymm c.Φ (hH_symm _ (hmaps_R hw))
  have hMinv_ell := uniformlyEllipticOn_inv_of_symm hM_ell hM_symm
  have hA₀_eq : A₀ = e.toContinuousLinearMap ∘L
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (chartHessian H c.Φ y₀)⁻¹ :
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
      e.symm.toContinuousLinearMap := by
    dsimp only [A₀, chartHessianInvBaseCLM, chartHessianInvEucCLM]
    rw [e.symm_apply_apply]
  have hA₀_quad : ∀ ξ, lam_M' * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ := fun ξ ↦ by
    rw [hA₀_eq]
    exact eucSplit_clm_quadratic_ge ((uniformlyEllipticOn_iff.1 hMinv_ell).2.2 hy₀_R).1 ξ
  obtain ⟨hM0_inv, -, hM0_mul, -⟩ :=
    chartHessian_inv_bounds_of_matrix h1N c hH_symm hlam hLam hH_ell hy₀_R
  refine ⟨hlam_M, hA₀_quad, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hy_mem : e.symm z ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (2 * r) :=
      mem_halfBall.2 (mem_halfBallOpen.1 (mem_halfBallEuc_iff.1 hz))
    have hy_R2 : e.symm z ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (c.R / 2) :=
      mem_halfBall.2 ⟨ball_subset_ball hr_le_R (mem_halfBall.1 hy_mem).1, (mem_halfBall.1 hy_mem).2⟩
    have hy_R : e.symm z ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
      mem_halfBall.2 ⟨ball_subset_ball hR2_lt.le (mem_halfBall.1 hy_R2).1, (mem_halfBall.1 hy_R2).2⟩
    obtain ⟨hMy_inv, -, -, hMy_mul⟩ :=
      chartHessian_inv_bounds_of_matrix h1N c hH_symm hlam hLam hH_ell hy_R
    have hdist_y : dist (e.symm z) y₀ ≤ 3 * r := by
      have h1 : ‖e.symm z‖ < 2 * r := by
        simpa [mem_ball, dist_zero_right] using (mem_halfBall.1 hy_mem).1
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    let M₁ := chartHessian H c.Φ (e.symm z)
    let M₀ := chartHessian H c.Φ y₀
    have hMdiff : ∀ k l : Fin (m + 1),
        |M₀ k l - M₁ k l| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 *
          (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
          max (r ^ (γ : ℝ)) r := fun k l ↦
      chartHessian_entry_osc_le h2N c hC2Φ hMH hK2 hr_pos hΦ2 hH_bnd hH_hol hy_R2 hy₀_mem
        hdist_y k l
    have hid : M₁⁻¹ - M₀⁻¹ = M₁⁻¹ * (M₀ - M₁) * M₀⁻¹ := by
      dsimp only [M₁, M₀]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hM0_mul, Matrix.mul_one,
        hMy_mul, Matrix.one_mul]
    have hmax_le : max (r ^ (γ : ℝ)) r ≤ δ_CZ * lam_M / C_lip :=
      (max_le hγ_le_ε₀ hr_le_ε₀).trans (min_le_right _ _)
    let D_osc : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 *
      (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
      max (r ^ (γ : ℝ)) r
    have hD_osc_nn : 0 ≤ D_osc := by positivity
    have hMinv_entry : ∀ i j : Fin (m + 1),
        |(M₁⁻¹ - M₀⁻¹) i j| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * D_osc := fun i j ↦ by
      rw [hid]
      exact (abs_mat3_le M₁⁻¹ (M₀ - M₁) M₀⁻¹ (by positivity) hD_osc_nn (by positivity)
        hMy_inv hMdiff hM0_inv i j).trans_eq (by dsimp only [B]; ring)
    have hsub_clm : A z - A₀ = e.toContinuousLinearMap ∘L
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M₁⁻¹ - M₀⁻¹) :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
        e.symm.toContinuousLinearMap := by
      rw [hA₀_eq]
      ext v
      change e (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁⁻¹ (e.symm v)) -
          e (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀⁻¹ (e.symm v)) =
        e (Matrix.toEuclideanCLM (𝕜 := ℝ) (M₁⁻¹ - M₀⁻¹) (e.symm v))
      rw [← e.map_sub]
      congr 1
      ext a
      simp [Matrix.toEuclideanCLM_apply]
    rw [hsub_clm]
    refine (norm_eucSplit_clm_le (M₁⁻¹ - M₀⁻¹) (by positivity) hMinv_entry).trans ?_
    calc ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * D_osc)
        = ((m + 1 : ℕ) : ℝ) ^ 5 * B ^ 2 *
            (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) *
            max (r ^ (γ : ℝ)) r := by dsimp only [D_osc]; ring
      _ ≤ C_lip * max (r ^ (γ : ℝ)) r := by
            have hle_c : ((m + 1 : ℕ) : ℝ) ^ 5 * B ^ 2 *
                (K2 * (c.L * 3) ^ (γ : ℝ) * c.L ^ 2 + 2 * MH * C2Φ * c.L * 3) ≤ C_lip := by
              dsimp only [C_lip]
              have : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 5 * B ^ 2 := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_right hle_c (le_max_of_le_right hr_pos.le)
      _ ≤ C_lip * (δ_CZ * lam_M / C_lip) := mul_le_mul_of_nonneg_left hmax_le hC_lip.le
      _ = δ_CZ * lam_M := by field_simp [hC_lip.ne']
  · have hy_mem : e.symm z ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (2 * r) :=
      mem_halfBall.2 (mem_halfBallOpen.1 (mem_halfBallEuc_iff.1 hz))
    have hy_R : e.symm z ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
      mem_halfBall.2 ⟨ball_subset_ball (hr_le_R.trans hR2_lt.le) (mem_halfBall.1 hy_mem).1,
        (mem_halfBall.1 hy_mem).2⟩
    obtain ⟨hMy_inv, -, -, -⟩ :=
      chartHessian_inv_bounds_of_matrix h1N c hH_symm hlam hLam hH_ell hy_R
    exact norm_eucSplit_clm_le _ (by positivity) hMy_inv

/-- Single half-space Calderón–Zygmund `L^s` Hessian bound in chart coordinates for a
continuous symmetric uniformly elliptic matrix field `H`. -/
lemma tangential_step_lpNorm_le {m : ℕ} {N : WithTop ℕ∞} (h2N : (2 : WithTop ℕ∞) ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < c.R)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH_cont : ContinuousOn H Ω)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω H lam_H Lam_H)
    {A₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {lam_M : ℝ} (hlam_M : 0 < lam_M) (hA₀ : ∀ ξ, lam_M * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ)
    (hA_osc : ∀ z ∈ (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM H c.Φ z - A₀‖ ≤ halfSpaceCZDelta m s hs hs_top * lam_M)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA_bnd : ∀ z ∈ (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM H c.Φ z‖ ≤ Λ)
    {ζ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ} {M₁ M₂ : ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ (ballEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))))
    (hζ_rng : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζ_one : ∀ z ∈ (halfBallEuc m (ρ / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ζ z = 1)
    (hζ_M₁ : ∀ z, ‖∇ ζ z‖ ≤ M₁) (hζ_M₂ : ∀ z, ‖fderiv ℝ (∇ ζ) z‖ ≤ M₂)
    {zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hzpq_cd : ContDiffOn ℝ 2 zpq (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (zW : TauCeti.Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
      (halfBallEuc m ρ) s 2)
    (v0 : TauCeti.W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
      (halfBallEuc m ρ) s)
    (hzW_ae : (TauCeti.Wkp.value 2 zW : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ)
      =ᵐ[volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
      (fun z ↦ zpq ((eucSplitEquiv m).symm z)))
    (hv0_ae : (TauCeti.W1p.value (v0 : TauCeti.W1p volume (halfBallEuc m ρ) s) :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ)
      =ᵐ[volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
      (fun z ↦ ζ z * TauCeti.Wkp.value 2 zW z))
    {f_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {F_bnd M_z0 M_z1 : ℝ} (hF_nn : 0 ≤ F_bnd) (hMz0_nn : 0 ≤ M_z0) (hMz1_nn : 0 ≤ M_z1)
    (hf_meas : AEStronglyMeasurable f_rhs
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hf_le : eLpNorm f_rhs s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal F_bnd)
    (hpde : ∀ y ∈ (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian H c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = f_rhs y)
    (hz0_le : eLpNorm zpq s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal M_z0)
    (hz1_le : eLpNorm (iteratedFDeriv ℝ 1 zpq) s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal M_z1) :
    lpNorm (iteratedFDeriv ℝ 2 zpq) s
        (volume.restrict (halfBallOpen m (ρ / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * F_bnd +
        ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
          (2 * M₁ * M_z1 + M₂ * M_z0) := by
  have _ := hρ_pos
  let e := eucSplitEquiv m
  let A : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := chartHessianInvEucCLM H c.Φ
  have hA_meas : AEStronglyMeasurable A
      (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
    aestronglyMeasurable_chartHessianInvEucCLM h2N c hρ_lt hH_cont hH_symm hlam hLam hH_ell
  have hA_osc_ae : ∀ᵐ z ∂volume.restrict
        (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      z ∈ tsupport ζ → ‖A z - A₀‖ ≤ halfSpaceCZDelta m s hs hs_top * lam_M :=
    (ae_restrict_mem (halfBallEuc m ρ).isOpen.measurableSet).mono fun z hz _ ↦ hA_osc z hz
  have hA_bnd_ae : ∀ᵐ z ∂volume.restrict
        (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      z ∈ tsupport ζ → ‖A z‖ ≤ Λ :=
    (ae_restrict_mem (halfBallEuc m ρ).isOpen.measurableSet).mono fun z hz _ ↦ hA_bnd z hz
  have hf_euc_mem : MemLp (f_rhs ∘ e.symm) s
      (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
    ((eLpNorm_comp_eucSplit_symm m ρ hf_meas).trans_le hf_le).trans_lt ENNReal.ofReal_lt_top
  let f_lp : Lp ℝ s
      (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
    hf_euc_mem.toLp (f_rhs ∘ e.symm)
  have hzpq_euc : ContDiffOn ℝ 2 (zpq ∘ e.symm)
      (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :=
    hzpq_cd.comp e.symm.contDiff.contDiffOn fun z hz ↦ mem_halfBallEuc_iff.1 hz
  have hzW_grad : (TauCeti.Wkp.iteratedGradient 1 zW :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
          TauCeti.IteratedGradient (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1)
      =ᵐ[volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
      TauCeti.iteratedGradientChain (zpq ∘ e.symm) 1 :=
    TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 zW hzpq_euc hzW_ae
  have hpde_ae : ∀ᵐ z ∂volume.restrict
        (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      TauCeti.traceCLM ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (A z ∘L TauCeti.Wkp.iteratedGradient 1 zW z) = f_lp z := by
    filter_upwards [ae_restrict_mem (halfBallEuc m ρ).isOpen.measurableSet, hzW_grad,
      hf_euc_mem.coeFn_toLp] with z hz hg hf_ae
    have hy : e.symm z ∈ (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
      mem_halfBallEuc_iff.1 hz
    have hy_R : e.symm z ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
      mem_halfBall.2 ⟨ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1,
        (mem_halfBallOpen.1 hy).2⟩
    have hyΩ : c.Φ (e.symm z) ∈ Ω :=
      (c.mem_Ω_iff (e.symm z) (mem_halfBall.1 hy_R).1).2 (mem_halfBall.1 hy_R).2
    have hsymm : (chartHessian H c.Φ (e.symm z))⁻¹.IsSymm :=
      Matrix.IsSymm.inv (chartHessian_isSymm c.Φ (hH_symm _ hyΩ))
    rw [hg]
    have htr := traceCLM_eucSplit_eq (halfBallOpen m ρ).isOpen hzpq_cd hy
      (chartHessian H c.Φ (e.symm z))⁻¹ hsymm
    dsimp only at htr
    rw [e.apply_symm_apply z] at htr
    dsimp only [A, chartHessianInvEucCLM]
    rw [htr, hpde (e.symm z) hy]
    exact hf_ae.symm
  have hcz_res := halfSpaceCZ_lpNorm_le m s hs hs_top 0 hlam_M hA₀
    (halfBallEuc_inter_ballEuc_eq m ρ) hζ_cd hζ_cpt hζ_sub hζ_M₁ hζ_M₂ hA_meas le_rfl
    hA_osc_ae hΛ hA_bnd_ae zW f_lp ⟨v0, hv0_ae⟩ hpde_ae
  have hfinrank : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) = m + 1 := by
    rw [← (eucSplitEquiv m).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hf_lp_le : lpNorm (fun z ↦ ζ z * f_lp z) s
      (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) ≤
      F_bnd := by
    have hmeas_ζf : AEStronglyMeasurable (fun z ↦ ζ z * f_lp z)
        (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
      hζ_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f_lp)
    have hle_ae : ∀ᵐ z ∂volume.restrict
          (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
        ‖ζ z * f_lp z‖ ≤ ‖f_rhs (e.symm z)‖ := by
      filter_upwards [hf_euc_mem.coeFn_toLp] with z hz
      rw [hz, Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ_rng z).1,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hζ_rng z).2
    have he : eLpNorm (fun z ↦ ζ z * f_lp z) s
          (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) ≤
        ENNReal.ofReal F_bnd :=
      (eLpNorm_mono_ae hmeas_ζf hle_ae).trans
        ((eLpNorm_comp_eucSplit_symm m ρ hf_meas).le.trans hf_le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hF_nn)
  have hz0_norm_le : ‖TauCeti.Wkp.value 2 zW‖ ≤ M_z0 := by
    rw [Lp.norm_def]
    have h_eq : eLpNorm (TauCeti.Wkp.value 2 zW) s
          (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) =
        eLpNorm zpq s
          (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      (eLpNorm_congr_ae hzW_ae).trans (eLpNorm_comp_eucSplit_symm m ρ
        (hzpq_cd.continuousOn.aestronglyMeasurable (halfBallOpen m ρ).isOpen.measurableSet))
    rw [h_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz0_le).trans_eq
      (ENNReal.toReal_ofReal hMz0_nn)
  have hz1_norm_le : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 zW)‖ ≤ M_z1 := by
    rw [Lp.norm_def]
    have hlo_ae : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 zW) :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ)
        =ᵐ[volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
        (fun z ↦ zpq (e.symm z)) := by
      rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one]; exact hzW_ae
    have hlo_grad := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0
      (TauCeti.Wkp.lowerOrder 1 zW) (hzpq_euc.of_le (by norm_num)) hlo_ae
    have hnorm_ae : ∀ᵐ z ∂volume.restrict
          (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 zW) z‖ =
          ‖iteratedFDeriv ℝ 1 zpq (e.symm z)‖ :=
      hlo_grad.mono fun z hz ↦ by
        rw [hz, TauCeti.norm_iteratedGradientChain (zpq ∘ e.symm) 0 z,
          e.symm.norm_iteratedFDeriv_comp_right]
    have hm1 : AEStronglyMeasurable
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 zW))
        (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
      Lp.aestronglyMeasurable _
    have hm2 : AEStronglyMeasurable (iteratedFDeriv ℝ 1 zpq)
        (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hzpq_cd (halfBallOpen m ρ).isOpen
        (by simp)).aestronglyMeasurable (halfBallOpen m ρ).isOpen.measurableSet
    have hm2' : AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ 1 zpq (e.symm z))
        (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
      hm2.comp_measurePreserving (eucSplit_measurePreserving_halfBall m ρ)
    have h_eq : eLpNorm (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 zW)) s
          (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) =
        eLpNorm (iteratedFDeriv ℝ 1 zpq) s
          (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
      rw [← eLpNorm_norm _ hm1, eLpNorm_congr_ae hnorm_ae, eLpNorm_norm _ hm2',
        eLpNorm_comp_eucSplit_symm m ρ hm2]
    rw [h_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz1_le).trans_eq
      (ENNReal.toReal_ofReal hMz1_nn)
  have hlhs_le : lpNorm (iteratedFDeriv ℝ 2 zpq) s
        (volume.restrict (halfBallOpen m (ρ / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      lpNorm (fun z ↦ ζ z • TauCeti.Wkp.iteratedGradient 1 zW z) s
        (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) := by
    have hsub : (halfBallEuc m (ρ / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ⊆
        (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by
      intro z hz
      rw [mem_halfBallEuc_iff, mem_halfBallOpen] at hz ⊢
      exact ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have hm_d2 : AEStronglyMeasurable (iteratedFDeriv ℝ 2 zpq)
        (volume.restrict (halfBallOpen m (ρ / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv hzpq_cd (halfBallOpen m ρ).isOpen
        (by simp)).mono (fun y hy ↦ by
          have hy' := mem_halfBallOpen.1 hy
          exact mem_halfBallOpen.2
            ⟨ball_subset_ball (by linarith) hy'.1, hy'.2⟩)).aestronglyMeasurable
        (halfBallOpen m (ρ / 2)).isOpen.measurableSet
    have hm_d2' : AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ 2 zpq (e.symm z))
        (volume.restrict (halfBallEuc m (ρ / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
      hm_d2.comp_measurePreserving (eucSplit_measurePreserving_halfBall m (ρ / 2))
    have hm_ζg : AEStronglyMeasurable (fun z ↦ ζ z • TauCeti.Wkp.iteratedGradient 1 zW z)
        (volume.restrict (halfBallEuc m (ρ / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
      (hζ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hnorm_ae : ∀ᵐ z ∂volume.restrict
          (halfBallEuc m (ρ / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
        ‖iteratedFDeriv ℝ 2 zpq (e.symm z)‖ = ‖ζ z • TauCeti.Wkp.iteratedGradient 1 zW z‖ := by
      have hzW_half : (TauCeti.Wkp.iteratedGradient 1 zW :
            WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
              TauCeti.IteratedGradient (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) 1)
          =ᵐ[volume.restrict
              (halfBallEuc m (ρ / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
          TauCeti.iteratedGradientChain (zpq ∘ e.symm) 1 :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hzW_grad
      filter_upwards [ae_restrict_mem (halfBallEuc m (ρ / 2)).isOpen.measurableSet, hzW_half]
        with z hz hg
      rw [hζ_one z hz, one_smul, hg, TauCeti.norm_iteratedGradientChain (zpq ∘ e.symm) 1 z,
        e.symm.norm_iteratedFDeriv_comp_right]
    have htop_ζg : eLpNorm (fun z ↦ ζ z • TauCeti.Wkp.iteratedGradient 1 zW z) s
          (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) ≠
          ⊤ := by
      have hmeas : AEStronglyMeasurable (fun z ↦ ζ z • TauCeti.Wkp.iteratedGradient 1 zW z)
          (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
        hζ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
      have hle_ae : ∀ᵐ z ∂volume.restrict
            (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
          ‖ζ z • TauCeti.Wkp.iteratedGradient 1 zW z‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 zW z‖ :=
        Eventually.of_forall fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζ_rng z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hζ_rng z).2
      exact ne_top_of_le_ne_top (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae hmeas hle_ae)
    have he_le : eLpNorm (iteratedFDeriv ℝ 2 zpq) s
          (volume.restrict (halfBallOpen m (ρ / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        eLpNorm (fun z ↦ ζ z • TauCeti.Wkp.iteratedGradient 1 zW z) s
          (volume.restrict (halfBallEuc m ρ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) := by
      rw [← eLpNorm_comp_eucSplit_symm m (ρ / 2) hm_d2, ← eLpNorm_norm _ hm_d2',
        eLpNorm_congr_ae hnorm_ae, eLpNorm_norm _ hm_ζg]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    exact ENNReal.toReal_mono htop_ζg he_le
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (∇ ζ 0)).trans (hζ_M₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (∇ ζ) 0)).trans (hζ_M₂ 0)
  have hC_nn : 0 ≤ (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M := by positivity
  rw [hfinrank] at hcz_res
  refine hlhs_le.trans (hcz_res.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hf_lp_le hC_nn)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hz1_norm_le (by linarith))
      (mul_le_mul_of_nonneg_left hz0_norm_le hM₂_nn)) (by positivity))

/-- `C^{m₀}` regularity and `C^n` derivative bounds (`n ≤ m₀`) for tangential second derivatives
`∂_q ∂_p (h ∘ c.Φ)` in a `C^N` boundary chart (`m₀ + 2 ≤ N`). -/
lemma zpq_contDiffOn_and_bound {m : ℕ} {N : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {ρ r2 CΦ : ℝ} (Mh : ℝ) {m₀ n : ℕ} (hn : n ≤ m₀)
    (hmN : ((m₀ + 2 : ℕ) : WithTop ℕ∞) ≤ N)
    (hρ_lt : ρ < c.R) (hρ2 : ρ ≤ r2) (hr2_lt : r2 < c.R)
    (hΦ_bnd : ∀ j, 2 ≤ j → j ≤ n + 2 →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r2,
        ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ CΦ)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : ContDiffOn ℝ (m₀ + 2) h Ω)
    (hh_bnd : ∀ k ≤ n + 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k h x‖ ≤ Mh)
    (p q : Fin (m + 1)) :
    let BΦ := max c.L CΦ
    let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (h ∘ c.Φ) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1)
    ContDiffOn ℝ m₀ zpq (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∧
      (∀ k ≤ n, ∀ y ∈ (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ k zpq y‖ ≤
          BΦ ^ (k + 2) * (Fintype.card (OrderedFinpartition (k + 2)) : ℝ) * Mh) := by
  intro BΦ zpq
  let S := (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hS_open : IsOpen S := (halfBallOpen m ρ).isOpen
  have hmaps : MapsTo c.Φ S Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1)).2
      (mem_halfBallOpen.1 hy).2
  have hΦ_S : ContDiffOn ℝ (m₀ + 2) c.Φ S :=
    (c.contDiffOn_Φ.of_le (by exact_mod_cast hmN)).mono fun y hy ↦
      ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1
  have hhΦ : ContDiffOn ℝ (m₀ + 2) (h ∘ c.Φ) S := hh.comp hΦ_S hmaps
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  let ev_p : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ep
  let ev_q : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ eq_
  have hevp : ‖ev_p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [ev_p, ep, PiLp.norm_single] using L.le_opNorm ep
  have hevq : ‖ev_q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [ev_q, eq_, PiLp.norm_single] using L.le_opNorm eq_
  have hwp_cd : ContDiffOn ℝ (m₀ + 1) (fun w ↦ fderiv ℝ (h ∘ c.Φ) w ep) S :=
    ev_p.contDiff.comp_contDiffOn
      (hhΦ.fderiv_of_isOpen (m := m₀ + 1) hS_open (by norm_cast))
  have hzpq_cd : ContDiffOn ℝ m₀ zpq S :=
    ev_q.contDiff.comp_contDiffOn
      (hwp_cd.fderiv_of_isOpen (m := m₀) hS_open (by norm_cast))
  refine ⟨hzpq_cd, fun k hk y hy ↦ ?_⟩
  have hk_m₀ : k ≤ m₀ := hk.trans hn
  have hy2r : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r2 :=
    mem_halfBall.2 ⟨ball_subset_ball hρ2 (mem_halfBallOpen.1 hy).1, (mem_halfBallOpen.1 hy).2⟩
  have hcomp_bnd : ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j (h ∘ c.Φ) y‖ ≤
      BΦ ^ j * (Fintype.card (OrderedFinpartition j) : ℝ) * Mh := fun j hj ↦
    norm_iteratedFDeriv_comp_chart_le_const hΩ_open c hr2_lt Mh
      (le_trans (Nat.cast_le.2 (hj.trans (Nat.add_le_add_right hn 2))) hmN)
      (fun l hl2 hlj w hw ↦ hΦ_bnd l hl2 (hlj.trans hj) w hw)
      (hh.of_le (by exact_mod_cast (hj.trans (Nat.add_le_add_right hn 2))))
      (fun l hl x hx ↦ hh_bnd l (hl.trans hj) x hx) hy2r
  have hfd_wp : ContDiffAt ℝ k (fderiv ℝ (fun w ↦ fderiv ℝ (h ∘ c.Φ) w ep)) y :=
    ((hwp_cd.fderiv_of_isOpen (m := m₀) hS_open (by norm_cast)).of_le
      (Nat.cast_le.2 hk_m₀)).contDiffAt (hS_open.mem_nhds hy)
  have hfd_h : ContDiffAt ℝ (k + 1) (fderiv ℝ (h ∘ c.Φ)) y :=
    ((hhΦ.fderiv_of_isOpen (m := m₀ + 1) hS_open (by norm_cast)).of_le
      (by exact_mod_cast (by omega : k + 1 ≤ m₀ + 1))).contDiffAt (hS_open.mem_nhds hy)
  calc ‖iteratedFDeriv ℝ k zpq y‖
      ≤ ‖ev_q‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (fun w ↦ fderiv ℝ (h ∘ c.Φ) w ep)) y‖ :=
        ev_q.norm_iteratedFDeriv_comp_left hfd_wp le_rfl
    _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) (fun w ↦ fderiv ℝ (h ∘ c.Φ) w ep) y‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul_of_nonneg_right hevq (norm_nonneg _)
    _ ≤ 1 * (‖ev_p‖ * ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ (h ∘ c.Φ)) y‖) := by
        rw [one_mul, one_mul]
        exact ev_p.norm_iteratedFDeriv_comp_left hfd_h le_rfl
    _ ≤ ‖iteratedFDeriv ℝ (k + 2) (h ∘ c.Φ) y‖ := by
        rw [norm_iteratedFDeriv_fderiv, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hevp
    _ ≤ BΦ ^ (k + 2) * (Fintype.card (OrderedFinpartition (k + 2)) : ℝ) * Mh :=
        hcomp_bnd (k + 2) (by omega)

/-- Uniform tangential `L^s` fourth-order chart bound on `halfBallOpen m r`. -/
lemma tangential_snd_deriv_lpNorm_unif_aux {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {lam_H Lam_H Mu Mφ c_g : ℝ}
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hc_g : 0 < c_g)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ)
    {r CΦ F_unif M₂₁ M₂₂ : ℝ}
    (hr_pos : 0 < r) (h2r_lt : 2 * r < c.R)
    (hΦ_bnd : ∀ j, 2 ≤ j → j ≤ 4 →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
        ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ CΦ)
    {ζ₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hζ₂_cd : ContDiff ℝ ∞ ζ₂) (hζ₂_cpt : HasCompactSupport ζ₂)
    (hζ₂_sub : tsupport ζ₂ ⊆
      (ballEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))))
    (hζ₂_rng : ∀ z, 0 ≤ ζ₂ z ∧ ζ₂ z ≤ 1)
    (hζ₂_one : ∀ z ∈ (halfBallEuc m ((2 * r) / 2) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))), ζ₂ z = 1)
    (hζ₂_M1 : ∀ z, ‖∇ ζ₂ z‖ ≤ M₂₁) (hζ₂_M2 : ∀ z, ‖fderiv ℝ (∇ ζ₂) z‖ ≤ M₂₂)
    (hF_unif : 0 ≤ F_unif)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ}
    (hMu4 : 0 ≤ Mu4) (hu_cont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 4 u Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hu4_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_bnd : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu)
    (hA₀_quad : ∀ ξ, chartHessianInvEllipticityLower c Lam_H * ‖ξ‖ ^ 2 ≤
      ⟪chartHessianInvBaseCLM (mongeAmpereHessian u) c.Φ r ξ, ξ⟫_ℝ)
    (hA_osc : ∀ z ∈ (halfBallEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM (mongeAmpereHessian u) c.Φ z -
        chartHessianInvBaseCLM (mongeAmpereHessian u) c.Φ r‖ ≤
        halfSpaceCZDelta m s hs hs_top * chartHessianInvEllipticityLower c Lam_H)
    (hA_bnd : ∀ z ∈ (halfBallEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM (mongeAmpereHessian u) c.Φ z‖ ≤
        ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H))
    (hf_le : ∀ p q : Fin (m + 1),
      eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q) s
        (volume.restrict (halfBallOpen m (2 * r) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal F_unif)
    (hg_lo : ∀ x ∈ Ω, c_g ≤ g x)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x) (hbdry : EqOn u φ (frontier Ω))
    {p q : Fin (m + 1)} (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    let BΦ := max c.L CΦ
    let lam_M := chartHessianInvEllipticityLower c Lam_H
    let Λ := ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H)
    let V₂ := ((volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r))) ^ s.toReal⁻¹).toReal
    let M_z0_u := BΦ ^ 2 * (Fintype.card (OrderedFinpartition 2) : ℝ) * (Mu + Mφ) * V₂
    let M_z1_u := BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ) * V₂
    lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * F_unif +
        ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
          (2 * M₂₁ * M_z1_u + M₂₂ * M_z0_u) := by
  intro BΦ lam_M Λ V₂ M_z0_u M_z1_u
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  have hlam_M : 0 < lam_M := inv_pos.2 (mul_pos hLam_pos (sq_pos_of_pos hL_pos))
  have hΛ : 0 ≤ Λ := by positivity
  have hBΦ_ge1 : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hBΦ : 0 ≤ BΦ := le_trans zero_le_one hBΦ_ge1
  have hV₂ : 0 ≤ V₂ := ENNReal.toReal_nonneg
  let H₂ := (halfBallOpen m (2 * r) : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hH₂_maps : MapsTo c.Φ H₂ Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball h2r_lt.le (mem_halfBallOpen.1 hy).1)).2
      (mem_halfBallOpen.1 hy).2
  let Mh4 : ℝ := BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * (Mu4 + Mφ)
  have hh4_bnd : ∀ k ≤ 4, ∀ y ∈ H₂,
      ‖iteratedFDeriv ℝ k (fun w ↦ u (c.Φ w) - φ (c.Φ w)) y‖ ≤ (Mh4.toNNReal : ℝ) := by
    intro k hk y hy
    have hy_ball : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (2 * r) :=
      mem_halfBall.2 (mem_halfBallOpen.1 hy)
    have h1 := norm_iteratedFDeriv_comp_chart_le_const hΩ_open c h2r_lt (Mu4 + Mφ)
      (by exact_mod_cast (hk.trans (by norm_num) : k ≤ 5))
      (fun j hj2 hjk ↦ hΦ_bnd j hj2 (hjk.trans hk))
      ((hu.sub hφ).of_le (Nat.cast_le.2 hk)) (fun j hj x hx ↦ by
        change ‖iteratedFDeriv ℝ j (u - φ) x‖ ≤ Mu4 + Mφ
        rw [iteratedFDeriv_sub_apply
          ((hu.of_le (Nat.cast_le.2 (hj.trans hk))).contDiffAt (hΩ_open.mem_nhds hx))
          ((hφ.of_le (Nat.cast_le.2 (hj.trans hk))).contDiffAt (hΩ_open.mem_nhds hx))]
        exact (norm_sub_le _ _).trans
          (add_le_add (hu4_bnd j (hj.trans hk) x hx) (hφ_bnd j (hj.trans hk) x hx))) hy_ball
    change ‖iteratedFDeriv ℝ k ((u - φ) ∘ c.Φ) y‖ ≤ (Mh4.toNNReal : ℝ)
    have hcard_le : Fintype.card (OrderedFinpartition k) ≤ ordPartCardMax 4 :=
      ordPartCard_le_max hk
    have hpow_le : BΦ ^ k ≤ BΦ ^ 4 := pow_le_pow_right₀ hBΦ_ge1 hk
    calc ‖iteratedFDeriv ℝ k ((u - φ) ∘ c.Φ) y‖
        ≤ BΦ ^ k * (Fintype.card (OrderedFinpartition k) : ℝ) * (Mu4 + Mφ) := h1
      _ ≤ Mh4 := by dsimp only [Mh4]; gcongr
      _ ≤ (Mh4.toNNReal : ℝ) := Real.le_coe_toNNReal Mh4
  obtain ⟨zW, v0, hzW_ae, hv0_ae⟩ := exists_w1p0_tangential_snd_deriv_euc hΩ_open c
    (show 0 < 2 * r by positivity) h2r_lt hs_top hu_cont hu hφ_cont hφ hbdry hh4_bnd hζ₂_cd
    hζ₂_cpt hζ₂_sub hp0 hq0
  let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
      (EuclideanSpace.single q 1)
  have hdiff3 : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u - φ) x‖ ≤ Mu + Mφ := fun k hk x hx ↦ by
    have hk4 : k ≤ 4 := hk.trans (by norm_num)
    rw [iteratedFDeriv_sub_apply
      ((hu.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))
      ((hφ.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))]
    exact (norm_sub_le _ _).trans (add_le_add (hu_bnd k hk x hx) (hφ_bnd k hk4 x hx))
  obtain ⟨hzpq_cd, hzpq_b⟩ := zpq_contDiffOn_and_bound hΩ_open c (Mu + Mφ) (m₀ := 2) (n := 1)
    (by norm_num) (by norm_num) h2r_lt le_rfl h2r_lt
    (fun j hj2 hj3 ↦ hΦ_bnd j hj2 (hj3.trans (by norm_num)))
    (hu.sub hφ) hdiff3 p q
  have hV₂_ne : (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r))) ^ s.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  have hz0_le : eLpNorm zpq s (volume.restrict H₂) ≤ ENNReal.ofReal M_z0_u := by
    have hm : AEStronglyMeasurable zpq (volume.restrict H₂) :=
      hzpq_cd.continuousOn.aestronglyMeasurable (halfBallOpen m (2 * r)).isOpen.measurableSet
    have hM0_nn : 0 ≤ BΦ ^ 2 * (Fintype.card (OrderedFinpartition 2) : ℝ) * (Mu + Mφ) := by
      positivity
    obtain ⟨hlp, -⟩ := eLpNorm_le_of_halfBall (Fact.out : 1 ≤ s) hs_top hM0_nn hm
      fun y hy ↦ by
        have hy' : y ∈ H₂ := mem_halfBallOpen.2 (mem_halfBall.1 hy)
        have hpt := hzpq_b 0 (by norm_num) y hy'
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at hpt
        exact hpt
    refine hlp.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hV₂_ne, ← ENNReal.ofReal_mul (by positivity)]
  have hz1_le :
      eLpNorm (iteratedFDeriv ℝ 1 zpq) s (volume.restrict H₂) ≤ ENNReal.ofReal M_z1_u := by
    have hm : AEStronglyMeasurable (iteratedFDeriv ℝ 1 zpq) (volume.restrict H₂) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hzpq_cd (halfBallOpen m (2 * r)).isOpen
        (by simp)).aestronglyMeasurable (halfBallOpen m (2 * r)).isOpen.measurableSet
    have hae : ∀ᵐ y ∂volume.restrict H₂, ‖iteratedFDeriv ℝ 1 zpq y‖ ≤
        BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ) :=
      (ae_restrict_mem (halfBallOpen m (2 * r)).isOpen.measurableSet).mono fun y hy ↦
        hzpq_b 1 (by norm_num) y hy
    have he := eLpNorm_le_of_ae_bound (p := s) hm hae
    rw [Measure.restrict_apply_univ] at he
    have hvol : volume H₂ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)) :=
      measure_mono fun y hy ↦ (mem_halfBallOpen.1 hy).1
    calc eLpNorm (iteratedFDeriv ℝ 1 zpq) s (volume.restrict H₂)
        ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r))) ^ s.toReal⁻¹ *
            ENNReal.ofReal (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ)) :=
          he.trans (by gcongr)
      _ = ENNReal.ofReal M_z1_u := by
          rw [mul_comm, ← ENNReal.ofReal_toReal hV₂_ne, ← ENNReal.ofReal_mul (by positivity)]
  let f_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q
  have hg_pos : ∀ x ∈ Ω, 0 < g x := fun x hx ↦ lt_of_lt_of_le hc_g (hg_lo x hx)
  have hf_cont : ContinuousOn f_rhs H₂ := by
    have hH₂_sub : H₂ ⊆ halfBall 0 0 c.R := fun y hy ↦
      mem_halfBall.2 ⟨ball_subset_ball h2r_lt.le (mem_halfBallOpen.1 hy).1,
        (mem_halfBallOpen.1 hy).2⟩
    have hlow := (continuousOn_tangentialTwiceRhsLow hΩ_open c hu hφ hg hg_pos hlam hLam hH_ell
      p q).mono hH₂_sub
    have hPhi_c : ContinuousOn c.Φ H₂ :=
      c.contDiffOn_Φ.continuousOn.mono
        fun y hy ↦ ball_subset_ball h2r_lt.le (mem_halfBallOpen.1 hy).1
    have hDPhi_c : ContinuousOn (fderiv ℝ c.Φ) H₂ :=
      (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
        fun y hy ↦ ball_subset_ball h2r_lt.le (mem_halfBallOpen.1 hy).1
    have hginv : ContinuousOn (fun y ↦ (g (c.Φ y))⁻¹) H₂ :=
      (hg.continuousOn.comp hPhi_c hH₂_maps).inv₀ fun y hy ↦ (hg_pos _ (hH₂_maps hy)).ne'
    have hD2g : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ g) (c.Φ y)) H₂ :=
      ((hg.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)).continuousOn_fderiv_of_isOpen
        hΩ_open le_rfl).comp hPhi_c hH₂_maps
    exact (hginv.mul ((hD2g.clm_apply (hDPhi_c.clm_apply continuousOn_const)).clm_apply
      (hDPhi_c.clm_apply continuousOn_const))).add hlow
  have hf_meas : AEStronglyMeasurable f_rhs (volume.restrict H₂) :=
    hf_cont.aestronglyMeasurable (halfBallOpen m (2 * r)).isOpen.measurableSet
  have hpde : ∀ y ∈ H₂,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = f_rhs y := fun y hy ↦ by
    have hy_R : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
      mem_halfBall.2 ⟨ball_subset_ball h2r_lt.le (mem_halfBallOpen.1 hy).1,
        (mem_halfBallOpen.1 hy).2⟩
    exact tangential_mongeAmpere_twice_full_identity hΩ_open c hu hφ hg hg_pos hdet hy_R p q
  have hzW_ae' : (TauCeti.Wkp.value 2 zW : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ)
      =ᵐ[volume.restrict (halfBallEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
      (fun z ↦ zpq ((eucSplitEquiv m).symm z)) := hzW_ae
  have hH_cont : ContinuousOn (mongeAmpereHessian u) Ω :=
    continuousOn_mongeAmpereHessian hΩ_open (hu.of_le (by norm_num))
  have hH_symm : ∀ x ∈ Ω, (mongeAmpereHessian u x).IsSymm := fun x hx ↦
    mongeAmpereHessian_isSymm ((hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))
  have hstep := tangential_step_lpNorm_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5) c hs hs_top
    (show 0 < 2 * r by positivity) h2r_lt hH_cont hH_symm hlam hLam hH_ell hlam_M hA₀_quad
    hA_osc hΛ hA_bnd hζ₂_cd hζ₂_cpt hζ₂_sub hζ₂_rng hζ₂_one hζ₂_M1 hζ₂_M2 hzpq_cd zW v0
    hzW_ae' hv0_ae hF_unif (by positivity : 0 ≤ M_z0_u) (by positivity : 0 ≤ M_z1_u)
    hf_meas (hf_le p q) hpde hz0_le hz1_le
  rwa [show (2 * r) / 2 = r by ring] at hstep

end CoreHelpers

end PaperLib.Analysis.PDE.MongeAmpere.Sb

end
